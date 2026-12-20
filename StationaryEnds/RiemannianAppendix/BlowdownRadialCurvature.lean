module

public import StationaryEnds.RiemannianAppendix.BlowdownDiskHessian

/-!
# Curvature in the radial direction

The commutator of the covariant derivatives of the homothetic
field vanishes. Hence every smooth radial test has zero Ricci
contraction in the limiting metric.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

open MetricConnection

variable {x : E3}

lemma curvature_null {H : E3 → Bil3} {C : MetricConnection H} {V : E3 → E3}
    (hs : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y ∧ Homothety.Equation C V y)
    (a b : E3) : C.curvature x a b (V x) = 0 := by
  have he : ∀ᶠ y in 𝓝 x, HasFDerivAt V (Homothety.rhs C V y) y := by
    filter_upwards [hs] with y hy
    rw [← (Homothety.equation_iff y).mp hy.2]
    exact hy.1.hasFDerivAt
  have hd := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ E3) x).sub
    (((C.smoothΓ.differentiable (by simp)) x).hasFDerivAt.clm_apply hs.self_of_nhds.1.hasFDerivAt)
  have ht := second_derivative_symmetric_of_eventually he hd a b
  simp only [sub_apply,zero_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at ht
  have hf := hs.self_of_nhds.2
  have hg (u : E3) : fderiv ℝ V x u = u - C.Γ x u (V x) := eq_sub_of_add_eq (hf u)
  rw [hg,hg,map_sub,map_sub,sub_apply,sub_apply,C.gamma_symm x a,C.gamma_symm x b,
    C.torsion x a b,C.torsion x (C.Γ x a (V x)),C.torsion x (C.Γ x b (V x))] at ht
  unfold MetricConnection.curvature
  convert sub_eq_zero.mpr ht.symm using 1
  abel

variable {D} {C : MetricConnection g} {i : Fin D.m}

lemma Rigid.euler_smooth (h : D.Rigid C) (hx : x ∈ ball 0 4) (i : Fin D.m) :
    ContDiffAt ℝ ∞ (D.euler C i) x := by
  have hr := h.smooth i x hx
  exact (D.connection C i).gradient_smooth (by unfold potential; fun_prop)

lemma Rigid.euler_kernel (h : D.Rigid C) (hx : x ∈ ball 0 4) (i : Fin D.m) (a b : E3) :
    (D.connection C i).curvature x a b (D.euler C i x) = 0 := by
  apply curvature_null (V:=D.euler C i)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact ⟨(h.euler_smooth hy i).differentiableAt (by simp),h.homothetic i y hy⟩

lemma Rigid.test_ricci (h : D.Rigid C) (hS : Tendsto S atTop atTop)
    (hx : x ∈ ball 0 4) (i : Fin D.m) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    (D.connection C i).ricci x (raised (Extension.metric (D.H i) x)
      (fderiv ℝ (χ ∘ D.radius i) x)) = 0 := by
  let H := D.connection C i
  let F := raised (Extension.metric (D.H i) x) (fderiv ℝ (χ ∘ D.radius i) x)
  let a := deriv χ (D.radius i x) / D.radius i x
  have hr : 0 < D.radius i x := lt_of_lt_of_le (by norm_num)
    (D.interior_band hS i (ball_subset_closedBall
      (ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hx))).1
  have hd := (h.smooth i x hx).differentiableAt (by simp)
  have he : F = a • D.euler C i x := by
    apply H.ext_vec
    intro u
    have hh := ((hχ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hd.hasFDerivAt)
    rw [euler_eq C hd,smul_smul,show a * D.radius i x = deriv χ (D.radius i x) from
      div_mul_cancel₀ _ hr.ne']
    unfold F
    rw [raised_pair (H.pos x),hh.fderiv,smul_apply,map_smul,smul_apply,H.gradient_pair]
  change H.ricci x F = 0
  obtain ⟨W,hW⟩ := H.exists_orthonormal x
  rw [← H.ricciPair_self,H.ricciPair_frame _ _ hW]
  apply Finset.sum_eq_zero
  intro j _
  have hn : H.curvature x (W (axes j)) F F = 0 := by
    have hh := h.euler_kernel hx i (W (axes j)) F
    change H.curvature _ _ _ _ = _ at hh
    rw [H.curvature_form] at hh ⊢
    exact (congrArg ((Completion.Frame.curvature H.Γ x (W (axes j)) F)) he).trans
      (by rw [map_smul,hh,smul_zero])
  simp only [hn,map_zero,zero_apply]

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
