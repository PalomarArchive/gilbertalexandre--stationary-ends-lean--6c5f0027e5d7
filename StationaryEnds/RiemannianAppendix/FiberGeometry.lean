module

public import StationaryEnds.RiemannianAppendix.FiberRotation

/-!
# Signed area and exterior derivative in angular coordinates
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff RealInnerProductSpace

namespace Cut.Fiber

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w L : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable (A : Angles Φ P) (B : MetricFace C Φ μ P)
variable {K M : ℝ} {v : E3 → ℝ} {d : Stokes.Form E3}


def pull (W : Stokes.Form E3) (v z : Plane) := W (A.u z) (fderiv ℝ A.u z v)

def signed (z : Plane) :=
  triple (normal (T.pull Φ) (A.u z)) (A.du z) (A.dv z)

theorem pull_period {i : Plane} (hi : Function.Periodic A.u i) (W : Stokes.Form E3)
    (v : Plane) : Function.Periodic (pull A W v) i := by
  intro z
  have hh : fderiv ℝ A.u (z+i) = fderiv ℝ A.u z := by
    have h : (fun y => A.u (y+i)) = A.u := funext hi
    rw [← fderiv_comp_add_right,h]
  rw [pull,pull,hi,hh]

theorem pull_deriv (W : Stokes.Form E3) {z : Plane}
    (hw : ContDiffAt ℝ 1 W (A.u z)) (u v : Plane) :
    fderiv ℝ (pull A W v) z u =
      fderiv ℝ W (A.u z) (fderiv ℝ A.u z u) (fderiv ℝ A.u z v) +
      W (A.u z) (fderiv ℝ (fderiv ℝ A.u) z u v) := by
  have hW := (hw.differentiableAt one_ne_zero).hasFDerivAt.comp z (A.regular_u z).hasFDerivAt
  have hd := (A.regular_d z).hasFDerivAt
  have he := hW.clm_apply (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v z))
  change fderiv ℝ (fun x => (W ∘ A.u) x (fderiv ℝ A.u x v)) z u = _
  rw [he.fderiv]
  simp [add_comm]

variable [BorelSpace X] [LocallyConnectedSpace X]
include B

theorem tangent (z v : Plane) : ⟪normal (T.pull Φ) (A.u z),fderiv ℝ A.u z v⟫ = 0 := by
  rw [normal_dot,A.tangent B z v,mul_zero]

theorem unit (z : Plane) : ‖normal (T.pull Φ) (A.u z)‖ = 1 :=
  (FaceAtlas.unit_near B (x := A.u z) (A.mem z)).self_of_nhds.2

theorem signed_cont : Continuous (signed A) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hn := (FaceAtlas.unit_near B (x := A.u z) (A.mem z)).self_of_nhds
  have hc := hn.1.continuousAt.comp A.smooth.continuous.continuousAt
  have hd := (A.smooth.continuous_fderiv (by norm_num)).continuousAt (x := z)
  exact ((volumeForm.continuous.continuousAt.comp hc).clm_apply
    (hd.clm_apply continuousAt_const)).clm_apply (hd.clm_apply continuousAt_const)

theorem unsigned (z : Plane) :
    |signed A z| * Surface.density (g (A.u z)) (normal (T.pull Φ)) (A.u z) =
      √(A.gram2 g z) := by
  have h := reference_basis (unit A B z) (seed_ne _ _)
  have he := h.determinant (C.symm (A.u z)) (tangent A B z (1,0)) (tangent A B z (0,1))
  have hu : √(determinant2 (innerSL ℝ) (A.du z) (A.dv z)) = |signed A z| := by
    rw [signed,Angles.du,Angles.dv,← sqrt_sq_eq_abs,triple_sq (unit A B z) (tangent A B z (1,0)) (tangent A B z (0,1))]
    rfl
  rw [← hu,mul_comm]
  exact he.symm

theorem orientation : ∃ e : ℝ, |e| = 1 ∧ ∀ z, e * signed A z = |signed A z| := by
  by_cases h : ∀ z, 0 ≤ signed A z
  · exact ⟨1,abs_one,fun z => by rw [one_mul,abs_of_nonneg (h z)]⟩
  push Not at h
  obtain ⟨x,hx⟩ := h
  refine ⟨-1,by norm_num,fun z => ?_⟩
  have ht : signed A z ≤ 0 := by
    by_contra! hp
    obtain ⟨u,_,he⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ z)
      (signed_cont A B).continuousOn (show (0:ℝ) ∈ Icc (signed A x) (signed A z) from ⟨hx.le,hp.le⟩)
    have hh := unsigned A B u
    rw [he,abs_zero,zero_mul] at hh
    exact (sqrt_pos.mpr (A.gram_pos C u)).ne hh
  rw [abs_of_nonpos ht,neg_one_mul]

theorem exterior {W : Stokes.Form E3} {z : Plane} (hw : ContDiffAt ℝ 1 W (A.u z)) :
    fderiv ℝ (pull A W (0,1)) z (1,0) - fderiv ℝ (pull A W (1,0)) z (0,1) =
      signed A z * curl (normal (T.pull Φ)) W (A.u z) := by
  rw [pull_deriv A W hw,pull_deriv A W hw,
    ((A.smooth.contDiffAt (x := z)).isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,1),
    add_sub_add_right_eq_sub]
  exact curl_tangent W (unit A B z) (tangent A B z (1,0)) (tangent A B z (0,1))

theorem rotate_pull {u : E3 → ℝ} {z : Plane} (hd : Spin.Representative d (A.u z) u) :
    let W := rotate g (normal (T.pull Φ)) d
    ContDiffAt ℝ 1 W (A.u z) ∧
    fderiv ℝ (pull A W (0,1)) z (1,0) - fderiv ℝ (pull A W (1,0)) z (0,1) =
      signed A z * (Surface.density (g (A.u z)) (normal (T.pull Φ)) (A.u z) *
        metricLaplace C (T.pull Φ) u (A.u z)) := by
  let N := normal (T.pull Φ)
  have h := FaceAtlas.unit_near B (x := A.u z) (A.mem z)
  have he := rotate_local (g := g) (N := N) hd.2
  have hu : ContDiffAt ℝ 2 u (A.u z) := hd.1.of_le (by simp)
  have hw := (globalStar_smooth C h hu).congr_of_eventuallyEq he
  refine ⟨hw,?_⟩
  rw [exterior A B hw]
  have hc : curl N (rotate g N d) (A.u z) = curl N (globalStar g N u) (A.u z) := by
    rw [curl,curl,he.fderiv_eq]
  exact congrArg (signed A z * ·) (hc.trans (globalStar_curl C hu
    (B.F.regular _ (A.in_strip B z)) (B.F.positive _ (A.in_strip B z)) h))

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
