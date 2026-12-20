module

public import StationaryEnds.RiemannianAppendix.GaussProjection
public import StationaryEnds.RiemannianAppendix.AngularPair

/-!
# Curvature in arbitrary coordinates on the cut

A change of tangent frame multiplies each alternating two-tensor by
the determinant of the change. Both the sectional curvature numerator
and Hessian determinant thus acquire the area factor of the new
parameters. This removes the choice of orthonormal frame from the
curvature integrals.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown

namespace MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {f : E3 → ℝ} {x : E3}

theorem tangent_expand (hp : 0 < C.gradientSq f x)
    {u : E3} (hu : fderiv ℝ f x u = 0) :
    ∃ a b : ℝ, u = a • C.axis f x 0 + b • C.axis f x 1 := by
  rw [← C.gradient_pair,C.normal,map_smul,smul_apply,smul_eq_mul] at hu
  have hz := (mul_eq_zero.mp hu).resolve_left (Real.sqrt_pos.mpr hp).ne'
  have h := frame_resolution (C.adapted_ortho f x) u
  rw [Fin.sum_univ_three] at h
  unfold axis at hz
  refine ⟨g x (C.axis f x 0) u,g x (C.axis f x 1) u,?_⟩
  simpa only [axis,hz,zero_smul,add_zero] using h.symm


theorem curvature_first (x e d u v : E3) (a b : ℝ) :
    C.curvature x (a • e + b • d) u v =
      a • C.curvature x e u v + b • C.curvature x d u v := by
  simp only [curvature,map_add,map_smul,add_apply,smul_apply,smul_add,smul_sub]
  abel

theorem curvature_last (x e d u v : E3) (a b : ℝ) :
    C.curvature x u v (a • e + b • d) =
      a • C.curvature x u v e + b • C.curvature x u v d := by
  simp only [curvature,map_add,map_smul,smul_add,smul_sub]
  abel

theorem curvature_change (x e d z : E3) (a b c t : ℝ) :
    C.curvature x (a • e + b • d) (c • e + t • d) z =
      (a*t-b*c) • C.curvature x e d z := by
  rw [C.curvature_first,C.curvature_swap x e,C.curvature_swap x d _ z,
    C.curvature_first,C.curvature_first,C.curvature_same,C.curvature_same,
    C.curvature_swap x d e]
  simp only [smul_zero,zero_add,add_zero,smul_neg,neg_neg,smul_smul,sub_smul]
  abel

theorem sectional_change (x e d : E3) (a b c t : ℝ) :
    g x (C.curvature x (a • e + b • d) (c • e + t • d) (c • e + t • d)) (a • e + b • d) =
      (a*t-b*c)^2 * g x (C.curvature x e d d) e := by
  have h := C.skew x e d e d
  rw [C.symm x e] at h
  rw [C.curvature_change,C.curvature_last]
  simp only [map_smul,map_add,smul_apply,add_apply,smul_eq_mul,C.orthogonal]
  linear_combination (a*t-b*c)*b*c*h

def determinant2 (H : Bil3) (u v : E3) :=
  H u u * H v v - H u v ^ 2

theorem determinant_change {H : Bil3} (e d : E3) (he : H d e = H e d)
    (a b c t : ℝ) :
    determinant2 H (a • e + b • d) (c • e + t • d) = (a*t-b*c)^2 * determinant2 H e d := by
  simp only [determinant2,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,he]
  ring

def HessianForm (f : E3 → ℝ) (x : E3) : Bil3 :=
  (g x).comp (C.covD (C.gradient f) x)

theorem determinant_axes (f : E3 → ℝ) (x : E3) :
    determinant2 (g x) (C.axis f x 0) (C.axis f x 1) = 1 := by
  simp [determinant2,C.axis_pair]

theorem level_formula (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    {u v : E3} (hu : fderiv ℝ f x u = 0) (hv : fderiv ℝ f x v = 0) :
    C.levelCurvature f x * determinant2 (g x) u v =
      g x (C.curvature x u v v) u +
        determinant2 (C.HessianForm f x) u v / C.gradientSq f x := by
  obtain ⟨a,b,rfl⟩ := C.tangent_expand hp hu
  obtain ⟨c,t,rfl⟩ := C.tangent_expand hp hv
  have he : (C.HessianForm f x) (C.axis f x 1) (C.axis f x 0) =
      (C.HessianForm f x) (C.axis f x 0) (C.axis f x 1) := C.hessian_symm hf _ _
  rw [determinant_change _ _ (C.symm x _ _),C.determinant_axes,C.sectional_change,
    determinant_change _ _ he]
  simp only [levelCurvature,sectionCurvature,components,hessian,HessianForm,determinant2,
    ContinuousLinearMap.comp_apply]
  ring

theorem hessian_continuous (hf : ContDiffAt ℝ ∞ f x) :
    ContinuousAt (C.HessianForm f) x := by
  have h₁ : ContinuousAt (fderiv ℝ (C.gradient f)) x :=
    (C.gradient_smooth hf).continuousAt_fderiv (by simp)
  have h₂ := C.smoothΓ.continuous.continuousAt.clm_apply (C.gradient_smooth hf).continuousAt
  exact C.smooth.continuous.continuousAt.clm_comp (h₁.add h₂)

theorem determinant_continuous {G : E3 → Bil3} {u v : E3 → E3}
    (h : ContinuousAt G x) (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => determinant2 (G y) (u y) (v y)) x :=
  (((h.clm_apply hu).clm_apply hu).mul ((h.clm_apply hv).clm_apply hv)).sub
    (((h.clm_apply hu).clm_apply hv).pow 2)

theorem curvature_continuous {u v : E3 → E3} (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => C.curvature y (u y) (v y) (v y)) x := by
  have hΓ : ContinuousAt C.Γ x := C.smoothΓ.continuous.continuousAt
  have hd : ContinuousAt (fderiv ℝ C.Γ) x :=
    C.smoothΓ.contDiffAt.continuousAt_fderiv (by simp)
  have h₁ := ((hd.clm_apply hu).clm_apply hv).clm_apply hv
  have h₂ := ((hd.clm_apply hv).clm_apply hu).clm_apply hv
  have h₃ := (hΓ.clm_apply hu).clm_apply ((hΓ.clm_apply hv).clm_apply hv)
  have h₄ := (hΓ.clm_apply hv).clm_apply ((hΓ.clm_apply hu).clm_apply hv)
  exact (((h₁.sub h₂).add h₃).sub h₄)

theorem level_continuous (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hp : 0 < C.gradientSq f x) : ContinuousAt (C.levelCurvature f) x := by
  let u := C.tangent f (fun _ => C.axis f x 0)
  let v := C.tangent f (fun _ => C.axis f x 1)
  have hs := hf.self_of_nhds
  have hu : ContinuousAt u x := (C.tangent_smooth hs hp contDiffAt_const).continuousAt
  have hv : ContinuousAt v x := (C.tangent_smooth hs hp contDiffAt_const).continuousAt
  have hu₀ : u x = C.axis f x 0 := C.project_eq (C.axis_tangent _ _ (by decide))
  have hv₀ : v x = C.axis f x 1 := C.project_eq (C.axis_tangent _ _ (by decide))
  let d := fun y => determinant2 (g y) (u y) (v y)
  have hg : ContinuousAt g x := C.smooth.continuous.continuousAt
  have hd : ContinuousAt d x := determinant_continuous hg hu hv
  have h₀ : d x ≠ 0 := by
    unfold d
    rw [hu₀,hv₀,C.determinant_axes]
    exact one_ne_zero
  have hh := determinant_continuous (C.hessian_continuous hs) hu hv
  have hk := (hg.clm_apply (C.curvature_continuous hu hv)).clm_apply hu
  have hq := (C.gradientSq_smooth hs).continuousAt
  refine ((hk.add (hh.div hq hp.ne')).div hd h₀).congr ?_
  filter_upwards [hf,hq.tendsto.eventually (lt_mem_nhds hp),hd.eventually_ne h₀]
    with y hy hhy hdy
  exact ((eq_div_iff hdy).mpr (C.level_formula hy hhy
    (C.projected_tangent hhy (C.axis f x 0))
    (C.projected_tangent hhy (C.axis f x 1)))).symm

end MetricConnection

end StationaryEnds.RiemannianAppendix
