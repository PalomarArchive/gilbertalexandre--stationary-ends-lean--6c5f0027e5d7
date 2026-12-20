module

public import StationaryEnds.RiemannianAppendix.DegreeForms

/-!
# Oriented projections about a regular pole
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

/-- Moving the pole by the elementary rotation in its meridian plane. -/
private theorem meridian {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ℝ} {d : V} (h : c^2 + ‖d‖^2 = 1) (hc : 0 < c) (t : ℝ) (u : V) :
    (c*t + ⟪d,u⟫)^2 + ‖u - (t + ⟪d,u⟫/(1+c)) • d‖^2 = t^2 + ‖u‖^2 := by
  have hp : 0 < 1+c := by linarith
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm d u,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,show ‖d‖^2 = 1-c^2 by linarith]
  field_simp
  ring

def planeL : E3 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap {
    toFun := plane
    map_add' := by intro x y; ext i; fin_cases i <;> rfl
    map_smul' := by intro t y; ext i; fin_cases i <;> rfl }

theorem planeL_apply (p : E3) : planeL p = plane p := rfl

def join2 (v : E2) (t : ℝ) : E3 := WithLp.toLp 2 ![v 0, v 1, t]

theorem plane_join (v : E2) (t : ℝ) : plane (join2 v t) = v := by
  ext i
  fin_cases i <;> rfl

theorem split_inner (x y : E3) :
    ⟪x,y⟫ = x 2*y 2 + ⟪plane x,plane y⟫ := by
  rw [inner3,inner2]
  change _ = x 2*y 2 + (x 0*y 0 + x 1*y 1)
  ring

theorem split_norm (x : E3) : (x 2)^2 + ‖plane x‖^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq x,split_inner,real_inner_self_eq_norm_sq,sq]

theorem join_norm (v : E2) (t : ℝ) : ‖join2 v t‖^2 = t^2 + ‖v‖^2 := by
  rw [← split_norm,plane_join]
  rfl

def proj2 (d : E3) : E3 →L[ℝ] E2 :=
  planeL - (EuclideanSpace.proj 2 + (1+d 2)⁻¹ •
    (innerSL ℝ (plane d)).comp planeL).smulRight (plane d)

def proj3 (d : Quat) : Quat →L[ℝ] E3 :=
  ContinuousLinearMap.snd ℝ ℝ E3 -
    (ContinuousLinearMap.fst ℝ ℝ E3 + (1+d.1)⁻¹ •
      (innerSL ℝ d.2).comp (ContinuousLinearMap.snd ℝ ℝ E3)).smulRight d.2

theorem proj2_apply (d u : E3) :
    proj2 d u = plane u - (u 2 + ⟪plane d,plane u⟫/(1+d 2)) • plane d := by
  rw [div_eq_inv_mul]
  rfl

theorem proj3_apply (d u : Quat) :
    proj3 d u = u.2 - (u.1 + ⟪d.2,u.2⟫/(1+d.1)) • d.2 := by
  rw [div_eq_inv_mul]
  rfl

theorem proj2_norm {d : E3} (hd : ‖d‖ = 1) (hd' : 0 < d 2) (y : E3) :
    (height2 d y)^2 + ‖proj2 d y‖^2 = ‖y‖^2 := by
  rw [height2,split_inner,proj2_apply,← split_norm y]
  exact meridian (by rw [split_norm,hd,one_pow]) hd' _ _

theorem proj3_norm {d : Quat} (hd : unit d) (hd' : 0 < d.1) (y : Quat) :
    (height3 d y)^2 + ‖proj3 d y‖^2 = y.1^2 + ‖y.2‖^2 := by
  rw [height3,proj3_apply]
  exact meridian hd hd' _ _

theorem proj2_isometry {d : E3} (hd : ‖d‖ = 1) (hd' : 0 < d 2) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∀ x : E3, plane (Q x) = proj2 d x ∧ Q x 2 = height2 d x := by
  let L : E3 →ₗ[ℝ] E3 := {
    toFun := fun x => join2 (proj2 d x) (height2 d x)
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [join2,height2,inner_add_right]
    map_smul' := by
      intro t y
      ext i
      fin_cases i <;> simp [join2,height2,real_inner_smul_right] }
  have hL (x : E3) : ‖L x‖ = ‖x‖ := by
    have hn : ‖L x‖^2 = ‖x‖^2 := by
      change ‖join2 _ _‖^2 = _
      rw [join_norm,proj2_norm hd hd']
    nlinarith [norm_nonneg (L x),norm_nonneg x]
  exact ⟨(LinearIsometry.mk L hL).toLinearIsometryEquiv rfl,
    fun x => ⟨plane_join _ _,rfl⟩⟩

private theorem area_sub (d u v : E2) (a b : ℝ) :
    area (u-a • d) (v-b • d) = area u v - a*area d v + b*area d u := by
  simp only [area,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem triple_sub (d u v w : E3) (a b c : ℝ) :
    triple (u-a • d) (v-b • d) (w-c • d) =
      triple u v w - a*triple d v w - b*triple d w u - c*triple d u v := by
  simp only [triple,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem plane_volume (d u v : E3) : triple d u v =
    d 2*area (plane u) (plane v) - u 2*area (plane d) (plane v) +
      v 2*area (plane d) (plane u) := by
  simp [triple,area,plane]
  ring

theorem proj2_area {d : E3} (hd : ‖d‖ = 1) (hd' : 0 < d 2) (u v : E3) :
    area (proj2 d u) (proj2 d v) = triple d u v := by
  have h := area_resolve (plane d) (plane d) (plane u) (plane v)
  rw [real_inner_self_eq_norm_sq,show ‖plane d‖^2 = 1 - (d 2)^2 by
    nlinarith [split_norm d]] at h
  rw [proj2_apply,proj2_apply,area_sub,plane_volume]
  apply mul_left_cancel₀ (show 1+d 2 ≠ 0 by linarith)
  field_simp
  linear_combination h

theorem proj3_volume {d : Quat} (hd : unit d) (hd' : 0 < d.1) (u v w : Quat) :
    triple (proj3 d u) (proj3 d v) (proj3 d w) = jac3 d u v w := by
  have h := triple_resolve d.2 d.2 u.2 v.2 w.2
  rw [real_inner_self_eq_norm_sq,show ‖d.2‖^2 = 1 - d.1^2 by
    unfold unit at hd; linarith] at h
  rw [proj3_apply,proj3_apply,proj3_apply,triple_sub,jac3]
  apply mul_left_cancel₀ (show 1+d.1 ≠ 0 by linarith)
  field_simp
  linear_combination h

theorem pole2_eq {d x : E3} (hd : ‖d‖ = 1) (hx : ‖x‖ = 1)
    (h : height2 d x = 1) : x = d := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  unfold height2 at h
  nlinarith [norm_sub_sq_real d x]

theorem pole3_eq {d x : Quat} (hd : unit d) (hx : unit x)
    (h : height3 d x = 1) : x = d := by
  unfold unit at hd hx
  unfold height3 at h
  have he : (d.1-x.1)^2 + ‖d.2-x.2‖^2 = 0 := by
    rw [norm_sub_sq_real]
    linear_combination hd + hx - 2*h
  apply Prod.ext
  · nlinarith [sq_nonneg ‖d.2-x.2‖]
  · have hv : d.2-x.2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg (d.1-x.1)])
    exact (sub_eq_zero.mp hv).symm

theorem proj2_det {d : E3} (hd : ‖d‖ = 1) (hd' : 0 < d 2)
    {U : E2 → E3} {x : E2} (hU : DifferentiableAt ℝ U x)
    (h : ∀ᶠ y in 𝓝 x, ‖U y‖ = 1) :
    height2 d (U x) * chartJac2 U x = (fderiv ℝ (proj2 d ∘ U) x).det := by
  rw [fderiv_comp x (proj2 d |>.differentiableAt) hU,
    (proj2 d).hasFDerivAt.fderiv,det2]
  simp only [ContinuousLinearMap.comp_apply]
  rw [proj2_area hd hd', projected_area d h.self_of_nhds (tangent2 hU h _) (tangent2 hU h _)]
  rfl

theorem proj3_det {d : Quat} (hd : unit d) (hd' : 0 < d.1)
    {U : E3 → Quat} {x : E3} (hU : DifferentiableAt ℝ U x)
    (h : ∀ᶠ y in 𝓝 x, unit (U y)) :
    height3 d (U x) * chartJac3 U x = (fderiv ℝ (proj3 d ∘ U) x).det := by
  rw [fderiv_comp x (proj3 d |>.differentiableAt) hU,
    (proj3 d).hasFDerivAt.fderiv,det3]
  simp only [ContinuousLinearMap.comp_apply]
  rw [proj3_volume hd hd',
    projected_volume d h.self_of_nhds (tangent3 hU h _) (tangent3 hU h _) (tangent3 hU h _)]
  rfl

theorem plane_det {U : E2 → E3} {x : E2} (hU : DifferentiableAt ℝ U x)
    (h : ∀ᶠ y in 𝓝 x, ‖U y‖ = 1) :
    (U x) 2 * chartJac2 U x = (fderiv ℝ (planeL ∘ U) x).det := by
  let e : E3 := EuclideanSpace.single 2 1
  have ht := projected_area e h.self_of_nhds
    (tangent2 hU h (EuclideanSpace.single 0 1)) (tangent2 hU h (EuclideanSpace.single 1 1))
  rw [fderiv_comp x planeL.differentiableAt hU,planeL.hasFDerivAt.fderiv,det2]
  simp only [ContinuousLinearMap.comp_apply,planeL_apply]
  rw [plane_volume] at ht
  simpa [height2,chartJac2,e,EuclideanSpace.inner_single_left,area,plane,Pi.single_apply] using ht.symm

theorem snd_det {U : E3 → Quat} {x : E3} (hU : DifferentiableAt ℝ U x)
    (h : ∀ᶠ y in 𝓝 x, unit (U y)) :
    (U x).1 * chartJac3 U x = (fderiv ℝ (Prod.snd ∘ U) x).det := by
  have ht := projected_volume (1,0) h.self_of_nhds
    (tangent3 hU h (EuclideanSpace.single 0 1)) (tangent3 hU h (EuclideanSpace.single 1 1))
    (tangent3 hU h (EuclideanSpace.single 2 1))
  rw [Function.comp_def,(hU.hasFDerivAt.snd).fderiv,det3]
  simpa [height3,chartJac3,jac3,triple] using ht.symm

end StationaryEnds.RiemannianAppendix.Cut.Degree
