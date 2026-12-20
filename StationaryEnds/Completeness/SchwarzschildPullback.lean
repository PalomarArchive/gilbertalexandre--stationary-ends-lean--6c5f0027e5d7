module

public import StationaryEnds.Completeness.SchwarzschildOrbit
public import StationaryEnds.Completeness.SchwarzschildFilling

/-!
# Pullback at the inner Schwarzschild end

The radial coordinate R = 1 + 1/r sends spatial infinity to the
finite endpoint R = 1. Compute its differential and identify the
smoothly filled metric with the Schwarzschild pullback on the tail.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Sharpness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open Completion Completion.Coupled.Ernst
open scoped Matrix ENNReal


def radialMap (x : E3) := ((‖x‖ + 1) / ‖x‖^2) • x

variable {x : E3}

lemma radialMap_smooth (hx : 0 < ‖x‖) : ContDiffAt ℝ ∞ radialMap x := by
  have hr : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x :=
    contDiffAt_id.norm ℝ (norm_pos_iff.mp hx)
  exact ((hr.add contDiffAt_const).div (hr.pow 2) (by positivity)).smul contDiffAt_id

lemma radialMap_norm (hx : 0 < ‖x‖) :
    ‖radialMap x‖ = (‖x‖ + 1) / ‖x‖ := by
  rw [radialMap,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

lemma rad_eq (y : E3) : HarmonicRicci.rad y.ofLp = ‖y‖ := by
  rw [HarmonicRicci.rad,show sqR y.ofLp = ‖y‖^2 by
    simp only [sqR,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs],Real.sqrt_sq (norm_nonneg _)]

lemma radialMap_exterior (hx : 0 < ‖x‖) : (radialMap x).ofLp ∈ exterior := by
  change 1 < HarmonicRicci.rad _
  rw [rad_eq,radialMap_norm hx,lt_div_iff₀ hx]
  linarith

lemma norm_deriv {q : ℝ → E3} {u : E3} {t : ℝ} (hq : HasDerivAt q u t)
    (hp : 0 < ‖q t‖) : HasDerivAt (fun s => ‖q s‖) (⟪q t,u⟫ / ‖q t‖) t := by
  have hd := hq.norm_sq.sqrt (sq_pos_of_pos hp).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  convert hd using 1
  field_simp

lemma radialMap_derivative (hx : 0 < ‖x‖) (u : E3) :
    fderiv ℝ radialMap x u = (-(‖x‖+2) * ⟪x,u⟫ / ‖x‖^4) • x +
      ((‖x‖+1) / ‖x‖^2) • u := by
  let f (t : ℝ) := x + t • u
  have hf : HasDerivAt f u 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have h₀ : f 0 = x := by simp [f]
  have hp : 0 < ‖f 0‖ := h₀.symm ▸ hx
  have hh := norm_deriv hf hp
  have hd := ((hh.add_const 1).div hf.norm_sq (by positivity)).smul hf
  have hm := ((radialMap_smooth hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hf
  have he := hm.unique hd
  simp only [Pi.div_apply,h₀] at he
  rw [he,add_comm]
  congr 2
  field_simp
  ring

lemma orbit_apply (x u w : E3) :
    ADM.form orbit x u w = (1 - 1/‖x‖^2) * ⟪u,w⟫ +
      (1/‖x‖^4) * (⟪x,u⟫ * ⟪x,w⟫) := by
  let B : Bil3 := (1 - 1/‖x‖^2) • flatMetric +
    (1/‖x‖^4) • (flatMetric x).smulRight (flatMetric x)
  change ADM.form orbit x u w = B u w
  refine Punctured.basis_ext (B := B) ?_ u w
  intro i j
  rw [ADM.form,matBil_single]
  simp [orbit,HarmonicRicci.schwG,HarmonicRicci.sA,HarmonicRicci.sB,
    HarmonicRicci.dl,rad_eq,B,flatMetric_apply,EuclideanSpace.inner_single_right,PiLp.single_apply,eq_comm]

lemma radial_pair (hx : 0 < ‖x‖) (u : E3) :
    ⟪radialMap x, fderiv ℝ radialMap x u⟫ =
      -(‖x‖+1) * ⟪x,u⟫ / ‖x‖^4 := by
  rw [radialMap_derivative hx,radialMap]
  simp only [real_inner_smul_left,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp
  ring

lemma derivative_pair (hx : 0 < ‖x‖) (u w : E3) :
    ⟪fderiv ℝ radialMap x u,fderiv ℝ radialMap x w⟫ =
      ((‖x‖ + 1) / ‖x‖^2)^2 * ⟪u,w⟫ -
      ((‖x‖ + 2)/‖x‖^5) * (⟪x,u⟫ * ⟪x,w⟫) := by
  rw [radialMap_derivative hx,radialMap_derivative hx]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm u x]
  field_simp
  ring

lemma pullback (hx : 1 ≤ ‖x‖) (u w : E3) :
    filled x u w = ADM.form orbit (radialMap x) (fderiv ℝ radialMap x u)
      (fderiv ℝ radialMap x w) := by
  have hp : 0 < ‖x‖ := zero_lt_one.trans_le hx
  rw [filled_apply,radius_eq hx,orbit_apply,derivative_pair hp,radial_pair hp,radial_pair hp,
    radialMap_norm hp]
  field_simp
  ring

lemma pulled_lapse (hx : 1 ≤ ‖x‖) (pos : Bool) :
    ernstVf (target pos) (radialMap x).ofLp = lapse pos x := by
  have hp : 0 < ‖x‖ := zero_lt_one.trans_le hx
  rw [target_lapse pos (radialMap_exterior hp),rad_eq,radialMap_norm hp,lapse,radius_eq hx]
  have h₁ : (‖x‖ + 1) / ‖x‖ - 1 = ‖x‖⁻¹ := by field_simp; ring
  have h₂ : (‖x‖ + 1) / ‖x‖ + 1 = (1 + 2 * ‖x‖) / ‖x‖ := by field_simp; ring
  rw [h₁,h₂]
  cases pos <;> simp <;> field_simp

lemma pullback_coefficients {y : Coords} (hy : 1 ≤ ‖coordMap y‖) :
    pullMetric (ADM.inCoords radialMap) orbit y = inCoords (chartMetric filled) y := by
  refine ADM.pullMetric_coords
    ((radialMap_smooth (zero_lt_one.trans_le hy)).differentiableAt (by simp)) ?_
  intro u w
  change physicalForm (chartMetric filled) (coordMap y) u w = _
  rw [chartMetric_field]
  exact pullback hy _ _

end StationaryEnds.Completeness.Sharpness
