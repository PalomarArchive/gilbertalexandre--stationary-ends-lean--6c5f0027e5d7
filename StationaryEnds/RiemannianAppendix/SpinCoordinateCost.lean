module

public import StationaryEnds.RiemannianAppendix.SpinCoordinate

/-!
# Boundary cost of the coordinate reference

The angular derivative of the normalized first coordinate direction
is bounded by its physical covariant derivative. The wedge product
contributes only the tangential derivative of the circle phase.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Surface

variable {S : Set E3} {P : Ramp} {f k : E3 → ℝ} {D : Stokes.Form E3}
    {Y : Plane → E3} {F G : Plane → ℝ} {a b : ℤ} {z v w : Plane} {R H : ℝ}
    {g : E3 → Bil3} (C : MetricConnection g)

include C in
lemma metric_inner_unit {x u v : E3} (hu : g x u u = 1) :
    |g x u v| ≤ √(g x v v) := by
  have h := C.cauchy x u v
  rw [hu,one_mul] at h
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

lemma reference_bound (hY : Defining S Y k) (hF : PeriodicLift F a b)
    (h : TangentBound C Y R G) (hz : P.active (F z))
    (hR : 0 < R) (hv : g (Y z) (fderiv ℝ Y z v) (fderiv ℝ Y z v) = 1) :
    R * |angular C Y (referenceAxis g Y k) z v| ≤ G z := by
  let A := referenceAxis g Y k z
  let U := coordinateTangent g Y
  have hh : R * √(g (Y z) (along C Y U z v) (along C Y U z v)) ≤ G z := by
    have he := h z v
    dsimp only at he
    rw [hv,sqrt_one,mul_one] at he
    rw [along_apply]
    exact he
  have ho : Ortho (g (Y z)) A := (hY.direction_frame F P).ortho C hz
  unfold referenceAxis
  rw [(hY.direction_frame F P).aligned_apply C hF.smooth.continuous hz,hY.coordinate]
  exact (mul_le_mul_of_nonneg_left (metric_inner_unit C ho.bb) hR.le).trans hh

theorem RegularTrace.reference_line (T : RegularTrace S f D Y k F a b P)
    (hd : ∀ x ∈ S, ∀ u, g x u u = 1 → R * |D x u| ≤ H) (hR : 0 < R)
    (h : TangentBound C Y R G) (hz : P.active (F z)) :
    |P.line F (fun z v => angular C Y (referenceAxis g Y k) z v) z| ≤
      |deriv P.degree (F z)| * (H * G z * areaElement g Y z / R^2) := by
  obtain ⟨v,w,hv,hw⟩ := T.params (g := g) hz
  have ho : Ortho (g (Y z)) (fderiv ℝ Y z v,fderiv ℝ Y z w) := by
    rw [hv,hw]
    exact T.frame C hz
  have he : D (Y z) (fderiv ℝ Y z v) = 0 := by rw [hv,(T.unit C hz).2.1]
  have h₁ := hd (Y z) (T.boundary.mem z) (fderiv ℝ Y z w) ho.bb
  have h₂ := reference_bound C T.boundary T.lift h hz hR (v := v) ho.aa
  rw [T.toTrace.area_line C ho he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [le_div_iff₀ (by positivity : 0 < R^2)]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ R * |D (Y z) (fderiv ℝ Y z w)|).trans h₁))
    (show 0 ≤ areaElement g Y z from sqrt_nonneg _)
  linarith

end Spin

end StationaryEnds.RiemannianAppendix.Cut
