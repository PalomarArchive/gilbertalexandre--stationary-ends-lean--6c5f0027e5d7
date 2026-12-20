module

public import StationaryEnds.Completeness.SchwarzschildPullback

/-!
# The two filled stationary products satisfy the vacuum equations

Pull back the literal Schwarzschild orbit equations on the tail.
The shift and twist both vanish. The stationary reduction then
computes vanishing spacetime Ricci for the actual matrix inverse.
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


variable {x : E3}

lemma stationary (pos : Bool) (hx : 1 < ‖x‖) :
    StationaryAt (chartMetric filled) (lapse pos) 0 x := by
  have hp : 0 < ‖x‖ := zero_lt_one.trans hx
  have hc : ∀ᶠ y in 𝓝 (vec x), 1 ≤ ‖coordMap y‖ :=
    (coordMap.continuous.norm.continuousAt.eventually (lt_mem_nhds hx)).mono
      (fun _ h => h.le)
  have hs : ContDiffAt ℝ 3 (ADM.inCoords radialMap) (vec x) := by
    change ContDiffAt ℝ 3 (ofLpL ∘ radialMap ∘ toLpL) (vec x)
    have hr : ContDiffAt ℝ 3 radialMap (toLpL (vec x)) := (radialMap_smooth hp).of_le (by simp)
    exact ofLpL.contDiff.contDiffAt.comp _ (hr.comp _ toLpL.contDiff.contDiffAt)
  have he := radialMap_exterior hp
  have hg := StationaryAt.pull_literal (z := vec x) (Φ := ADM.inCoords radialMap)
    (g' := inCoords (chartMetric filled)) (target_equations pos he)
    (metric_regular he) (target_smooth pos he)
    (by rw [show ernstOmegaf (target pos) = fun _ => 0 from funext (target_twist pos)]
        exact contDiffAt_const)
    hs (hc.mono fun _ h => pullback_coefficients h)
    (Eventually.of_forall fun _ => connection.chart_positive _)
  refine ⟨connection.chart_positive _,lapse_pos pos _,(lapse_smooth pos).contDiffAt,
    contDiffAt_const,orbit_congr hg ?_ ?_⟩
  · exact hc.mono (fun _ h => pulled_lapse h pos)
  exact Eventually.of_forall (fun _ => target_twist pos _)

set_option maxHeartbeats 800000 in
lemma static_vacuum {g : E3 → Bil3} {v : E3 → ℝ} (C : MetricConnection g)
    (hp : ∀ x, 0 < v x) (h : StationaryAt (chartMetric g) v 0 x) :
    RawVacuumAt (chartMetric g) v 0 x := by
  let V := inCoords v
  let Q := inCoords (chartMetric g)
  let Qi := inCoords (fun y => (chartMetric g y)⁻¹)
  have hi : (fun p => (stat4 V 0 Q p)⁻¹) = stat4Inv V 0 Qi := by
    funext p
    exact Matrix.inv_eq_right_inv (stationaryMetric4D_mul_inv (hp _).ne'
      (Matrix.mul_nonsing_inv _ (C.chart_positive _).det_pos.ne'.isUnit))
  refine ⟨h.positive,h.lapse,fun _ _ =>
    ((C.smooth.contDiffAt.clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).of_le (by simp),h.norm,contDiffAt_const,fun i j => ?_⟩
  rw [hi]
  have hv : ContDiffAt ℝ 3 V (vec x) :=
    (h.norm.comp (vec x) coordMap.contDiff.contDiffAt).of_le (by simp)
  let p : Fin 4 → ℝ := Fin.cons (0:ℝ) (vec x)
  have ho : Eikonal.OrbitEquations Q Qi V (fun _ => 0) (spat p) := h.orbit
  refine ricci4D_stationaryMetric_eq_zero (γ := Q) (γi := Qi) (V := V) (α := 0)
    («ω» := fun _ => 0) (p := p) hv (fun _ => contDiffAt_const)
    (C.metricC3 x) contDiffAt_const h.lapse h.positive ho.ric ho.norm ?_ i j
  exact Eventually.of_forall (fun _ _ _ => by simp [twistComp,pd])

theorem vacuum (pos : Bool) : ∀ᶠ x in ADM.infinity,
    RawVacuumAt (chartMetric filled) (lapse pos) 0 x :=
  (ADM.eventually_gt 1).mono fun _ h =>
    static_vacuum connection (lapse_pos pos) (stationary pos h)

end StationaryEnds.Completeness.Sharpness
