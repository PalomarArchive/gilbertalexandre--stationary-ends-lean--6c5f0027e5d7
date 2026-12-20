module

public import StationaryEnds.Completeness.ConformalGrowth
public import StationaryEnds.Completion.IntrinsicVacuum

/-!
# Conformal completeness of a physical stationary vacuum end

A smooth positive orbit metric, positive lapse and a coordinate
shift satisfying the stationary vacuum equations off a compact set
suffice. Both the length metric and the two curvature estimates are
constructed from these data.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open Completion Completion.Coupled.Ernst Completion.Geometry
open ADM (infinity)
variable {g : E3 → Bil3} {v : E3 → ℝ} {α : Coords → Coords} {p : ℝ}

theorem vacuum_conformal_iff (C : MetricConnection g)
    (hr : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x)
    (hv : Continuous v) (hpos : ∀ x, 0 < v x) (hp : |p| < 2) :
    Complete (conformal g (logLapse v) p) ↔ Complete g := by
  have hc : Continuous (logLapse v) := (hv.log (fun x => (hpos x).ne')).div_const 2
  exact conformal_iff (physical C) (approximates C) hc (lapse_bound C hr) (bochner_bound C hr) hp

theorem vacuum_conformal_endpoint (C : MetricConnection g)
    (hr : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x)
    (hv : Continuous v) (hpos : ∀ x, 0 < v x) (hp : |p| ≤ 2) (hg : Complete g) :
    Complete (conformal g (logLapse v) p) := by
  have hc : Continuous (logLapse v) := (hv.log (fun x => (hpos x).ne')).div_const 2
  exact conformal_of_complete (physical C) (approximates C) hc (lapse_bound C hr)
    (bochner_bound C hr) hp hg

theorem vacuum_rest_iff (C : MetricConnection g)
    (hr : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x)
    (hv : Continuous v) (hpos : ∀ x, 0 < v x) :
    Complete (fun x => (v x)⁻¹ • g x) ↔ Complete g := by
  rw [← rest_eq g hpos]
  exact vacuum_conformal_iff C hr hv hpos (by norm_num)

end StationaryEnds.Completeness
