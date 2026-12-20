module

public import StationaryEnds.RiemannianAppendix.CurvatureDecay
public import StationaryEnds.Completion.IntrinsicEntry

/-!
# Covariant curvature decay from the four-dimensional stationary metric

On a full exterior the vacuum equations give a twist primitive and the
stationary equations. The derivative estimates use the original metric,
prior to the construction of any asymptotic coordinates.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.CurvatureTower

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MeasureTheory Completeness Completion Completion.Coupled.Ernst
open ADM (infinity)

variable {g : E3 → Bil3} {C : MetricConnection g} (J : C.CurvatureTower)
    {v : Coupled.Scalar} {α : Coords → Coords}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
    {Φ : E3 ≃ₜ X} {μ : Measure X}

theorem vacuum_decay (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (o : X) {r₀ : ℝ} (hr : 0 ≤ r₀)
    (hv : ∀ᶠ y in infinity, RawVacuumAt (chartMetric g) v α y) :
    J.Decay Φ o r₀ := by
  obtain ⟨w,hw⟩ := RawVacuumAt.stationary hv (chartMetric_smooth h.smooth)
  rw [infinity_eq_cocompact] at hw
  exact J.stationary_decay h ha o hr (hw.mono fun _ hy => hy.2)

end StationaryEnds.RiemannianAppendix.MetricConnection.CurvatureTower
