module

public import StationaryEnds.RiemannianAppendix.BlowdownLength

/-!
# Local rescaled estimates through an arbitrary finite order

The order parameter is retained through diagonal selection. The closed
model annulus, including its boundary, is used for all the higher-order bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

/-- The `Cᵏ` estimate in addition to the first-order estimate consumed by
the gluing argument. Its error tends to zero as the order tends to infinity. -/
def Jets (g : E3 → Bil3) (k : ℕ) (S : ℝ) (e : ShellChart) : Prop :=
  SmoothAnnulus g S (chartError k) e ∧
    ∀ j ≤ k, ∀ u : E3, ‖u‖ ∈ Icc (1/8 : ℝ) 16 →
      ‖iteratedFDeriv ℝ j (scaledPullback g S e.F - fun _ => flatMetric) u‖ ≤ chartError k

/-- Keep just the estimates needed by the first-order coordinate theorem. -/
theorem metricAnnuli_of_jets {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} (h : LocalAnnuli μ Φ o (Jets g)) :
    MetricAnnuli μ Φ o g := by
  intro a ha k
  filter_upwards [h a ha k] with S hs
  intro p hp hv
  obtain ⟨e,he,hr,hj⟩ := hs p hp hv
  exact ⟨e,he,hr,hj.1⟩

end StationaryEnds.RiemannianAppendix.Blowdown
