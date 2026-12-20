module

public import StationaryEnds.RiemannianAppendix.PhysicalGap
public import StationaryEnds.RiemannianAppendix.BlowdownVacuumAnnuli
public import StationaryEnds.RiemannianAppendix.VacuumDerivatives
public import StationaryEnds.RiemannianAppendix.CurvatureConstruction

/-!
# From torus period estimates to the physical vacuum chart

The connection, curvature bounds, regular cuts and exterior comparison
all come from the original metric. The three surface and period inputs
apply to the actual closed sets of that metric.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Cut Completion.Coupled.Ernst

namespace Blowdown.Physical

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {v : E3 → ℝ} {α : Coords → Coords}
variable [LocallyConnectedSpace X] [PreconnectedSpace X] [IsFiniteMeasureOnCompacts μ]
variable [μ.IsOpenPosMeasure]

variable (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
variable (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
variable (hc : ZeroTori h.connection Φ μ o)
variable (hn : ∀ᶠ r₀ : ℝ in atTop, ∀ σ : Averages X, DetectionTheory h.connection h o r₀ σ)
variable (hp : ∀ᶠ r₀ : ℝ in atTop, ∀ σ : Averages X, ShortSurvival h.connection h o r₀ σ)

include h ha hv hc hn hp

theorem cubic_of_periods :
    ∃ b, 0 < b ∧ Tendsto (fun R => μ.real (ball o R) / R ^ 3) atTop (𝓝 b) := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  obtain ⟨r₀,⟨G,HG⟩,hr,hn',hp'⟩ := ((h.comparison_of_vacuum o hv ha).and
    ((eventually_ge_atTop 0).and (hn.and hp))).exists
  exact positive_of_periods (h.connection.tower.vacuum_decay h ha o hr hv) h ha hr G
    HG.endNormals hc hn' hp'

theorem vacuum_exterior_of_periods : Nonempty (FlatExterior g Φ o) := by
  obtain ⟨b,hb,ht⟩ := h.cubic_of_periods ha o hv hc hn hp
  exact h.vacuum_exterior ha o hv hb ht

theorem vacuum_entry_of_periods :
    ∃ w s d Y, (∀ᶠ x in ADM.infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  obtain ⟨b,hb,ht⟩ := h.cubic_of_periods ha o hv hc hn hp
  exact h.vacuum_entry ha o hv hb ht

end Blowdown.Physical

end StationaryEnds.RiemannianAppendix
