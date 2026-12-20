module

public import StationaryEnds.RiemannianAppendix.VolumeFromFrames
public import StationaryEnds.RiemannianAppendix.SpinCost
public import StationaryEnds.RiemannianAppendix.SpinSurvival
public import StationaryEnds.RiemannianAppendix.ConformalGeometry

/-!
# Noncollapse reduced to bounded-side detection
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Blowdown.Physical

open Cut Completion.Coupled.Ernst



variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {v : E3 → ℝ} {α : Coords → Coords}
variable [LocallyConnectedSpace X] [PreconnectedSpace X] [IsFiniteMeasureOnCompacts μ]
variable [μ.IsOpenPosMeasure]

variable (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
variable (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)

include h ha hv

theorem angular_survival :
    ∀ᶠ r₀ : ℝ in atTop, ∀ σ : Averages X, ControlledSurvival h.connection h o r₀ σ := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  obtain ⟨κ,hκ,hK⟩ := Spin.physical_estimate
  filter_upwards [h.comparison_of_vacuum o hv ha,eventually_ge_atTop 0] with r₀ hG hr σ
  exact controlled_survival (h.connection.tower.vacuum_decay h ha o hr hv) h hr hG.1 σ
    hκ (hK _)

variable (hn : ∀ᶠ r₀ : ℝ in atTop, ∀ σ : Averages X, DetectionTheory h.connection h o r₀ σ)
include hn

theorem cubic_of_detection :
    ∃ b, 0 < b ∧ Tendsto (fun R => μ.real (ball o R) / R ^ 3) atTop (𝓝 b) :=
  h.cubic_of_frames ha o hv (conformal_tori _ _ _ _) hn (h.angular_survival ha o hv)

theorem vacuum_exterior_of_detection : Nonempty (FlatExterior g Φ o) := by
  obtain ⟨b,hb,ht⟩ := h.cubic_of_detection ha o hv hn
  exact h.vacuum_exterior ha o hv hb ht

theorem vacuum_entry_of_detection :
    ∃ w s d Y, (∀ᶠ x in ADM.infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  obtain ⟨b,hb,ht⟩ := h.cubic_of_detection ha o hv hn
  exact h.vacuum_entry ha o hv hb ht

end Blowdown.Physical

end StationaryEnds.RiemannianAppendix
