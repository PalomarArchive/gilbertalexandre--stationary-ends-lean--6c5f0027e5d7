module

public import StationaryEnds.RiemannianAppendix.UniformAngularFrames
public import StationaryEnds.RiemannianAppendix.ControlledSurvival
public import StationaryEnds.RiemannianAppendix.VacuumPeriods

/-!
# Noncollapse from controlled representatives on the physical faces
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

variable [NoncompactSpace X]

open Truncation


theorem ControlledSurvival.selected {h : Physical μ Φ g} (hs : ControlledSurvival C h o r₀ σ)
    (hf : ConformalTori C Φ μ o) (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (hric : ∀ y, r₀ < dist (Φ y) o → ∀ v, 0 ≤ C.ricci y v) : SelectedSurvival C h o r₀ σ := by
  intro a D L w ha Q hw hw' N
  obtain ⟨M,hM,hm⟩ := hf.far_frames h hr G hric hw Q σ a
  filter_upwards [hs a D L w ha Q hw hw' N] with K hK H c₀ hc₀
  obtain ⟨c,hc,ε,hε,h₀⟩ := hK H M hM c₀ hc₀
  refine ⟨c,hc,ε,hε,?_⟩
  filter_upwards [hm,h₀] with n hn h₁ A F J U W ht
  obtain ⟨Y,hY⟩ := hn A F J ht
  exact ⟨Y,h₁ A F J U Y W hY⟩

theorem positive_of_frames {J : CurvatureTower C} (hd : J.Decay Φ o r₀)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (HG : EndNormals μ o r₀) (hric : ∀ y, r₀ < dist (Φ y) o → ∀ v, 0 ≤ C.ricci y v)
    (hf : ConformalTori C Φ μ o)
    (hn : ∀ σ : Averages X, DetectionTheory C h o r₀ σ)
    (hp : ∀ σ : Averages X, ControlledSurvival C h o r₀ σ) :
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R^3) atTop (𝓝 v) := by
  obtain ⟨a,ha',_,σ,D,hD,hu⟩ := hd.smoothing h ha
  obtain ⟨M,hM,hκ⟩ := CurvatureTower.section_bound hd
  exact positive_of_selected hd h ha hr G HG ha' hD hu hM hκ
    (curvature_gap _ _ _ _) (hn σ) ((hp σ).selected hf hr G hric)

end Cut

open Cut Completion.Coupled.Ernst

namespace Blowdown.Physical


variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {v : E3 → ℝ} {α : Coords → Coords}
variable [LocallyConnectedSpace X] [PreconnectedSpace X] [IsFiniteMeasureOnCompacts μ]
variable [μ.IsOpenPosMeasure]

variable (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
variable (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
variable (hc : ConformalTori h.connection Φ μ o)
variable (hn : ∀ᶠ r₀ : ℝ in atTop, ∀ σ : Averages X, DetectionTheory h.connection h o r₀ σ)
variable (hp : ∀ᶠ r₀ : ℝ in atTop, ∀ σ : Averages X, ControlledSurvival h.connection h o r₀ σ)

include h ha hv hc hn hp

theorem cubic_of_frames :
    ∃ b, 0 < b ∧ Tendsto (fun R => μ.real (ball o R) / R ^ 3) atTop (𝓝 b) := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  obtain ⟨r₀,hR,hr,hn',hp'⟩ := ((h.ricci_of_vacuum o hv).and
    ((eventually_ge_atTop 0).and (hn.and hp))).exists
  obtain ⟨G,HG⟩ := h.comparison_of_intrinsic ha hR hr
  exact positive_of_frames (h.connection.tower.vacuum_decay h ha o hr hv) h ha hr G
    HG.endNormals hR hc hn' hp'

theorem vacuum_exterior_of_frames : Nonempty (FlatExterior g Φ o) := by
  obtain ⟨b,hb,ht⟩ := h.cubic_of_frames ha o hv hc hn hp
  exact h.vacuum_exterior ha o hv hb ht

theorem vacuum_entry_of_frames :
    ∃ w s d Y, (∀ᶠ x in ADM.infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  obtain ⟨b,hb,ht⟩ := h.cubic_of_frames ha o hv hc hn hp
  exact h.vacuum_entry ha o hv hb ht

end Blowdown.Physical

end StationaryEnds.RiemannianAppendix
