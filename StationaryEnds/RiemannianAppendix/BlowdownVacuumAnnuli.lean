module

public import StationaryEnds.RiemannianAppendix.BlowdownVacuum
public import StationaryEnds.RiemannianAppendix.DiskShell

/-!
# Rescaled annuli for a vacuum end

The marked subsequence criterion now uses only the physical metric,
its induced distance and the eventual vacuum equations. The full
unmarked exterior chart additionally uses positive cubic volume.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace


open Completion.Coupled.Ernst

namespace Physical

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X}
  {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {v : E3 → ℝ} {α : Coords → Coords}

theorem vacuum_jets (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x) :
    LocalAnnuli μ Φ o (ExtendedJets g) := by
  apply localAnnuli_of_subsequence
  intro b hb S p hS hp
  obtain ⟨σ,hσ,Q,_,D,⟨G⟩,hf⟩ := h.flat_disks ha o hv hb hS hp
  exact ⟨σ,hσ,D.shell_from_flat h.connection G (intrinsic_segments h.connection h ha)
    (hS.comp hσ.tendsto_atTop) hf h⟩

theorem vacuum_annuli (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x) :
    MetricAnnuli μ Φ o g := by
  have hh := h.vacuum_jets ha o hv
  intro a ha k
  filter_upwards [hh a ha k] with S hs
  intro p hp hv
  obtain ⟨e,he,hr,hj⟩ := hs p hp hv
  exact ⟨e,he,hr,hj.1.1⟩

theorem vacuum_exterior (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    {b : ℝ} (hb : 0 < b) (ht : Tendsto (fun R => μ.real (ball o R) / R ^ 3) atTop (𝓝 b)) :
    Nonempty (FlatExterior g Φ o) := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  let : LocallyConnectedSpace X := Φ.symm.locallyConnectedSpace
  let : ConnectedSpace X := Φ.surjective.connectedSpace Φ.continuous
  let : IsFiniteMeasureOnCompacts μ := h.finite_compacts
  let : μ.IsOpenPosMeasure := h.positive_open
  obtain ⟨r,⟨G,_⟩,hr⟩ := ((h.comparison_of_vacuum o hv ha).and (eventually_ge_atTop 0)).exists
  have hj : LocalAnnuli μ Φ o (Jets g) := by
    intro a ha' k
    filter_upwards [h.vacuum_jets ha o hv a ha' k] with S hs
    intro p hp hV
    obtain ⟨e,he,hR,hj⟩ := hs p hp hV
    exact ⟨e,he,hR,hj.1⟩
  obtain ⟨c,hf,hb,hj,he⟩ := Completion.global_flat_chart hj h.smooth G hr hb ht
  exact ⟨⟨c,hf,hb,hj,he⟩⟩

theorem vacuum_entry (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    {b : ℝ} (hb : 0 < b) (ht : Tendsto (fun R => μ.real (ball o R) / R ^ 3) atTop (𝓝 b)) :
    ∃ w s d Y, (∀ᶠ x in ADM.infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  obtain ⟨B⟩ := h.vacuum_exterior ha o hv hb ht
  exact B.vacuum_entry h.smooth hv

theorem vacuum_entry_of_cuts [LocallyConnectedSpace X] [PreconnectedSpace X]
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    (hcuts : ∀ᶠ r : ℝ in atTop, Nonempty (Cut.Geometry μ Φ o r)) :
    ∃ w s d Y, (∀ᶠ x in ADM.infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  let : IsFiniteMeasureOnCompacts μ := h.finite_compacts
  let : μ.IsOpenPosMeasure := h.positive_open
  obtain ⟨b,hb,ht,_⟩ := h.cubic_of_vacuum o hv ha hcuts
  exact h.vacuum_entry ha o hv hb ht

end Physical

end StationaryEnds.RiemannianAppendix.Blowdown
