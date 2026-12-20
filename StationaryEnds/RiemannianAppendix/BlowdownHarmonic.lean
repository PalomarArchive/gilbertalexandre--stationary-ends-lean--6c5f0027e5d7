module

public import StationaryEnds.RiemannianAppendix.BlowdownVacuumAnnuli

/-!
# Annular compactness from the harmonic map alone

The stationary Ricci and Ernst equations suffice for curvature decay,
volume comparison and flatness on the limiting disks. No shift or
four-dimensional metric needs to be given.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open Completion.Coupled.Ernst

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {v w : E3 → ℝ}

namespace Physical

theorem comparison_of_harmonic (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    ∀ᶠ r : ℝ in atTop, ExteriorNormals μ o r ∧ AlignedNormals μ o r := by
  let : IsFiniteMeasureOnCompacts μ := h.finite_compacts
  have he := (at_infinity_iff Φ o).mp hv
  filter_upwards [he,eventually_ge_atTop 0] with r hr hr₀
  exact h.comparison_of_intrinsic ha (fun y hy => h.connection.ricci_nonneg (hr y hy)) hr₀

theorem harmonic_jets (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    LocalAnnuli μ Φ o (ExtendedJets g) := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  let : IsFiniteMeasureOnCompacts μ := h.finite_compacts
  let : μ.IsOpenPosMeasure := h.positive_open
  obtain ⟨r,⟨hn,hal⟩,hr⟩ := ((h.comparison_of_harmonic ha o hv).and
    (eventually_ge_atTop 0)).exists
  have hw := hv
  rw [Completion.infinity_eq_cocompact] at hw
  have hd := h.connection.tower.stationary_decay h ha o hr hw
  have hg := intrinsic_segments h.connection h ha
  apply localAnnuli_of_subsequence
  intro b hb S p hS hp
  obtain ⟨σ,hσ,Q,ht,⟨D⟩⟩ := compact_disks h ha hn hr hd hb hS hp
  have hs := hS.comp hσ.tendsto_atTop
  obtain ⟨G⟩ := D.glued h.connection hg hs
  have hf := G.flat h.connection h hg hs ht hal hv
  exact ⟨σ,hσ,D.shell_from_flat h.connection G hg hs hf h⟩

end Physical

end StationaryEnds.RiemannianAppendix.Blowdown
