module

public import StationaryEnds.RiemannianAppendix.CutCoordinates
public import StationaryEnds.Completion.GlobalAsymptotics

/-!
# Global chart with all Cartesian derivative limits

Both directions of the coordinate change preserve the filter at
infinity. Their smoothness and inverse identities on full tails
allow physical fields to be transferred directly.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory ADM Completion


open scoped ContDiff

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3}

/-- The global exterior coordinates with the full derivative estimates
for the metric tensor viewed both as a form and in coefficients. -/
structure FlatExterior (g : E3 → Bil3) (Φ : E3 ≃ₜ X) (o : X)
    extends AsymptoticCoordinates g (fun x => dist (Φ x) o) where
  forward : Tendsto e infinity infinity
  backward : Tendsto e.symm infinity infinity
  jets : FlatAtInfinity (scaledPullback g 1 e.symm)
  coefficients : Coupled.Ernst.FlatChart
    (Coupled.Ernst.chartMetric (scaledPullback g 1 e.symm))

namespace FlatExterior

variable (B : FlatExterior g Φ o)

theorem source_tail [ProperSpace X] : ∀ᶠ x in infinity, x ∈ B.e.source := by
  have hp : Tendsto (fun x => dist (Φ x) o) infinity atTop := by
    rw [infinity_eq_cocompact]
    exact (tendsto_dist_right_cocompact_atTop o).comp Φ.isClosedEmbedding.tendsto_cocompact
  exact (hp.eventually_ge_atTop (3 * B.R)).mono fun _ hx => B.source hx

theorem target_tail : ∀ᶠ y in infinity, y ∈ B.e.target := by
  rw [B.target]
  exact ADM.eventually_gt _

theorem smooth_tail [ProperSpace X] : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ B.e x :=
  B.source_tail.mono B.smooth

theorem inverse_tail : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ B.e.symm y :=
  B.target_tail.mono B.inverse

theorem left [ProperSpace X] : (B.e.symm ∘ B.e) =ᶠ[infinity] id :=
  B.source_tail.mono fun _ h => B.e.left_inv h

theorem right : (B.e ∘ B.e.symm) =ᶠ[infinity] id :=
  B.target_tail.mono fun _ h => B.e.right_inv h

theorem norm_forward : Tendsto (fun x => ‖B.e x‖) infinity atTop :=
  (show Tendsto (fun x : E3 => ‖x‖) infinity atTop from tendsto_comap).comp B.forward

theorem norm_backward : Tendsto (fun x => ‖B.e.symm x‖) infinity atTop :=
  (show Tendsto (fun x : E3 => ‖x‖) infinity atTop from tendsto_comap).comp B.backward

theorem distance_backward [ProperSpace X] :
    Tendsto (fun y => dist (Φ (B.e.symm y)) o) infinity atTop := by
  have h : Tendsto Φ infinity (cocompact X) := by
    rw [infinity_eq_cocompact]
    exact Φ.isClosedEmbedding.tendsto_cocompact
  exact ((tendsto_dist_right_cocompact_atTop o).comp h).comp B.backward

end FlatExterior

open Blowdown

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [NoncompactSpace X]
variable [LocallyConnectedSpace X] [PreconnectedSpace X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {r₀ : ℝ}

theorem Cut.Geometry.flat_exterior (H : Cut.Geometry μ Φ o r₀)
    (h : Physical μ Φ g) (hr : 0 ≤ r₀) (hc : Measured μ Φ o g)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀) :
    Nonempty (FlatExterior g Φ o) := by
  obtain ⟨G,A⟩ := aligned_of_variations h hr hvar
  obtain ⟨v,hv,hvol⟩ := H.positive G hr A.endNormals
  obtain ⟨c,hf,hb,hj,he⟩ := global_flat_chart (hc.jets h A) h.smooth G hr hv hvol
  exact ⟨⟨c,hf,hb,hj,he⟩⟩

end StationaryEnds.RiemannianAppendix
