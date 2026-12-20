module

public import StationaryEnds.RiemannianAppendix.CubicGrowth
public import StationaryEnds.RiemannianAppendix.BlowdownMeasured

/-!
# From regular-cut geometry to a single chart on the exterior

The geodesic variation and physical change-of-variables inputs supply
both comparisons. The torus-cut argument proves positivity and the
measured limit argument produces the jets on the local annuli. The
final chart is obtained by the selection, alignment and inversion
proofs.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Geometry

open Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] [NoncompactSpace X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {r₀ : ℝ}
variable (H : Geometry μ Φ o r₀) (h : Physical μ Φ g) (hr : 0 ≤ r₀)
variable (hc : Measured μ Φ o g)
variable (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀)

include H h hr hc hvar

theorem annuli :
    ExteriorNormals μ o r₀ ∧ LocalAnnuli μ Φ o (ExtendedJets g) ∧
    ∃ v : ℝ, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R^3) atTop (𝓝 v) := by
  obtain ⟨G,A⟩ := aligned_of_variations h hr hvar
  exact ⟨G,hc.annuli h A,H.positive G hr A.endNormals⟩

theorem coordinates : Nonempty (AsymptoticCoordinates g (fun x => dist (Φ x) o)) := by
  obtain ⟨G,A⟩ := aligned_of_variations h hr hvar
  obtain ⟨v,hv,hvol⟩ := H.positive G hr A.endNormals
  exact hc.coordinates h A G hr hv hvol

end Cut.Geometry

end StationaryEnds.RiemannianAppendix
