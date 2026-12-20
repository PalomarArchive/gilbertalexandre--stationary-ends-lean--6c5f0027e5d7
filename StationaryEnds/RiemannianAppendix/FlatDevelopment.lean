module

public import StationaryEnds.RiemannianAppendix.BlowdownInversion

/-!
# Radial isometry charts in the flat limit

On each overlap the two Euclidean developments agree locally up to
an orientation-preserving rotation about the origin.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology Metric

structure FlatAtlas {Z : Type} [MetricSpace Z] (s : Z → ℝ) where
  chart : Z → OpenPartialHomeomorph Z E3
  center : ∀ z, s z ∈ band → z ∈ (chart z).source
  radius : ∀ z, s z ∈ band → ∀ y ∈ (chart z).source, ‖chart z y‖ = s y
  rotation : ∀ z w, s z ∈ band → s w ∈ band →
    ∀ y ∈ (chart z).source ∩ (chart w).source,
      ∃ Q : Ortho3, 0 < (asCLM Q).det ∧ ∀ᶠ u in 𝓝 y, chart z u = Q (chart w u)

end StationaryEnds.RiemannianAppendix.Blowdown
