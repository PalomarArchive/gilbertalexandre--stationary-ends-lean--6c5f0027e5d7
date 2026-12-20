module

public import StationaryEnds.RiemannianAppendix.UniformAngularFrames
public import StationaryEnds.Completion.SurfaceTorus

/-!
# Conformal parametrization of all zero-total-curvature faces
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open MeasureTheory


namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable {g : E3 → Bil3}

theorem conformal_tori (C : MetricConnection g) (Φ : E3 ≃ₜ X) (μ : Measure X) (o : X) :
    ConformalTori C Φ μ o := by
  intro R a D w T P B A hz
  obtain ⟨E,u,M,hu,hM⟩ := A.conformal_angles B hz
  exact ⟨E,u,M,hu.smooth,hu.equation,hM⟩

theorem zero_tori (C : MetricConnection g) (Φ : E3 ≃ₜ X) (μ : Measure X) (o : X) :
    ZeroTori C Φ μ o := ConformalTori.zero (conformal_tori C Φ μ o)

end Cut

end StationaryEnds.RiemannianAppendix
