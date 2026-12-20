module

public import StationaryEnds.RiemannianAppendix.AngularArea

/-!
# Mean derivative of an angular frame in the physical metric
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix
open Set Filter Topology MeasureTheory Metric Real Blowdown MetricConnection
open scoped ContDiff
namespace Cut.Angles

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {P : Side T.core}
variable (A : Angles Φ P)

def unitTangent (g : E3 → Bil3) (z : Plane) :=
  (√(g (A.u z) (A.du z) (A.du z)))⁻¹ • A.du z

/-- Average control in the intrinsic metric at the radius of this cut. -/
def ControlledFrame (C : MetricConnection g) (M : ℝ) : Prop :=
  ∃ G : Plane → ℝ, (∀ z, 0 ≤ G z) ∧ IntegrableOn (fun z => G z * A.element g z) square ∧
    (∫ z in square, G z * A.element g z) ≤ M * (∫ z in square, A.element g z) ∧
    ∀ z v, let W := fderiv ℝ A.u z v
           let V := fderiv ℝ (A.unitTangent g) z v + C.Γ (A.u z) W (A.unitTangent g z)
           R * √(g (A.u z) V V) ≤ G z * √(g (A.u z) W W)

end Cut.Angles
end StationaryEnds.RiemannianAppendix
