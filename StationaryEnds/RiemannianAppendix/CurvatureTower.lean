module

public import StationaryEnds.RiemannianAppendix.CompleteSpray

/-!
# Covariant curvature derivatives

The first slot of each higher curvature derivative is the newest
differentiation direction. The final three slots are the two curvature
directions followed by the vector being acted on.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

variable {g : E3 → Bil3}

/-- Curvature and its iterated covariant derivatives as multilinear maps. -/
structure CurvatureTower (C : MetricConnection g) where
  D : ∀ k : ℕ, E3 → ContinuousMultilinearMap ℝ (fun _ : Fin (k+3) => E3) E3
  smooth : ∀ k, ContDiff ℝ ∞ (D k)
  initial : ∀ x a b c, D 0 x ![a,b,c] = C.curvature x a b c
  deriv : ∀ k x v (V : Fin (k+3) → E3),
    D (k+1) x (Fin.cons v V) = fderiv ℝ (D k) x v V + C.Γ x v (D k x V) -
      ∑ i, D k x (Function.update V i (C.Γ x v (V i)))

namespace CurvatureTower

variable {C : MetricConnection g} (J : CurvatureTower C)

def Decay {X : Type*} [MetricSpace X] (Φ : E3 ≃ₜ X) (o : X) (r₀ : ℝ) : Prop :=
  ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x, r₀ < dist (Φ x) o → ∀ V,
    normAt g (x,J.D k x V) ≤ M / dist (Φ x) o ^ (k+2) * ∏ i, normAt g (x,V i)

end CurvatureTower

end StationaryEnds.RiemannianAppendix.MetricConnection
