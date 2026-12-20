module

public import StationaryEnds.RiemannianAppendix.EnergyParameter

/-!
# Signed spherical Jacobians

Use the boundary orientation on each unit sphere. For the unit
quaternions the real component comes first. A cap around a pole
can be projected onto the complementary coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

abbrev E2 := EuclideanSpace ℝ (Fin 2)

abbrev Quat := ℝ × E3

def triple (u v w : E3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

def jac3 (p u v w : Quat) : ℝ :=
  p.1 * triple u.2 v.2 w.2 - u.1 * triple p.2 v.2 w.2 -
    v.1 * triple p.2 w.2 u.2 - w.1 * triple p.2 u.2 v.2

def unit (p : Quat) : Prop := p.1 ^ 2 + ‖p.2‖ ^ 2 = 1

def orthogonal (p u : Quat) : Prop := p.1 * u.1 + ⟪p.2,u.2⟫ = 0

/-- The multiplier of the area form obtained from the zonal primitive. -/
def multiplier (n : ℕ) (b : ℝ → ℝ) (z : ℝ) :=
  (n:ℝ) * z * b z - (1 - z^2) * deriv b z

/-- The scalar integral tested by a smooth radial primitive. -/
def Stokes {Y : Type*} (n : ℕ) (I : (Y → ℝ) → ℝ) (z J : Y → ℝ) : Prop :=
  ∀ b : ℝ → ℝ, ContDiff ℝ 1 b → I (fun y => multiplier n b (z y) * J y) = 0

/-- A continuous weight supported in the cap above height `a`. -/
def weight (a z : ℝ) := if a < z then z * (z^2 - a^2) else 0

end StationaryEnds.RiemannianAppendix.Cut.Degree
