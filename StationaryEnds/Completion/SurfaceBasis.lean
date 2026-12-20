module

public import StationaryEnds.NutObstruction

/-!
# Embedded regular surfaces in Euclidean three-space

The tangent projection, intrinsic Laplacian and Gaussian curvature use
the ambient Euclidean metric. They do not involve the auxiliary metric
in which the physical cut was chosen.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- The standard Cartesian frame. -/
def ev (i : Fin 3) : E3 := EuclideanSpace.single i 1

def project (N : E3 → E3) (x v : E3) : E3 :=
  v - ⟪v, N x⟫ • N x

/-- Tangential Laplacian, computed with the projected Cartesian vector fields. -/
def laplace (N : E3 → E3) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (project N y (ev i))) x
    (project N x (ev i))

/-- Gaussian curvature of the induced Euclidean metric. -/
def gauss (N : E3 → E3) (x : E3) : ℝ :=
  ((∑ i : Fin 3, ⟪ev i,fderiv ℝ N x (project N x (ev i))⟫)^2 -
    ∑ i : Fin 3, ∑ j : Fin 3, ⟪ev i,fderiv ℝ N x (project N x (ev j))⟫ *
      ⟪ev j,fderiv ℝ N x (project N x (ev i))⟫) / 2

def normal (f : E3 → ℝ) (x : E3) : E3 :=
  let v := (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f x)
  ‖v‖⁻¹ • v

/-- The compact connected regular level surface used for the torus criterion. -/
structure Embedded (S : Set E3) (N : E3 → E3) : Prop where
  compact : IsCompact S
  connected : IsConnected S
  level : ∃ (f : E3 → ℝ) (t : ℝ), N = normal f ∧
    ∀ x ∈ S, ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = t


end

end StationaryEnds.RiemannianAppendix.Cut.Surface
