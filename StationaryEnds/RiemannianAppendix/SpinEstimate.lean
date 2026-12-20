module

public import StationaryEnds.RiemannianAppendix.SpinObstruction
public import StationaryEnds.RiemannianAppendix.SpinDefining
public import StationaryEnds.RiemannianAppendix.SurfaceTransgression
public import StationaryEnds.RiemannianAppendix.SpinRegularSum

/-!
# Intrinsic costs for a regular phase

The interior density uses the curvature of the level with its
induced volume. The boundary expression is measured along the common
tangent to the boundary and the level.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open MetricConnection Blowdown

variable {g : E3 → Bil3}

def areaElement (g : E3 → Bil3) (Y : Plane → E3) (z : Plane) :=
  √(determinant2 (g (Y z)) (fderiv ℝ Y z (1,0)) (fderiv ℝ Y z (0,1)))

def bulkCost (C : MetricConnection g) (u : E3 → ℝ) (x : E3) :=
  density (g x) * √(C.gradientSq u x) * |C.levelCurvature u x|

def boundaryCost (C : MetricConnection g) (u k : E3 → ℝ) (x M : E3) :=
  |C.hessian u x M M| +
    √(C.gradientSq u x) * (|C.hessian k x M M| / √(C.gradientSq k x))

def Representative (D : Stokes.Form E3) (x : E3) (u : E3 → ℝ) :=
  ContDiffAt ℝ ∞ u x ∧ fderiv ℝ u =ᶠ[𝓝 x] D

def CommonUnit (g : E3 → Bil3) (D : Stokes.Form E3) (k : E3 → ℝ) (x M : E3) :=
  g x M M = 1 ∧ D x M = 0 ∧ fderiv ℝ k x M = 0

def BulkBound (C : MetricConnection g) (S : Set E3) (D : Stokes.Form E3) (W : E3 → ℝ) :=
  ∀ x ∈ S, D x ≠ 0 → ∀ u, Representative D x u → bulkCost C u x ≤ W x

def BoundaryBound (C : MetricConnection g) (Y : Plane → E3) (k : E3 → ℝ)
    (D : Stokes.Form E3) (B : Plane → ℝ) :=
  ∀ z ∈ square, ∀ u, Representative D (Y z) u →
    ∀ M, CommonUnit g D k (Y z) M → areaElement g Y z * boundaryCost C u k (Y z) M ≤ B z

/-- The compact-side estimate uses the first boundary coordinate as
the circle phase. No bound on the period of the dual cycle is needed. -/
def CompactEstimate (C : MetricConnection g) (K : ℝ) : Prop :=
  ∀ {S : Set E3} {Y : Plane → E3} {k : E3 → ℝ} {s : ℤ}
    {f : E3 → ℝ} {D : Stokes.Form E3} {W : E3 → ℝ} {B : Plane → ℝ},
    IsCompact S → volume (frontier S) = 0 → Defining S Y k →
    |s| = 1 → BoundaryStokes S (fun _ : Fin 1 => Y) (fun _ => s) →
    SmoothPhase S f D → (∀ z, (f (Y z) : Circle) = (z.1 : Circle)) →
    BulkBound C S D W → BoundaryBound C Y k D B →
    IntegrableOn W S → IntegrableOn B square →
    (∀ x ∈ S, 0 ≤ W x) → (∀ z ∈ square, 0 ≤ B z) →
    π^2 ≤ K * ((∫ x in S, W x) + (∫ z in square, B z))

end Spin

end StationaryEnds.RiemannianAppendix.Cut
