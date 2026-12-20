module

public import StationaryEnds.Completion.SurfaceBounds
public import StationaryEnds.RiemannianAppendix.TangentCurvature

/-!
# Intrinsic differential operators of a regular metric level

The correction to an ordinary second derivative contains both the ambient
connection and the normal acceleration of a tangent geodesic. The area
density is relative to the Euclidean induced measure.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g) (f : E3 → ℝ)

def adjustment (x a b : E3) :=
  C.Γ x a b + C.hessian f x a b • C.normalized f x

def surfaceHessian (u : E3 → ℝ) (x a b : E3) :=
  fderiv ℝ (fderiv ℝ u) x a b - fderiv ℝ u x (adjustment C f x a b)

def metricLaplace (u : E3 → ℝ) (x : E3) :=
  surfaceHessian C f u x (C.axis f x 0) (C.axis f x 0) +
  surfaceHessian C f u x (C.axis f x 1) (C.axis f x 1)

def metricGauss (x : E3) :=
  let u := C.axis f x 0
  let v := C.axis f x 1
  g x (C.surfaceCurvature f x u v v) u

structure MetricBalance (S : Set E3) (σ : Measure S) (ρ : E3 → ℝ) : Prop
    extends Balanced S (Surface.normal f) σ where
  density : ∀ x ∈ S, ContDiffAt ℝ 1 ρ x ∧ 0 < ρ x
  trace : ∀ u : E3 → ℝ, (∀ x ∈ S, ContDiffAt ℝ 2 u x) →
    (∫ x : S, ρ x.val * metricLaplace C f u x.val ∂σ) = 0

structure MetricLevel (S : Set E3) : Prop extends Embedded S (Surface.normal f) where
  smoothLevel : ∀ x ∈ S, ContDiffAt ℝ ∞ f x
  positive : ∀ x ∈ S, 0 < C.gradientSq f x
  levelEq : ∃ t, ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = t

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
