module

public import StationaryEnds.RiemannianAppendix.SpinProjection
public import StationaryEnds.RiemannianAppendix.DegreeQuantization
public import StationaryEnds.RiemannianAppendix.CompactStokes

/-!
# The Gauss linking integral and the oriented boundary convention
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

def Link (p γ : ℝ → E3) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
    omega (fun z : Plane => normal (γ z.2 - p z.1)) (x,y) (1,0) (0,1)

/-- Stokes for a compact piece with a finite family of parametrized
boundary tori. The signs record the boundary orientations relative
to the two tangent vectors in the order of the parameters. -/
def BoundaryStokes {ι : Type} [Fintype ι] (S : Set E3) (Y : ι → Plane → E3)
    (sign : ι → ℤ) : Prop :=
  ∀ W : E3 → E3 → E3 → ℝ,
    (∀ x ∈ S, ∀ u v, ContDiffAt ℝ 1 (fun y => W y u v) x) →
    (∀ x ∈ S, ∃ L : E3 →L[ℝ] E3 →L[ℝ] ℝ, ∀ u v,
      W x u v = L u v ∧ W x u v = -W x v u) →
    (∫ x in S,
      fderiv ℝ (fun y => W y (Surface.ev 1) (Surface.ev 2)) x (Surface.ev 0) +
      fderiv ℝ (fun y => W y (Surface.ev 2) (Surface.ev 0)) x (Surface.ev 1) +
      fderiv ℝ (fun y => W y (Surface.ev 0) (Surface.ev 1)) x (Surface.ev 2)) =
      ∑ i : ι, (sign i : ℝ) * ∫ z in square,
        W (Y i z) (fderiv ℝ (Y i) z (1,0)) (fderiv ℝ (Y i) z (0,1))

end StationaryEnds.RiemannianAppendix.Cut.Spin
