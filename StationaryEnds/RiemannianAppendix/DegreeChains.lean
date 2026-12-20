module

public import StationaryEnds.RiemannianAppendix.Degree
public import StationaryEnds.Completion.SurfaceBasis

/-!
# Degree integrands on Euclidean chains and smooth surfaces

On smooth pieces we evaluate the signed spherical Jacobian on the
Cartesian frame. The surface chart convention below is insensitive
to orientation choices for either the chart or the pole.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Degree

def chartJac3 (u : E3 → Quat) (x : E3) : ℝ :=
  jac3 (u x) (fderiv ℝ u x (EuclideanSpace.single 0 1))
    (fderiv ℝ u x (EuclideanSpace.single 1 1))
    (fderiv ℝ u x (EuclideanSpace.single 2 1))

def height3 (d y : Quat) : ℝ := d.1 * y.1 + ⟪d.2,y.2⟫

def chartJac2 (u : E2 → E3) (x : E2) : ℝ :=
  triple (u x) (fderiv ℝ u x (EuclideanSpace.single 0 1))
    (fderiv ℝ u x (EuclideanSpace.single 1 1))

def height2 (d y : E3) : ℝ := ⟪d,y⟫

/-- Projection in the first two coordinates. -/
def plane (x : E3) : E2 := WithLp.toLp 2 ![x 0, x 1]

end Degree

namespace Surface

open Degree

def curl (N : E3 → E3) (W : E3 → (E3 →L[ℝ] ℝ)) (x : E3) : ℝ :=
  N x 0 * (fderiv ℝ W x (ev 1) (ev 2) - fderiv ℝ W x (ev 2) (ev 1)) +
  N x 1 * (fderiv ℝ W x (ev 2) (ev 0) - fderiv ℝ W x (ev 0) (ev 2)) +
  N x 2 * (fderiv ℝ W x (ev 0) (ev 1) - fderiv ℝ W x (ev 1) (ev 0))

/-- The local signed change of variables for projected normal coordinates. -/
def NormalCharts (S : Set E3) (N : E3 → E3) (σ : Measure S) : Prop :=
  ∀ p : S, ∃ φ : OpenPartialHomeomorph S E2, p ∈ φ.source ∧
    (∀ v ∈ φ.target, ContDiffAt ℝ 1 (fun u => N (φ.symm u).val) v) ∧
    ∀ Q : E3 ≃ₗᵢ[ℝ] E3, ∃ e : ℤ, ∀ V : Set S, IsCompact V → V ⊆ φ.source →
      ∀ h : S → ℝ, Continuous h →
        (∫ y in V, h y * (Q (N y.val) 2 * gauss N y.val) ∂σ) =
          (e : ℝ) * ∫ v in φ '' V, h (φ.symm v) *
            (fderiv ℝ (fun u => plane (Q (N (φ.symm u).val))) v).det

end Surface
end StationaryEnds.RiemannianAppendix.Cut
