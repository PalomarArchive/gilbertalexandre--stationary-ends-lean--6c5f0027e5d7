module

public import StationaryEnds.RiemannianAppendix.ConformalAcceleration

/-!
# Differentiating the positive unit tangent in an angular direction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.Angles

open Stokes.Tube

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

variable (A : Angles Φ P)

variable {u : E3 → ℝ} {L : Plane ≃L[ℝ] Plane}


def turnRate (C : MetricConnection g) (z v : Plane) :=
  fderiv ℝ (A.unitTangent g) z v + C.Γ (A.u z) (fderiv ℝ A.u z v) (A.unitTangent g z)

def inverseLength (g : E3 → Bil3) (z : Plane) :=
  (√(g (A.u z) (A.du z) (A.du z)))⁻¹

theorem unit_length (C : MetricConnection g) (z : Plane) :
    normAt g (A.u z,A.unitTangent g z) = 1 := by
  have hv : A.du z ≠ 0 := fun he =>
    one_ne_zero (congrArg Prod.fst (show ((1,0):Plane) = 0 from
      A.immersion z (he.trans (map_zero _).symm)))
  have hp := C.pos (A.u z) _ hv
  unfold unitTangent
  rw [normAt_smul (by positivity),normAt,inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne']

variable (h : A.FlatGram g u L) {z : Plane}
  (hu : DifferentiableAt ℝ u (A.u z))

include h

theorem inverseLength_eq (z : Plane) :
    A.inverseLength g z = exp (u (A.u z)) *
      (√((L (1,0)).1 * (L (1,0)).1 + (L (1,0)).2 * (L (1,0)).2))⁻¹ := by
  rw [inverseLength,du,h,show -2 * u (A.u z) = -(u (A.u z)) + -(u (A.u z)) by ring,
    Real.exp_add,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (exp_pos _).le,
    Real.exp_neg,mul_inv,inv_inv]

include hu

theorem inverseLength_deriv :
    HasFDerivAt (A.inverseLength g) (A.inverseLength g z •
      ((fderiv ℝ u (A.u z)).comp (fderiv ℝ A.u z))) z := by
  rw [funext (A.inverseLength_eq h)]
  have hd := (hu.hasFDerivAt.comp z (A.regular_u z).hasFDerivAt).exp
  refine (hd.mul_const _).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp
  ring

theorem turnRate_eq (C : MetricConnection g) (v : Plane) :
    A.turnRate C z v =
      A.inverseLength g z • (A.acceleration C z v (1,0) +
        fderiv ℝ u (A.u z) (fderiv ℝ A.u z v) • A.du z) := by
  have hd := (A.inverseLength_deriv h hu).smul
    ((A.regular_d z).hasFDerivAt.clm_apply (hasFDerivAt_const ((1,0):Plane) z))
  have hh : A.unitTangent g = A.inverseLength g • fun y => fderiv ℝ A.u y (1,0) := rfl
  rw [turnRate,hh,hd.fderiv]
  simp [acceleration,du]
  module

end Cut.Angles

end StationaryEnds.RiemannianAppendix
