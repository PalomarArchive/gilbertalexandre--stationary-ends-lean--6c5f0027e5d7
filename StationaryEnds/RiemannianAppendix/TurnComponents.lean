module

public import StationaryEnds.RiemannianAppendix.UnitTurn
public import StationaryEnds.RiemannianAppendix.PhysicalHessian

/-!
# Tangential and normal parts of the unit frame derivative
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


open Surface

variable (h : A.FlatGram g u L) {z : Plane} (hu : DifferentiableAt ℝ u (A.u z))
include h hu

theorem turnRate_pair (C : MetricConnection g) (v b : Plane) :
    let x := A.u z
    let W := fderiv ℝ A.u z
    let U := A.unitTangent g z
    let d := fderiv ℝ u x
    g x (A.turnRate C z v) (W b) =
      -(d U) * g x (W v) (W b) + d (W b) * g x (W v) U := by
  dsimp only
  have eq : A.unitTangent g z = A.inverseLength g z • fderiv ℝ A.u z (1,0) := rfl
  rw [A.turnRate_eq h hu,eq,map_smul,smul_apply,smul_eq_mul,map_add,add_apply,
    A.conformal_connection C h hu]
  simp only [map_smul,smul_apply,smul_eq_mul,du]
  ring

variable [BorelSpace X] [LocallyConnectedSpace X] (B : MetricFace C Φ μ P)
include B

theorem turnRate_normal (v : Plane) :
    fderiv ℝ (T.pull Φ) (A.u z) (A.turnRate C z v) =
      - C.hessian (T.pull Φ) (A.u z) (fderiv ℝ A.u z v) (A.unitTangent g z) := by
  have eq : A.unitTangent g z = A.inverseLength g z • fderiv ℝ A.u z (1,0) := rfl
  rw [A.turnRate_eq h hu,eq,map_smul,smul_eq_mul,map_add,A.acceleration_normal B,
    map_smul,smul_eq_mul,du,A.tangent B]
  simp [hessian]

omit h hu in
theorem unit_tangent (z : Plane) :
    fderiv ℝ (T.pull Φ) (A.u z) (A.unitTangent g z) = 0 := by
  rw [unitTangent,map_smul,du,A.tangent B,smul_zero]

theorem turnRate_tangent (v : Plane) {Y : E3}
    (hy : fderiv ℝ (T.pull Φ) (A.u z) Y = 0) :
    |g (A.u z) (A.turnRate C z v) Y| ≤
      2 * gradNorm C (T.pull Φ) u (A.u z) * normAt g (A.u z,fderiv ℝ A.u z v) *
        normAt g (A.u z,Y) := by
  have hp := B.F.positive _ (A.in_strip B z)
  have he := tangent_le (u := u) hp (A.unit_tangent B z)
  change _ ≤ _ * normAt g (A.u z,A.unitTangent g z) at he
  rw [A.unit_length C,mul_one] at he
  have he' := C.abs_metric_le (A.u z) (fderiv ℝ A.u z v) (A.unitTangent g z)
  rw [A.unit_length C,mul_one] at he'
  obtain ⟨b,rfl⟩ := A.tangent_onto B z hy
  rw [A.turnRate_pair h hu C]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_mul]
  refine (add_le_add (mul_le_mul he (C.abs_metric_le _ _ _) (abs_nonneg _)
    (gradNorm_nonneg _ _ _ _)) (mul_le_mul (tangent_le (u := u) hp hy) he'
    (abs_nonneg _) (mul_nonneg (gradNorm_nonneg _ _ _ _) (sqrt_nonneg _)))).trans_eq ?_
  simp only [normAt]
  ring

end Cut.Angles

end StationaryEnds.RiemannianAppendix
