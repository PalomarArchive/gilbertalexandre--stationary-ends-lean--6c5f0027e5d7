module

public import StationaryEnds.RiemannianAppendix.AngularEnergy
public import StationaryEnds.RiemannianAppendix.AngularSweep
public import StationaryEnds.RiemannianAppendix.LiftedDerivative

/-!
# The angular differential identifies the whole tangent plane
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

variable (A : Angles Φ P) (B : MetricFace C Φ μ P)


def acceleration (C : MetricConnection g) (z a b : Plane) :=
  fderiv ℝ (fderiv ℝ A.u) z a b +
    C.Γ (A.u z) (fderiv ℝ A.u z a) (fderiv ℝ A.u z b)

theorem acceleration_symm (C : MetricConnection g) (z a b : Plane) :
    A.acceleration C z a b = A.acceleration C z b a := by
  rw [acceleration,acceleration,
    ((A.smooth.contDiffAt (x := z)).isSymmSndFDerivAt (by norm_num)).eq a b,C.torsion]

theorem regular_u (z : Plane) : DifferentiableAt ℝ A.u z :=
  A.smooth.differentiable (by norm_num) z

theorem regular_d (z : Plane) : DifferentiableAt ℝ (fderiv ℝ A.u) z :=
  (A.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z

variable [BorelSpace X] [LocallyConnectedSpace X]
include B

theorem tangent_onto (z : Plane) {w : E3}
    (hw : fderiv ℝ (T.pull Φ) (A.u z) w = 0) : ∃ v, fderiv ℝ A.u z v = w := by
  let U := (fderiv ℝ A.u z).toLinearMap
  let Q := (fderiv ℝ (T.pull Φ) (A.u z)).toLinearMap
  have hi : Function.Injective U := A.immersion z
  have hs : Function.Surjective Q := by
    have hp := B.F.positive _ (A.in_strip B z)
    have he : Q (C.normalized (T.pull Φ) (A.u z)) = 1 := C.normalized_speed hp
    exact fun r => ⟨r • C.normalized (T.pull Φ) (A.u z),by rw [map_smul,he,smul_eq_mul,mul_one]⟩
  have h : LinearMap.range U = LinearMap.ker Q := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,rfl⟩
      exact A.tangent B z v
    have hn := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs] at hn
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Plane,E3,Module.finrank_prod] at hn ⊢
    omega
  change w ∈ LinearMap.range U
  rw [h]
  exact hw

theorem acceleration_normal (z v e : Plane) :
    fderiv ℝ (T.pull Φ) (A.u z) (A.acceleration C z v e) =
      - C.hessian (T.pull Φ) (A.u z) (fderiv ℝ A.u z v) (fderiv ℝ A.u z e) := by
  have hf := B.F.regular _ (A.in_strip B z)
  have ha := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp z (A.regular_u z).hasFDerivAt
  have hb := (A.regular_d z).hasFDerivAt.clm_apply (hasFDerivAt_const e z)
  have he : (fun y => fderiv ℝ (T.pull Φ) (A.u y) (fderiv ℝ A.u y e)) = fun _ => 0 :=
    funext fun y => A.tangent B y e
  have hd := (ha.clm_apply hb).fderiv
  simp only [Function.comp_def,he,fderiv_const_apply] at hd
  have hh := DFunLike.congr_fun hd v
  simp at hh
  rw [acceleration,map_add,C.hessian_eq hf]
  linarith

end Cut.Angles

end StationaryEnds.RiemannianAppendix
