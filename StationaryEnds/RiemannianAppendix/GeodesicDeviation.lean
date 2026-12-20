module

public import StationaryEnds.RiemannianAppendix.GeodesicExponential

/-!
# Differentiating the geodesic equation in the initial direction

The angular differential of the actual exponential is a Jacobi field.
This is proved by commuting the derivatives of a smooth two-parameter
variation, first on position and then on velocity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)

set_option maxHeartbeats 1900000 in
/-- Interchange derivatives of a parameterized family supplied by their
one-dimensional differential characterizations. -/
theorem commute {F P Q : ℝ → ℝ → E3}
    (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (hp : ∀ t s, HasDerivAt (fun r => F r s) (P t s) t)
    (hq : ∀ t s, HasDerivAt (F t) (Q t s) s) (a b : ℝ) :
    HasDerivAt (P a) (deriv (fun t => Q t b) a) b := by
  let G := Function.uncurry F
  have h₁ (t s : ℝ) : HasDerivAt (fun r => (r,s)) ((1,0) : ℝ × ℝ) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h₂ (t s : ℝ) : HasDerivAt (fun r => (t,r)) ((0,1) : ℝ × ℝ) s :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have e₁ : P a = fun s => fderiv ℝ G (a,s) (1,0) := funext fun s =>
    (hp a s).unique ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (h₁ a s))
  have e₂ : (fun t => Q t b) = fun t => fderiv ℝ G (t,b) (0,1) := funext fun t =>
    (hq t b).unique ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (h₂ t b))
  have hd : Differentiable ℝ (fderiv ℝ G) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hx := ((hd (a,b)).hasFDerivAt.comp_hasDerivAt a (h₁ a b)).clm_apply
    (hasDerivAt_const a ((0,1) : ℝ × ℝ))
  have hy := ((hd (a,b)).hasFDerivAt.comp_hasDerivAt b (h₂ a b)).clm_apply
    (hasDerivAt_const b ((1,0) : ℝ × ℝ))
  rw [e₁,e₂]
  simp only [Function.comp_def,map_zero,add_zero] at hx hy
  rw [hx.deriv]
  exact hy.congr_deriv (hf.contDiffAt.isSymmSndFDerivAt (x := (a,b)) (by simp) _ _)

structure Jacobi (q u Y Z : ℝ → E3) : Prop where
  first : ∀ t, HasDerivAt Y (Z t - C.Γ (q t) (u t) (Y t)) t
  second : ∀ t, HasDerivAt Z (-(C.curvature (q t) (Y t) (u t) (u t)) -
    C.Γ (q t) (u t) (Z t)) t

namespace Exponential
variable {C} {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {x : X} (A : C.Exponential Φ x)

def angular (u v : E3) (t : ℝ) :=
  fderiv ℝ A.F (t • u) (t • v)

def mixed (u v : E3) (t : ℝ) :=
  deriv (fun a : ℝ => A.vel (u+a • v) t) 0

def angularD (u v : E3) (t : ℝ) :=
  A.mixed u v t + C.Γ (A.ray u t) (A.vel u t) (A.angular u v t)

theorem variation (u v : E3) (a t : ℝ) :
    HasDerivAt (fun r : ℝ => A.ray (u+r • v) t) (A.angular (u+a • v) v t) a := by
  have h : HasDerivAt (fun r : ℝ => t • (u+r • v)) (t • v) a := by
    simpa only [one_smul] using! (((hasDerivAt_id' a).smul_const v).const_add u).const_smul t
  exact (A.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a h

theorem vel_smooth (u v : E3) :
    ContDiff ℝ ∞ (Function.uncurry (fun a : ℝ => A.vel (u+a • v))) := by
  have hf := A.smooth.fderiv_right (m := ∞) (by simp)
  unfold Function.uncurry vel
  fun_prop

theorem velocity_variation (u v : E3) (a t : ℝ) :
    HasDerivAt (fun r : ℝ => A.vel (u+r • v) t)
      (deriv (fun r : ℝ => A.vel (u+r • v) t) a) a := by
  apply DifferentiableAt.hasDerivAt
  have hh : DifferentiableAt ℝ (fun r : ℝ => (r,t)) a := by fun_prop
  exact ((A.vel_smooth u v).differentiable (by simp) (a,t)).comp a hh

theorem angular_deriv (u v : E3) (t : ℝ) :
    HasDerivAt (A.angular u v) (A.mixed u v t) t := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun a : ℝ => A.ray (u+a • v))) := by
    have hf := A.smooth
    unfold Function.uncurry ray
    fun_prop
  simpa [mixed] using commute h (A.variation u v) (fun a => A.tangent (u+a • v)) 0 t

theorem mixed_deriv (u v : E3) (t : ℝ) :
    HasDerivAt (A.mixed u v)
      (-(fderiv ℝ C.Γ (A.ray u t) (A.angular u v t) (A.vel u t) (A.vel u t) +
        C.Γ (A.ray u t) (A.mixed u v t) (A.vel u t) +
        C.Γ (A.ray u t) (A.vel u t) (A.mixed u v t))) t := by
  have h := commute (A.vel_smooth u v) (A.velocity_variation u v)
    (fun a => A.equation (u+a • v)) 0 t
  have hd := C.connection_rule (A.variation u v 0 t)
    (A.velocity_variation u v 0 t) (A.velocity_variation u v 0 t)
  have hh := hd.neg.deriv
  simp only [zero_smul,add_zero] at hh
  exact h.congr_deriv hh

theorem jacobi (u v : E3) :
    C.Jacobi (A.ray u) (A.vel u) (A.angular u v) (A.angularD u v) := by
  constructor
  · intro t
    unfold angularD
    rw [add_sub_cancel_right]
    exact A.angular_deriv u v t
  · intro t
    have he : HasDerivAt (A.vel u) (-(C.Γ (A.ray u t) (A.vel u t) (A.vel u t))) t :=
      A.equation u t
    have hc := C.connection_rule (A.tangent u t) he (A.angular_deriv u v t)
    refine ((A.mixed_deriv u v t).fun_add hc).congr_deriv ?_
    simp only [angularD,curvature,map_add,map_neg,neg_apply,
      C.torsion _ (A.mixed u v t) (A.vel u t),
      C.torsion _ (C.Γ _ (A.vel u t) (A.vel u t)) (A.angular u v t),
      C.torsion _ (A.angular u v t) (A.vel u t), C.gamma_symm _ (A.vel u t) (A.vel u t)
        (A.angular u v t)]
    abel

theorem angular_zero (u v : E3) : A.angular u v 0 = 0 := by simp [angular]

theorem angularD_zero (u v : E3) : A.angularD u v 0 = fderiv ℝ A.F 0 v := by
  simp only [angularD,angular_zero,map_zero,add_zero,mixed,vel,zero_smul]
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  simpa [Function.comp_def] using
    ((fderiv ℝ A.F 0).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd).deriv

end Exponential
end MetricConnection
end StationaryEnds.RiemannianAppendix
