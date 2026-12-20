module

public import StationaryEnds.RiemannianAppendix.SpinAngular
public import StationaryEnds.RiemannianAppendix.DegreeAlternating

/-!
# Jacobian of the suspension into the three-sphere

Write the polar derivative as a radial component plus the derivative
of a unit axis. Three angular columns have rank at most two.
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

open Degree hiding triple det3

lemma jac_affine (p u v w t : Quat) (a : ℝ) :
    jac3 p (a • t + u) v w = a * jac3 p t v w + jac3 p u v w := by
  simp [jac3,det3]
  ring

lemma jac_same (p u v : Quat) : jac3 p u v v = 0 := by
  linarith [jac3_swap p u v v]

lemma jac_along (p v w t : Quat) (b c : ℝ) :
    jac3 p t (b • t + v) (c • t + w) = jac3 p t v w := by
  have h₀ (u) : jac3 p t u t = 0 := by rw [jac3_cycle,jac_same]
  have h₁ (u) : jac3 p t t u = 0 := by rw [jac3_cycle,h₀]
  rw [jac3_cycle,jac_affine,h₀,mul_zero,zero_add,
    jac3_cycle,jac_affine,h₁,mul_zero,zero_add,jac3_cycle]

lemma jac_split (p u v w t : Quat) (a b c : ℝ) :
    jac3 p (a • t + u) (b • t + v) (c • t + w) =
      a * jac3 p t v w + b * jac3 p t w u + c * jac3 p t u v + jac3 p u v w := by
  rw [jac_affine,jac_along,jac3_cycle p u,jac_affine]
  have hb : jac3 p t (c • t + w) u = jac3 p t w u := by
    simpa using jac_along p w u t c 0
  rw [hb,jac3_cycle p v,jac_affine,jac3_cycle p w]
  ring

def suspension (s : ℝ) (n : E3) : Quat := (cos s,sin s • n)

def polar (s : ℝ) (n : E3) : Quat := (-sin s,cos s • n)

def tangent (s : ℝ) (u : E3) : Quat := (0,sin s • u)

lemma suspension_unit (s : ℝ) {n : E3} (hn : ‖n‖ = 1) : unit (suspension s n) := by
  simp [Degree.unit,suspension,norm_smul,hn,Real.cos_sq_add_sin_sq]

lemma triple_scale (n u v : E3) (a b c : ℝ) :
    det3 (a • n) (b • u) (c • v) = a*b*c * det3 n u v := by
  simp [det3]
  ring

lemma jac_polar (s : ℝ) (n u v : E3) :
    jac3 (suspension s n) (polar s n) (tangent s u) (tangent s v) =
      sin s ^ 2 * det3 n u v := by
  simp only [jac3,suspension,polar,tangent,triple_scale,zero_mul,sub_zero]
  linear_combination (sin s ^ 2 * det3 n u v) * Real.sin_sq_add_cos_sq s

lemma jac_angular (s : ℝ) {n u v w : E3} (hn : ‖n‖ = 1)
    (hu : ⟪n,u⟫ = 0) (hv : ⟪n,v⟫ = 0) (hw : ⟪n,w⟫ = 0) :
    jac3 (suspension s n) (tangent s u) (tangent s v) (tangent s w) = 0 := by
  have ht : det3 u v w = 0 := by
    rw [← cross_dot,cross,Surface.cross_tangent hn hu hv,real_inner_smul_left,hw,mul_zero]
  simp only [jac3,suspension,tangent,triple_scale,zero_mul,sub_zero,ht,mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : E → E3} {θ : E → ℝ} {x : E}

lemma suspension_smooth {p : ℕ∞ω}
    (ht : ContDiffAt ℝ p θ x) (hn : ContDiffAt ℝ p n x) :
    ContDiffAt ℝ p (fun y => suspension (θ y) (n y)) x :=
  ht.cos.prodMk (ht.sin.smul hn)

lemma suspension_derivative (ht : DifferentiableAt ℝ θ x) (hn : DifferentiableAt ℝ n x) (v : E) :
    fderiv ℝ (fun y => suspension (θ y) (n y)) x v =
      fderiv ℝ θ x v • polar (θ x) (n x) + tangent (θ x) (fderiv ℝ n x v) := by
  unfold suspension
  have hv : DifferentiableAt ℝ (fun y => sin (θ y) • n y) x := ht.sin.smul hn
  rw [(ht.cos.hasFDerivAt.prodMk hv.hasFDerivAt).fderiv,fderiv_fun_smul ht.sin hn,
    ht.hasFDerivAt.cos.fderiv,ht.hasFDerivAt.sin.fderiv]
  ext <;> simp [polar,tangent] <;> ring

def jacAt (U : E → Quat) (x u v w : E) :=
  jac3 (U x) (fderiv ℝ U x u) (fderiv ℝ U x v) (fderiv ℝ U x w)

def wedgeArea (θ : E → ℝ) (n : E → E3) (x u v w : E) :=
  fderiv ℝ θ x u * omega n x v w + fderiv ℝ θ x v * omega n x w u +
    fderiv ℝ θ x w * omega n x u v

theorem suspension_jac (ht : DifferentiableAt ℝ θ x) (hn : DifferentiableAt ℝ n x)
    (hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (u v w : E) :
    jacAt (fun y => suspension (θ y) (n y)) x u v w =
      sin (θ x) ^ 2 * wedgeArea θ n x u v w := by
  unfold jacAt wedgeArea omega
  rw [suspension_derivative ht hn,suspension_derivative ht hn,
    suspension_derivative ht hn,jac_split,jac_angular _ hu.self_of_nhds
      (d_unit hn hu _) (d_unit hn hu _) (d_unit hn hu _),jac_polar,jac_polar,jac_polar]
  ring

lemma suspension_const {e : E3} (he : ‖e‖ = 1) (ht : DifferentiableAt ℝ θ x) (u v w : E) :
    jacAt (fun y => suspension (θ y) e) x u v w = 0 := by
  rw [suspension_jac ht (differentiableAt_const e) (Eventually.of_forall (fun _ => he))]
  simp [wedgeArea,omega,det3]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
