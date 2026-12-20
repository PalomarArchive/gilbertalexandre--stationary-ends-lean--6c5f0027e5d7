module

public import StationaryEnds.RiemannianAppendix.AmbientPartition

/-!
# Metric gradient and Hessian bounds from two normal derivatives
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open _root_.StationaryEnds.RiemannianAppendix.Lift
open Kernel
open scoped ContDiff

variable {X : Type*} [MetricSpace X]
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g}
  {a ε δ R D : ℝ} {p o : X} {P : Endpoint C} {k : ℕ}

namespace Kernel

theorem lift_unit (A : C.Exponential Φ p) {v : E3}
    (hv : g (A.F 0) v v = 1) : ∃ u : E3, ‖u‖ = 1 ∧ fderiv ℝ A.F 0 u = v := by
  obtain ⟨u,hu⟩ := frame_onto A.ortho v
  have hn := frame_pairing A.ortho u u
  rw [hu,hv,real_inner_self_eq_norm_sq] at hn
  exact ⟨u,by nlinarith [norm_nonneg u],hu⟩

def derivativeCost (a D : ℝ) := max ((10*D+11)/(10*a)) ((10*D+11)/(10*a^2))

theorem derivative_bounds (A : C.Exponential Φ p) (ha : 0 < a) (hR : 0 < R)
    {f : E3 → ℝ} (hf : ContDiffAt ℝ ∞ f (A.F 0))
    (h : JetAt 2 D (f ∘ chart A a R) 0)
    {u v : E3} (hu : g (A.F 0) u u = 1) (hv : g (A.F 0) v v = 1) :
    R * |fderiv ℝ f (A.F 0) u| ≤ derivativeCost a D ∧
      R^2 * |C.hessian f (A.F 0) u v| ≤ derivativeCost a D := by
  obtain ⟨x,hx,he⟩ := lift_unit A hu
  obtain ⟨y,hy,he'⟩ := lift_unit A hv
  have hh : JetAt 2 (10*D+11) (raised A a R f) 0 := by
    have hj := (h.smul 10).add_const (-11)
    norm_num [raised,sub_eq_add_neg,Pi.smul_apply,Function.comp_def] at hj ⊢
    exact hj
  constructor
  · have hb := hh.deriv.value
    have h₁ := (fderiv ℝ (raised A a R f) 0).le_opNorm x
    rw [hx,mul_one,raised_first A hf,he,Real.norm_eq_abs] at h₁
    have ht := h₁.trans hb
    rw [abs_mul,abs_mul,abs_of_pos (mul_pos ha hR),abs_of_pos (by norm_num : (0:ℝ)<10)] at ht
    refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ (by positivity)]
    convert ht using 1
    ring
  let T := fderiv ℝ (fderiv ℝ (raised A a R f)) 0
  have hb : ‖T‖ ≤ 10*D+11 := hh.deriv.deriv.value
  have h₁ := T.le_opNorm x
  have h₂ := (T x).le_opNorm y
  rw [hx,mul_one] at h₁
  rw [hy,mul_one] at h₂
  have ht := h₂.trans (h₁.trans hb)
  unfold T at ht
  rw [raised_second A hf,he,he',Real.norm_eq_abs,abs_mul,abs_of_pos
    (by positivity : 0 < 10 * (a*R)^2)] at ht
  refine le_trans ?_ (le_max_right _ _)
  rw [le_div_iff₀ (by positivity)]
  convert ht using 1
  ring

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
