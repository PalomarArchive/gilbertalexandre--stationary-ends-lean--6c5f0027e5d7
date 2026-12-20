module

public import StationaryEnds.RiemannianAppendix.SpinAngular

/-!
# A real angle for a unit complex curve

Integrating the angular velocity gives a smooth lift on the whole
real line. Antipodal or equal endpoints determine the parity of
the angle increment.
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

lemma angular_lift {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (hu : ∀ t, x t ^ 2 + y t ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 1 θ ∧ (∀ t, x t = cos (θ t)) ∧ ∀ t, y t = sin (θ t) := by
  let w := fun t => x t * deriv y t - y t * deriv x t
  have hw : Continuous w := (hx.continuous.mul (hy.continuous_deriv le_rfl)).sub
    (hy.continuous.mul (hx.continuous_deriv le_rfl))
  have hx' (t) := (hx.differentiable one_ne_zero t).hasDerivAt
  have hy' (t) := (hy.differentiable one_ne_zero t).hasDerivAt
  have ht (t) : x t * deriv x t + y t * deriv y t = 0 := by
    have h₁ := ((hx' t).pow 2).add ((hy' t).pow 2)
    rw [show x ^ 2 + y ^ 2 = fun _ => 1 from funext hu] at h₁
    have hh := h₁.unique (hasDerivAt_const _ _)
    norm_num at hh
    linarith
  have h₁ (t) : deriv x t = -w t * y t := by
    unfold w
    linear_combination x t * ht t - deriv x t * hu t
  have h₂ (t) : deriv y t = w t * x t := by
    unfold w
    linear_combination y t * ht t - deriv y t * hu t
  let z : ℂ := ⟨x 0,y 0⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(x 0 * x 0 + y 0 * y 0) = _
    rw [← pow_two,← pow_two,hu,Real.sqrt_one]
  let θ := fun t => z.arg + ∫ s in (0:ℝ)..t, w s
  have hθ (t) : HasDerivAt θ (w t) t := HasDerivAt.const_add _ <|
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have hc : ContDiff ℝ 1 θ := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hθ t).differentiableAt,(show deriv θ = w from funext fun t => (hθ t).deriv).symm ▸ hw⟩
  let b := fun t => x t * cos (θ t) + y t * sin (θ t)
  have hb (t) : HasDerivAt b 0 t := by
    have h := ((hx' t).mul (hθ t).cos).add ((hy' t).mul (hθ t).sin)
    convert h using 1
    rw [h₁,h₂]
    ring
  have h₀ : b 0 = 1 := by
    have hz' := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    simp only [b,θ,intervalIntegral.integral_same,add_zero,Complex.cos_arg hz',Complex.sin_arg,
      hz,div_one]
    simpa [pow_two,z] using hu 0
  have he (t) : x t = cos (θ t) ∧ y t = sin (θ t) := by
    have hi : b t = 1 :=
      (is_const_of_deriv_eq_zero (f := b) (fun s => (hb s).differentiableAt)
        (fun s => (hb s).deriv) t 0).trans h₀
    have hs : (x t-cos (θ t))^2 + (y t-sin (θ t))^2 = 0 := by
      unfold b at hi
      linear_combination hu t + Real.sin_sq_add_cos_sq (θ t) - 2 * hi
    constructor <;> nlinarith [sq_nonneg (x t-cos (θ t)),sq_nonneg (y t-sin (θ t))]
  exact ⟨θ,hc,fun _ => (he _).1,fun _ => (he _).2⟩

lemma endpoint_increment {a b σ : ℝ}
    (h₁ : cos b = σ * cos a) (h₂ : sin b = σ * sin a) :
    ∃ l : ℤ, b-a = (l:ℝ)*π ∧ (-1:ℝ)^l = σ := by
  have hh : sin (b-a) = 0 := by rw [Real.sin_sub,h₁,h₂]; ring
  obtain ⟨l,hl⟩ := Real.sin_eq_zero_iff.mp hh
  refine ⟨l,hl.symm,?_⟩
  rw [← Real.cos_int_mul_pi,hl,Real.cos_sub,h₁,h₂]
  linear_combination σ * Real.sin_sq_add_cos_sq a

lemma neg_one_sign (l : ℤ) : (-1:ℝ)^l = 1 ∨ (-1:ℝ)^l = -1 := by
  rcases mul_eq_zero.mp (show ((-1:ℝ)^l - 1) * ((-1:ℝ)^l + 1) = 0 by
    linarith [sign_square l]) with h|h
  · exact .inl (sub_eq_zero.mp h)
  · exact .inr (eq_neg_of_add_eq_zero_left h)

end Spin

end StationaryEnds.RiemannianAppendix.Cut
