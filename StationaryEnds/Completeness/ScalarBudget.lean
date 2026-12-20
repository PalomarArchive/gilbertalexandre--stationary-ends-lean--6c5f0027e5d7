module

public import StationaryEnds.PhysicalCompleteness

/-!
# Cauchy–Schwarz on the central interval of the index test

Complete a square with weight x and integrate. The cross term is
evaluated by the fundamental theorem for the actual logarithmic lapse.
The resulting conformal length estimate allows either sign of p.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


variable {a b p : ℝ} {ℓ v : ℝ → ℝ}

/-- Weighted Cauchy–Schwarz, retaining the exact logarithmic constant. -/
theorem weighted_cs (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt ℓ (v x) x) (hc : ContinuousOn v (Icc a b)) :
    (ℓ b - ℓ a) ^ 2 ≤ log (b / a) * ∫ x in a..b, x * v x ^ 2 := by
  rcases hab.eq_or_lt with he | hlt
  · subst b
    simp
  have hb := ha.trans hlt
  let A := log (b / a)
  let D := ℓ b - ℓ a
  have hA : 0 < A := log_pos (by rw [lt_div_iff₀ ha]; linarith)
  have hi := hc.intervalIntegrable_of_Icc hab (μ := volume)
  have hx : IntervalIntegrable (fun x => x * v x ^ 2) volume a b :=
    (continuousOn_id.mul (hc.pow 2)).intervalIntegrable_of_Icc hab
  have hv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
    ((continuousOn_id (s := Icc a b)).inv₀ (fun x hx => (ha.trans_le hx.1).ne')).intervalIntegrable_of_Icc hab
  have hn : 0 ≤ ∫ x in a..b, (A^2 * (x * v x ^ 2) - 2*A*D*v x + D^2 * x⁻¹) := by
    refine intervalIntegral.integral_nonneg hab fun x hx => ?_
    have h := ha.trans_le hx.1
    have he : A^2 * (x * v x ^ 2) - 2*A*D*v x + D^2 * x⁻¹ = (A*x*v x-D)^2 / x := by
      field_simp
      ring
    rw [he]
    positivity
  have hft : (∫ x in a..b, v x) = D :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ℓ)
      (by rwa [uIcc_of_le hab]) hi
  rw [intervalIntegral.integral_add ((hx.const_mul _).sub (hi.const_mul _)) (hv.const_mul _),
    intervalIntegral.integral_sub (hx.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hft,integral_inv_of_pos ha hb] at hn
  change 0 ≤ A^2 * _ - 2*A*D*D + D^2*A at hn
  change D^2 ≤ A * _
  apply le_of_mul_le_mul_left _ hA
  linarith

/-- Energy supplied by the two transverse variations gives the
oscillation of the logarithmic lapse along the segment. -/
theorem lapse_budget (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt ℓ (v x) x) (hc : ContinuousOn v (Icc a b))
    (he : (∫ x in a..b, x * v x ^ 2) ≤ log (b / a) / 4 + 3) :
    (ℓ b - ℓ a) ^ 2 ≤ log (b / a) * (log (b / a) / 4 + 3) :=
  (weighted_cs ha hab hd hc).trans
    (mul_le_mul_of_nonneg_left he (log_nonneg (by rw [le_div_iff₀ ha]; linarith)))

def weight (p : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) := exp (-p * ℓ x)

theorem subcritical_integral (hp : |p| < 2) (ha : 0 < a) (hab : a ≤ b)
    (hc : ContinuousOn ℓ (Icc a b))
    (hosc : ∀ x ∈ Icc a b, |ℓ b - ℓ x| ≤ log (b / x) / 2 + 3) :
    IntervalIntegrable (weight p ℓ) volume a b ∧
    (∫ x in a..b, weight p ℓ x) ≤ 2*b*exp (3*|p| - p * ℓ b) / (2 - |p|) := by
  refine ⟨(continuous_exp.comp_continuousOn (continuousOn_const.mul hc)).intervalIntegrable_of_Icc
    hab,?_⟩
  rcases le_total 0 p with h | h
  · rw [abs_of_nonneg h] at hp ⊢
    rw [show 3*p - p*ℓ b = p * (3 - ℓ b) by ring]
    exact subcritical_weight_integral_le h hp ha hab hc hosc
  rw [abs_of_nonpos h] at hp ⊢
  have hneg : ∀ x ∈ Icc a b, |-ℓ b - (-ℓ) x| ≤ log (b / x) / 2 + 3 := by
    intro x hx
    rw [Pi.neg_apply,neg_sub_neg,abs_sub_comm]
    exact hosc x hx
  have he := subcritical_weight_integral_le (neg_nonneg.mpr h) hp ha hab hc.neg hneg
  rw [show 3*(-p) - p*ℓ b = -p * (3 - -ℓ b) by ring]
  simpa [weight,neg_mul] using he

end StationaryEnds.Completeness
