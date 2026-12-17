module

public import Mathlib

/-!
# Physical-to-conformal completeness index

We formalize the elementary analytic steps of the argument that `q`-completeness forces
`γ`-completeness, together with the sharpness of the exponent bound `|p| < 2`.

* `rampF a b` is the piecewise test function vanishing outside `(a / 2, 2 b)`, equal to `√x` on
  `[a, b]`, and linear on the two ramps. Its Dirichlet energy splits as `2` (left ramp),
  `(log b - log a) / 4` (middle) and `1` (right ramp), giving the budget `log (b / a) / 4 + 3`.
* A Cauchy–Schwarz estimate against this budget bounds the lapse oscillation by
  `log (b / a) / 2 + 3` (`lapse_log_oscillation_bound`).
* This gives the density bound `e^{-λ(x)} ≤ C √b / √x`. The `q`-length is then uniformly
  bounded by `2 b e^{3 - λ(b)}`, which contradicts `q`-completeness
  (`gamma_completeness_of_q_completeness`).
* For general `p ≥ 0` the density is `(b / x)^{p / 2}`. Since `log (b / a)` is unbounded as
  `a → 0`, the exponent `p = 2` (logarithmic divergence) is sharp (`exponent_two_unbounded`).
-/

@[expose] public section

namespace StationaryEnds

/-- The piecewise ramp test function: zero up to `a / 2`, linear up to `√a` at `a`, equal to `√x`
on `[a, b]`, linear down to `0` at `2 b`, and zero afterwards. -/
noncomputable def rampF (a b x : ℝ) : ℝ :=
  if x ≤ a / 2 then 0
  else if x < a then (2 / Real.sqrt a) * (x - a / 2)
  else if x ≤ b then Real.sqrt x
  else if x < 2 * b then (1 / Real.sqrt b) * (2 * b - x)
  else 0

theorem rampF_nonneg {a b : ℝ} (_ha : 0 < a) (_hab : a ≤ b) (x : ℝ) : 0 ≤ rampF a b x := by
  unfold rampF
  split_ifs with h1 h2 h3 h4
  · exact le_refl 0
  · exact mul_nonneg (by positivity) (by linarith [not_le.mp h1])
  · exact Real.sqrt_nonneg x
  · exact mul_nonneg (by positivity) (by linarith)
  · exact le_refl 0

theorem rampF_eq_sqrt {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    rampF a b x = Real.sqrt x := by
  unfold rampF
  have h1 : ¬ x ≤ a / 2 := not_le.mpr (by linarith)
  have h2 : ¬ x < a := not_lt.mpr hax
  simp [h1, h2, hxb]

theorem rampF_half_left {a b : ℝ} : rampF a b (a / 2) = 0 := by
  unfold rampF
  simp

theorem rampF_at_left {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rampF a b a = Real.sqrt a :=
  rampF_eq_sqrt ha (le_refl a) hab

theorem rampF_at_right {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rampF a b b = Real.sqrt b :=
  rampF_eq_sqrt ha hab (le_refl b)

theorem rampF_two_mul_right {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rampF a b (2 * b) = 0 := by
  unfold rampF
  have h1 : ¬ 2 * b ≤ a / 2 := not_le.mpr (by linarith)
  have h2 : ¬ 2 * b < a := not_lt.mpr (by linarith)
  have h3 : ¬ 2 * b ≤ b := not_le.mpr (by linarith)
  simp [h1, h2, h3]

/-- Dirichlet energy of the left ramp. -/
theorem left_ramp_energy {a : ℝ} (ha : 0 < a) : (a - a / 2) * (2 / Real.sqrt a) ^ 2 = 2 := by
  have ha' : a ≠ 0 := ha.ne'
  rw [div_pow, Real.sq_sqrt ha.le]
  field_simp
  ring

/-- Dirichlet energy of the right ramp. -/
theorem right_ramp_energy {b : ℝ} (hb : 0 < b) : (2 * b - b) * (-1 / Real.sqrt b) ^ 2 = 1 := by
  have hb' : b ≠ 0 := hb.ne'
  rw [div_pow, Real.sq_sqrt hb.le]
  field_simp
  ring

/-- The middle energy density `((√x)')² = 1 / (4x)` has antiderivative `(1/4) log x`. -/
theorem middle_energy_antideriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (1 / 4 : ℝ) * Real.log t) ((1 / (2 * Real.sqrt x)) ^ 2) x := by
  have h := (Real.hasDerivAt_log hx.ne').const_mul (1 / 4 : ℝ)
  have hx' : x ≠ 0 := hx.ne'
  have e : (1 / (2 * Real.sqrt x)) ^ 2 = (1 / 4 : ℝ) * x⁻¹ := by
    rw [div_pow, mul_pow, Real.sq_sqrt hx.le]
    field_simp
    ring
  rw [e]
  exact h

/-- Total Dirichlet budget of the ramp test function. -/
theorem total_ramp_dirichlet_budget {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 + ((1 / 4 : ℝ) * Real.log b - (1 / 4 : ℝ) * Real.log a) + 1
      = Real.log (b / a) / 4 + 3 := by
  rw [Real.log_div hb.ne' ha.ne']
  ring

theorem sqrt_budget_le_half_add_three {A : ℝ} (hA : 0 ≤ A) :
    Real.sqrt (A * (A / 4 + 3)) ≤ A / 2 + 3 := by
  have h1 : A * (A / 4 + 3) ≤ (A / 2 + 3) ^ 2 := by nlinarith
  have h2 : 0 ≤ A / 2 + 3 := by linarith
  calc Real.sqrt (A * (A / 4 + 3)) ≤ Real.sqrt ((A / 2 + 3) ^ 2) := Real.sqrt_le_sqrt h1
    _ = A / 2 + 3 := Real.sqrt_sq h2

/-- **Logarithmic lapse oscillation bound.** -/
theorem lapse_log_oscillation_bound {a b la lb : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcs : (lb - la) ^ 2 ≤ Real.log (b / a) * (Real.log (b / a) / 4 + 3)) :
    |lb - la| ≤ Real.log (b / a) / 2 + 3 := by
  have hL : 0 ≤ Real.log (b / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  calc |lb - la| = Real.sqrt ((lb - la) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (Real.log (b / a) * (Real.log (b / a) / 4 + 3)) := Real.sqrt_le_sqrt hcs
    _ ≤ Real.log (b / a) / 2 + 3 := sqrt_budget_le_half_add_three hL

/-- The `q`-density `e^{-λ}` is bounded by `C / √x`. -/
theorem q_density_upper_bound {b x lx lb : ℝ} (hx : 0 < x) (hxb : x ≤ b)
    (hosc : |lb - lx| ≤ Real.log (b / x) / 2 + 3) :
    Real.exp (-lx) ≤ (Real.exp (3 - lb) * Real.sqrt b) / Real.sqrt x := by
  have hb : 0 < b := lt_of_lt_of_le hx hxb
  have hbx : 0 < b / x := div_pos hb hx
  have h2 : Real.exp (Real.log (b / x) / 2) ^ 2 = b / x := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hbx]
  have hs : Real.exp (Real.log (b / x) / 2) = Real.sqrt b / Real.sqrt x := by
    rw [← Real.sqrt_div hb.le x]
    have h3 := Real.sqrt_sq (Real.exp_pos (Real.log (b / x) / 2)).le
    rw [h2] at h3
    exact h3.symm
  have hle : -lx ≤ (3 - lb) + Real.log (b / x) / 2 := by
    have h4 := (abs_le.mp hosc).2
    linarith
  calc Real.exp (-lx) ≤ Real.exp ((3 - lb) + Real.log (b / x) / 2) := Real.exp_le_exp.mpr hle
    _ = Real.exp (3 - lb) * Real.exp (Real.log (b / x) / 2) := Real.exp_add _ _
    _ = (Real.exp (3 - lb) * Real.sqrt b) / Real.sqrt x := by rw [hs]; ring

/-- The weight `e^{-pλ}` is bounded by `C (b / x)^{p/2}`. -/
theorem general_p_density_bound {p b x lx lb : ℝ} (hp : 0 ≤ p) (hx : 0 < x) (hxb : x ≤ b)
    (hosc : |lb - lx| ≤ Real.log (b / x) / 2 + 3) :
    Real.exp (-p * lx) ≤ Real.exp (p * (3 - lb)) * (b / x) ^ (p / 2) := by
  have hb : 0 < b := lt_of_lt_of_le hx hxb
  have hbx : 0 < b / x := div_pos hb hx
  have h1 : lb - lx ≤ Real.log (b / x) / 2 + 3 := (abs_le.mp hosc).2
  have h2 : p * (lb - lx) ≤ p * (Real.log (b / x) / 2 + 3) := mul_le_mul_of_nonneg_left h1 hp
  have hle : -p * lx ≤ p * (3 - lb) + Real.log (b / x) * (p / 2) := by linarith [h2]
  rw [Real.rpow_def_of_pos hbx, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hle

theorem q_antideriv_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => 2 * Real.sqrt t) (1 / Real.sqrt x) x := by
  have h := (Real.hasDerivAt_sqrt hx.ne').const_mul (2 : ℝ)
  have e : (2 : ℝ) * (1 / (2 * Real.sqrt x)) = 1 / Real.sqrt x := by
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [e] at h
  exact h

/-- The `q`-length from `a` to `b` is bounded independently of `a`. -/
theorem q_length_uniform_bound {a b lb : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Real.exp (3 - lb) * Real.sqrt b) * (2 * Real.sqrt b - 2 * Real.sqrt a)
      ≤ 2 * b * Real.exp (3 - lb) := by
  have hE := Real.exp_pos (3 - lb)
  have hb : 0 ≤ b := by linarith
  have h1 : 0 ≤ Real.sqrt b * Real.sqrt a :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have e : (Real.exp (3 - lb) * Real.sqrt b) * (2 * Real.sqrt b - 2 * Real.sqrt a)
      = 2 * b * Real.exp (3 - lb)
        - 2 * Real.exp (3 - lb) * (Real.sqrt b * Real.sqrt a) := by
    have hsb := Real.sq_sqrt hb
    linear_combination (2 * Real.exp (3 - lb)) * hsb
  rw [e]
  nlinarith [mul_nonneg hE.le h1]

/-- **`q`-completeness forces `γ`-completeness**: a uniformly bounded `q`-length cannot diverge. -/
theorem gamma_completeness_of_q_completeness {b lb : ℝ} (_hb : 0 < b) (qLen : ℝ → ℝ)
    (hq_bound : ∀ a, 0 < a → a ≤ b →
      qLen a ≤ (Real.exp (3 - lb) * Real.sqrt b) * (2 * Real.sqrt b - 2 * Real.sqrt a))
    (hq_inf : ∀ M : ℝ, ∃ a, 0 < a ∧ a ≤ b ∧ M < qLen a) : False := by
  obtain ⟨a, ha, hab, hM⟩ := hq_inf (2 * b * Real.exp (3 - lb))
  have h1 := hq_bound a ha hab
  have h2 := q_length_uniform_bound (lb := lb) ha hab
  linarith

/-- **Sharpness at `|p| = 2`**: the borderline weight `b / x` integrates to `log (b / a)`, which
is unbounded as `a → 0`. -/
theorem exponent_two_unbounded {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∃ a, 0 < a ∧ a ≤ b ∧ M < Real.log (b / a) := by
  have hpos : 0 < b * Real.exp (-(|M| + 1)) := mul_pos hb (Real.exp_pos _)
  refine ⟨b * Real.exp (-(|M| + 1)), hpos, ?_, ?_⟩
  · have hneg : -(|M| + 1) ≤ 0 := by linarith [abs_nonneg M]
    have hle : Real.exp (-(|M| + 1)) ≤ 1 :=
      (Real.exp_le_exp.mpr hneg).trans_eq Real.exp_zero
    exact mul_le_of_le_one_right hb.le hle
  · rw [Real.log_div hb.ne' hpos.ne', Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith [le_abs_self M]

end StationaryEnds
