module

public import Mathlib

/-!
# Physical-to-conformal completeness index

We formalize the one-dimensional logarithmic-capacity and weighted-integral estimates behind the
argument that `q`-completeness forces `γ`-completeness, together with the subcritical weighted
integrability for `0 ≤ p < 2` and the logarithmic divergence of the borderline `p = 2` majorant.

* `rampF a b` is the continuous piecewise test function vanishing outside `(a / 2, 2 b)`, equal to
  `√x` on `[a, b]`, and linear on the two ramps. Its Dirichlet energy splits as `2` (left ramp),
  `(log b - log a) / 4` (middle) and `1` (right ramp), giving the integrated Dirichlet energy
  `∫ x in (a / 2)..(2 * b), deriv (rampF a b) x ^ 2 = log (b / a) / 4 + 3`
  (`rampF_dirichlet_integral`).
* A Cauchy–Schwarz estimate against this budget bounds the lapse oscillation by
  `log (b / a) / 2 + 3` (`lapse_log_oscillation_bound`).
* This gives the density bound `e^{-λ(x)} ≤ C √b / √x` (`C = e^{3 - λ(b)}`), whose interval
  integral over `[a, b]` is bounded by `C √b (2√b - 2√a) ≤ 2 b C` (`q_length_integral_le`,
  `q_length_integral_uniform_le`), ruling out an unbounded `q`-length
  (`gamma_completeness_of_q_completeness`).
* For general `0 ≤ p < 2` the weighted density `e^{-p λ(x)} ≤ e^{p(3 - λ(b))} (b / x)^{p / 2}`
  integrates uniformly to at most `2 b e^{p(3 - λ(b))} / (2 - p)`
  (`subcritical_weight_integral_le`), whereas at the critical exponent `p = 2` the majorant `b / x`
  integrates to `b log (b / a)` (`borderline_majorant_integral`), which is unbounded as `a → 0⁺`
  (`borderline_majorant_unbounded`, `exponent_two_unbounded`).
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

/-- **Borderline logarithmic divergence**: `log (b / a)` (the integral of `1 / x` from `a` to `b`)
is unbounded as `a → 0⁺`. -/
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

/-! ### Integrated capacity and weighted-length estimates -/

theorem rampF_eq_zero_of_le_half {a b x : ℝ} (hx : x ≤ a / 2) : rampF a b x = 0 := by
  unfold rampF
  simp [hx]

theorem rampF_eq_zero_of_two_mul_le {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : 2 * b ≤ x) :
    rampF a b x = 0 := by
  unfold rampF
  have h1 : ¬ x ≤ a / 2 := not_le.mpr (by linarith)
  have h2 : ¬ x < a := not_lt.mpr (by linarith)
  have h3 : ¬ x ≤ b := not_le.mpr (by linarith)
  have h4 : ¬ x < 2 * b := not_lt.mpr hx
  simp [h1, h2, h3, h4]

private lemma rampF_eq_if_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rampF a b = fun x =>
      if x ≤ a / 2 then 0
      else if x ≤ a then (2 / Real.sqrt a) * (x - a / 2)
      else if x ≤ b then Real.sqrt x
      else if x ≤ 2 * b then (1 / Real.sqrt b) * (2 * b - x)
      else 0 := by
  ext x
  unfold rampF
  by_cases h1 : x ≤ a / 2
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    rcases lt_trichotomy x a with h2 | hxa | h2
    · simp [h2, h2.le]
    · rw [hxa]
      simp only [lt_irrefl, ↓reduceIte, le_refl, hab]
      have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      have ha2 : a - a / 2 = a / 2 := by ring
      rw [ha2]
      calc Real.sqrt a = (Real.sqrt a ^ 2) / Real.sqrt a := by
            rw [sq, mul_div_cancel_right₀ _ hsq]
        _ = a / Real.sqrt a := by rw [Real.sq_sqrt ha.le]
        _ = (2 / Real.sqrt a) * (a / 2) := by ring
    · have h2' : ¬ x ≤ a := not_le.mpr h2
      have h2'' : ¬ x < a := not_lt.mpr h2.le
      simp only [h2'', h2', ↓reduceIte]
      by_cases h3 : x ≤ b
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        rcases lt_trichotomy x (2 * b) with h4 | rfl | h4
        · simp [h4, h4.le]
        · simp
        · simp [not_lt.mpr h4.le, not_le.mpr h4]

/-- The piecewise ramp test function `rampF a b` is continuous on all of `ℝ`. -/
theorem rampF_continuous {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Continuous (rampF a b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [rampF_eq_if_le ha hab]
  have hc4 : Continuous (fun x : ℝ =>
      if x ≤ 2 * b then (1 / Real.sqrt b) * (2 * b - x) else 0) := by
    refine continuous_if_le continuous_id continuous_const
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      continuous_const.continuousOn ?_
    intro x hx
    simp [hx]
  have hc3 : Continuous (fun x : ℝ =>
      if x ≤ b then Real.sqrt x
      else if x ≤ 2 * b then (1 / Real.sqrt b) * (2 * b - x) else 0) := by
    refine continuous_if_le continuous_id continuous_const
      Real.continuous_sqrt.continuousOn hc4.continuousOn ?_
    intro x hx
    rw [hx]
    have hb2 : b ≤ 2 * b := by linarith
    simp only [hb2, ↓reduceIte]
    have hsq : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    calc Real.sqrt b = (Real.sqrt b ^ 2) / Real.sqrt b := by
          rw [sq, mul_div_cancel_right₀ _ hsq]
      _ = b / Real.sqrt b := by rw [Real.sq_sqrt hb.le]
      _ = (1 / Real.sqrt b) * (2 * b - b) := by ring
  have hc2 : Continuous (fun x : ℝ =>
      if x ≤ a then (2 / Real.sqrt a) * (x - a / 2)
      else if x ≤ b then Real.sqrt x
      else if x ≤ 2 * b then (1 / Real.sqrt b) * (2 * b - x) else 0) := by
    refine continuous_if_le continuous_id continuous_const
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      hc3.continuousOn ?_
    intro x hx
    rw [hx]
    simp only [hab, ↓reduceIte]
    have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    calc (2 / Real.sqrt a) * (a - a / 2) = a / Real.sqrt a := by ring
      _ = (Real.sqrt a ^ 2) / Real.sqrt a := by rw [Real.sq_sqrt ha.le]
      _ = Real.sqrt a := by rw [sq, mul_div_cancel_right₀ _ hsq]
  refine continuous_if_le continuous_id continuous_const
    continuous_const.continuousOn hc2.continuousOn ?_
  intro x hx
  rw [hx]
  have ha2 : a / 2 ≤ a := by linarith
  simp [ha2]

private lemma deriv_rampF_left {a b x : ℝ} (hx : x ∈ Set.Ioo (a / 2) a) :
    deriv (rampF a b) x = 2 / Real.sqrt a := by
  have hEq : rampF a b =ᶠ[nhds x] fun y => (2 / Real.sqrt a) * (y - a / 2) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    unfold rampF
    simp [not_le.mpr hy.1, hy.2]
  rw [hEq.deriv_eq]
  exact (((hasDerivAt_id x).sub_const (a / 2)).const_mul (2 / Real.sqrt a)
    |>.congr_deriv (mul_one _)).deriv

private lemma deriv_rampF_mid {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioo a b) :
    deriv (rampF a b) x = 1 / (2 * Real.sqrt x) := by
  have hEq : rampF a b =ᶠ[nhds x] Real.sqrt := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact rampF_eq_sqrt ha hy.1.le hy.2.le
  rw [hEq.deriv_eq]
  exact (Real.hasDerivAt_sqrt (lt_trans ha hx.1).ne').deriv

private lemma deriv_rampF_right {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : x ∈ Set.Ioo b (2 * b)) :
    deriv (rampF a b) x = -1 / Real.sqrt b := by
  have hEq : rampF a b =ᶠ[nhds x] fun y => (1 / Real.sqrt b) * (2 * b - y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    unfold rampF
    have h1 : ¬ y ≤ a / 2 := not_le.mpr (by linarith [hy.1])
    have h2 : ¬ y < a := not_lt.mpr (by linarith [hy.1])
    have h3 : ¬ y ≤ b := not_le.mpr hy.1
    simp [h1, h2, h3, hy.2]
  rw [hEq.deriv_eq]
  have hd : HasDerivAt (fun y => (1 / Real.sqrt b) * (2 * b - y)) (-1 / Real.sqrt b) x := by
    refine (((hasDerivAt_id x).const_sub (2 * b)).const_mul (1 / Real.sqrt b)).congr_deriv ?_
    ring
  exact hd.deriv

/-- **Integrated Dirichlet energy of `rampF` (Lemma 15):**
`∫ x in (a / 2)..(2 * b), deriv (rampF a b) x ^ 2 = log (b / a) / 4 + 3`. -/
theorem rampF_dirichlet_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in (a / 2)..(2 * b), deriv (rampF a b) x ^ 2 = Real.log (b / a) / 4 + 3 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hle1 : a / 2 ≤ a := by linarith
  have hle3 : b ≤ 2 * b := by linarith
  set f : ℝ → ℝ := fun x => deriv (rampF a b) x ^ 2
  have eq1 : Set.EqOn (fun _ : ℝ => (2 / Real.sqrt a) ^ 2) f (Set.Ioo (a / 2) a) :=
    fun x hx => by simp only [f, deriv_rampF_left hx]
  have eq2 : Set.EqOn (fun x : ℝ => (1 / (2 * Real.sqrt x)) ^ 2) f (Set.Ioo a b) :=
    fun x hx => by simp only [f, deriv_rampF_mid ha hx]
  have eq3 : Set.EqOn (fun _ : ℝ => (-1 / Real.sqrt b) ^ 2) f (Set.Ioo b (2 * b)) :=
    fun x hx => by simp only [f, deriv_rampF_right ha hab hx]
  have hint1 : IntervalIntegrable f MeasureTheory.volume (a / 2) a :=
    intervalIntegrable_const.congr_uIoo (Set.uIoo_of_le hle1 ▸ eq1)
  have hcont2 : ContinuousOn (fun x : ℝ => (1 / (2 * Real.sqrt x)) ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ((continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_).pow 2)
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hxpos).ne'
  have hint2_aux : IntervalIntegrable (fun x : ℝ => (1 / (2 * Real.sqrt x)) ^ 2)
      MeasureTheory.volume a b := hcont2.intervalIntegrable
  have hint2 : IntervalIntegrable f MeasureTheory.volume a b :=
    hint2_aux.congr_uIoo (Set.uIoo_of_le hab ▸ eq2)
  have hint3 : IntervalIntegrable f MeasureTheory.volume b (2 * b) :=
    intervalIntegrable_const.congr_uIoo (Set.uIoo_of_le hle3 ▸ eq3)
  have I1 : ∫ x in (a / 2)..a, f x = 2 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hle1 eq1.symm,
      intervalIntegral.integral_const, smul_eq_mul, left_ramp_energy ha]
  have I2 : ∫ x in a..b, f x = (1 / 4 : ℝ) * Real.log b - (1 / 4 : ℝ) * Real.log a := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab eq2.symm]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1 / 4 : ℝ) * Real.log t) ?_ hint2_aux
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact middle_energy_antideriv (lt_of_lt_of_le ha hx.1)
  have I3 : ∫ x in b..(2 * b), f x = 1 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hle3 eq3.symm,
      intervalIntegral.integral_const, smul_eq_mul, right_ramp_energy hb]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, I1, I2, I3]
  exact total_ramp_dirichlet_budget ha hb

/-- **Integrated `q`-length bound (Lemma 15 / Section 9.1):** under logarithmic lapse oscillation on
`[a, b]`, `∫ x in a..b, exp (-lx x) ≤ exp (3 - lb) * √b * (2√b - 2√a)`. -/
theorem q_length_integral_le {a b lb : ℝ} {lx : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlx : ContinuousOn lx (Set.Icc a b))
    (hosc : ∀ x ∈ Set.Icc a b, |lb - lx x| ≤ Real.log (b / x) / 2 + 3) :
    ∫ x in a..b, Real.exp (-lx x) ≤
      (Real.exp (3 - lb) * Real.sqrt b) * (2 * Real.sqrt b - 2 * Real.sqrt a) := by
  have hint_lhs : IntervalIntegrable (fun x => Real.exp (-lx x)) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact Real.continuous_exp.comp_continuousOn hlx.neg
  have hcont_inv : ContinuousOn (fun x : ℝ => 1 / Real.sqrt x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div Real.continuous_sqrt.continuousOn fun x hx =>
      (Real.sqrt_pos.mpr (lt_of_lt_of_le ha hx.1)).ne'
  have hint_inv : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt x) MeasureTheory.volume a b :=
    hcont_inv.intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun x : ℝ => (Real.exp (3 - lb) * Real.sqrt b) * (1 / Real.sqrt x))
      MeasureTheory.volume a b := hint_inv.const_mul _
  have hmono : ∫ x in a..b, Real.exp (-lx x) ≤
      ∫ x in a..b, (Real.exp (3 - lb) * Real.sqrt b) * (1 / Real.sqrt x) := by
    refine intervalIntegral.integral_mono_on hab hint_lhs hint_rhs fun x hx => ?_
    simpa [div_eq_mul_inv] using q_density_upper_bound (lt_of_lt_of_le ha hx.1) hx.2 (hosc x hx)
  have heval : ∫ x in a..b, (1 / Real.sqrt x) = 2 * Real.sqrt b - 2 * Real.sqrt a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 2 * Real.sqrt t) ?_ hint_inv
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact q_antideriv_hasDerivAt (lt_of_lt_of_le ha hx.1)
  rw [intervalIntegral.integral_const_mul, heval] at hmono
  exact hmono

/-- Uniform `a`-independent bound on the integrated `q`-length over `[a, b]`. -/
theorem q_length_integral_uniform_le {a b lb : ℝ} {lx : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlx : ContinuousOn lx (Set.Icc a b))
    (hosc : ∀ x ∈ Set.Icc a b, |lb - lx x| ≤ Real.log (b / x) / 2 + 3) :
    ∫ x in a..b, Real.exp (-lx x) ≤ 2 * b * Real.exp (3 - lb) :=
  (q_length_integral_le ha hab hlx hosc).trans (q_length_uniform_bound ha hab)

/-- **Subcritical weighted integral bound (`0 ≤ p < 2`):** under logarithmic lapse oscillation on
`[a, b]`, `∫ x in a..b, exp (-p * lx x) ≤ 2 * b * exp (p * (3 - lb)) / (2 - p)`. -/
theorem subcritical_weight_integral_le {p a b lb : ℝ} {lx : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp2 : p < 2) (ha : 0 < a) (hab : a ≤ b)
    (hlx : ContinuousOn lx (Set.Icc a b))
    (hosc : ∀ x ∈ Set.Icc a b, |lb - lx x| ≤ Real.log (b / x) / 2 + 3) :
    ∫ x in a..b, Real.exp (-p * lx x) ≤ 2 * b * Real.exp (p * (3 - lb)) / (2 - p) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hint_lhs : IntervalIntegrable (fun x => Real.exp (-p * lx x)) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlx)
  have hcont_rpow : ContinuousOn (fun x : ℝ => x ^ (-(p / 2))) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
      Or.inl (lt_of_lt_of_le ha hx.1).ne'
  have hint_rpow : IntervalIntegrable (fun x : ℝ => x ^ (-(p / 2))) MeasureTheory.volume a b :=
    hcont_rpow.intervalIntegrable
  set C : ℝ := Real.exp (p * (3 - lb)) * b ^ (p / 2)
  have hint_rhs : IntervalIntegrable (fun x : ℝ => C * x ^ (-(p / 2))) MeasureTheory.volume a b :=
    hint_rpow.const_mul C
  have hmono : ∫ x in a..b, Real.exp (-p * lx x) ≤ ∫ x in a..b, C * x ^ (-(p / 2)) := by
    refine intervalIntegral.integral_mono_on hab hint_lhs hint_rhs fun x hx => ?_
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hdens := general_p_density_bound hp0 hxpos hx.2 (hosc x hx)
    have hrw : (b / x) ^ (p / 2) = b ^ (p / 2) * x ^ (-(p / 2)) := by
      rw [Real.div_rpow hb.le hxpos.le, div_eq_mul_inv, Real.rpow_neg hxpos.le]
    simpa [C, hrw, mul_assoc] using hdens
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < -(p / 2)))] at hmono
  have hden : (0 : ℝ) < -(p / 2) + 1 := by linarith
  have ha_nonneg : (0 : ℝ) ≤ a ^ (-(p / 2) + 1) := Real.rpow_nonneg ha.le _
  have hC_nonneg : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hb.le _)
  have hsub : (b ^ (-(p / 2) + 1) - a ^ (-(p / 2) + 1)) / (-(p / 2) + 1) ≤
      b ^ (-(p / 2) + 1) / (-(p / 2) + 1) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have hprod : b ^ (p / 2) * b ^ (-(p / 2) + 1) = b := by
    rw [← Real.rpow_add hb]
    have hexp : p / 2 + (-(p / 2) + 1) = 1 := by ring
    rw [hexp, Real.rpow_one]
  calc ∫ x in a..b, Real.exp (-p * lx x)
      ≤ C * ((b ^ (-(p / 2) + 1) - a ^ (-(p / 2) + 1)) / (-(p / 2) + 1)) := hmono
    _ ≤ C * (b ^ (-(p / 2) + 1) / (-(p / 2) + 1)) := mul_le_mul_of_nonneg_left hsub hC_nonneg
    _ = (Real.exp (p * (3 - lb)) * (b ^ (p / 2) * b ^ (-(p / 2) + 1))) / (-(p / 2) + 1) := by
        dsimp [C]; ring
    _ = Real.exp (p * (3 - lb)) * b / (-(p / 2) + 1) := by rw [hprod]
    _ = 2 * b * Real.exp (p * (3 - lb)) / (2 - p) := by
        have h2p : (2 - p : ℝ) ≠ 0 := by linarith
        have h1p : (-(p / 2) + 1 : ℝ) ≠ 0 := hden.ne'
        rw [div_eq_div_iff h1p h2p]
        ring

/-- **Critical `p = 2` majorant integral:** `∫ x in a..b, b / x = b * log (b / a)`. -/
theorem borderline_majorant_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, b / x = b * Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hfun : (fun x : ℝ => b / x) = fun x => b * x⁻¹ := funext fun _ => div_eq_mul_inv _ _
  rw [hfun, intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

/-- **Critical `p = 2` majorant divergence:** `∫ x in a..b, b / x` is unbounded over `a ∈ (0, b]`. -/
theorem borderline_majorant_unbounded {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∃ a, 0 < a ∧ a ≤ b ∧ M < ∫ x in a..b, b / x := by
  obtain ⟨a, ha, hab, hM⟩ := exponent_two_unbounded hb (M / b)
  refine ⟨a, ha, hab, ?_⟩
  rw [borderline_majorant_integral ha hab]
  exact (div_lt_iff₀' hb).mp hM

end StationaryEnds
