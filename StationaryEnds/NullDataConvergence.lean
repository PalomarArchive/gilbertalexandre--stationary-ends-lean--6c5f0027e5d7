module

public import StationaryEnds.FactoredContraction

/-!
# Analytic convergence for the null-data correspondence (Proposition 18, Appendix B)

This module formalizes quantitative analytic ingredients of Proposition 18 of
`Stationary-Ends.tex`, complementing the formal recurrences of `Recurrence` and `Inversion`.
Statements are made over an arbitrary commutative unital Banach `ℝ`-algebra `𝒜` with `‖1‖ = 1`,
the role played in Appendix B by the graded `ℓ¹` STF algebra `ℋ` (whose construction is not
formalized here); the non-vacuity witnesses instantiate `𝒜 = ℝ`.

* **Majorant bounds** on the ball `‖w‖ ≤ b = (16 C L)⁻¹` for centered data
  `M₀ = 1, J₀ = 0, M₁ = 0`, `‖Mₙ‖ + ‖Jₙ‖ ≤ C Lⁿ n!`:
  `‖M - 1‖ + ‖J‖ ≤ 1/15`, `‖F - 1‖ ≤ 31/225`, `‖F² - 1‖ < 1/3`, `‖F'‖ ≤ 3CL`,
  `‖F''‖ ≤ 8C²L²` and `‖F⁻¹‖ ≤ 225/194`.
* **Compositional inverse** of any `s` with `s(0) = 0`, `s' = F²` on the ball, by the contraction
  `w ↦ σ·1 + w - s(w)`.
* **Low-order null data** `ψ₁ = J₁`, `ψ₂ = J₂`, `Ψ₂ = -2(M₂ + J₁²)`, `Ψ₃ = -2(M₃ + 3J₁J₂)` in
  any differential algebra.
* **Kerr moments at every rank**, `Mₙ + iJₙ = (2n-1)!! (ia)ⁿ STF(dz^{⊗n})`: STF sequences of
  factorial class with the centering conditions, whose axial coefficients are null moment data,
  and whose quadrupole datum is `Ψ₂ = 4a² STF(dz²)`.
-/

@[expose] public section

namespace StationaryEnds

open scoped BigOperators

/-! ### Majorant bounds -/

section Majorants

variable {𝒜 : Type*} [NormedCommRing 𝒜] [NormedAlgebra ℝ 𝒜]

/-- The `k`-th formal derivative `Σₙ a_{n+k} wⁿ / n!` of the exponential generating series
`Σₙ aₙ wⁿ / n!`, for `w` in the algebra. -/
noncomputable def egf (a : ℕ → 𝒜) (k : ℕ) (w : 𝒜) : 𝒜 :=
  ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (a (n + k) * w ^ n)

/-- Centered moment data in mass units: `M₀ = 1`, `J₀ = 0`, `M₁ = 0` and the factorial bound
`‖Mₙ‖ + ‖Jₙ‖ ≤ C Lⁿ n!` with `C ≥ 1` (forced by `‖M₀‖ = 1`). -/
structure NullMomentData (M J : ℕ → 𝒜) (C L : ℝ) : Prop where
  one_le_C : 1 ≤ C
  L_pos : 0 < L
  bound : ∀ n, ‖M n‖ + ‖J n‖ ≤ C * L ^ n * n.factorial
  M0 : M 0 = 1
  J0 : J 0 = 0
  M1 : M 1 = 0

omit [NormedAlgebra ℝ 𝒜] in
theorem norm_tsum_add_norm_tsum_le {f g : ℕ → 𝒜} {u : ℕ → ℝ} {U : ℝ} (hu : HasSum u U)
    (h : ∀ n, ‖f n‖ + ‖g n‖ ≤ u n) : ‖∑' n, f n‖ + ‖∑' n, g n‖ ≤ U := by
  have hf : Summable fun n => ‖f n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => by linarith [h n, norm_nonneg (g n)]) hu.summable
  have hg : Summable fun n => ‖g n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => by linarith [h n, norm_nonneg (f n)]) hu.summable
  calc ‖∑' n, f n‖ + ‖∑' n, g n‖ ≤ ∑' n, ‖f n‖ + ∑' n, ‖g n‖ :=
        add_le_add (norm_tsum_le_tsum_norm hf) (norm_tsum_le_tsum_norm hg)
    _ = ∑' n, (‖f n‖ + ‖g n‖) := (hf.tsum_add hg).symm
    _ ≤ U := by rw [← hu.tsum_eq]; exact (hf.add hg).tsum_le_tsum h hu.summable

theorem norm_smul_mul_pow_le [NormOneClass 𝒜] (c : ℝ) (hc : 0 ≤ c) (a w : 𝒜) (n : ℕ) :
    ‖c • (a * w ^ n)‖ ≤ c * ‖a‖ * ‖w‖ ^ n := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))) hc

variable {M J : ℕ → 𝒜} {C L : ℝ}

omit [NormedAlgebra ℝ 𝒜] in
/-- The radius `x₀ = L b = 1/(16 C)` of the scalar majorant. -/
theorem x0_bounds (hD : NullMomentData M J C L) :
    0 < 1 / (16 * C) ∧ 1 / (16 * C) ≤ 1 / 16 ∧ 1 / (1 - 1 / (16 * C)) ≤ 16 / 15 := by
  have hC := hD.one_le_C
  refine ⟨by positivity, by gcongr; linarith, ?_⟩
  have h1 : 1 / (16 * C) ≤ 1 / 16 := by gcongr; linarith
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

omit [NormedAlgebra ℝ 𝒜] in
theorem Lw_le (hD : NullMomentData M J C L) {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L)) :
    L * ‖w‖ ≤ 1 / (16 * C) := by
  have hL := hD.L_pos
  have hC : 0 < C := by linarith [hD.one_le_C]
  calc L * ‖w‖ ≤ L * (1 / (16 * C * L)) := mul_le_mul_of_nonneg_left hw hL.le
    _ = 1 / (16 * C) := by field_simp

/-- The termwise majorant of the `k`-th derivative series of `M` (and of `J`). -/
theorem norm_egf_term_le [NormOneClass 𝒜] (hD : NullMomentData M J C L) {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L))
    (k n : ℕ) :
    ‖((n.factorial : ℝ)⁻¹) • (M (n + k) * w ^ n)‖ + ‖((n.factorial : ℝ)⁻¹) • (J (n + k) * w ^ n)‖ ≤
      C * L ^ k * k.factorial * (((n + k).choose k : ℝ) * (1 / (16 * C)) ^ n) := by
  obtain ⟨hx0, -, -⟩ := x0_bounds hD
  have hL := hD.L_pos
  have hC : 0 ≤ C := by linarith [hD.one_le_C]
  have h1 := norm_smul_mul_pow_le ((n.factorial : ℝ)⁻¹) (by positivity) (M (n + k)) w n
  have h2 := norm_smul_mul_pow_le ((n.factorial : ℝ)⁻¹) (by positivity) (J (n + k)) w n
  have hb := hD.bound (n + k)
  have hfac : ((n + k).factorial : ℝ) = ((n + k).choose k : ℝ) * n.factorial * k.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  have hwn : (L * ‖w‖) ^ n ≤ (1 / (16 * C)) ^ n :=
    pow_le_pow_left₀ (by positivity) (Lw_le hD hw) n
  calc ‖((n.factorial : ℝ)⁻¹) • (M (n + k) * w ^ n)‖ +
        ‖((n.factorial : ℝ)⁻¹) • (J (n + k) * w ^ n)‖
      ≤ (n.factorial : ℝ)⁻¹ * (‖M (n + k)‖ + ‖J (n + k)‖) * ‖w‖ ^ n := by linarith
    _ ≤ (n.factorial : ℝ)⁻¹ * (C * L ^ (n + k) * (n + k).factorial) * ‖w‖ ^ n := by gcongr
    _ = C * L ^ k * k.factorial * (((n + k).choose k : ℝ) * (L * ‖w‖) ^ n) := by
        rw [hfac, mul_pow, pow_add]
        have : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ C * L ^ k * k.factorial * (((n + k).choose k : ℝ) * (1 / (16 * C)) ^ n) := by gcongr

theorem summable_egf [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L) {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L))
    (k : ℕ) : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (M (n + k) * w ^ n)) ∧
      Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (J (n + k) * w ^ n)) := by
  obtain ⟨hx0, hx16, -⟩ := x0_bounds hD
  have hsum := ((summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) k
    (r := 1 / (16 * C)) (by rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith))).mul_left
      (C * L ^ k * k.factorial)
  refine ⟨Summable.of_norm_bounded hsum fun n => ?_, Summable.of_norm_bounded hsum fun n => ?_⟩
  · have := norm_egf_term_le hD hw k n
    have h0 := norm_nonneg (((n.factorial : ℝ)⁻¹) • (J (n + k) * w ^ n))
    linarith
  · have := norm_egf_term_le hD hw k n
    have h0 := norm_nonneg (((n.factorial : ℝ)⁻¹) • (M (n + k) * w ^ n))
    linarith

/-- **Majorant for the `k`-th derivative series**:
`‖M⁽ᵏ⁾(w)‖ + ‖J⁽ᵏ⁾(w)‖ ≤ C Lᵏ k! / (1 - x₀)^{k+1}` on `‖w‖ ≤ (16CL)⁻¹`, `x₀ = 1/(16C)`. -/
theorem norm_egf_add_le [NormOneClass 𝒜] (hD : NullMomentData M J C L) {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L))
    (k : ℕ) : ‖egf M k w‖ + ‖egf J k w‖ ≤
      C * L ^ k * k.factorial * (1 / (1 - 1 / (16 * C)) ^ (k + 1)) := by
  obtain ⟨hx0, hx16, -⟩ := x0_bounds hD
  have hsum := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k
    (r := 1 / (16 * C)) (by rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith)).mul_left
      (C * L ^ k * k.factorial)
  exact norm_tsum_add_norm_tsum_le hsum (norm_egf_term_le hD hw k)

/-- The tails `M(w) - 1`, `J(w)` of the centered series, bounded by `Σ_{n≥1} C xⁿ`. -/
theorem norm_M_sub_one_add_norm_J_le [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L) {w : 𝒜}
    (hw : ‖w‖ ≤ 1 / (16 * C * L)) : ‖egf M 0 w - 1‖ + ‖egf J 0 w‖ ≤ 1 / 15 := by
  obtain ⟨hx0, hx16, hx15⟩ := x0_bounds hD
  obtain ⟨sM, sJ⟩ := summable_egf hD hw 0
  have eM : egf M 0 w - 1 = ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • (M (n + 1 + 0) * w ^ (n + 1)) := by
    rw [egf, sM.tsum_eq_zero_add]
    simp [hD.M0]
  have eJ : egf J 0 w = ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • (J (n + 1 + 0) * w ^ (n + 1)) := by
    rw [egf, sJ.tsum_eq_zero_add]
    simp [hD.J0]
  rw [eM, eJ]
  set x₀ := 1 / (16 * C)
  have hC := hD.one_le_C
  have hgeom : HasSum (fun n : ℕ => C * x₀ ^ (n + 1)) (C * (x₀ * (1 - x₀)⁻¹)) := by
    have h := (hasSum_geometric_of_lt_one hx0.le (by linarith)).mul_left (C * x₀)
    convert h using 1
    · funext n; ring
    · ring
  refine (norm_tsum_add_norm_tsum_le hgeom fun n => ?_).trans ?_
  · have h := norm_egf_term_le hD hw 0 (n + 1)
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
      Nat.factorial_zero] at h
    exact h.trans_eq (by ring)
  · have h1 : C * x₀ = 1 / 16 := by simp only [x₀]; field_simp
    have h2 : (1 - x₀)⁻¹ ≤ 16 / 15 := by rw [← one_div]; exact hx15
    calc C * (x₀ * (1 - x₀)⁻¹) = 1 / 16 * (1 - x₀)⁻¹ := by rw [← mul_assoc, h1]
      _ ≤ 1 / 16 * (16 / 15) := by gcongr
      _ = 1 / 15 := by norm_num

variable (M J) in
/-- `F(w) = M(w)² + J(w)²` (mass units). -/
noncomputable def nullF (w : 𝒜) : 𝒜 := egf M 0 w ^ 2 + egf J 0 w ^ 2

variable (M J) in
/-- The derivative series `F' = 2(M M' + J J')`. -/
noncomputable def nullF1 (w : 𝒜) : 𝒜 := 2 * (egf M 0 w * egf M 1 w + egf J 0 w * egf J 1 w)

variable (M J) in
/-- The second derivative series `F'' = 2(M'² + M M'' + J'² + J J'')`. -/
noncomputable def nullF2 (w : 𝒜) : 𝒜 :=
  2 * (egf M 1 w ^ 2 + egf M 0 w * egf M 2 w + egf J 1 w ^ 2 + egf J 0 w * egf J 2 w)

omit [NormedAlgebra ℝ 𝒜] in
theorem norm_two_mul_le [NormOneClass 𝒜] (a : 𝒜) : ‖(2 : 𝒜) * a‖ ≤ 2 * ‖a‖ := by
  refine (norm_mul_le _ _).trans ?_
  have : ‖(2 : 𝒜)‖ ≤ 2 := by
    rw [show (2 : 𝒜) = 1 + 1 by norm_num]
    exact (norm_add_le _ _).trans (by rw [norm_one]; norm_num)
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

theorem norm_egf_zero_M_le [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L)
    {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L)) : ‖egf M 0 w‖ ≤ 16 / 15 ∧ ‖egf J 0 w‖ ≤ 1 / 15 := by
  have h0 := norm_M_sub_one_add_norm_J_le hD hw
  have := norm_add_le (egf M 0 w - 1) 1
  rw [sub_add_cancel, norm_one] at this
  constructor <;> linarith [norm_nonneg (egf M 0 w - 1), norm_nonneg (egf J 0 w)]

theorem norm_egf_one_add_le [NormOneClass 𝒜] (hD : NullMomentData M J C L) {w : 𝒜}
    (hw : ‖w‖ ≤ 1 / (16 * C * L)) : ‖egf M 1 w‖ + ‖egf J 1 w‖ ≤ 256 / 225 * (C * L) := by
  obtain ⟨hx0, hx16, hx15⟩ := x0_bounds hD
  have hC := hD.one_le_C
  have hL := hD.L_pos
  refine (norm_egf_add_le hD hw 1).trans ?_
  rw [← one_div_pow]
  have hq0 : 0 ≤ 1 / (1 - 1 / (16 * C)) := by
    have : 1 / (16 * C) < 1 := by linarith
    positivity
  have hp : (1 / (1 - 1 / (16 * C))) ^ (1 + 1) ≤ (16 / 15) ^ (1 + 1) :=
    pow_le_pow_left₀ hq0 hx15 _
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hp ⊢
  have hCL : 0 ≤ C * L := by positivity
  nlinarith

theorem norm_egf_two_add_le [NormOneClass 𝒜] (hD : NullMomentData M J C L) {w : 𝒜}
    (hw : ‖w‖ ≤ 1 / (16 * C * L)) : ‖egf M 2 w‖ + ‖egf J 2 w‖ ≤ 8192 / 3375 * (C * L ^ 2) := by
  obtain ⟨hx0, hx16, hx15⟩ := x0_bounds hD
  have hC := hD.one_le_C
  have hL := hD.L_pos
  refine (norm_egf_add_le hD hw 2).trans ?_
  rw [← one_div_pow]
  have hq0 : 0 ≤ 1 / (1 - 1 / (16 * C)) := by
    have : 1 / (16 * C) < 1 := by linarith
    positivity
  have hp : (1 / (1 - 1 / (16 * C))) ^ (2 + 1) ≤ (16 / 15) ^ (2 + 1) :=
    pow_le_pow_left₀ hq0 hx15 _
  simp only [Nat.factorial_two, Nat.cast_ofNat] at hp ⊢
  have hCL : 0 ≤ C * L ^ 2 := by positivity
  nlinarith

/-- `‖F - 1‖ ≤ 31/225`. -/
theorem norm_nullF_sub_one_le [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L)
    {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L)) : ‖nullF M J w - 1‖ ≤ 31 / 225 := by
  have h0 := norm_M_sub_one_add_norm_J_le hD hw
  have eF : nullF M J w - 1 = (egf M 0 w - 1) ^ 2 + 2 * (egf M 0 w - 1) + egf J 0 w ^ 2 := by
    simp only [nullF]; ring
  rw [eF]
  refine (norm_add₃_le).trans ?_
  have e1 : ‖(egf M 0 w - 1) ^ 2‖ ≤ ‖egf M 0 w - 1‖ ^ 2 := norm_pow_le _ _
  have e2 := norm_two_mul_le (egf M 0 w - 1)
  have e3 : ‖egf J 0 w ^ 2‖ ≤ ‖egf J 0 w‖ ^ 2 := norm_pow_le _ _
  have ha := norm_nonneg (egf M 0 w - 1)
  have hj := norm_nonneg (egf J 0 w)
  nlinarith

/-- `‖F² - 1‖ < 1/3`. -/
theorem norm_nullF_sq_sub_one_lt [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L)
    {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L)) : ‖nullF M J w ^ 2 - 1‖ < 1 / 3 := by
  have hF1 := norm_nullF_sub_one_le hD hw
  have e : nullF M J w ^ 2 - 1 = (nullF M J w - 1) * ((nullF M J w - 1) + 2) := by ring
  rw [e]
  refine (norm_mul_le _ _).trans_lt ?_
  have e2 : ‖(nullF M J w - 1) + 2‖ ≤ 31 / 225 + 2 := by
    refine (norm_add_le _ _).trans (add_le_add hF1 ?_)
    rw [show (2 : 𝒜) = 1 + 1 by norm_num]
    exact (norm_add_le _ _).trans (by rw [norm_one]; norm_num)
  have hn := norm_nonneg (nullF M J w - 1)
  have hm := norm_nonneg ((nullF M J w - 1) + 2)
  calc ‖nullF M J w - 1‖ * ‖(nullF M J w - 1) + 2‖ ≤ 31 / 225 * (31 / 225 + 2) :=
        mul_le_mul hF1 e2 hm (by norm_num)
    _ < 1 / 3 := by norm_num

/-- `‖F'‖ ≤ 3 C L`. -/
theorem norm_nullF1_le [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L)
    {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L)) : ‖nullF1 M J w‖ ≤ 3 * C * L := by
  obtain ⟨hM, hJ⟩ := norm_egf_zero_M_le hD hw
  have hd1 := norm_egf_one_add_le hD hw
  have hC := hD.one_le_C
  have hL := hD.L_pos
  refine (norm_two_mul_le _).trans ?_
  have e1 := norm_mul_le (egf M 0 w) (egf M 1 w)
  have e2 := norm_mul_le (egf J 0 w) (egf J 1 w)
  have e3 := norm_add_le (egf M 0 w * egf M 1 w) (egf J 0 w * egf J 1 w)
  have f1 : ‖egf M 0 w‖ * ‖egf M 1 w‖ ≤ 16 / 15 * ‖egf M 1 w‖ :=
    mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  have f2 : ‖egf J 0 w‖ * ‖egf J 1 w‖ ≤ 16 / 15 * ‖egf J 1 w‖ :=
    mul_le_mul_of_nonneg_right (hJ.trans (by norm_num)) (norm_nonneg _)
  have hCL : 0 ≤ C * L := by positivity
  linarith

/-- `‖F''‖ ≤ 8 C² L²`. -/
theorem norm_nullF2_le [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L)
    {w : 𝒜} (hw : ‖w‖ ≤ 1 / (16 * C * L)) : ‖nullF2 M J w‖ ≤ 8 * C ^ 2 * L ^ 2 := by
  obtain ⟨hM, hJ⟩ := norm_egf_zero_M_le hD hw
  have hd1 := norm_egf_one_add_le hD hw
  have hd2 := norm_egf_two_add_le hD hw
  have hC := hD.one_le_C
  have hL := hD.L_pos
  refine (norm_two_mul_le _).trans ?_
  set p := ‖egf M 1 w‖
  set q := ‖egf J 1 w‖
  set r := ‖egf M 2 w‖
  set t := ‖egf J 2 w‖
  have hp := norm_nonneg (egf M 1 w)
  have hq := norm_nonneg (egf J 1 w)
  have hr := norm_nonneg (egf M 2 w)
  have ht := norm_nonneg (egf J 2 w)
  have s1 : ‖egf M 1 w ^ 2 + egf M 0 w * egf M 2 w + egf J 1 w ^ 2 + egf J 0 w * egf J 2 w‖ ≤
      p ^ 2 + q ^ 2 + 16 / 15 * (r + t) := by
    have e5 : ‖egf M 1 w ^ 2 + egf M 0 w * egf M 2 w + egf J 1 w ^ 2 + egf J 0 w * egf J 2 w‖ ≤
        ‖egf M 1 w ^ 2‖ + ‖egf M 0 w * egf M 2 w‖ + ‖egf J 1 w ^ 2‖ + ‖egf J 0 w * egf J 2 w‖ :=
      norm_add₄_le
    have e1 : ‖egf M 1 w ^ 2‖ ≤ p ^ 2 := norm_pow_le _ _
    have e3 : ‖egf J 1 w ^ 2‖ ≤ q ^ 2 := norm_pow_le _ _
    have e2 : ‖egf M 0 w * egf M 2 w‖ ≤ 16 / 15 * r :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hM hr)
    have e4 : ‖egf J 0 w * egf J 2 w‖ ≤ 16 / 15 * t :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hJ.trans (by norm_num)) ht)
    linarith
  have s2 : p ^ 2 + q ^ 2 ≤ 65536 / 50625 * (C ^ 2 * L ^ 2) := by
    have hpq : (p + q) ^ 2 ≤ (256 / 225 * (C * L)) ^ 2 := pow_le_pow_left₀ (by positivity) hd1 2
    have e : (256 / 225 * (C * L)) ^ 2 = 65536 / 50625 * (C ^ 2 * L ^ 2) := by ring
    nlinarith [mul_nonneg hp hq]
  have s3 : r + t ≤ 8192 / 3375 * (C ^ 2 * L ^ 2) := by
    have : C * L ^ 2 ≤ C ^ 2 * L ^ 2 := by nlinarith [sq_nonneg L]
    linarith
  have hCL : 0 ≤ C ^ 2 * L ^ 2 := by positivity
  linarith

/-- `F` is a unit with `‖F⁻¹‖ ≤ 225/194`. -/
theorem nullF_inverse [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L) {w : 𝒜}
    (hw : ‖w‖ ≤ 1 / (16 * C * L)) :
    IsUnit (nullF M J w) ∧ ‖Ring.inverse (nullF M J w)‖ ≤ 225 / 194 := by
  have hF1 := norm_nullF_sub_one_le hD hw
  have hlt : ‖-(nullF M J w - 1)‖ < 1 := by rw [norm_neg]; linarith
  have hunit : IsUnit (nullF M J w) := by
    have := isUnit_one_sub_of_norm_lt_one hlt
    rwa [sub_neg_eq_add, add_sub_cancel] at this
  have hinv : Ring.inverse (nullF M J w) = ∑' i : ℕ, (-(nullF M J w - 1)) ^ i := by
    rw [geom_series_eq_inverse _ hlt, sub_neg_eq_add, add_sub_cancel]
  refine ⟨hunit, ?_⟩
  rw [hinv]
  refine (tsum_geometric_le_of_norm_lt_one _ hlt).trans ?_
  rw [norm_one, sub_self, zero_add, norm_neg]
  have : 194 / 225 ≤ 1 - ‖nullF M J w - 1‖ := by linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- **The majorant bounds of Proposition 18** on `‖w‖ ≤ b = (16 C L)⁻¹`:
`‖M - 1‖ + ‖J‖ ≤ 1/15`, `‖F - 1‖ ≤ 31/225`, `‖F² - 1‖ < 1/3`, `‖F'‖ ≤ 3 C L`,
`‖F''‖ ≤ 8 C² L²`, and `F` is a unit with `‖F⁻¹‖ ≤ 225/194`. -/
theorem null_majorants [NormOneClass 𝒜] [CompleteSpace 𝒜] (hD : NullMomentData M J C L) {w : 𝒜}
    (hw : ‖w‖ ≤ 1 / (16 * C * L)) :
    ‖egf M 0 w - 1‖ + ‖egf J 0 w‖ ≤ 1 / 15 ∧
    ‖nullF M J w - 1‖ ≤ 31 / 225 ∧ ‖nullF M J w ^ 2 - 1‖ < 1 / 3 ∧
      ‖nullF1 M J w‖ ≤ 3 * C * L ∧ ‖nullF2 M J w‖ ≤ 8 * C ^ 2 * L ^ 2 ∧
      IsUnit (nullF M J w) ∧ ‖Ring.inverse (nullF M J w)‖ ≤ 225 / 194 :=
  ⟨norm_M_sub_one_add_norm_J_le hD hw, norm_nullF_sub_one_le hD hw,
    norm_nullF_sq_sub_one_lt hD hw, norm_nullF1_le hD hw, norm_nullF2_le hD hw,
    (nullF_inverse hD hw).1, (nullF_inverse hD hw).2⟩

end Majorants

/-! ### The compositional inverse `w(s)` of `s(w) = ∫₀ʷ F²` -/

section CompositionalInverse

variable {𝒜 : Type*} [NormedCommRing 𝒜] [NormedAlgebra ℝ 𝒜] [NormOneClass 𝒜] [CompleteSpace 𝒜]

omit [NormOneClass 𝒜] [CompleteSpace 𝒜] in
/-- If `S` has derivative `G(w)·` with `‖G(w) - 1‖ ≤ 1/3` on the ball `‖w‖ ≤ b`, then `w ↦ w - S w`
has Lipschitz constant `1/3` there. -/
theorem lipschitz_id_sub_of_hasFDerivAt {S G : 𝒜 → 𝒜} {b : ℝ}
    (hS : ∀ w, ‖w‖ ≤ b → HasFDerivAt S (G w • (1 : 𝒜 →L[ℝ] 𝒜)) w)
    (hG : ∀ w, ‖w‖ ≤ b → ‖G w - 1‖ ≤ 1 / 3) {w w' : 𝒜} (hw : ‖w‖ ≤ b) (hw' : ‖w'‖ ≤ b) :
    ‖(w - S w) - (w' - S w')‖ ≤ 1 / 3 * ‖w - w'‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : 𝒜) b) := convex_closedBall 0 b
  have mem : ∀ v : 𝒜, ‖v‖ ≤ b → v ∈ Metric.closedBall (0 : 𝒜) b := fun v hv => by
    rwa [Metric.mem_closedBall, dist_zero_right]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun v : 𝒜 => v - S v) (f' := fun v => (1 : 𝒜 →L[ℝ] 𝒜) - G v • (1 : 𝒜 →L[ℝ] 𝒜))
    (fun v hv => ?_) (fun v hv => ?_) hs (mem w' hw') (mem w hw)
  · rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact ((hasFDerivAt_id v).sub (hS v hv)).hasFDerivWithinAt
  · rw [Metric.mem_closedBall, dist_zero_right] at hv
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    have e : ((1 : 𝒜 →L[ℝ] 𝒜) - G v • (1 : 𝒜 →L[ℝ] 𝒜)) y = -((G v - 1) * y) := by
      simp [sub_mul]
    rw [e, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hG v hv) (norm_nonneg y))

/-- **Compositional inverse by contraction.** If `S(0) = 0` and `w ↦ w - S w` has Lipschitz
constant `1/3` on `‖w‖ ≤ b`, then for every scalar `|σ| ≤ b/2` the map `w ↦ σ·1 + w - S w` is
`ContractingWith (1/3)` on the ball, and `S w = σ·1` has exactly one solution there. -/
theorem compositional_inverse {S : 𝒜 → 𝒜} {b : ℝ} (hb : 0 < b) (hS0 : S 0 = 0)
    (hlip : ∀ w w' : 𝒜, ‖w‖ ≤ b → ‖w'‖ ≤ b → ‖(w - S w) - (w' - S w')‖ ≤ 1 / 3 * ‖w - w'‖)
    {σ : ℝ} (hσ : |σ| ≤ b / 2) :
    ∃ hmaps : Set.MapsTo (fun w => σ • (1 : 𝒜) + (w - S w)) (Metric.closedBall 0 b)
        (Metric.closedBall 0 b),
      ContractingWith (1 / 3) (hmaps.restrict _ _ _) ∧
        ∃! w : 𝒜, ‖w‖ ≤ b ∧ S w = σ • (1 : 𝒜) := by
  have hmaps : Set.MapsTo (fun w => σ • (1 : 𝒜) + (w - S w)) (Metric.closedBall 0 b)
      (Metric.closedBall 0 b) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    have h := hlip w 0 hw (by simp; exact hb.le)
    rw [hS0, sub_zero, sub_zero, sub_zero] at h
    calc ‖σ • (1 : 𝒜) + (w - S w)‖ ≤ ‖σ • (1 : 𝒜)‖ + ‖w - S w‖ := norm_add_le _ _
      _ ≤ b / 2 + 1 / 3 * b := by
          rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
          exact add_le_add hσ (h.trans (mul_le_mul_of_nonneg_left hw (by norm_num)))
      _ ≤ b := by linarith
  have hc : ContractingWith (1 / 3) (hmaps.restrict _ _ _) := by
    refine ⟨by rw [one_div]; exact (inv_lt_one₀ (by norm_num)).mpr (by norm_num),
      LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hw := w.2
    have hw' := w'.2
    rw [Metric.mem_closedBall, dist_zero_right] at hw hw'
    simp only [Set.MapsTo.val_restrict_apply, add_sub_add_left_eq_sub]
    simpa using hlip w w' hw hw'
  refine ⟨hmaps, hc, ?_⟩
  have : CompleteSpace (Metric.closedBall (0 : 𝒜) b) :=
    Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty (Metric.closedBall (0 : 𝒜) b) := ⟨⟨0, Metric.mem_closedBall_self hb.le⟩⟩
  set w := ContractingWith.fixedPoint _ hc
  have hfix : σ • (1 : 𝒜) + (w.1 - S w.1) = w.1 :=
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hc)
  have hw := w.2
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  refine ⟨w.1, ⟨hw, by linear_combination -hfix⟩, fun v hv => ?_⟩
  have h := hlip v w.1 hv.1 hw
  have hSw : S w.1 = σ • (1 : 𝒜) := by linear_combination -hfix
  have e : (v - S v) - (w.1 - S w.1) = v - w.1 := by rw [hv.2, hSw]; abel
  rw [e] at h
  have : ‖v - w.1‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (v - w.1)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- **The inverse `w(s)` for the null map**: for centered factorial-class data and any
antiderivative `S` of `F²` on `‖w‖ ≤ b = (16CL)⁻¹` with `S(0) = 0` (the integral `∫₀ʷ F²`),
every `|σ| ≤ b/2` has a unique preimage `w(σ)` in the ball. -/
theorem null_compositional_inverse {M J : ℕ → 𝒜} {C L : ℝ} (hD : NullMomentData M J C L)
    {S : 𝒜 → 𝒜} (hS0 : S 0 = 0)
    (hS : ∀ w, ‖w‖ ≤ 1 / (16 * C * L) → HasFDerivAt S (nullF M J w ^ 2 • (1 : 𝒜 →L[ℝ] 𝒜)) w)
    {σ : ℝ} (hσ : |σ| ≤ 1 / (16 * C * L) / 2) :
    ∃! w : 𝒜, ‖w‖ ≤ 1 / (16 * C * L) ∧ S w = σ • (1 : 𝒜) := by
  have hb : 0 < 1 / (16 * C * L) := by
    have := hD.L_pos; have := hD.one_le_C; positivity
  obtain ⟨-, -, h⟩ := compositional_inverse hb hS0 (fun w w' hw hw' =>
    lipschitz_id_sub_of_hasFDerivAt hS (fun v hv => (norm_nullF_sq_sub_one_lt hD hv).le) hw hw')
    hσ
  exact h

/-- Non-vacuity: a genuinely nonlinear `S(w) = w + w²/10` on the unit ball of `ℝ`. -/
theorem exists_compositional_witness :
    ∃ S : ℝ → ℝ, S 0 = 0 ∧ (∀ w w' : ℝ, ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 →
      ‖(w - S w) - (w' - S w')‖ ≤ 1 / 3 * ‖w - w'‖) ∧ S 1 ≠ 1 := by
  refine ⟨fun w => w + w ^ 2 / 10, by norm_num, fun w w' hw hw' => ?_, by norm_num⟩
  simp only [Real.norm_eq_abs] at *
  have e : (w - (w + w ^ 2 / 10)) - (w' - (w' + w' ^ 2 / 10)) = -((w + w') / 10) * (w - w') := by
    ring
  rw [e, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  have := abs_add_le w w'
  linarith

end CompositionalInverse

/-! ### Low-order null data (`(896)–(898)`) in any differential algebra

With `d/ds = F⁻² d/dw`, `φ = J F^{-1/2}` and `ℛ = (2F'² - F F'')F⁻⁶`, evaluation at the origin
under the centering `M(0) = 1`, `J(0) = 0`, `M'(0) = 0` (positive branch `F^{-1/2}(0) = 1`) gives
`ψ₁ = J₁`, `ψ₂ = J₂`, `Ψ₂ = -2(M₂ + J₁²)`, `Ψ₃ = -2(M₃ + 3 J₁ J₂)`. -/

section LowOrder

variable {R T : Type*} [CommRing R] [Algebra ℚ R] [CommRing T]

/-- **Explicit low-order null data.** -/
theorem null_low_order (D : Derivation ℚ R R) (ev : R →+* T) {M J F Fi Rt : R}
    (hF : F = M ^ 2 + J ^ 2) (hFi : F * Fi = 1) (hRt : Rt ^ 2 * F = 1)
    (hM0 : ev M = 1) (hJ0 : ev J = 0) (hM1 : ev (D M) = 0) (hRt0 : ev Rt = 1) :
    ev (Fi ^ 2 * D (J * Rt)) = ev (D J) ∧
    ev (Fi ^ 2 * D (Fi ^ 2 * D (J * Rt))) = ev (D (D J)) ∧
    ev ((2 * D F ^ 2 - F * D (D F)) * Fi ^ 6) = -2 * (ev (D (D M)) + ev (D J) ^ 2) ∧
    ev (Fi ^ 2 * D ((2 * D F ^ 2 - F * D (D F)) * Fi ^ 6)) =
      -2 * (ev (D (D (D M))) + 3 * ev (D J) * ev (D (D J))) := by
  have two : D (2 : R) = 0 := by
    rw [show (2 : R) = ((2 : ℕ) : R) by norm_num, Derivation.map_natCast]
  -- derivatives of the inverse and of the square root
  have hDFi : D Fi = -(Fi ^ 2 * D F) := by
    have h := congrArg D hFi
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination Fi * h - (D Fi) * hFi
  have hc2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hDRt : D Rt = -(algebraMap ℚ R (1 / 2) * Rt * Fi * D F) := by
    have h := congrArg D hRt
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero] at h
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl,
      pow_one] at h
    linear_combination (algebraMap ℚ R (1 / 2) * Rt) * h - D Rt * hc2 -
      (2 * algebraMap ℚ R (1 / 2) * D Rt) * hRt -
      (algebraMap ℚ R (1 / 2) * Rt * D F * Fi) * hRt +
      (algebraMap ℚ R (1 / 2) * Rt * D F * Rt ^ 2) * hFi
  have hF0 : ev F = 1 := by rw [hF, map_add, map_pow, map_pow, hM0, hJ0]; ring
  have hFi0 : ev Fi = 1 := by
    have := congrArg ev hFi
    rwa [map_mul, map_one, hF0, one_mul] at this
  subst hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hDRt,
      map_add, map_mul, map_neg, map_pow, map_natCast, hM0, hJ0, hM1, hRt0, hFi0]
    ring
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hDRt,
      hDFi, map_add, map_mul, map_neg, map_pow, map_natCast, Derivation.map_algebraMap,
      hM0, hJ0, hM1, hRt0, hFi0]
    ring
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
      map_add, map_mul, map_pow, map_natCast, map_sub, map_ofNat, hM0, hJ0, hM1, hFi0]
    ring
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hDFi,
      map_add, map_mul, map_neg, map_pow, map_natCast, map_sub, two, map_ofNat, hM0, hJ0, hM1,
      hFi0, Derivation.map_natCast, map_zero]
    ring

end LowOrder

/-! ### Non-vacuity of the analytic hypotheses -/

section NullWitnesses

/-- Centered moment data with a nonzero current dipole, in the Banach algebra `ℝ`. -/
theorem exists_nullMomentData :
    ∃ M J : ℕ → ℝ, NullMomentData M J 1 1 ∧ J 1 ≠ 0 := by
  refine ⟨fun n => if n = 0 then 1 else 0, fun n => if n = 1 then 1 else 0,
    ⟨le_rfl, one_pos, fun n => ?_, by simp, by simp, by simp⟩, by simp⟩
  rcases n with _ | _ | n <;> simp

/-- **Non-vacuity of `null_compositional_inverse`**: for `M = (1, 0, …)`, `J = (0, 1, 0, …)` one
has `F(w) = 1 + w²`, and `s(w) = w + 2w³/3 + w⁵/5` is a genuine antiderivative of `F²`. -/
theorem null_compositional_witness :
    ∃ (M J : ℕ → ℝ) (S : ℝ → ℝ), NullMomentData M J 1 1 ∧ J 1 ≠ 0 ∧ S 0 = 0 ∧
      (∀ w, HasFDerivAt S (nullF M J w ^ 2 • (1 : ℝ →L[ℝ] ℝ)) w) ∧ S 1 ≠ 0 := by
  obtain ⟨hD, hJ1⟩ : NullMomentData (fun n => if n = 0 then (1 : ℝ) else 0)
      (fun n => if n = 1 then (1 : ℝ) else 0) 1 1 ∧ (if 1 = 1 then (1 : ℝ) else 0) ≠ 0 := by
    refine ⟨⟨le_rfl, one_pos, fun n => ?_, by simp, by simp, by simp⟩, by simp⟩
    rcases n with _ | _ | n <;> simp
  refine ⟨_, _, fun w => w + 2 / 3 * w ^ 3 + w ^ 5 / 5, hD, hJ1, by simp, fun w => ?_, by norm_num⟩
  have hM : egf (fun n => if n = 0 then (1 : ℝ) else 0) 0 w = 1 := by
    unfold egf
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp
  have hJ : egf (fun n => if n = 1 then (1 : ℝ) else 0) 0 w = w := by
    unfold egf
    rw [tsum_eq_single 1 (fun n hn => by simp [hn])]
    simp
  have hF : nullF (fun n => if n = 0 then (1 : ℝ) else 0)
      (fun n => if n = 1 then (1 : ℝ) else 0) w = 1 + w ^ 2 := by
    simp [nullF, hM, hJ]
  refine (((hasDerivAt_id w).add ((hasDerivAt_pow 3 w).const_mul (2 / 3))).add
    ((hasDerivAt_pow 5 w).div_const 5)).hasFDerivAt.congr_fderiv ?_
  ext
  simp [hF]
  ring

/-- The inverse `u = (1 + X²)⁻¹` in `ℚ⟦X⟧`. -/
noncomputable def pythU : PowerSeries ℚ := (1 + PowerSeries.X ^ 2)⁻¹

theorem one_add_X_sq_mul_pythU : (1 + PowerSeries.X ^ 2) * pythU = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem constantCoeff_pythU : PowerSeries.constantCoeff pythU = 1 := by
  have := congrArg PowerSeries.constantCoeff one_add_X_sq_mul_pythU
  simpa using this

theorem derivative_pythU :
    PowerSeries.derivative (R := ℚ) pythU = -(2 * PowerSeries.X * pythU ^ 2) := by
  have h := congrArg (PowerSeries.derivative (R := ℚ)) one_add_X_sq_mul_pythU
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul, map_add,
    Derivation.map_one_eq_zero, Derivation.leibniz_pow, PowerSeries.derivative_X] at h
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, zero_add, mul_one] at h
  linear_combination pythU * h - PowerSeries.derivative (R := ℚ) pythU * one_add_X_sq_mul_pythU

/-- **Non-vacuity of `null_low_order`**: the Pythagorean data `M = (1 - X²)/(1 + X²)`,
`J = 2X/(1 + X²)` (`F = 1`) satisfy every hypothesis with nonzero `J₁ = 2`. -/
theorem null_low_order_witness :
    let M := (1 - PowerSeries.X ^ 2) * pythU
    let J := 2 * PowerSeries.X * pythU
    (1 : PowerSeries ℚ) = M ^ 2 + J ^ 2 ∧
      PowerSeries.constantCoeff M = 1 ∧ PowerSeries.constantCoeff J = 0 ∧
      PowerSeries.constantCoeff (PowerSeries.derivative (R := ℚ) M) = 0 ∧
      PowerSeries.constantCoeff (PowerSeries.derivative (R := ℚ) J) = 2 := by
  intro M J
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := one_add_X_sq_mul_pythU
    simp only [M, J]
    linear_combination (-(1 + PowerSeries.X ^ 2) * pythU - 1) * h
  · simp [M, constantCoeff_pythU]
  · simp [J]
  · simp only [M, Derivation.leibniz, derivative_pythU, smul_eq_mul, map_sub,
      Derivation.map_one_eq_zero, Derivation.leibniz_pow, PowerSeries.derivative_X]
    simp [constantCoeff_pythU]
  · simp only [J, Derivation.leibniz, derivative_pythU, smul_eq_mul, PowerSeries.derivative_X]
    have h2 : PowerSeries.derivative (R := ℚ) (2 : PowerSeries ℚ) = 0 := by
      rw [show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) by norm_num,
        Derivation.map_natCast]
    simp [h2, constantCoeff_pythU, map_ofNat]

end NullWitnesses

/-! ### Kerr at every rank: `Mₙ + i Jₙ = (2n - 1)!! (i a)ⁿ STF(dz^{⊗n})` -/

section Kerr

/-- `STF(dz^{⊗n})`, the axial symmetric trace-free tensor of rank `n`. -/
noncomputable def axialSTF (n : ℕ) : Tensor n := stfProj n (basisT fun _ : Fin n => (2 : Fin 3))

theorem axialSTF_mem (n : ℕ) : axialSTF n ∈ stf n := stfProj_mem _

theorem norm_basisT_eq {n : ℕ} (u : Fin n → Fin 3) : ‖basisT u‖ = 1 := by
  have h : ‖basisT u‖ ^ 2 = 1 := by
    rw [tensor_norm_sq]
    simp only [basisT_apply]
    rw [Finset.sum_eq_single u (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have := norm_nonneg (basisT u)
  nlinarith

theorem norm_axialSTF_le (n : ℕ) : ‖axialSTF n‖ ≤ 1 :=
  (norm_stfProj_le _).trans (norm_basisT_eq _).le

theorem axialSTF_zero : axialSTF 0 = unitTensor0 := by
  have hb : (basisT fun _ : Fin 0 => (2 : Fin 3)) = unitTensor0 := by
    ext i
    rw [basisT_apply, show i = fun _ => 2 from funext fun k => Fin.elim0 k]
    simp [unitTensor0]
  rw [axialSTF, hb]
  exact stfProj_of_mem (monopoleSeq_mem_stf 0)

theorem axialSTF_one_ne_zero : axialSTF 1 ≠ 0 := by
  rw [axialSTF, stfProj_of_mem (mem_stf_one _)]
  intro h
  have := norm_basisT_eq (fun _ : Fin 1 => (2 : Fin 3))
  rw [h, norm_zero] at this
  norm_num at this

/-- `Re iⁿ`. -/
def kerrRe (n : ℕ) : ℝ := if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

/-- `Im iⁿ`. -/
def kerrIm (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem abs_kerrRe_le (n : ℕ) : |kerrRe n| ≤ 1 := by unfold kerrRe; split_ifs <;> simp

theorem abs_kerrIm_le (n : ℕ) : |kerrIm n| ≤ 1 := by unfold kerrIm; split_ifs <;> simp

theorem abs_kerrRe_add_abs_kerrIm_le (n : ℕ) : |kerrRe n| + |kerrIm n| ≤ 1 := by
  unfold kerrRe kerrIm
  split_ifs <;> first | omega | norm_num

/-- The axial mass coefficients `mₙ = Re((2n - 1)!! (i a)ⁿ)` (mass units `m = 1`). -/
noncomputable def kerrMs (a : ℝ) (n : ℕ) : ℝ :=
  ((2 * n - 1).doubleFactorial : ℝ) * a ^ n * kerrRe n

/-- The axial current coefficients `jₙ = Im((2n - 1)!! (i a)ⁿ)`. -/
noncomputable def kerrJs (a : ℝ) (n : ℕ) : ℝ :=
  ((2 * n - 1).doubleFactorial : ℝ) * a ^ n * kerrIm n

/-- The Kerr mass moments `Mₙ = mₙ STF(dz^{⊗n})`. -/
noncomputable def kerrM (a : ℝ) (n : ℕ) : Tensor n := kerrMs a n • axialSTF n

/-- The Kerr current moments `Jₙ = jₙ STF(dz^{⊗n})`. -/
noncomputable def kerrJ (a : ℝ) (n : ℕ) : Tensor n := kerrJs a n • axialSTF n

theorem doubleFactorial_odd_succ (n : ℕ) :
    (2 * (n + 1) - 1).doubleFactorial = (2 * n + 1) * (2 * n - 1).doubleFactorial := by
  rcases n with _ | n
  · rfl
  · rw [show 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two]
    congr 1

theorem doubleFactorial_odd_le (n : ℕ) : (2 * n - 1).doubleFactorial ≤ 2 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [doubleFactorial_odd_succ, pow_succ, Nat.factorial_succ]
    nlinarith [Nat.zero_le (2 ^ n * n.factorial)]

theorem kerr_mem_stf (a : ℝ) (n : ℕ) : kerrM a n ∈ stf n ∧ kerrJ a n ∈ stf n :=
  ⟨(stf n).smul_mem _ (axialSTF_mem n), (stf n).smul_mem _ (axialSTF_mem n)⟩

theorem norm_kerr_coeff_le (a : ℝ) (n : ℕ) {c : ℝ} (hc : |c| ≤ 1) :
    ‖(((2 * n - 1).doubleFactorial : ℝ) * a ^ n * c) • axialSTF n‖ ≤
      1 * (2 * |a|) ^ n * n.factorial := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have h1 : ((2 * n - 1).doubleFactorial : ℝ) ≤ 2 ^ n * n.factorial := by
    exact_mod_cast doubleFactorial_odd_le n
  have h2 := norm_axialSTF_le n
  calc ((2 * n - 1).doubleFactorial : ℝ) * |a| ^ n * |c| * ‖axialSTF n‖
      ≤ (2 ^ n * n.factorial) * |a| ^ n * 1 * 1 := by gcongr
    _ = 1 * (2 * |a|) ^ n * n.factorial := by rw [mul_pow]; ring

/-- **The Kerr moments are of factorial class** (`C = 1`, `L = 2|a|`). -/
theorem factorialClass_kerr (a : ℝ) : FactorialClass (kerrM a) ∧ FactorialClass (kerrJ a) :=
  ⟨⟨1, 2 * |a|, fun n => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact norm_kerr_coeff_le a n (abs_kerrRe_le n)⟩,
    ⟨1, 2 * |a|, fun n => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact norm_kerr_coeff_le a n (abs_kerrIm_le n)⟩⟩

/-- **Centering** `M₀ = 1`, `J₀ = 0`, `M₁ = 0`, and the nonzero spin dipole `J₁ = a STF(dz)`. -/
theorem kerr_centered (a : ℝ) (ha : a ≠ 0) :
    kerrM a 0 = unitTensor0 ∧ kerrJ a 0 = 0 ∧ kerrM a 1 = 0 ∧ kerrJ a 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [kerrM, kerrMs, kerrRe, axialSTF_zero]
  · simp [kerrJ, kerrJs, kerrIm]
  · simp [kerrM, kerrMs, kerrRe]
  · simp [kerrJ, kerrJs, kerrIm, ha, axialSTF_one_ne_zero]

/-- **The Kerr axial coefficients are centered null moment data** in the Banach algebra `ℝ`
(`C = 1`, `L = 2|a|`), so `null_majorants` and `null_compositional_inverse` apply to them. -/
theorem kerr_nullMomentData (a : ℝ) (ha : a ≠ 0) :
    NullMomentData (kerrMs a) (kerrJs a) 1 (2 * |a|) ∧ kerrJs a 1 ≠ 0 := by
  have hpos : 0 < |a| := abs_pos.mpr ha
  refine ⟨⟨le_rfl, by linarith, fun n => ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [kerrMs, kerrJs, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : ((2 * n - 1).doubleFactorial : ℝ) ≤ 2 ^ n * n.factorial := by
      exact_mod_cast doubleFactorial_odd_le n
    have h2 := abs_kerrRe_add_abs_kerrIm_le n
    calc ((2 * n - 1).doubleFactorial : ℝ) * |a| ^ n * |kerrRe n| +
          ((2 * n - 1).doubleFactorial : ℝ) * |a| ^ n * |kerrIm n|
        = ((2 * n - 1).doubleFactorial : ℝ) * |a| ^ n * (|kerrRe n| + |kerrIm n|) := by ring
      _ ≤ (2 ^ n * n.factorial) * |a| ^ n * 1 := by gcongr
      _ = 1 * (2 * |a|) ^ n * n.factorial := by rw [mul_pow]; ring
  · simp [kerrMs, kerrRe]
  · simp [kerrJs, kerrIm]
  · simp [kerrMs, kerrRe]
  · simp [kerrJs, kerrIm, ha]

theorem stfMul_axialSTF_one : stfMul (axialSTF 1) (axialSTF 1) = axialSTF 2 := by
  rw [axialSTF, stfMul_stfProj_left, stfMul_stfProj_right, stfMul, axialSTF]
  congr 1
  ext i
  simp only [tprod_apply, basisT_apply]
  by_cases h : ∀ k, i k = 2
  · have h1 : i ∘ Fin.castAdd 1 = fun _ => 2 := funext fun _ => h _
    have h2 : i ∘ Fin.natAdd 1 = fun _ => 2 := funext fun _ => h _
    have h3 : i = fun _ => 2 := funext h
    rw [h1, h2]
    simp [h3]
  · have h3 : ¬ i = fun _ => 2 := fun e => h fun k => congrFun e k
    rw [not_forall] at h
    obtain ⟨k, hk⟩ := h
    simp only [h3, ↓reduceIte]
    fin_cases k
    · have h1 : ¬ i ∘ Fin.castAdd 1 = fun _ => 2 := fun e => hk (by simpa using congrFun e 0)
      simp [h1]
    · have h2 : ¬ i ∘ Fin.natAdd 1 = fun _ => 2 := fun e => hk (by simpa using congrFun e 0)
      simp [h2]

theorem stfMul_smul_right {n m : ℕ} (c : ℝ) (a : Tensor n) (b : Tensor m) :
    stfMul a (c • b) = c • stfMul a b := by
  unfold stfMul
  rw [← map_smul]
  congr 1
  ext i
  simp only [tprod_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Kerr quadrupole null datum** `Ψ₂ = -2(M₂ + J₁ ⋆ J₁) = 4a² STF(dz²)`; its coefficient is the
constant `4a²` of the scalar ray identity `kerr_ray_ricci`. -/
theorem kerr_Psi2 (a : ℝ) :
    (-2 : ℝ) • (kerrM a 2 + stfMul (kerrJ a 1) (kerrJ a 1)) = (4 * a ^ 2) • axialSTF 2 := by
  have hM : kerrM a 2 = (-3 * a ^ 2) • axialSTF 2 := by
    simp only [kerrM, kerrMs, kerrRe]
    norm_num [Nat.doubleFactorial]
  have hJ : kerrJ a 1 = a • axialSTF 1 := by
    simp only [kerrJ, kerrJs, kerrIm]
    norm_num
  rw [hM, hJ, stfMul_smul_left, stfMul_smul_right, stfMul_axialSTF_one, smul_smul, ← add_smul,
    smul_smul]
  congr 1
  ring

end Kerr

end StationaryEnds
