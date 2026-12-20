module

public import Mathlib

/-!
# Friedman's shrinking-ball recursion

The combinatorial core of the Friedman–Morrey analyticity proof. If nonnegative quantities
`a k ρ` (the `L²` norms of all `k`-th derivatives on `B_ρ`) obey the nested-ball recursion
`a (k+2) r ≤ K (F k R + (R - r)⁻¹ a (k+1) R + (R - r)⁻² a k R)` for `r < R < R₀`, with
`F k R ≤ M_f B_fᵏ k!`, then `a k ρ (R₀ - ρ)ᵏ ≤ M Bᵏ k!` for all `ρ < R₀` (`friedman_bound`).
The proof applies the recursion between `ρ` and `ρ + (R₀ - ρ)/(k + 2)` and uses
`(1 + 1/(k+1))ᵏ⁺¹ ≤ e < 3` (`one_add_inv_pow_le_three`).
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open Nat

theorem one_add_inv_pow_le_three (k : ℕ) : (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) ≤ 3 := by
  have h1 : 1 + 1 / ((k : ℝ) + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
    have := Real.add_one_le_exp (1 / ((k : ℝ) + 1)); linarith
  have h2 : (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) h1 _
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 := by push_cast; field_simp
  rw [h3] at h2
  have h4 := Real.exp_one_lt_d9
  linarith

theorem transfer_one {T Tp q a1 M B f : ℝ} (k : ℕ) (hT : 0 < T) (hTp : 0 < Tp) (hTq : T = q * Tp)
    (hq3 : q ^ (k + 1) ≤ 3) (ha1 : 0 ≤ a1)
    (hIH : a1 * Tp ^ (k + 1) ≤ M * B ^ (k + 1) * (((k : ℝ) + 1) * f)) :
    T ^ (k + 2) * ((T / ((k : ℝ) + 2))⁻¹ * a1) ≤
      3 * M * B ^ (k + 1) * (((k : ℝ) + 2) * ((k : ℝ) + 1) * f) := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have e1 : T ^ (k + 2) * ((T / ((k : ℝ) + 2))⁻¹ * a1) =
      ((k : ℝ) + 2) * q ^ (k + 1) * (a1 * Tp ^ (k + 1)) := by
    have : T ^ (k + 2) * (T / ((k : ℝ) + 2))⁻¹ = ((k : ℝ) + 2) * T ^ (k + 1) := by
      rw [pow_succ]; field_simp
    rw [← mul_assoc, this, hTq, mul_pow]; ring
  rw [e1]
  have hpos : 0 ≤ a1 * Tp ^ (k + 1) := mul_nonneg ha1 (by positivity)
  calc ((k : ℝ) + 2) * q ^ (k + 1) * (a1 * Tp ^ (k + 1))
      ≤ ((k : ℝ) + 2) * 3 * (M * B ^ (k + 1) * (((k : ℝ) + 1) * f)) := by
        gcongr
    _ = _ := by ring

theorem transfer_zero {T Tp q a0 M B f : ℝ} (k : ℕ) (hT : 0 < T) (hTp : 0 < Tp) (hTq : T = q * Tp)
    (hq3 : q ^ k ≤ 3) (ha0 : 0 ≤ a0) (hMBf : 0 ≤ M * B ^ k * f)
    (hIH : a0 * Tp ^ k ≤ M * B ^ k * f) :
    T ^ (k + 2) * (((T / ((k : ℝ) + 2)) ^ 2)⁻¹ * a0) ≤
      6 * M * B ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1) * f) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have e0 : T ^ (k + 2) * (((T / ((k : ℝ) + 2)) ^ 2)⁻¹ * a0) =
      ((k : ℝ) + 2) ^ 2 * q ^ k * (a0 * Tp ^ k) := by
    have : T ^ (k + 2) * ((T / ((k : ℝ) + 2)) ^ 2)⁻¹ = ((k : ℝ) + 2) ^ 2 * T ^ k := by
      rw [pow_add]; field_simp
    rw [← mul_assoc, this, hTq, mul_pow]; ring
  rw [e0]
  have hpos : 0 ≤ a0 * Tp ^ k := mul_nonneg ha0 (by positivity)
  have hc : ((k : ℝ) + 2) ^ 2 * 3 ≤ 6 * (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
    have : 6 * (((k : ℝ) + 2) * ((k : ℝ) + 1)) - ((k : ℝ) + 2) ^ 2 * 3 = 3 * ((k : ℝ) + 2) * k := by
      ring
    have : 0 ≤ 3 * ((k : ℝ) + 2) * k := by positivity
    linarith
  calc ((k : ℝ) + 2) ^ 2 * q ^ k * (a0 * Tp ^ k)
      ≤ ((k : ℝ) + 2) ^ 2 * 3 * (M * B ^ k * f) := by gcongr
    _ ≤ 6 * (((k : ℝ) + 2) * ((k : ℝ) + 1)) * (M * B ^ k * f) :=
        mul_le_mul_of_nonneg_right hc hMBf
    _ = 6 * M * B ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1) * f) := by ring

theorem transfer_forcing {T R₀ Fv Mf Bf B f : ℝ} (k : ℕ) (hT : 0 < T) (hTR : T ≤ R₀)
    (hMf : 0 ≤ Mf) (hBf : 0 ≤ Bf) (hf : 0 < f) (hRB : R₀ * Bf ≤ B)
    (hFk : Fv ≤ Mf * Bf ^ k * f) :
    T ^ (k + 2) * Fv ≤ R₀ ^ 2 * Mf * B ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1) * f) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR₀ : 0 ≤ R₀ := hT.le.trans hTR
  have h1 : 1 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  calc T ^ (k + 2) * Fv ≤ T ^ (k + 2) * (Mf * Bf ^ k * f) :=
        mul_le_mul_of_nonneg_left hFk (by positivity)
    _ ≤ R₀ ^ (k + 2) * (Mf * Bf ^ k * f) := by gcongr
    _ = R₀ ^ 2 * Mf * (R₀ * Bf) ^ k * f := by ring
    _ ≤ R₀ ^ 2 * Mf * B ^ k * f := by gcongr
    _ ≤ R₀ ^ 2 * Mf * B ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1) * f) := by
        have hB0 : 0 ≤ B := (mul_nonneg hR₀ hBf).trans hRB
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hf.le h1) (by positivity)

theorem two_K_le {K B : ℝ} (hK : 0 ≤ K) (hB : 18 * K + 1 ≤ B) : 2 * K * (3 * B + 6) ≤ B ^ 2 := by
  have hB1 : 1 ≤ B := by linarith
  nlinarith

theorem friedman_combine {K M B Mf R₀ P a2 T Fv d1 d0 : ℝ} (k : ℕ) (hK : 0 ≤ K) (hM0 : 0 ≤ M)
    (hB1 : 1 ≤ B) (hBK : 2 * K * (3 * B + 6) ≤ B ^ 2) (hKM : K * (R₀ ^ 2 * Mf) ≤ M / 2)
    (hP0 : 0 ≤ P) (hT0 : 0 < T) (hr : a2 ≤ K * (Fv + d1 + d0))
    (hbF : T ^ (k + 2) * Fv ≤ R₀ ^ 2 * Mf * B ^ k * P)
    (hb1 : T ^ (k + 2) * d1 ≤ 3 * M * B ^ (k + 1) * P)
    (hb0 : T ^ (k + 2) * d0 ≤ 6 * M * B ^ k * P) :
    a2 * T ^ (k + 2) ≤ M * B ^ (k + 2) * P := by
  have hBk : 0 ≤ B ^ k := by positivity
  have hmain : a2 * T ^ (k + 2) ≤
      K * (T ^ (k + 2) * Fv + T ^ (k + 2) * d1 + T ^ (k + 2) * d0) := by
    have h := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ T ^ (k + 2))
    calc a2 * T ^ (k + 2) ≤ K * (Fv + d1 + d0) * T ^ (k + 2) := h
      _ = _ := by ring
  have hsum : T ^ (k + 2) * Fv + T ^ (k + 2) * d1 + T ^ (k + 2) * d0 ≤
      R₀ ^ 2 * Mf * B ^ k * P + 3 * M * B ^ (k + 1) * P + 6 * M * B ^ k * P :=
    add_le_add (add_le_add hbF hb1) hb0
  have h2 : M * (K * (3 * B + 6)) ≤ M * (B ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hM0
  have h3 : M / 2 + M * (B ^ 2 / 2) ≤ M * B ^ 2 := by
    have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
    have : M * B ^ 2 - (M / 2 + M * (B ^ 2 / 2)) = M * (B ^ 2 - 1) / 2 := by ring
    have : 0 ≤ M * (B ^ 2 - 1) / 2 := by
      have := mul_nonneg hM0 (sub_nonneg.mpr hB2); linarith
    linarith
  have hBP : 0 ≤ B ^ k * P := mul_nonneg hBk hP0
  calc a2 * T ^ (k + 2)
      ≤ K * (R₀ ^ 2 * Mf * B ^ k * P + 3 * M * B ^ (k + 1) * P + 6 * M * B ^ k * P) :=
        hmain.trans (mul_le_mul_of_nonneg_left hsum hK)
    _ = B ^ k * P * (K * (R₀ ^ 2 * Mf) + M * (K * (3 * B + 6))) := by ring
    _ ≤ B ^ k * P * (M / 2 + M * (B ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hKM h2) hBP
    _ ≤ B ^ k * P * (M * B ^ 2) := mul_le_mul_of_nonneg_left h3 hBP
    _ = M * B ^ (k + 2) * P := by ring

/-- **Friedman's nested-ball recursion yields factorial bounds.** -/
theorem friedman_bound {R₀ K A0 A1 Mf Bf : ℝ} (hR₀ : 0 < R₀) (hK : 0 ≤ K) (hMf : 0 ≤ Mf)
    (hBf : 0 ≤ Bf) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (a F : ℕ → ℝ → ℝ)
    (ha : ∀ k ρ, 0 ≤ a k ρ) (h0 : ∀ ρ, 0 ≤ ρ → ρ < R₀ → a 0 ρ ≤ A0) (h1 : ∀ ρ, 0 ≤ ρ → ρ < R₀ → a 1 ρ ≤ A1)
    (hF : ∀ k R, 0 ≤ R → R < R₀ → F k R ≤ Mf * Bf ^ k * k !)
    (hrec : ∀ k r R, 0 ≤ r → r < R → R < R₀ →
      a (k + 2) r ≤ K * (F k R + (R - r)⁻¹ * a (k + 1) R + ((R - r) ^ 2)⁻¹ * a k R)) :
    ∃ M B : ℝ, 0 ≤ M ∧ 1 ≤ B ∧
      ∀ k ρ, 0 ≤ ρ → ρ < R₀ → a k ρ * (R₀ - ρ) ^ k ≤ M * B ^ k * k ! := by
  set M : ℝ := A0 + R₀ * A1 + 2 * K * R₀ ^ 2 * Mf with hM
  set B : ℝ := 1 + R₀ * Bf + 18 * K with hB
  have hM0 : 0 ≤ M := by positivity
  have hB1 : 1 ≤ B := by
    have : 0 ≤ R₀ * Bf + 18 * K := by positivity
    linarith
  refine ⟨M, B, hM0, hB1, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ρ hρ hρR
  match k, ih with
  | 0, _ =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    have : A0 ≤ M := by
      have : 0 ≤ R₀ * A1 + 2 * K * R₀ ^ 2 * Mf := by positivity
      linarith
    exact (h0 ρ hρ hρR).trans this
  | 1, _ =>
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
    have hT : R₀ - ρ ≤ R₀ := by linarith
    have hT0 : 0 ≤ R₀ - ρ := by linarith
    calc a 1 ρ * (R₀ - ρ) ≤ A1 * R₀ :=
          mul_le_mul (h1 ρ hρ hρR) hT hT0 hA1
      _ ≤ M := by
          have : 0 ≤ A0 + 2 * K * R₀ ^ 2 * Mf := by positivity
          nlinarith
      _ ≤ M * B := le_mul_of_one_le_right hM0 hB1
  | k + 2, ih =>
    have hT0 : 0 < R₀ - ρ := by linarith
    have hTR : R₀ - ρ ≤ R₀ := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hδ0 : 0 < (R₀ - ρ) / ((k : ℝ) + 2) := by positivity
    have hTp : R₀ - (ρ + (R₀ - ρ) / ((k : ℝ) + 2)) = (R₀ - ρ) * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      field_simp; ring
    have hTp0 : 0 < (R₀ - ρ) * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
    have hR'R : ρ + (R₀ - ρ) / ((k : ℝ) + 2) < R₀ := by linarith
    have hR'0 : 0 ≤ ρ + (R₀ - ρ) / ((k : ℝ) + 2) := by positivity
    have hr := hrec k ρ _ hρ (by linarith) hR'R
    rw [show ρ + (R₀ - ρ) / ((k : ℝ) + 2) - ρ = (R₀ - ρ) / ((k : ℝ) + 2) by ring] at hr
    have hIH1 := ih (k + 1) (by omega) _ hR'0 hR'R
    have hIH0 := ih k (by omega) _ hR'0 hR'R
    rw [hTp] at hIH1 hIH0
    have hfac1 : ((k + 1) ! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((k + 2) ! : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hfac1] at hIH1
    rw [hfac2]
    have hq1 : 1 ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by rw [le_div_iff₀ hk1]; linarith
    have hq3 : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 1) ≤ 3 := by
      have h := one_add_inv_pow_le_three k
      have : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by field_simp; ring
      rw [this]; exact h
    have hq3' : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ k ≤ 3 :=
      (pow_le_pow_right₀ hq1 (Nat.le_succ k)).trans hq3
    have hTq : R₀ - ρ = ((k : ℝ) + 2) / ((k : ℝ) + 1) *
        ((R₀ - ρ) * ((k : ℝ) + 1) / ((k : ℝ) + 2)) := by field_simp
    have hf0 : (0 : ℝ) < (k ! : ℝ) := by positivity
    have hb1 := transfer_one k hT0 hTp0 hTq hq3 (ha _ _) hIH1
    have hb0 := transfer_zero k hT0 hTp0 hTq hq3' (ha _ _) (by positivity) hIH0
    have hRB : R₀ * Bf ≤ B := by
      have : 0 ≤ 1 + 18 * K := by positivity
      linarith
    have hbF := transfer_forcing k hT0 hTR hMf hBf hf0 hRB (hF k _ hR'0 hR'R)
    have hBK : 2 * K * (3 * B + 6) ≤ B ^ 2 := two_K_le hK (by
      have : 0 ≤ R₀ * Bf := by positivity
      linarith)
    have hKM : K * (R₀ ^ 2 * Mf) ≤ M / 2 := by
      have e : K * (R₀ ^ 2 * Mf) = (2 * K * R₀ ^ 2 * Mf) / 2 := by ring
      have : 0 ≤ A0 + R₀ * A1 := by positivity
      rw [e]; linarith
    exact friedman_combine k hK hM0 hB1 hBK hKM (by positivity) hT0 hr hbF hb1 hb0

end StationaryEnds.Elliptic
