module

public import StationaryEnds.STFAlgebra
public import StationaryEnds.NullDataBijection
public import StationaryEnds.NullDataConvergence

/-!
# Proposition 18 (`prop:null`) completed: square roots and the `(M, J) ↔ (ψ, Ψ)` bijection

`NullDataBijection` proves the `F ↔ ℛ` core of Proposition 18 over any complete normed commutative
`ℝ`-algebra. This module closes the two remaining pieces.

* **Binomial square roots.** With `C(1/2, k) = Ring.choose (1/2) k` (`halfBinom`), the
  Chu–Vandermonde identity `Σ_{i+j=n} C(1/2,i) C(1/2,j) = C(1,n)` (`halfBinom_conv`) gives
  `sqrtOnePlus u = Σ C(1/2,k) uᵏ` with `(sqrtOnePlus u)² = 1 + u` in every Banach algebra with
  `‖1‖ = 1` for `‖u‖ < 1` (`sqrtOnePlus_mul_self`), `‖(1 + u)^{1/2} - 1‖ ≤ ‖u‖` for
  `‖u‖ ≤ 1/2`, and the inverse root `invSqrtOnePlus u = ninv ((1 + u)^{1/2} - 1)`. Formally,
  `sqrtPS P = (binomialSeries (1/2)) ∘ (P - 1)` is the unique series with `S² = P`, `S(0) = 1`
  (`eq_sqrtPS`), and the analytic root has the formal root as power series (`coeffPS_sqrtOnePlus`).
* **The pair maps.** In mass units `m = 1`, `pairFwd (M, J) = (φ, ℛ)` with `F = M² + J²`,
  `ℛ = nullFwd F` and `φ = (J F^{-1/2}) ∘ w`, `w = s⁻¹`, `s = ∫ F²`; `pairBwd (φ, ℛ) = (M, J)`
  with `A'' = -ℛ A`, `w = ∫ A⁻²`, `s = w⁻¹` and `(M, J) = (A^{1/2} (1 - φ²)^{1/2}, A^{1/2} φ) ∘ s`.
  They are mutually inverse between centered moment pairs (`M(0) = 1`, `J(0) = 0`, `M'(0) = 0`) and
  null data with `φ(0) = 0` (`pairBwd_pairFwd`, `pairFwd_pairBwd`), both preserve the factorial
  class (`pairFwd_factClass`, `pairBwd_factClass`), and `prop_null_pair_bijection` packages the
  two-sided factorial-class bijection; the mass-`m` form is `prop_null_pair_bijection_mass`.
* **Rank preservation over `STFAlg`.** The grading automorphisms `σ_λ` of `STFAlg` commute with
  both pair maps after the rescaling `t ↦ λ⁻¹ t` (`twist_pairFwd`, `twist_pairBwd`), so the
  `n`-th coefficients of `M, J` lie in rank `n` iff those of `φ` lie in rank `n` and those of `ℛ` in
  rank `n + 2` (`pair_rank_preservation`). `prop_null_stf_complete` is the resulting bijection
  between rank-graded STF moment pairs and rank-graded null data; `momentSeries` embeds tensor
  moment lists with matching factorial class (`factClass_momentSeries_iff`), and
  `prop_null_kerr_witness` instantiates it on the Kerr moments.
-/

@[expose] public section

namespace StationaryEnds

open scoped BigOperators
open Finset

/-! ### The binomial coefficients `C(1/2, k)` -/

/-- The binomial coefficients `C(1/2, k)` of `(1 + u)^{1/2}`. -/
noncomputable def halfBinom (k : ℕ) : ℝ := Ring.choose (1 / 2 : ℝ) k

theorem halfBinom_zero : halfBinom 0 = 1 := Ring.choose_zero_right _

theorem halfBinom_one : halfBinom 1 = 1 / 2 := Ring.choose_one_right _

theorem halfBinom_succ (k : ℕ) :
    ((k : ℝ) + 1) * halfBinom (k + 1) = halfBinom k * (1 / 2 - k) := by
  have h := Ring.choose_smul_choose (1 / 2 : ℝ) (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul] at h
  push_cast at h
  simpa [halfBinom] using h

theorem abs_halfBinom_succ_le (k : ℕ) : |halfBinom (k + 1)| ≤ |halfBinom k| := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h2 : |halfBinom (k + 1)| * ((k : ℝ) + 1) = |halfBinom k| * |1 / 2 - (k : ℝ)| := by
    rw [← abs_of_pos hk, ← abs_mul, ← abs_mul, mul_comm, halfBinom_succ]
  have h3 : |1 / 2 - (k : ℝ)| ≤ k + 1 := by
    rw [abs_le]; constructor <;> linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  refine le_of_mul_le_mul_right ?_ hk
  rw [h2]
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

theorem abs_halfBinom_le_half {k : ℕ} (hk : 1 ≤ k) : |halfBinom k| ≤ 1 / 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rw [halfBinom_one]; norm_num
    · exact (abs_halfBinom_succ_le k).trans (ih hk')

theorem abs_halfBinom_le_one (k : ℕ) : |halfBinom k| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [halfBinom_zero, abs_one]
  · exact (abs_halfBinom_le_half hk).trans (by norm_num)

/-- **Chu–Vandermonde for `C(1/2, ·)`**: `Σ_{i+j=n} C(1/2,i) C(1/2,j) = C(1,n)`. -/
theorem halfBinom_conv (n : ℕ) :
    ∑ p ∈ antidiagonal n, halfBinom p.1 * halfBinom p.2 = if n ≤ 1 then 1 else 0 := by
  have h := Ring.add_choose_eq (r := (1 / 2 : ℝ)) (s := 1 / 2) n (Commute.all _ _)
  rw [show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℕ) : ℝ) by norm_num, Ring.choose_natCast] at h
  simp only [halfBinom, ← h]
  rcases n with _ | _ | n <;> simp [Nat.choose]

/-! ### The square root in a Banach algebra -/

section BanachSqrt

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R] [CompleteSpace R]

/-- `(1 + u)^{1/2} = Σ C(1/2, k) uᵏ` in a Banach algebra. -/
noncomputable def sqrtOnePlus (u : R) : R := ∑' k : ℕ, halfBinom k • u ^ k

omit [CompleteSpace R] in
theorem norm_halfBinom_smul_pow_le (u : R) (k : ℕ) : ‖halfBinom k • u ^ k‖ ≤ ‖u‖ ^ k := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |halfBinom k| * ‖u ^ k‖ ≤ 1 * ‖u‖ ^ k :=
        mul_le_mul (abs_halfBinom_le_one k) (norm_pow_le u k) (norm_nonneg _) zero_le_one
    _ = ‖u‖ ^ k := one_mul _

omit [CompleteSpace R] in
theorem summable_sqrtTerm {u : R} (hu : ‖u‖ < 1) : Summable fun k => ‖halfBinom k • u ^ k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_halfBinom_smul_pow_le u)
    (summable_geometric_of_lt_one (norm_nonneg _) hu)

/-- **The binomial square root squares to `1 + u`.** -/
theorem sqrtOnePlus_mul_self {u : R} (hu : ‖u‖ < 1) :
    sqrtOnePlus u * sqrtOnePlus u = 1 + u := by
  have hs := summable_sqrtTerm hu
  rw [sqrtOnePlus, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  have e : ∀ n, ∑ kl ∈ antidiagonal n, halfBinom kl.1 • u ^ kl.1 * (halfBinom kl.2 • u ^ kl.2) =
      (if n ≤ 1 then (1 : ℝ) else 0) • u ^ n := by
    intro n
    rw [← halfBinom_conv n, Finset.sum_smul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [smul_mul_smul_comm, ← pow_add, hkl]
  simp_rw [e]
  rw [tsum_eq_sum (s := range 2) (fun n hn => by
    simp only [mem_range, not_lt] at hn
    rw [ite_eq_right (by omega), zero_smul])]
  simp [sum_range_succ]

/-- `‖(1 + u)^{1/2} - 1‖ ≤ ‖u‖` for `‖u‖ ≤ 1/2`. -/
theorem norm_sqrtOnePlus_sub_one_le {u : R} (hu : ‖u‖ ≤ 1 / 2) :
    ‖sqrtOnePlus u - 1‖ ≤ ‖u‖ := by
  have hu1 : ‖u‖ < 1 := by linarith
  have hs' : Summable fun k => halfBinom k • u ^ k := (summable_sqrtTerm hu1).of_norm
  rw [sqrtOnePlus, hs'.tsum_eq_zero_add]
  simp only [halfBinom_zero, pow_zero, one_smul, add_sub_cancel_left]
  have hb : ∀ k : ℕ, ‖halfBinom (k + 1) • u ^ (k + 1)‖ ≤ 1 / 2 * ‖u‖ * ‖u‖ ^ k := fun k => by
    rw [norm_smul, Real.norm_eq_abs]
    calc |halfBinom (k + 1)| * ‖u ^ (k + 1)‖ ≤ 1 / 2 * ‖u‖ ^ (k + 1) :=
          mul_le_mul (abs_halfBinom_le_half (by omega)) (norm_pow_le u _) (norm_nonneg _)
            (by norm_num)
      _ = 1 / 2 * ‖u‖ * ‖u‖ ^ k := by ring
  have hg : HasSum (fun k : ℕ => 1 / 2 * ‖u‖ * ‖u‖ ^ k) (1 / 2 * ‖u‖ * (1 - ‖u‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hu1).mul_left _
  refine (tsum_of_norm_bounded hg hb).trans ?_
  rw [mul_inv_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg u]

/-- The inverse square root `(1 + u)^{-1/2}`. -/
noncomputable def invSqrtOnePlus (u : R) : R := ninv (sqrtOnePlus u - 1)

theorem sqrtOnePlus_mul_invSqrtOnePlus {u : R} (hu : ‖u‖ ≤ 1 / 2) :
    sqrtOnePlus u * invSqrtOnePlus u = 1 := by
  have h := one_add_mul_ninv (u := sqrtOnePlus u - 1)
    ((norm_sqrtOnePlus_sub_one_le hu).trans_lt (by linarith))
  rwa [add_sub_cancel] at h

/-- **The inverse square root**: `((1 + u)^{-1/2})² (1 + u) = 1`. -/
theorem invSqrtOnePlus_sq_mul {u : R} (hu : ‖u‖ ≤ 1 / 2) :
    invSqrtOnePlus u * invSqrtOnePlus u * (1 + u) = 1 := by
  have h := sqrtOnePlus_mul_invSqrtOnePlus hu
  rw [← sqrtOnePlus_mul_self (by linarith)]
  linear_combination (invSqrtOnePlus u * sqrtOnePlus u + 1) * h

end BanachSqrt

/-! ### The formal square root -/

section FormalSqrt

variable {B : Type*} [CommRing B] [Algebra ℝ B]

open PowerSeries

/-- The formal square root `(binomialSeries (1/2)) ∘ (P - 1)` of a series with `P(0) = 1`. -/
noncomputable def sqrtPS (P : PowerSeries B) : PowerSeries B :=
  subst (P - 1) (binomialSeries B (1 / 2 : ℝ))

omit [Algebra ℝ B] in
theorem hasSubst_sub_one {P : PowerSeries B} (h : coeff 0 P = 1) : HasSubst (P - 1) :=
  HasSubst.of_constantCoeff_zero' (by
    rw [map_sub, ← coeff_zero_eq_constantCoeff_apply, h, map_one, sub_self])

omit [Algebra ℝ B] in
theorem constantCoeff_sub_one {P : PowerSeries B} (h : coeff 0 P = 1) :
    constantCoeff (P - 1) = 0 := by
  rw [map_sub, ← coeff_zero_eq_constantCoeff_apply, h, map_one, sub_self]

theorem sqrtPS_mul_self {P : PowerSeries B} (h : coeff 0 P = 1) : sqrtPS P * sqrtPS P = P := by
  have hs := hasSubst_sub_one h
  rw [sqrtPS, ← subst_mul hs, ← binomialSeries_add,
    show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℕ) : ℝ) by norm_num, binomialSeries_nat, pow_one,
    subst_add hs, subst_X hs, subst_one' hs]
  ring

theorem coeff_zero_sqrtPS {P : PowerSeries B} (h : coeff 0 P = 1) : coeff 0 (sqrtPS P) = 1 := by
  rw [sqrtPS, coeff_zero_subst (constantCoeff_sub_one h), binomialSeries_coeff,
    Ring.choose_zero_right, one_smul]

theorem isUnit_two_add {a b : B} (ha : a = 1) (hb : b = 1) : IsUnit (a + b) := by
  rw [ha, hb]
  refine IsUnit.of_mul_eq_one (algebraMap ℝ B (1 / 2)) ?_
  rw [← map_one (algebraMap ℝ B), ← map_add, ← map_mul]
  norm_num

/-- **Uniqueness of the formal square root** with constant coefficient `1`. -/
theorem eq_sqrtPS {P S : PowerSeries B} (hP : coeff 0 P = 1) (hS : S * S = P)
    (hS0 : coeff 0 S = 1) : S = sqrtPS P := by
  have hT := sqrtPS_mul_self hP
  have hu : IsUnit (S + sqrtPS P) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, map_add]
    exact isUnit_two_add hS0 (coeff_zero_sqrtPS hP)
  have e : (S - sqrtPS P) * (S + sqrtPS P) = 0 := by linear_combination hS - hT
  exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp e)

omit [Algebra ℝ B] in
theorem coeff_zero_mul_of {P Q : PowerSeries B} {a b : B} (hP : coeff 0 P = a) (hQ : coeff 0 Q = b) :
    coeff 0 (P * Q) = a * b := by
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, hP, hQ]

theorem sqrtPS_mul {P Q : PowerSeries B} (hP : coeff 0 P = 1) (hQ : coeff 0 Q = 1) :
    sqrtPS (P * Q) = sqrtPS P * sqrtPS Q := by
  have hPQ : coeff 0 (P * Q) = 1 := by rw [coeff_zero_mul_of hP hQ, mul_one]
  refine (eq_sqrtPS hPQ ?_ ?_).symm
  · rw [show sqrtPS P * sqrtPS Q * (sqrtPS P * sqrtPS Q) =
        (sqrtPS P * sqrtPS P) * (sqrtPS Q * sqrtPS Q) by ring, sqrtPS_mul_self hP,
      sqrtPS_mul_self hQ]
  · rw [coeff_zero_mul_of (coeff_zero_sqrtPS hP) (coeff_zero_sqrtPS hQ), mul_one]

theorem sqrtPS_mul_self' {S : PowerSeries B} (hS : coeff 0 S = 1) : sqrtPS (S * S) = S :=
  (eq_sqrtPS (by rw [coeff_zero_mul_of hS hS, mul_one]) rfl hS).symm

theorem subst_sqrtPS {w P : PowerSeries B} (hw : constantCoeff w = 0) (hP : coeff 0 P = 1) :
    subst w (sqrtPS P) = sqrtPS (subst w P : PowerSeries B) := by
  have hws : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  refine eq_sqrtPS (by rw [coeff_zero_subst hw, hP]) ?_ ?_
  · rw [← subst_mul hws, sqrtPS_mul_self hP]
  · rw [coeff_zero_subst hw, coeff_zero_sqrtPS hP]

omit [Algebra ℝ B] in
theorem mul_invPS' {P : PowerSeries B} (h : coeff 0 P = 1) : invPS P * P = 1 := by
  rw [mul_comm]; exact mul_invPS h

omit [Algebra ℝ B] in
theorem subst_invPS {w P : PowerSeries B} (hw : constantCoeff w = 0) (hP : coeff 0 P = 1) :
    subst w (invPS P) = invPS (subst w P : PowerSeries B) := by
  have hws : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  have h1 : (subst w P : PowerSeries B) * subst w (invPS P) = 1 := by
    rw [← subst_mul hws, mul_invPS hP, subst_one' hws]
  have h2 := mul_invPS' (P := (subst w P : PowerSeries B)) (by rw [coeff_zero_subst hw, hP])
  exact (left_inv_eq_right_inv h2 h1).symm

end FormalSqrt

/-! ### The formal pair bijection -/

section PairFormal

variable {B : Type*} [CommRing B] [Algebra ℝ B]

open PowerSeries

/-- Intermediate data of the forward map: `w = s⁻¹` for `s = ∫ F²`, `A = F ∘ w` solves the reverse
problem, and the reverse reparametrization recovers `s`. -/
theorem nullFwd_data {F : PowerSeries B} (hF0 : coeff 0 F = 1) (hF1 : coeff 1 F = 0) :
    constantCoeff (cinv (integPS (F ^ 2))) = 0 ∧
      subst (integPS (F ^ 2)) (cinv (integPS (F ^ 2))) = (X : PowerSeries B) ∧
      ivpSol (nullFwd F) = subst (cinv (integPS (F ^ 2))) F ∧
      cinv (integPS (invPS (ivpSol (nullFwd F)) ^ 2)) = integPS (F ^ 2) := by
  set s := integPS (F ^ 2) with hsdef
  have hs0 : constantCoeff s = 0 := constantCoeff_integPS _
  have hs1 := isUnit_coeff_one_integPS_sq hF0
  obtain ⟨hw0, hsw, hws⟩ := cinv_spec hs0 hs1
  set w := cinv s with hwdef
  have hwsub : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  have hFi := mul_invPS hF0
  obtain ⟨hode, hAw⟩ := formal_forward hFi (derivative_integPS _) hw0 hsw
  have hA0 : coeff 0 (subst w F : PowerSeries B) = 1 := by rw [coeff_zero_subst hw0, hF0]
  have hA1 : coeff 1 (subst w F : PowerSeries B) = 0 := coeff_one_subst_eq_zero hw0 hF1
  obtain ⟨hI, hI0, hI1⟩ := ivpSol_spec (nullFwd F)
  have hAeq : ivpSol (nullFwd F) = subst w F :=
    formal_ivp_unique hI hode (by rw [hI0, hA0]) (by rw [hI1, hA1])
  have h2 : (subst w F : PowerSeries B) * subst w (invPS F) = 1 := by
    rw [← subst_mul hwsub, hFi, subst_one' hwsub]
  have hinv : invPS (ivpSol (nullFwd F)) = subst w (invPS F) := by
    have h1 := mul_invPS (P := ivpSol (nullFwd F)) hI0
    have h1' : invPS (ivpSol (nullFwd F)) * subst w F = 1 := by rw [← hAeq, mul_comm]; exact h1
    exact left_inv_eq_right_inv h1' h2
  have hw' : integPS (invPS (ivpSol (nullFwd F)) ^ 2) = w := by
    refine (eq_integPS ?_ (by rw [coeff_zero_eq_constantCoeff_apply, hw0])).symm
    rw [hinv]
    linear_combination (subst w (invPS F) : PowerSeries B) ^ 2 * hAw -
      derivative (R := B) w * ((subst w F : PowerSeries B) * subst w (invPS F) + 1) * h2
  have hw1 : IsUnit (coeff 1 w) := by
    rw [← hw']; exact isUnit_coeff_one_integPS_sq (coeff_zero_invPS (ivpSol (nullFwd F)))
  refine ⟨hw0, hws, hAeq, ?_⟩
  rw [hw']
  exact (eq_cinv hw0 hw1 hs0 hws).symm

/-- Intermediate data of the reverse map: with `A = ivpSol ℛ`, `w = ∫ A⁻²` and `s = w⁻¹`,
`F = nullBwd ℛ = A ∘ s` has `∫ F² = s` and `s⁻¹ = w`. -/
theorem nullBwd_data (R : PowerSeries B) :
    constantCoeff (cinv (integPS (invPS (ivpSol R) ^ 2))) = 0 ∧
      subst (integPS (invPS (ivpSol R) ^ 2)) (cinv (integPS (invPS (ivpSol R) ^ 2))) =
        (X : PowerSeries B) ∧
      integPS (nullBwd R ^ 2) = cinv (integPS (invPS (ivpSol R) ^ 2)) ∧
      cinv (cinv (integPS (invPS (ivpSol R) ^ 2))) = integPS (invPS (ivpSol R) ^ 2) := by
  obtain ⟨hA, hA0, hA1⟩ := ivpSol_spec R
  set A := ivpSol R
  have hAi := mul_invPS hA0
  set w := integPS (invPS A ^ 2) with hwdef
  have hw0 : constantCoeff w = 0 := constantCoeff_integPS _
  have hw1 := isUnit_coeff_one_integPS_sq (coeff_zero_invPS A)
  obtain ⟨hs0, hw_s, hs_w⟩ := cinv_spec hw0 hw1
  set s := cinv w
  set F := (subst s A : PowerSeries B)
  have hF0 : coeff 0 F = 1 := by rw [coeff_zero_subst hs0, hA0]
  have hDs := formal_backward hAi (derivative_integPS _) hs0 hw_s
  have hs' : integPS (F ^ 2) = s :=
    (eq_integPS hDs (by rw [coeff_zero_eq_constantCoeff_apply, hs0])).symm
  have hs1 : IsUnit (coeff 1 s) := by rw [← hs']; exact isUnit_coeff_one_integPS_sq hF0
  exact ⟨hs0, hs_w, hs', (eq_cinv hs0 hs1 hw0 hs_w).symm⟩

omit [Algebra ℝ B] in
/-- Centered moment data give a centered `F = M² + J²`. -/
theorem momentF_centered {M J : PowerSeries B} (hM0 : coeff 0 M = 1) (hJ0 : coeff 0 J = 0)
    (hM1 : coeff 1 M = 0) : coeff 0 (M ^ 2 + J ^ 2) = 1 ∧ coeff 1 (M ^ 2 + J ^ 2) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [map_add, sq, sq, coeff_zero_mul_of hM0 hM0, coeff_zero_mul_of hJ0 hJ0]; ring
  · rw [map_add, sq, sq, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i M * coeff j M),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i J * coeff j J)]
    simp [Finset.sum_range_succ, hM0, hJ0, hM1]

/-- **The forward pair map** (mass units `m = 1`): `(M, J) ↦ (φ, ℛ)` with `F = M² + J²`,
`ℛ = nullFwd F` and `φ = (J F^{-1/2}) ∘ w`, `w = s⁻¹`, `s = ∫₀ʷ F²`. -/
noncomputable def pairFwd (M J : PowerSeries B) : PowerSeries B × PowerSeries B :=
  (subst (cinv (integPS ((M ^ 2 + J ^ 2) ^ 2))) (J * invPS (sqrtPS (M ^ 2 + J ^ 2))),
    nullFwd (M ^ 2 + J ^ 2))

/-- **The reverse pair map**: `(φ, ℛ) ↦ (M, J)` with `A'' = -ℛ A`, `A(0) = 1`, `A'(0) = 0`,
`w = ∫₀ˢ A⁻²`, `s = w⁻¹` and `(M, J) = (A^{1/2} (1 - φ²)^{1/2}, A^{1/2} φ) ∘ s`. -/
noncomputable def pairBwd (φ R : PowerSeries B) : PowerSeries B × PowerSeries B :=
  (subst (cinv (integPS (invPS (ivpSol R) ^ 2))) (sqrtPS (ivpSol R) * sqrtPS (1 - φ ^ 2)),
    subst (cinv (integPS (invPS (ivpSol R) ^ 2))) (sqrtPS (ivpSol R) * φ))

omit [Algebra ℝ B] in
theorem subst_subst_eq_self {s w : PowerSeries B} (hs0 : constantCoeff s = 0)
    (hw0 : constantCoeff w = 0) (hsw : subst s w = (X : PowerSeries B)) (P : PowerSeries B) :
    subst s (subst w P : PowerSeries B) = P := by
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hw0)
    (HasSubst.of_constantCoeff_zero' hs0), hsw, subst_X_self]

omit [Algebra ℝ B] in
theorem coeff_zero_one_sub_sq {φ : PowerSeries B} (hφ0 : coeff 0 φ = 0) :
    coeff 0 (1 - φ ^ 2) = 1 := by
  rw [map_sub, sq, coeff_zero_mul_of hφ0 hφ0, coeff_one]; simp

/-- **The reverse pair map inverts the forward map** on centered moment pairs. -/
theorem pairBwd_pairFwd {M J : PowerSeries B} (hM0 : coeff 0 M = 1) (hJ0 : coeff 0 J = 0)
    (hM1 : coeff 1 M = 0) : pairBwd (pairFwd M J).1 (pairFwd M J).2 = (M, J) := by
  obtain ⟨hF0, hF1⟩ := momentF_centered hM0 hJ0 hM1
  obtain ⟨hw0, hws, hA, hs'⟩ := nullFwd_data hF0 hF1
  simp only [pairBwd, pairFwd]
  rw [hs', hA]
  set F := M ^ 2 + J ^ 2
  set s := integPS (F ^ 2)
  set w := cinv s
  have hs0 : constantCoeff s = 0 := constantCoeff_integPS _
  have hssub : HasSubst s := HasSubst.of_constantCoeff_zero' hs0
  set G := sqrtPS F
  have hG0 : coeff 0 G = 1 := coeff_zero_sqrtPS hF0
  have hGG : G * G = F := sqrtPS_mul_self hF0
  have hGi : G * invPS G = 1 := mul_invPS hG0
  have hφ0 : coeff 0 (J * invPS G) = 0 := by rw [coeff_zero_mul_of hJ0 (coeff_zero_invPS G)]; ring
  have hwF0 : coeff 0 (subst w F : PowerSeries B) = 1 := by rw [coeff_zero_subst hw0, hF0]
  have e1 : subst s (sqrtPS (subst w F : PowerSeries B)) = G := by
    rw [subst_sqrtPS hs0 hwF0, subst_subst_eq_self hs0 hw0 hws]
  have hsφ : subst s (subst w (J * invPS G) : PowerSeries B) = J * invPS G :=
    subst_subst_eq_self hs0 hw0 hws _
  have hφ0' : coeff 0 (subst w (J * invPS G) : PowerSeries B) = 0 := by
    rw [coeff_zero_subst hw0, hφ0]
  have e2 : subst s (sqrtPS (1 - (subst w (J * invPS G) : PowerSeries B) ^ 2)) =
      sqrtPS (1 - (J * invPS G) ^ 2) := by
    rw [subst_sqrtPS hs0 (coeff_zero_one_sub_sq hφ0'), subst_sub hssub, subst_one' hssub,
      subst_pow hssub, hsφ]
  have hprod : G * sqrtPS (1 - (J * invPS G) ^ 2) = M := by
    have h1 : coeff 0 (1 - (J * invPS G) ^ 2) = 1 := coeff_zero_one_sub_sq hφ0
    have hQ := sqrtPS_mul_self h1
    have hMM : coeff 0 (M * M) = 1 := by rw [coeff_zero_mul_of hM0 hM0, mul_one]
    rw [← sqrtPS_mul_self' hM0]
    refine eq_sqrtPS hMM ?_ (by rw [coeff_zero_mul_of hG0 (coeff_zero_sqrtPS h1), mul_one])
    linear_combination G ^ 2 * hQ + hGG - J ^ 2 * (G * invPS G + 1) * hGi
  refine Prod.ext ?_ ?_
  · show subst s (sqrtPS (subst w F : PowerSeries B) *
        sqrtPS (1 - (subst w (J * invPS G) : PowerSeries B) ^ 2)) = M
    rw [subst_mul hssub, e1, e2, hprod]
  · show subst s (sqrtPS (subst w F : PowerSeries B) * subst w (J * invPS G)) = J
    rw [subst_mul hssub, e1, hsφ]
    linear_combination J * hGi

/-- **The forward pair map inverts the reverse map** on null data with `φ(0) = 0`. -/
theorem pairFwd_pairBwd {φ : PowerSeries B} (R : PowerSeries B) (hφ0 : coeff 0 φ = 0) :
    pairFwd (pairBwd φ R).1 (pairBwd φ R).2 = (φ, R) := by
  obtain ⟨hs0, hsw, hint, hcc⟩ := nullBwd_data R
  obtain ⟨-, hA0, -⟩ := ivpSol_spec R
  set A := ivpSol R
  set w := integPS (invPS A ^ 2)
  set s := cinv w
  have hw0 : constantCoeff w = 0 := constantCoeff_integPS _
  have hssub : HasSubst s := HasSubst.of_constantCoeff_zero' hs0
  have hws : subst w s = (X : PowerSeries B) := by
    have := (cinv_spec hw0 (isUnit_coeff_one_integPS_sq (coeff_zero_invPS A))).2.2
    exact this
  set G := sqrtPS A
  have hG0 : coeff 0 G = 1 := coeff_zero_sqrtPS hA0
  have hGG : G * G = A := sqrtPS_mul_self hA0
  have hGi : G * invPS G = 1 := mul_invPS hG0
  have hQ := sqrtPS_mul_self (coeff_zero_one_sub_sq hφ0)
  have hMJ : (pairBwd φ R).1 ^ 2 + (pairBwd φ R).2 ^ 2 = nullBwd R := by
    simp only [pairBwd]
    rw [← subst_pow hssub, ← subst_pow hssub, ← subst_add hssub]
    show _ = subst s A
    congr 1
    linear_combination sqrtPS (ivpSol R) ^ 2 * hQ + sqrtPS_mul_self hA0
  simp only [pairFwd]
  rw [hMJ, nullFwd_nullBwd, hint, hcc]
  refine Prod.ext ?_ rfl
  show subst w ((subst s (G * φ) : PowerSeries B) * invPS (sqrtPS (nullBwd R))) = φ
  have hFb : nullBwd R = subst s A := rfl
  rw [hFb, ← subst_sqrtPS hs0 hA0, ← subst_invPS hs0 hG0, ← subst_mul hssub,
    show G * φ * invPS G = φ by linear_combination φ * hGi, subst_subst_eq_self hw0 hs0 hws]

/-- The reverse pair map produces centered moment pairs. -/
theorem pairBwd_spec {φ : PowerSeries B} (R : PowerSeries B) (hφ0 : coeff 0 φ = 0) :
    coeff 0 (pairBwd φ R).1 = 1 ∧ coeff 0 (pairBwd φ R).2 = 0 ∧ coeff 1 (pairBwd φ R).1 = 0 := by
  obtain ⟨hs0, -, -, -⟩ := nullBwd_data R
  obtain ⟨-, hA0, -⟩ := ivpSol_spec R
  have hG0 := coeff_zero_sqrtPS hA0
  have hM0 : coeff 0 (pairBwd φ R).1 = 1 := by
    simp only [pairBwd]
    rw [coeff_zero_subst hs0, coeff_zero_mul_of hG0 (coeff_zero_sqrtPS
      (coeff_zero_one_sub_sq hφ0)), mul_one]
  have hJ0 : coeff 0 (pairBwd φ R).2 = 0 := by
    simp only [pairBwd]
    rw [coeff_zero_subst hs0, coeff_zero_mul_of hG0 hφ0, mul_zero]
  refine ⟨hM0, hJ0, ?_⟩
  -- `M² + J² = nullBwd ℛ` has vanishing first coefficient
  have hssub : HasSubst (cinv (integPS (invPS (ivpSol R) ^ 2))) :=
    HasSubst.of_constantCoeff_zero' hs0
  have hMJ : (pairBwd φ R).1 ^ 2 + (pairBwd φ R).2 ^ 2 = nullBwd R := by
    simp only [pairBwd]
    rw [← subst_pow hssub, ← subst_pow hssub, ← subst_add hssub]
    show _ = subst _ (ivpSol R)
    congr 1
    linear_combination sqrtPS (ivpSol R) ^ 2 * sqrtPS_mul_self (coeff_zero_one_sub_sq hφ0) +
      sqrtPS_mul_self hA0
  have h1 := (nullBwd_spec R).2
  rw [← hMJ, map_add, sq, sq, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (pairBwd φ R).1 *
      coeff j (pairBwd φ R).1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (pairBwd φ R).2 *
      coeff j (pairBwd φ R).2)] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hM0, hJ0, one_mul, mul_one,
    zero_mul, mul_zero, add_zero, Nat.sub_self, Nat.sub_zero] at h1
  have h2 : (2 : ℝ) • coeff 1 (pairBwd φ R).1 = 0 := by rw [two_smul]; exact h1
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

/-- The forward pair map produces null data with `φ(0) = 0`. -/
theorem pairFwd_spec {M J : PowerSeries B} (hM0 : coeff 0 M = 1) (hJ0 : coeff 0 J = 0)
    (hM1 : coeff 1 M = 0) : coeff 0 (pairFwd M J).1 = 0 := by
  obtain ⟨hF0, hF1⟩ := momentF_centered hM0 hJ0 hM1
  obtain ⟨hw0, -, -, -⟩ := nullFwd_data hF0 hF1
  simp only [pairFwd]
  rw [coeff_zero_subst hw0, coeff_zero_mul_of hJ0 (coeff_zero_invPS _), zero_mul]

end PairFormal

/-! ### Grading equivariance: the twist `T G = σ(G(λ⁻¹ w))` -/

section Twist

variable {B : Type*} [CommRing B] [Algebra ℝ B] (σ : B →ₐ[ℝ] B)

open PowerSeries

/-- The twist `T G = σ(G(λ⁻¹ w))` of a power series by an algebra endomorphism `σ`,
coefficientwise `Tₙ = λ⁻ⁿ σ(Gₙ)`. -/
noncomputable def twist (l : ℝ) : PowerSeries B →+* PowerSeries B :=
  (PowerSeries.map σ.toRingHom).comp (rescale (algebraMap ℝ B l⁻¹))

theorem coeff_twist (l : ℝ) (G : PowerSeries B) (n : ℕ) :
    coeff n (twist σ l G) = (l⁻¹ ^ n) • σ (coeff n G) := by
  simp only [twist, RingHom.coe_comp, Function.comp_apply, coeff_map, coeff_rescale,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, AlgHom.commutes,
    Algebra.smul_def, map_pow]

theorem twist_smul (l c : ℝ) (G : PowerSeries B) : twist σ l (c • G) = c • twist σ l G := by
  ext n; rw [coeff_twist, coeff_smul, map_smul, coeff_smul, coeff_twist, smul_comm]

theorem constantCoeff_smul' (c : ℝ) (G : PowerSeries B) :
    constantCoeff (c • G) = c • constantCoeff G := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply]

omit [Algebra ℝ B] in
theorem derivative_smul' {B : Type*} [CommRing B] [Algebra ℝ B] (c : ℝ) (G : PowerSeries B) :
    derivative (R := B) (c • G) = c • derivative (R := B) G := by
  ext n; rw [coeff_derivative, coeff_smul, coeff_smul, coeff_derivative, smul_mul_assoc]

theorem coeff_zero_twist (l : ℝ) (G : PowerSeries B) : coeff 0 (twist σ l G) = σ (coeff 0 G) := by
  rw [coeff_twist, pow_zero, one_smul]

theorem constantCoeff_twist (l : ℝ) (G : PowerSeries B) :
    constantCoeff (twist σ l G) = σ (constantCoeff G) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_twist, coeff_zero_eq_constantCoeff_apply]

theorem twist_X (l : ℝ) : twist σ l X = l⁻¹ • (X : PowerSeries B) := by
  ext n
  rw [coeff_twist, coeff_smul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem twist_derivative {l : ℝ} (hl : l ≠ 0) (G : PowerSeries B) :
    twist σ l (derivative (R := B) G) = l • derivative (R := B) (twist σ l G) := by
  ext n
  rw [coeff_twist, coeff_derivative, coeff_smul, coeff_derivative, coeff_twist, smul_mul_assoc,
    smul_smul, map_mul]
  have hσ : σ ((n : B) + 1) = (n : B) + 1 := by simp
  rw [hσ]
  congr 1
  rw [inv_pow, inv_pow, pow_succ]
  field_simp

theorem twist_integPS (l : ℝ) (G : PowerSeries B) :
    twist σ l (integPS G) = l⁻¹ • integPS (twist σ l G) := by
  ext n
  rcases n with _ | m
  · rw [coeff_zero_twist, coeff_zero_integPS, coeff_smul, coeff_zero_integPS, map_zero, smul_zero]
  · rw [coeff_twist, coeff_smul]
    simp only [integPS, coeff_mk, integCoeff, map_smul, coeff_twist, smul_smul]
    congr 1
    rw [pow_succ]
    ring

theorem twist_subst {l : ℝ} (hl : l ≠ 0) {w : PowerSeries B} (hw : constantCoeff w = 0)
    (G : PowerSeries B) :
    twist σ l (subst w G : PowerSeries B) = subst (l • twist σ l w) (twist σ l G) := by
  have hws : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  have hcX : ∀ c : B, HasSubst (c • X : PowerSeries B) := fun c =>
    HasSubst.of_constantCoeff_zero' (by simp)
  set c := algebraMap ℝ B l⁻¹
  have h1 : rescale c (subst w G : PowerSeries B) = subst (rescale c w) G := by
    rw [rescale_eq_subst, subst_comp_subst_apply hws (hcX c), ← rescale_eq_subst]
  have hv : HasSubst (rescale c w) := HasSubst.of_constantCoeff_zero' (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hw])
  have h2 : PowerSeries.map σ.toRingHom G = rescale (algebraMap ℝ B l) (twist σ l G) := by
    ext n
    rw [coeff_map, coeff_rescale, coeff_twist, Algebra.smul_def, ← mul_assoc, ← map_pow,
      ← map_mul, ← mul_pow, mul_inv_cancel₀ hl, one_pow, map_one, one_mul]
    rfl
  have h3 : twist σ l (subst w G : PowerSeries B) =
      subst (twist σ l w) (PowerSeries.map σ.toRingHom G) := by
    show PowerSeries.map σ.toRingHom (rescale c (subst w G : PowerSeries B)) = _
    rw [h1]
    exact map_subst hv G
  have htw : HasSubst (twist σ l w) := HasSubst.of_constantCoeff_zero' (by
    rw [constantCoeff_twist, hw, map_zero])
  rw [h3, h2, rescale_eq_subst, subst_comp_subst_apply (hcX _) htw, subst_smul htw, subst_X htw,
    algebraMap_smul]

theorem twist_invPS (l : ℝ) {P : PowerSeries B} (hP : coeff 0 P = 1) :
    twist σ l (invPS P) = invPS (twist σ l P) := by
  have h1 : twist σ l P * twist σ l (invPS P) = 1 := by rw [← map_mul, mul_invPS hP, map_one]
  have h2 := mul_invPS' (P := twist σ l P) (by rw [coeff_zero_twist, hP, map_one])
  exact (left_inv_eq_right_inv h2 h1).symm

theorem twist_sqrtPS (l : ℝ) {P : PowerSeries B} (hP : coeff 0 P = 1) :
    twist σ l (sqrtPS P) = sqrtPS (twist σ l P) := by
  refine eq_sqrtPS (by rw [coeff_zero_twist, hP, map_one]) ?_ ?_
  · rw [← map_mul, sqrtPS_mul_self hP]
  · rw [coeff_zero_twist, coeff_zero_sqrtPS hP, map_one]

/-- A series scaling like `λ⁻¹` under the twist has a compositional inverse scaling like `λ⁻¹`. -/
theorem twist_cinv {l : ℝ} (hl : l ≠ 0) {s : PowerSeries B} (hs0 : constantCoeff s = 0)
    (hs1 : IsUnit (coeff 1 s)) (hT : twist σ l s = l⁻¹ • s) :
    twist σ l (cinv s) = l⁻¹ • cinv s := by
  obtain ⟨hw0, hsw, -⟩ := cinv_spec hs0 hs1
  have e := congrArg (twist σ l) hsw
  rw [twist_subst σ hl hw0, hT, twist_X σ l,
    subst_smul (HasSubst.of_constantCoeff_zero' (by
      rw [constantCoeff_smul', constantCoeff_twist, hw0, map_zero, smul_zero]))] at e
  have e' : subst (l • twist σ l (cinv s)) s = (X : PowerSeries B) := by
    have := congrArg (fun x : PowerSeries B => l • x) e
    simpa only [smul_smul, mul_inv_cancel₀ hl, one_smul] using this
  have hc := eq_cinv hs0 hs1 (by rw [constantCoeff_smul', constantCoeff_twist, hw0, map_zero,
    smul_zero]) e'
  calc twist σ l (cinv s) = l⁻¹ • (l • twist σ l (cinv s)) := by
        rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
    _ = l⁻¹ • cinv s := by rw [hc]

/-- The reverse initial-value solution is twist invariant when `ℛ` scales like `λ²`. -/
theorem twist_ivpSol {l : ℝ} (hl : l ≠ 0) {R : PowerSeries B} (hR : twist σ l R = l ^ 2 • R) :
    twist σ l (ivpSol R) = ivpSol R := by
  obtain ⟨hA, hA0, hA1⟩ := ivpSol_spec R
  refine formal_ivp_unique (Rs := R) ?_ hA ?_ ?_
  · have e := congrArg (twist σ l) hA
    rw [twist_derivative σ hl, twist_derivative σ hl, derivative_smul', smul_smul, map_neg,
      map_mul, hR, smul_mul_assoc, ← smul_neg] at e
    have := congrArg (fun x : PowerSeries B => (l * l)⁻¹ • x) e
    simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hl hl), one_smul, sq] using this
  · rw [coeff_zero_twist, hA0, map_one]
  · rw [coeff_twist, hA1, map_zero, smul_zero]

/-- **Grading equivariance of the forward pair map**: twist-invariant centered moments `(M, J)`
give a twist-invariant `φ` and a null datum `ℛ` scaling like `λ²`. -/
theorem twist_pairFwd {l : ℝ} (hl : l ≠ 0) {M J : PowerSeries B} (hM0 : coeff 0 M = 1)
    (hJ0 : coeff 0 J = 0) (hM1 : coeff 1 M = 0) (hTM : twist σ l M = M)
    (hTJ : twist σ l J = J) :
    twist σ l (pairFwd M J).1 = (pairFwd M J).1 ∧
      twist σ l (pairFwd M J).2 = l ^ 2 • (pairFwd M J).2 := by
  obtain ⟨hF0, hF1⟩ := momentF_centered hM0 hJ0 hM1
  set F := M ^ 2 + J ^ 2
  have hTF : twist σ l F = F := by simp only [F, map_add, map_pow, hTM, hTJ]
  set s := integPS (F ^ 2)
  have hs0 : constantCoeff s = 0 := constantCoeff_integPS _
  have hs1 := isUnit_coeff_one_integPS_sq hF0
  have hTs : twist σ l s = l⁻¹ • s := by rw [twist_integPS σ l, map_pow, hTF]
  have hTw := twist_cinv σ hl hs0 hs1 hTs
  obtain ⟨hw0, -, -⟩ := cinv_spec hs0 hs1
  have hlw : l • twist σ l (cinv s) = cinv s := by
    rw [hTw, smul_smul, mul_inv_cancel₀ hl, one_smul]
  refine ⟨?_, ?_⟩
  · show twist σ l (subst (cinv s) (J * invPS (sqrtPS F))) = subst (cinv s) (J * invPS (sqrtPS F))
    rw [twist_subst σ hl hw0, hlw, map_mul, hTJ, twist_invPS σ l (coeff_zero_sqrtPS hF0),
      twist_sqrtPS σ l hF0, hTF]
  · show twist σ l (nullFwd F) = l ^ 2 • nullFwd F
    have hFi := coeff_zero_invPS F
    have hI : twist σ l (nullIntegrand F (invPS F)) = l ^ 2 • nullIntegrand F (invPS F) := by
      simp only [nullIntegrand, map_mul, map_sub, map_pow, map_ofNat, twist_derivative σ hl,
        derivative_smul', hTF, twist_invPS σ l hF0]
      simp only [Algebra.smul_def, map_pow]
      ring
    rw [nullFwd, twist_subst σ hl hw0, hlw, hI,
      subst_smul (HasSubst.of_constantCoeff_zero' hw0)]

/-- **Grading equivariance of the reverse pair map**: a twist-invariant `φ` and a null datum `ℛ`
scaling like `λ²` give twist-invariant moments `(M, J)`. -/
theorem twist_pairBwd {l : ℝ} (hl : l ≠ 0) {φ R : PowerSeries B} (hφ0 : coeff 0 φ = 0)
    (hTφ : twist σ l φ = φ) (hTR : twist σ l R = l ^ 2 • R) :
    twist σ l (pairBwd φ R).1 = (pairBwd φ R).1 ∧ twist σ l (pairBwd φ R).2 = (pairBwd φ R).2 := by
  obtain ⟨-, hA0, -⟩ := ivpSol_spec R
  have hTA := twist_ivpSol σ hl hTR
  set A := ivpSol R
  set w := integPS (invPS A ^ 2)
  have hw0 : constantCoeff w = 0 := constantCoeff_integPS _
  have hw1 := isUnit_coeff_one_integPS_sq (coeff_zero_invPS A)
  have hTw : twist σ l w = l⁻¹ • w := by
    rw [twist_integPS σ l, map_pow, twist_invPS σ l hA0, hTA]
  have hTs := twist_cinv σ hl hw0 hw1 hTw
  obtain ⟨hs0, -, -⟩ := cinv_spec hw0 hw1
  have hls : l • twist σ l (cinv w) = cinv w := by
    rw [hTs, smul_smul, mul_inv_cancel₀ hl, one_smul]
  have hQ0 := coeff_zero_one_sub_sq hφ0
  refine ⟨?_, ?_⟩
  · show twist σ l (subst (cinv w) (sqrtPS A * sqrtPS (1 - φ ^ 2))) =
      subst (cinv w) (sqrtPS A * sqrtPS (1 - φ ^ 2))
    rw [twist_subst σ hl hs0, hls, map_mul, twist_sqrtPS σ l hA0, twist_sqrtPS σ l hQ0, hTA,
      map_sub, map_one, map_pow, hTφ]
  · show twist σ l (subst (cinv w) (sqrtPS A * φ)) = subst (cinv w) (sqrtPS A * φ)
    rw [twist_subst σ hl hs0, hls, map_mul, twist_sqrtPS σ l hA0, hTA, hTφ]

end Twist

/-! ### Convergence: both pair maps preserve the factorial class -/

namespace SeriesL1

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] [NormOneClass B] [CompleteSpace B]
  {r : ℝ}

open PowerSeries

theorem cf_sqrtOnePlus_zero {u : SeriesL1 B r} (hu : ‖u‖ < 1) (hu0 : cf u 0 = 0) :
    cf (sqrtOnePlus u) 0 = 1 := by
  have hs : Summable fun k => halfBinom k • u ^ k := (summable_sqrtTerm hu).of_norm
  rw [← cfL_apply, sqrtOnePlus, ContinuousLinearMap.map_tsum _ hs]
  simp only [map_smul, cfL_apply, cf_pow_zero, hu0]
  rw [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, smul_zero])]
  simp [halfBinom_zero]

/-- **The analytic square root has the formal square root as power series.** -/
theorem coeffPS_sqrtOnePlus {u : SeriesL1 B r} (hu : ‖u‖ < 1) (hu0 : cf u 0 = 0) :
    coeffPS (sqrtOnePlus u) = sqrtPS (coeffPS (1 + u)) := by
  refine eq_sqrtPS ?_ ?_ ?_
  · rw [coeff_coeffPS, cf_add, cf_one, hu0]; simp
  · rw [← map_mul, sqrtOnePlus_mul_self hu]
  · rw [coeff_coeffPS, cf_sqrtOnePlus_zero hu hu0]

theorem coeffPS_invSqrtOnePlus {u : SeriesL1 B r} (hu : ‖u‖ ≤ 1 / 2) (hu0 : cf u 0 = 0) :
    coeffPS (invSqrtOnePlus u) = invPS (sqrtPS (coeffPS (1 + u))) := by
  rw [invSqrtOnePlus, coeffPS_ninv ((norm_sqrtOnePlus_sub_one_le hu).trans_lt (by linarith))
    (cf_sqrtOnePlus_zero (by linarith) hu0), coeffPS_sqrtOnePlus (by linarith) hu0]

/-- **Convergence of `φ = (J F^{-1/2}) ∘ w`**: for `F(0) = 1` and `‖F - 1‖ ≤ 1/8` on the radius
`r`, the reparametrized current potential converges on the radius `r/16`. -/
theorem phiFwd_converges (hr : 0 < r) {F : SeriesL1 B r} (J : SeriesL1 B r) (hF0 : cf F 0 = 1)
    (hF : ‖F - 1‖ ≤ 1 / 8) :
    ∃ Φ : SeriesL1 B (r / 16), coeffPS Φ =
      PowerSeries.subst (cinv (integPS (coeffPS F ^ 2)))
        (coeffPS J * invPS (sqrtPS (coeffPS F))) := by
  set sS := integS (F * F)
  have hsS : coeffPS sS = integPS (coeffPS F ^ 2) := by
    refine eq_integPS ?_ (by rw [coeff_coeffPS, cf_integS_zero])
    rw [derivative_coeffPS_integS hr.ne', map_mul, sq]
  have hinv : InvData sS := by
    refine ⟨hr, cf_integS_zero _, ?_, ?_⟩
    · rw [cf_integS_succ hr.ne', cf_mul_zero, hF0]; simp
    · have e : sS - idS = integS (F * F - 1) := by rw [map_sub]; rfl
      rw [e]
      refine (norm_integS_le _).trans ?_
      have h := norm_sq_sub_one_le hF
      rw [abs_of_pos hr]
      nlinarith [norm_nonneg (F - 1)]
  obtain ⟨w, hw, hw0, hsw⟩ := exists_compInv hinv
  have hwc : coeffPS w = cinv (integPS (coeffPS F ^ 2)) := by
    rw [coeffPS_compInv hinv hw hw0 hsw, hsS]
  have hu0 : cf (F - 1) 0 = 0 := by rw [cf_sub, hF0, cf_one]; simp
  have hG : coeffPS (J * invSqrtOnePlus (F - 1)) = coeffPS J * invPS (sqrtPS (coeffPS F)) := by
    rw [map_mul, coeffPS_invSqrtOnePlus (by linarith) hu0, add_sub_cancel]
  refine ⟨compS (J * invSqrtOnePlus (F - 1)) w, ?_⟩
  rw [coeffPS_compS hr _ (hw.trans (by linarith)) hw0, hG, hwc]

/-- **Convergence of the reverse pair map**: for `r² ‖ℛ‖ ≤ 1/64`, `‖φ‖ ≤ 1/2` and `φ(0) = 0`,
both components of `(M, J) = (A^{1/2} (1 - φ²)^{1/2}, A^{1/2} φ) ∘ s` converge on `r/16`. -/
theorem pairBwd_converges (hr : 0 < r) {R Φ : SeriesL1 B r} (hR : r ^ 2 * ‖R‖ ≤ 1 / 64)
    (hΦ : ‖Φ‖ ≤ 1 / 2) (hΦ0 : cf Φ 0 = 0) :
    ∃ M J : SeriesL1 B (r / 16), coeffPS M = (pairBwd (coeffPS Φ) (coeffPS R)).1 ∧
      coeffPS J = (pairBwd (coeffPS Φ) (coeffPS R)).2 := by
  have hR2 : r ^ 2 * ‖R‖ ≤ 1 / 2 := hR.trans (by norm_num)
  set A := voltFix R hR2
  obtain ⟨hAode, hA0, hA1⟩ := voltFix_ode hr.ne' R hR2
  obtain ⟨hI, hI0, hI1⟩ := ivpSol_spec (coeffPS R)
  have hAc : coeffPS A = ivpSol (coeffPS R) :=
    formal_ivp_unique hAode hI (by rw [hA0, hI0]) (by rw [hA1, hI1])
  have hA1n : ‖A - 1‖ ≤ 1 / 32 := (norm_voltFix_sub_one_le R hR2).trans (by linarith)
  have hAc0 : cf A 0 = 1 := by rw [← coeff_coeffPS, hA0]
  set Ai := ninv (A - 1)
  have hAAi : A * Ai = 1 := by
    have h := one_add_mul_ninv (u := A - 1) (hA1n.trans_lt (by norm_num))
    rwa [add_sub_cancel] at h
  have hAic : coeffPS Ai = invPS (ivpSol (coeffPS R)) := by
    rw [coeffPS_ninv (hA1n.trans_lt (by norm_num)) hAc0, hAc]
  have hAi_norm : ‖Ai‖ ≤ 32 / 31 := by
    refine (norm_ninv_le (hA1n.trans_lt (by norm_num))).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hAi1 : ‖Ai - 1‖ ≤ 1 / 31 := by
    have e : Ai - 1 = -(Ai * (A - 1)) := by
      rw [mul_sub, mul_comm Ai A, hAAi]; ring
    rw [e, norm_neg]
    calc _ ≤ ‖Ai‖ * ‖A - 1‖ := norm_mul_le _ _
      _ ≤ 32 / 31 * (1 / 32) := mul_le_mul hAi_norm hA1n (norm_nonneg _) (by norm_num)
      _ = 1 / 31 := by norm_num
  set wS := integS (Ai * Ai)
  have hwS : coeffPS wS = integPS (invPS (ivpSol (coeffPS R)) ^ 2) := by
    refine eq_integPS ?_ (by rw [coeff_coeffPS, cf_integS_zero])
    rw [derivative_coeffPS_integS hr.ne', map_mul, hAic, sq]
  have hAi0 : cf Ai 0 = 1 := by
    have h := congrArg (fun x => cf x 0) hAAi
    simp only [cf_mul_zero, hAc0, one_mul, cf_one, ↓reduceIte] at h
    exact h
  have hinv : InvData wS := by
    refine ⟨hr, cf_integS_zero _, ?_, ?_⟩
    · rw [cf_integS_succ hr.ne', cf_mul_zero, hAi0]; simp
    · have e : wS - idS = integS (Ai * Ai - 1) := by rw [map_sub]; rfl
      rw [e]
      refine (norm_integS_le _).trans ?_
      have h := norm_sq_sub_one_le hAi1
      rw [abs_of_pos hr]
      nlinarith [norm_nonneg (Ai * Ai - 1)]
  obtain ⟨sS, hs, hs0, hws⟩ := exists_compInv hinv
  have hsc : coeffPS sS = cinv (integPS (invPS (ivpSol (coeffPS R)) ^ 2)) := by
    rw [coeffPS_compInv hinv hs hs0 hws, hwS]
  have hsr : ‖sS‖ ≤ r := hs.trans (by linarith)
  have hu0 : cf (A - 1) 0 = 0 := by rw [cf_sub, hAc0, cf_one]; simp
  have hG : coeffPS (sqrtOnePlus (A - 1)) = sqrtPS (ivpSol (coeffPS R)) := by
    rw [coeffPS_sqrtOnePlus (hA1n.trans_lt (by norm_num)) hu0, add_sub_cancel, hAc]
  have hq : ‖-(Φ * Φ)‖ < 1 := by
    rw [norm_neg]
    calc ‖Φ * Φ‖ ≤ ‖Φ‖ * ‖Φ‖ := norm_mul_le _ _
      _ ≤ 1 / 2 * (1 / 2) := mul_le_mul hΦ hΦ (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  have hq0 : cf (-(Φ * Φ)) 0 = 0 := by rw [cf_neg, cf_mul_zero, hΦ0, mul_zero, neg_zero]
  have hQ : coeffPS (sqrtOnePlus (-(Φ * Φ))) = sqrtPS (1 - coeffPS Φ ^ 2) := by
    rw [coeffPS_sqrtOnePlus hq hq0]
    congr 1
    simp only [map_add, map_one, map_neg, map_mul, sq, sub_eq_add_neg]
  refine ⟨compS (sqrtOnePlus (A - 1) * sqrtOnePlus (-(Φ * Φ))) sS,
    compS (sqrtOnePlus (A - 1) * Φ) sS, ?_, ?_⟩
  · rw [coeffPS_compS hr _ hsr hs0, map_mul, hG, hQ, hsc]; rfl
  · rw [coeffPS_compS hr _ hsr hs0, map_mul, hG, hsc]; rfl

omit [NormOneClass B] [CompleteSpace B] in
theorem restrS_sub_one {r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) (u : SeriesL1 B r) :
    restrS hr'.le hrr u - 1 = restrS hr'.le hrr (u - 1) := by
  refine coeffPS_injective hr'.ne' ?_
  rw [map_sub, map_one, coeffPS_restrS hr' hrr, coeffPS_restrS hr' hrr, map_sub, map_one]

omit [NormOneClass B] [CompleteSpace B] in
/-- A centered (`P(0) = 0`) factorial-class series is `1/8`-small on a small radius. -/
theorem exists_series_near_zero {P : PowerSeries B} (hP : FactClass (psJet P))
    (hP0 : PowerSeries.coeff 0 P = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : SeriesL1 B r, coeffPS u = P ∧ ‖u‖ ≤ 1 / 8 := by
  obtain ⟨r₀, hr₀, v, hv⟩ := (factClass_psJet_iff P).mp hP
  have h1 : FactClass (psJet (1 + P)) :=
    (factClass_psJet_iff _).mpr ⟨r₀, hr₀, 1 + v, by rw [map_add, map_one, hv]⟩
  obtain ⟨r, hr, u, hu, hu1⟩ := exists_series_near_one h1 (by rw [map_add, hP0]; simp)
  refine ⟨r, hr, u - 1, ?_, hu1⟩
  rw [map_sub, hu, map_one, add_sub_cancel_left]

/-- **Factorial class of the forward pair map**: centered factorial-class moments `(M, J)` give
factorial-class null data `(φ, ℛ)`. -/
theorem pairFwd_factClass {M J : PowerSeries B} (hM : FactClass (psJet M))
    (hJ : FactClass (psJet J)) (hM0 : coeff 0 M = 1) (hJ0 : coeff 0 J = 0)
    (hM1 : coeff 1 M = 0) :
    FactClass (psJet (pairFwd M J).1) ∧ FactClass (psJet (pairFwd M J).2) := by
  obtain ⟨hFf, hF0, hF1⟩ := nullF_factClass hM hJ hM0 hJ0 hM1
  refine ⟨?_, (prop_null_bijection (B := B)).1 _ hF0 hF1 hFf⟩
  obtain ⟨r₁, hr₁, u, hu, hu1⟩ := exists_series_near_one hFf hF0
  obtain ⟨r₂, hr₂, v, hv⟩ := (factClass_psJet_iff J).mp hJ
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  set F' := restrS hr.le (min_le_left _ _) u
  set J' := restrS hr.le (min_le_right _ _) v
  have hF'c : coeffPS F' = M ^ 2 + J ^ 2 := by rw [coeffPS_restrS hr, hu]
  have hJ'c : coeffPS J' = J := by rw [coeffPS_restrS hr, hv]
  have hF'0 : cf F' 0 = 1 := by rw [← coeff_coeffPS, hF'c, hF0]
  have hF'1 : ‖F' - 1‖ ≤ 1 / 8 := by
    rw [restrS_sub_one hr]; exact (norm_restrS_le _ _ _).trans hu1
  obtain ⟨Φ, hΦ⟩ := phiFwd_converges hr J' hF'0 hF'1
  rw [hF'c, hJ'c] at hΦ
  exact (factClass_psJet_iff _).mpr ⟨min r₁ r₂ / 16, by positivity, Φ, hΦ⟩

/-- **Factorial class of the reverse pair map**: factorial-class null data `(φ, ℛ)` with
`φ(0) = 0` give factorial-class moments `(M, J)`. -/
theorem pairBwd_factClass {φ R : PowerSeries B} (hφ : FactClass (psJet φ))
    (hR : FactClass (psJet R)) (hφ0 : coeff 0 φ = 0) :
    FactClass (psJet (pairBwd φ R).1) ∧ FactClass (psJet (pairBwd φ R).2) := by
  obtain ⟨r₁, hr₁, u, hu, hu1⟩ := exists_series_near_zero hφ hφ0
  obtain ⟨r₂, hr₂, v, hv, hv1⟩ := exists_series_small hR
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  set Φ := restrS hr.le (min_le_left _ _) u
  set R' := restrS hr.le (min_le_right _ _) v
  have hΦc : coeffPS Φ = φ := by rw [coeffPS_restrS hr, hu]
  have hR'c : coeffPS R' = R := by rw [coeffPS_restrS hr, hv]
  have hΦn : ‖Φ‖ ≤ 1 / 2 := (norm_restrS_le _ _ _).trans (hu1.trans (by norm_num))
  have hΦ0 : cf Φ 0 = 0 := by rw [← coeff_coeffPS, hΦc, hφ0]
  have hR'n : min r₁ r₂ ^ 2 * ‖R'‖ ≤ 1 / 64 := by
    refine le_trans ?_ hv1
    exact mul_le_mul (pow_le_pow_left₀ hr.le (min_le_right _ _) 2) (norm_restrS_le _ _ _)
      (norm_nonneg _) (by positivity)
  obtain ⟨M', J', hM', hJ'⟩ := pairBwd_converges hr hR'n hΦn hΦ0
  rw [hΦc, hR'c] at hM' hJ'
  exact ⟨(factClass_psJet_iff _).mpr ⟨min r₁ r₂ / 16, by positivity, M', hM'⟩,
    (factClass_psJet_iff _).mpr ⟨min r₁ r₂ / 16, by positivity, J', hJ'⟩⟩

/-- **Proposition 18 (`prop:null`), complete** (mass units `m = 1`): over every complete normed
commutative `ℝ`-algebra with `‖1‖ = 1`, the forward map `(M, J) ↦ (φ, ℛ)` and the reverse map
`(φ, ℛ) ↦ (M, J)` are mutually inverse bijections between centered factorial-class moment pairs
(`M(0) = 1`, `J(0) = 0`, `M'(0) = 0`) and factorial-class null data with `φ(0) = 0`. -/
theorem prop_null_pair_bijection :
    (∀ M J : PowerSeries B, coeff 0 M = 1 → coeff 0 J = 0 → coeff 1 M = 0 →
        FactClass (psJet M) → FactClass (psJet J) →
        FactClass (psJet (pairFwd M J).1) ∧ FactClass (psJet (pairFwd M J).2) ∧
          coeff 0 (pairFwd M J).1 = 0) ∧
      (∀ φ R : PowerSeries B, coeff 0 φ = 0 → FactClass (psJet φ) → FactClass (psJet R) →
        FactClass (psJet (pairBwd φ R).1) ∧ FactClass (psJet (pairBwd φ R).2) ∧
          coeff 0 (pairBwd φ R).1 = 1 ∧ coeff 0 (pairBwd φ R).2 = 0 ∧
          coeff 1 (pairBwd φ R).1 = 0) ∧
      (∀ M J : PowerSeries B, coeff 0 M = 1 → coeff 0 J = 0 → coeff 1 M = 0 →
        pairBwd (pairFwd M J).1 (pairFwd M J).2 = (M, J)) ∧
      (∀ φ R : PowerSeries B, coeff 0 φ = 0 → pairFwd (pairBwd φ R).1 (pairBwd φ R).2 = (φ, R)) :=
  ⟨fun _ _ hM0 hJ0 hM1 hM hJ =>
      ⟨(pairFwd_factClass hM hJ hM0 hJ0 hM1).1, (pairFwd_factClass hM hJ hM0 hJ0 hM1).2,
        pairFwd_spec hM0 hJ0 hM1⟩,
    fun _ R hφ0 hφ hR =>
      ⟨(pairBwd_factClass hφ hR hφ0).1, (pairBwd_factClass hφ hR hφ0).2, pairBwd_spec R hφ0⟩,
    fun _ _ hM0 hJ0 hM1 => pairBwd_pairFwd hM0 hJ0 hM1,
    fun _ R hφ0 => pairFwd_pairBwd R hφ0⟩

omit [NormOneClass B] [CompleteSpace B] in
theorem factClass_psJet_smul (c : ℝ) {P : PowerSeries B} (hP : FactClass (psJet P)) :
    FactClass (psJet (c • P)) := by
  obtain ⟨C, L, hL, h⟩ := hP
  refine ⟨|c| * C, L, hL, fun n => ?_⟩
  have e : psJet (c • P) n = c • psJet P n := by
    rw [psJet, psJet, coeff_smul, smul_comm]
  rw [e, norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h n) (abs_nonneg c)

/-- The forward pair map at mass `m ≠ 0`: `(M, J) ↦ (m φ̃, ℛ)` for `(φ̃, ℛ) = pairFwd (M/m, J/m)`,
i.e. `F = (M² + J²)/m²` and `φ = (J F^{-1/2}) ∘ w`. -/
noncomputable def pairFwdMass (m : ℝ) (M J : PowerSeries B) : PowerSeries B × PowerSeries B :=
  (m • (pairFwd (m⁻¹ • M) (m⁻¹ • J)).1, (pairFwd (m⁻¹ • M) (m⁻¹ • J)).2)

/-- The reverse pair map at mass `m ≠ 0`: `(M, J) = m (A^{1/2} (1 - φ²/m²)^{1/2}, A^{1/2} φ/m) ∘ s`,
which is `(A^{1/2} (m² - φ²)^{1/2}, A^{1/2} φ) ∘ s` for `m > 0`. -/
noncomputable def pairBwdMass (m : ℝ) (φ R : PowerSeries B) : PowerSeries B × PowerSeries B :=
  (m • (pairBwd (m⁻¹ • φ) R).1, m • (pairBwd (m⁻¹ • φ) R).2)

/-- **Proposition 18 at any nonzero mass** `M₀ = m ≠ 0` (either sign): the rescaled pair maps are
mutually inverse factorial-class bijections between moment pairs with `M(0) = m`, `J(0) = 0`,
`M'(0) = 0` and null data with `φ(0) = 0`. -/
theorem prop_null_pair_bijection_mass {m : ℝ} (hm : m ≠ 0) :
    (∀ M J : PowerSeries B, coeff 0 M = algebraMap ℝ B m → coeff 0 J = 0 → coeff 1 M = 0 →
        FactClass (psJet M) → FactClass (psJet J) →
        FactClass (psJet (pairFwdMass m M J).1) ∧ FactClass (psJet (pairFwdMass m M J).2) ∧
          coeff 0 (pairFwdMass m M J).1 = 0 ∧
          pairBwdMass m (pairFwdMass m M J).1 (pairFwdMass m M J).2 = (M, J)) ∧
      (∀ φ R : PowerSeries B, coeff 0 φ = 0 → FactClass (psJet φ) → FactClass (psJet R) →
        FactClass (psJet (pairBwdMass m φ R).1) ∧ FactClass (psJet (pairBwdMass m φ R).2) ∧
          coeff 0 (pairBwdMass m φ R).1 = algebraMap ℝ B m ∧ coeff 0 (pairBwdMass m φ R).2 = 0 ∧
          coeff 1 (pairBwdMass m φ R).1 = 0 ∧
          pairFwdMass m (pairBwdMass m φ R).1 (pairBwdMass m φ R).2 = (φ, R)) := by
  have hmm : ∀ X : PowerSeries B, m⁻¹ • m • X = X := fun X => by
    rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
  have hmm' : ∀ X : PowerSeries B, m • m⁻¹ • X = X := fun X => by
    rw [smul_smul, mul_inv_cancel₀ hm, one_smul]
  refine ⟨fun M J hM0 hJ0 hM1 hM hJ => ?_, fun φ R hφ0 hφ hR => ?_⟩
  · have hM0' : coeff 0 (m⁻¹ • M) = 1 := by
      rw [coeff_smul, hM0, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hm, map_one]
    have hJ0' : coeff 0 (m⁻¹ • J) = 0 := by rw [coeff_smul, hJ0, smul_zero]
    have hM1' : coeff 1 (m⁻¹ • M) = 0 := by rw [coeff_smul, hM1, smul_zero]
    obtain ⟨h1, h2⟩ := pairFwd_factClass (factClass_psJet_smul m⁻¹ hM)
      (factClass_psJet_smul m⁻¹ hJ) hM0' hJ0' hM1'
    refine ⟨factClass_psJet_smul m h1, h2, ?_, ?_⟩
    · rw [pairFwdMass, coeff_smul, pairFwd_spec hM0' hJ0' hM1', smul_zero]
    · simp only [pairBwdMass, pairFwdMass, hmm]
      rw [pairBwd_pairFwd hM0' hJ0' hM1', hmm', hmm']
  · have hφ0' : coeff 0 (m⁻¹ • φ) = 0 := by rw [coeff_smul, hφ0, smul_zero]
    obtain ⟨h1, h2⟩ := pairBwd_factClass (factClass_psJet_smul m⁻¹ hφ) hR hφ0'
    obtain ⟨h3, h4, h5⟩ := pairBwd_spec R hφ0'
    refine ⟨factClass_psJet_smul m h1, factClass_psJet_smul m h2, ?_, ?_, ?_, ?_⟩
    · rw [pairBwdMass, coeff_smul, h3, Algebra.algebraMap_eq_smul_one]
    · rw [pairBwdMass, coeff_smul, h4, smul_zero]
    · rw [pairBwdMass, coeff_smul, h5, smul_zero]
    · simp only [pairBwdMass, pairFwdMass, hmm]
      rw [pairFwd_pairBwd R hφ0', hmm']

end SeriesL1

/-! ### Specialization to the graded STF algebra `ℋ` and rank preservation -/

section STFRank

open PowerSeries SeriesL1

/-- The weighted series algebra over `ℋ` is a unital Banach algebra with product constant one. -/
theorem seriesL1_stfAlg_banach (r : ℝ) :
    CompleteSpace (SeriesL1 STFAlg r) ∧ ‖(1 : SeriesL1 STFAlg r)‖ = 1 ∧
      ∀ u v : SeriesL1 STFAlg r, ‖u * v‖ ≤ ‖u‖ * ‖v‖ :=
  ⟨inferInstance, norm_one, fun u v => norm_mul_le u v⟩

/-- A power series over `ℋ` with `Gₙ ∈ V_{n+d}` for every `n` (rank shift `d`). -/
def HasShift (d : ℕ) (G : PowerSeries STFAlg) : Prop := ∀ n, STFAlg.IsRank (n + d) (coeff n G)

/-- The rank twist `T G = σ_{1/2}(G(2w))`. -/
noncomputable abbrev rankTwist : PowerSeries STFAlg →+* PowerSeries STFAlg :=
  twist (STFAlg.grade (1 / 2) (by norm_num)) (1 / 2)

/-- **Rank shifts through the grading automorphisms**: `Gₙ ∈ V_{n+d}` for all `n` iff
`σ_{1/2}(G(2w)) = 2⁻ᵈ G`. -/
theorem hasShift_iff_twist (d : ℕ) (G : PowerSeries STFAlg) :
    HasShift d G ↔ rankTwist G = (1 / 2 : ℝ) ^ d • G := by
  simp only [HasShift, STFAlg.isRank_iff_grade]
  constructor
  · intro h
    ext n
    rw [coeff_twist, h n, coeff_smul, smul_smul]
    congr 1
    rw [pow_add, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · intro h n
    have e := congrArg (coeff n) h
    rw [coeff_twist, coeff_smul] at e
    have hc : ((1 / 2 : ℝ)⁻¹ ^ n) ≠ 0 := by positivity
    calc (STFAlg.grade (1 / 2) _) (coeff n G) =
          ((1 / 2 : ℝ)⁻¹ ^ n)⁻¹ • (((1 / 2 : ℝ)⁻¹ ^ n) • (STFAlg.grade (1 / 2) _) (coeff n G)) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = (1 / 2 : ℝ) ^ (n + d) • coeff n G := by
          rw [e, smul_smul, pow_add, inv_pow, inv_inv]

/-- **Rank preservation (Proposition 18)**: for centered moment pairs over `ℋ`, `Mₙ, Jₙ ∈ V_n` for
all `n` iff the null data satisfy `ψⱼ ∈ V_j` and `Ψ_{j+2} ∈ V_{j+2}` for all `j`. -/
theorem pair_rank_preservation {M J : PowerSeries STFAlg} (hM0 : coeff 0 M = 1)
    (hJ0 : coeff 0 J = 0) (hM1 : coeff 1 M = 0) :
    (HasShift 0 M ∧ HasShift 0 J) ↔
      (HasShift 0 (pairFwd M J).1 ∧ HasShift 2 (pairFwd M J).2) := by
  simp only [hasShift_iff_twist, pow_zero, one_smul]
  constructor
  · rintro ⟨hM, hJ⟩
    exact twist_pairFwd _ (by norm_num) hM0 hJ0 hM1 hM hJ
  · rintro ⟨hφ, hR⟩
    have h := twist_pairBwd _ (by norm_num) (pairFwd_spec hM0 hJ0 hM1) hφ hR
    rwa [pairBwd_pairFwd hM0 hJ0 hM1] at h

/-- **Rank preservation, reverse direction**: for null data over `ℋ` with `φ(0) = 0`. -/
theorem pair_rank_preservation_bwd {φ R : PowerSeries STFAlg} (hφ0 : coeff 0 φ = 0) :
    (HasShift 0 φ ∧ HasShift 2 R) ↔
      (HasShift 0 (pairBwd φ R).1 ∧ HasShift 0 (pairBwd φ R).2) := by
  obtain ⟨hM0, hJ0, hM1⟩ := pairBwd_spec R hφ0
  rw [pair_rank_preservation hM0 hJ0 hM1, pairFwd_pairBwd R hφ0]

/-- **Proposition 18 over `ℋ`, complete**: the forward and reverse pair maps are mutually inverse
bijections between centered factorial-class moment series with `Mₙ, Jₙ ∈ V_n` and factorial-class
null data with `ψ₀ = 0`, `ψⱼ ∈ V_j` and `Ψ_{j+2} ∈ V_{j+2}`. -/
theorem prop_null_stf_complete :
    (∀ M J : PowerSeries STFAlg, coeff 0 M = 1 → coeff 0 J = 0 → coeff 1 M = 0 →
        HasShift 0 M → HasShift 0 J → FactClass (psJet M) → FactClass (psJet J) →
        HasShift 0 (pairFwd M J).1 ∧ HasShift 2 (pairFwd M J).2 ∧
          FactClass (psJet (pairFwd M J).1) ∧ FactClass (psJet (pairFwd M J).2) ∧
          coeff 0 (pairFwd M J).1 = 0 ∧ pairBwd (pairFwd M J).1 (pairFwd M J).2 = (M, J)) ∧
      (∀ φ R : PowerSeries STFAlg, coeff 0 φ = 0 → HasShift 0 φ → HasShift 2 R →
        FactClass (psJet φ) → FactClass (psJet R) →
        HasShift 0 (pairBwd φ R).1 ∧ HasShift 0 (pairBwd φ R).2 ∧
          FactClass (psJet (pairBwd φ R).1) ∧ FactClass (psJet (pairBwd φ R).2) ∧
          coeff 0 (pairBwd φ R).1 = 1 ∧ coeff 0 (pairBwd φ R).2 = 0 ∧
          coeff 1 (pairBwd φ R).1 = 0 ∧ pairFwd (pairBwd φ R).1 (pairBwd φ R).2 = (φ, R)) := by
  refine ⟨fun M J hM0 hJ0 hM1 hSM hSJ hM hJ => ?_, fun φ R hφ0 hSφ hSR hφ hR => ?_⟩
  · obtain ⟨h1, h2⟩ := (pair_rank_preservation hM0 hJ0 hM1).mp ⟨hSM, hSJ⟩
    obtain ⟨h3, h4⟩ := pairFwd_factClass hM hJ hM0 hJ0 hM1
    exact ⟨h1, h2, h3, h4, pairFwd_spec hM0 hJ0 hM1, pairBwd_pairFwd hM0 hJ0 hM1⟩
  · obtain ⟨h1, h2⟩ := (pair_rank_preservation_bwd hφ0).mp ⟨hSφ, hSR⟩
    obtain ⟨h3, h4⟩ := pairBwd_factClass hφ hR hφ0
    obtain ⟨h5, h6, h7⟩ := pairBwd_spec R hφ0
    exact ⟨h1, h2, h3, h4, h5, h6, h7, pairFwd_pairBwd R hφ0⟩

/-! ### Moment lists as `ℋ`-valued generating series -/

/-- The `ℋ`-valued generating series `M(w) = Σ Mₙ wⁿ / n!` of a list of rank-`n` tensors. -/
noncomputable def momentSeries (T : (n : ℕ) → Tensor n) : PowerSeries STFAlg :=
  PowerSeries.mk fun n => ((n.factorial : ℝ))⁻¹ • STFAlg.single n (T n)

theorem psJet_momentSeries (T : (n : ℕ) → Tensor n) (n : ℕ) :
    psJet (momentSeries T) n = STFAlg.single n (T n) := by
  rw [psJet, momentSeries, coeff_mk, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]

theorem coeff_momentSeries (T : (n : ℕ) → Tensor n) (n : ℕ) :
    coeff n (momentSeries T) = ((n.factorial : ℝ))⁻¹ • STFAlg.single n (T n) := by
  rw [momentSeries, coeff_mk]

theorem hasShift_momentSeries (T : (n : ℕ) → Tensor n) : HasShift 0 (momentSeries T) :=
  fun n i hi => by
    rw [coeff_momentSeries, STFAlg.cmp_smul, STFAlg.isRank_single n (T n) i hi, smul_zero]

/-- **Factorial classes agree**: an STF moment list is of factorial class `‖Tₙ‖ ≤ C Lⁿ n!` iff its
`ℋ`-valued generating series has factorial-class jets. -/
theorem factClass_momentSeries_iff {T : (n : ℕ) → Tensor n} (hT : ∀ n, T n ∈ stf n) :
    FactClass (psJet (momentSeries T)) ↔ FactorialClass T := by
  simp only [FactClass, FactorialClass, FactorialBound, psJet_momentSeries,
    STFAlg.norm_single (hT _), abs_norm]
  constructor
  · rintro ⟨C, L, -, h⟩; exact ⟨C, L, h⟩
  · rintro ⟨C, L, h⟩
    refine ⟨|C|, |L|, abs_nonneg _, fun n => (h n).trans ?_⟩
    have hf : (0 : ℝ) ≤ n.factorial := by positivity
    have : C * L ^ n ≤ |C| * |L| ^ n := by
      rw [← abs_pow, ← abs_mul]; exact le_abs_self _
    nlinarith

theorem momentSeries_coeff_zero {T : (n : ℕ) → Tensor n} (h : T 0 = unitT) :
    coeff 0 (momentSeries T) = 1 := by
  rw [coeff_momentSeries, h, STFAlg.single_unitT]; simp

theorem momentSeries_coeff_eq_zero {T : (n : ℕ) → Tensor n} {n : ℕ} (h : T n = 0) :
    coeff n (momentSeries T) = 0 := by
  rw [coeff_momentSeries, h, STFAlg.single_zero, smul_zero]

/-- **Non-vacuity of Proposition 18 over `ℋ`: Kerr.** For every `a ≠ 0`, the Kerr moment series
`Mₙ + i Jₙ = (2n-1)!! (ia)ⁿ STF(dz^{⊗n})` (mass units) are centered, rank-graded and of factorial
class, and their null data `(φ, ℛ)` are rank-graded (`ψⱼ ∈ V_j`, `Ψ_{j+2} ∈ V_{j+2}`), of factorial
class, with `φ ≠ 0`, and are mapped back to the Kerr moments. -/
theorem prop_null_kerr_witness (a : ℝ) (ha : a ≠ 0) :
    HasShift 0 (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).1 ∧
      HasShift 2 (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).2 ∧
      FactClass (psJet (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).1) ∧
      FactClass (psJet (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).2) ∧
      (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).1 ≠ 0 ∧
      pairBwd (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).1
        (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).2 =
        (momentSeries (kerrM a), momentSeries (kerrJ a)) := by
  obtain ⟨hM0', hJ0', hM1', hJ1'⟩ := kerr_centered a ha
  have hM0 : coeff 0 (momentSeries (kerrM a)) = 1 :=
    momentSeries_coeff_zero (by rw [hM0']; rfl)
  have hJ0 : coeff 0 (momentSeries (kerrJ a)) = 0 := momentSeries_coeff_eq_zero hJ0'
  have hM1 : coeff 1 (momentSeries (kerrM a)) = 0 := momentSeries_coeff_eq_zero hM1'
  have hfM := (factClass_momentSeries_iff (fun n => (kerr_mem_stf a n).1)).mpr
    (factorialClass_kerr a).1
  have hfJ := (factClass_momentSeries_iff (fun n => (kerr_mem_stf a n).2)).mpr
    (factorialClass_kerr a).2
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := prop_null_stf_complete.1 _ _ hM0 hJ0 hM1
    (hasShift_momentSeries _) (hasShift_momentSeries _) hfM hfJ
  refine ⟨h1, h2, h3, h4, fun hφ => ?_, h6⟩
  have hJ := congrArg Prod.snd h6
  obtain ⟨hs0, -, -, -⟩ :=
    nullBwd_data (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).2
  have hs := HasSubst.of_constantCoeff_zero' hs0
  have h0 : subst (cinv (integPS (invPS (ivpSol
      (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).2) ^ 2)))
      (0 : PowerSeries STFAlg) = (0 : PowerSeries STFAlg) := by
    simpa using subst_smul hs (0 : ℝ) (1 : PowerSeries STFAlg)
  simp only [pairBwd, hφ, mul_zero, h0] at hJ
  have hJ1 := congrArg (coeff 1) hJ
  rw [map_zero, coeff_momentSeries] at hJ1
  exact STFAlg.single_ne_zero (kerr_mem_stf a 1).2 hJ1' (by simpa using hJ1.symm)

end STFRank

end StationaryEnds
