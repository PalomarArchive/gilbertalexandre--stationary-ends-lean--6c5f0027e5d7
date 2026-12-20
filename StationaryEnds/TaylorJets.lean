module

public import StationaryEnds.InnerContraction

/-!
# Taylor jets of evaluated series as iterated Fréchet derivatives

For every `g ∈ X_p` the evaluated function `evalX g` has the explicit power series
`jetSeries g` at the origin, whose `n`-th term contracts `(n!)⁻¹ jetAtZero n g` with
`v₁ ⊗ ⋯ ⊗ vₙ`, on the sup-norm ball of radius `1/8` (`hasFPowerSeriesOnBall_jetSeries`). With
Mathlib's formula for the iterated derivative of an analytic function, the library jet
`jetAtZero n g` is exactly the tensor of `n`-th coordinate derivatives of `evalX g` at `0`
(`taylorTensor_evalX`): `∂ᵢ₁ ⋯ ∂ᵢₙ (evalX g)(0) = (jetAtZero n g)ᵢ`.
-/

@[expose] public section

namespace StationaryEnds

open Finset XSpace

/-! ### Contraction of tensors with vectors -/

section Contraction

variable {n : ℕ}

/-- `T ↦ (v₁, …, vₙ) ↦ Σᵢ Tᵢ v₁(i₁) ⋯ vₙ(iₙ)` as a continuous multilinear map on `(ℝ³)ⁿ`. -/
noncomputable def tensorML (T : Tensor n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin 3 → ℝ) ℝ :=
  ∑ u : Fin n → Fin 3, T u • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (u k))

theorem tensorML_apply (T : Tensor n) (v : Fin n → Fin 3 → ℝ) :
    tensorML T v = ∑ u : Fin n → Fin 3, T u * ∏ k, v k (u k) := by
  simp [tensorML]

/-- The `ℓ¹` norm of the components of a tensor. -/
noncomputable def l1T (T : Tensor n) : ℝ := ∑ u, |T u|

theorem l1T_nonneg (T : Tensor n) : 0 ≤ l1T T := sum_nonneg fun _ _ => abs_nonneg _

theorem norm_tensorML_le (T : Tensor n) : ‖tensorML T‖ ≤ l1T T := by
  refine ContinuousMultilinearMap.opNorm_le_bound (l1T_nonneg T) fun v => ?_
  rw [tensorML_apply, Real.norm_eq_abs, l1T, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun k _ => ?_)) (abs_nonneg _)
  exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (v k) (u k))

theorem l1T_add_le (S T : Tensor n) : l1T (S + T) ≤ l1T S + l1T T := by
  rw [l1T, l1T, l1T, ← sum_add_distrib]
  exact sum_le_sum fun u _ => by simpa using abs_add_le (S u) (T u)

theorem l1T_smul (c : ℝ) (T : Tensor n) : l1T (c • T) = |c| * l1T T := by
  rw [l1T, l1T, mul_sum]
  exact sum_congr rfl fun u _ => by simp [abs_mul]

theorem l1T_sum_le {ι : Type*} (s : Finset ι) (T : ι → Tensor n) :
    l1T (∑ i ∈ s, T i) ≤ ∑ i ∈ s, l1T (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1T]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (l1T_add_le _ _).trans (add_le_add le_rfl ih)

theorem l1T_reindex {p q : ℕ} (e : Fin p ≃ Fin q) (T : Tensor p) : l1T (reindex e T) = l1T T :=
  sum_reindex e (fun j => |T j|)

theorem l1T_symz_le (T : Tensor n) : l1T (symz T) ≤ l1T T := by
  have hf : (0 : ℝ) < n.factorial := by positivity
  have h : ∀ u, |symz T u| ≤ ((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), |T (u ∘ σ)| :=
    fun u => by
      rw [symz_apply, abs_mul, abs_of_pos (inv_pos.mpr hf)]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_pos.mpr hf).le
  calc l1T (symz T) ≤ ∑ u, ((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), |T (u ∘ σ)| :=
        sum_le_sum fun u _ => h u
    _ = ((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∑ u, |T (u ∘ σ)| := by
        rw [← mul_sum, sum_comm]
    _ = ((n.factorial : ℝ))⁻¹ * ∑ _σ : Equiv.Perm (Fin n), l1T T := by
        congr 1
        exact sum_congr rfl fun σ _ => sum_reindex σ (fun j => |T j|)
    _ = l1T T := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hf.ne', one_mul]

theorem l1T_tprod {m : ℕ} (a : Tensor n) (b : Tensor m) : l1T (tprod a b) = l1T a * l1T b := by
  rw [l1T, sum_split, l1T, l1T, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [abs_mul]

theorem l1T_basisT (u : Fin n → Fin 3) : l1T (basisT u) = 1 := by
  simp [l1T, basisT_apply, apply_ite]

theorem l1T_delta2 : l1T delta2 = 3 := by
  rw [l1T, sum_fun_fin_two]
  simp [apply_ite]

theorem l1T_deltaPow : ∀ j : ℕ, l1T (deltaPow j) = 3 ^ j
  | 0 => by simp [l1T, deltaPow]
  | j + 1 => by rw [deltaPow, l1T_tprod, l1T_deltaPow j, l1T_delta2, pow_succ]

theorem l1T_rawJet (m : QIdx) : l1T (rawJet m) = 3 ^ m.2 := by
  have h := l1T_tprod (basisT (xword m.1)) (deltaPow m.2)
  rw [l1T_basisT, l1T_deltaPow, one_mul] at h
  exact h

theorem l1T_monoJet_le (n : ℕ) (m : QIdx) :
    l1T (((n.factorial : ℝ))⁻¹ • monoJet n m) ≤ 3 ^ m.2 := by
  unfold monoJet
  split_ifs with h
  · rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, l1T_reindex]
    exact (l1T_symz_le _).trans (l1T_rawJet m).le
  · simp [l1T]

end Contraction

/-! ### Polynomial evaluation of jets -/

section Evaluation

variable {n : ℕ}

theorem tensorML_diag_eq_eval (T : Tensor n) (y : Fin 3 → ℝ) :
    tensorML T (fun _ => y) = MvPolynomial.eval y (wordPoly T) := by
  simp [tensorML_apply, wordPoly]

theorem wordPoly_basisT (u : Fin n → Fin 3) :
    wordPoly (basisT u) = ∏ k, (MvPolynomial.X (u k) : MvPolynomial (Fin 3) ℝ) := by
  simp [wordPoly, basisT_apply, ite_smul]

theorem wordPoly_deltaPow : ∀ j : ℕ, wordPoly (deltaPow j) = rsq ^ j
  | 0 => by
    have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty'
    simp [wordPoly, deltaPow, Finset.univ_unique]
  | j + 1 => by rw [deltaPow, wordPoly_tprod, wordPoly_deltaPow j, wordPoly_delta2, pow_succ]

theorem eval_rsq (y : Fin 3 → ℝ) : MvPolynomial.eval y rsq = radS y := by
  simp [rsq, sA, radS_eq_sum]

theorem eval_prod_xword (α : Fin 3 → ℕ) (y : Fin 3 → ℝ) :
    MvPolynomial.eval y (∏ k, (MvPolynomial.X (xword α k) : MvPolynomial (Fin 3) ℝ)) =
      ∏ i, y i ^ α i := by
  rw [prod_X_eq_monomial, MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _
    (fun _ => pow_zero _)]
  refine Fintype.prod_congr _ _ fun a => ?_
  rw [degFinsupp_apply]
  have h := wcount_xword_cast α (rfl : xdeg α = xdeg α) a
  simp only [Fin.cast_eq_self] at h
  rw [h]

theorem eval_wordPoly_rawJet (m : QIdx) (y : Fin 3 → ℝ) :
    MvPolynomial.eval y (wordPoly (rawJet m)) = mono y m := by
  have h := wordPoly_tprod (basisT (xword m.1)) (deltaPow m.2)
  rw [wordPoly_basisT, wordPoly_deltaPow] at h
  change MvPolynomial.eval y (wordPoly (tprod (basisT (xword m.1)) (deltaPow m.2))) = mono y m
  rw [h, map_mul, eval_prod_xword, map_pow, eval_rsq, mono]

theorem eval_wordPoly_monoJet (n : ℕ) (m : QIdx) (y : Fin 3 → ℝ) :
    MvPolynomial.eval y (wordPoly (((n.factorial : ℝ))⁻¹ • monoJet n m)) =
      if qDeg m = n then mono y m else 0 := by
  unfold monoJet
  split_ifs with h
  · rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, wordPoly_reindex, wordPoly_symz,
      eval_wordPoly_rawJet]
  · simp [wordPoly]

theorem wordPoly_sum {ι : Type*} (s : Finset ι) (T : ι → Tensor n) :
    wordPoly (∑ i ∈ s, T i) = ∑ i ∈ s, wordPoly (T i) := by
  simp only [wordPoly, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem wordPoly_smul (c : ℝ) (T : Tensor n) : wordPoly (c • T) = c • wordPoly T := by
  simp only [wordPoly, Finset.smul_sum, smul_smul]
  rfl

end Evaluation

/-! ### The power series of `evalX g` at the origin -/

section PowerSeries

variable {p : ℕ}

/-- The power series `Σₙ ⟨(n!)⁻¹ jetAtZero n g, v₁ ⊗ ⋯ ⊗ vₙ⟩` of `evalX g` at the origin. -/
noncomputable def jetSeries (g : XSpace p) : FormalMultilinearSeries ℝ (Fin 3 → ℝ) ℝ :=
  fun n => tensorML (((n.factorial : ℝ))⁻¹ • jetAtZero n g)

theorem jetSeries_diag (g : XSpace p) (n : ℕ) (y : Fin 3 → ℝ) :
    jetSeries g n (fun _ => y) = ∑ m ∈ degSet n, coeff g m * mono y m := by
  rw [jetSeries, tensorML_diag_eq_eval, jetAtZero_eq, smul_sum, wordPoly_sum, map_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [smul_comm, wordPoly_smul, MvPolynomial.smul_eval, eval_wordPoly_monoJet]
  simp only [mem_degSet.mp hm, ↓reduceIte]

theorem norm_jetSeries_le (g : XSpace p) (n : ℕ) :
    ‖jetSeries g n‖ ≤ ∑ m ∈ degSet n, |coeff g m| * 3 ^ m.2 := by
  refine (norm_tensorML_le _).trans ?_
  rw [jetAtZero_eq, smul_sum]
  refine (l1T_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [smul_comm, l1T_smul]
  exact mul_le_mul_of_nonneg_left (l1T_monoJet_le n m) (abs_nonneg _)

theorem three_pow_mul_le_idxWeight (m : QIdx) :
    (3 : ℝ) ^ m.2 * (1 / 8) ^ qDeg m ≤ idxWeight p m := by
  refine le_trans ?_ (inv_two_pow_le_idxWeight p m)
  obtain ⟨a, ha⟩ : ∃ a, a = m.1 0 + m.1 1 + m.1 2 := ⟨_, rfl⟩
  have hq : qDeg m = a + 2 * m.2 := by rw [ha]; rfl
  have e1 : (1 / 8 : ℝ) ^ qDeg m = (1 / 8) ^ a * ((1 / 8) ^ 2) ^ m.2 := by
    rw [hq, pow_add, pow_mul]
  have e2 : (1 / 2 : ℝ) ^ qDeg m = (1 / 2) ^ a * ((1 / 2) ^ 2) ^ m.2 := by
    rw [hq, pow_add, pow_mul]
  rw [e1, e2]
  have h1 : ((1 : ℝ) / 8) ^ a ≤ (1 / 2) ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (3 : ℝ) ^ m.2 * ((1 / 8) ^ 2) ^ m.2 ≤ ((1 / 2) ^ 2) ^ m.2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc (3 : ℝ) ^ m.2 * ((1 / 8) ^ a * ((1 / 8) ^ 2) ^ m.2)
      = (1 / 8) ^ a * ((3 : ℝ) ^ m.2 * ((1 / 8) ^ 2) ^ m.2) := by ring
    _ ≤ (1 / 2) ^ a * ((1 / 2) ^ 2) ^ m.2 := mul_le_mul h1 h2 (by positivity) (by positivity)

theorem norm_jetSeries_mul_le (g : XSpace p) (n : ℕ) :
    ‖jetSeries g n‖ * (1 / 8 : ℝ) ^ n ≤ ‖g‖ := by
  refine (mul_le_mul_of_nonneg_right (norm_jetSeries_le g n) (by positivity)).trans ?_
  rw [sum_mul]
  calc ∑ m ∈ degSet n, |coeff g m| * 3 ^ m.2 * (1 / 8 : ℝ) ^ n
      ≤ ∑ m ∈ degSet n, |coeff g m| * idxWeight p m := sum_le_sum fun m hm => by
        rw [mul_assoc, ← mem_degSet.mp hm]
        exact mul_le_mul_of_nonneg_left (three_pow_mul_le_idxWeight m) (abs_nonneg _)
    _ ≤ ∑' m, |coeff g m| * idxWeight p m :=
        (summable_coeff g).sum_le_tsum _ fun m _ => mul_nonneg (abs_nonneg _) (idxWeight_pos p m).le
    _ = ‖g‖ := (norm_eq_tsum g).symm

/-- The sup-norm radius `1/8`. -/
noncomputable def eighth : NNReal := 8⁻¹

theorem coe_eighth : ((eighth : NNReal) : ℝ) = 1 / 8 := by simp [eighth]

theorem inBox_of_norm_lt {y : Fin 3 → ℝ} (hy : ‖y‖ < 1 / 8) : InBox y := fun i =>
  ((Real.norm_eq_abs (y i)).symm.le.trans (norm_le_pi_norm y i)).trans (by linarith)

/-- **`evalX g` has the power series `jetSeries g` on the ball of radius `1/8`.** -/
theorem hasFPowerSeriesOnBall_jetSeries (g : XSpace p) :
    HasFPowerSeriesOnBall (evalX g) (jetSeries g) 0 (eighth : ENNReal) where
  r_le := (jetSeries g).le_radius_of_bound ‖g‖ fun n => by
    rw [coe_eighth]; exact norm_jetSeries_mul_le g n
  r_pos := by simp [eighth]
  hasSum := fun {y} hy => by
    rw [zero_add]
    have h1 : ‖y‖ₑ < (eighth : ENNReal) := by
      have := Metric.mem_eball.mp hy
      rwa [edist_zero_right] at this
    have h2 : ‖y‖₊ < eighth := by rwa [eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at h1
    have hy' : ‖y‖ < 1 / 8 := by rw [← coe_eighth]; exact_mod_cast h2
    have h := hasSum_radJet g (inBox_of_norm_lt hy')
    simp only [coeff_radJet, radCoeffL_apply] at h
    simpa only [jetSeries_diag] using h

theorem isSymm_jetAtZero (n : ℕ) (g : XSpace p) : IsSymm (jetAtZero n g) := by
  rw [jetAtZero_eq]
  intro σ i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun m _ => ?_
  unfold monoJet
  split_ifs with h
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [isSymm_reindex (finCongr h) (isSymm_symz _) σ i]
  · rfl

/-- **The library jet is the tensor of `n`-th coordinate derivatives at the origin:**
`∂ᵢ₁ ⋯ ∂ᵢₙ (evalX g)(0) = (jetAtZero n g)ᵢ`. -/
theorem iteratedFDeriv_evalX_basis (g : XSpace p) (n : ℕ) (i : Fin n → Fin 3) :
    iteratedFDeriv ℝ n (evalX g) 0 (fun k => Pi.single (i k) 1) = jetAtZero n g i := by
  rw [(hasFPowerSeriesOnBall_jetSeries g).iteratedFDeriv_eq_sum_of_completeSpace]
  have hσ : ∀ σ : Equiv.Perm (Fin n), jetSeries g n (fun k => Pi.single (i (σ k)) 1) =
      ((n.factorial : ℝ))⁻¹ * jetAtZero n g i := fun σ => by
    rw [jetSeries, tensorML_apply]
    have hprod : ∀ u : Fin n → Fin 3,
        ∏ k, (Pi.single (i (σ k)) (1 : ℝ) : Fin 3 → ℝ) (u k) = if u = i ∘ σ then 1 else 0 :=
      fun u => by
        split_ifs with hu
        · subst hu; simp
        · obtain ⟨k, hk⟩ : ∃ k, u k ≠ i (σ k) := by
            by_contra hall
            push Not at hall
            exact hu (funext hall)
          exact prod_eq_zero (mem_univ k) (by simp [hk])
    simp only [hprod, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [isSymm_jetAtZero n g σ i]
  simp only [hσ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end PowerSeries

/-! ### Non-vacuity -/

/-- The jet identity is non-vacuous: the evaluated monopole polynomial has value `1` at `0`. -/
theorem iteratedFDeriv_evalX_witness :
    ∃ g : XSpace 2, iteratedFDeriv ℝ 0 (evalX g) 0 (fun k => Pi.single (Fin.elim0 k : Fin 3) 1) = 1 := by
  refine ⟨stfPoly 0 unitTensor0, ?_⟩
  rw [iteratedFDeriv_evalX_basis _ 0 Fin.elim0, jetAtZero_stfPoly (fun _ _ => rfl)]
  rfl

end StationaryEnds
