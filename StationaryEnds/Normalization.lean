module

public import StationaryEnds.STF

/-!
# Normalization dictionary

* The Hansen recursion `P₀ = φ`, `P_{s+1} = C (D P_s - ½ s (2s - 1) R P_{s-1})` is linear in the
  potential, so reflecting the mass potential negates the whole moment sequence
  (`hansenSeq_linear`, `hansenSeq_neg`).
* The factorial class `|T_n| ≤ C Lⁿ n!` of (M1) is closed under rank-wise scalings `|c_n| ≤ Kⁿ⁺¹`
  (`factorialBound_scale`), under rank-wise linear isometries and under the action of `O(3)` on
  tensors (`rot_inner`, `norm_rot`, `factorialClass_rot`), which preserves the STF subspace and
  commutes with `stfProj` and `stfMul` (`rot_mem_stf`, `rot_stfProj`, `rot_stfMul`). The
  normalization by `n!` leaves the class (`factorial_rescale_leaves_class`).
* Hilbert–Schmidt versus max norm: `|T|_max ≤ |T|_HS ≤ (√3)ⁿ |T|_max` (`hs_max_equiv`).
-/

@[expose] public section

namespace StationaryEnds

open Finset

/-! ### The Hansen recursion -/

section Hansen

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The Hansen recursion, with `C` the STF projection, `D` the covariant derivative and `Rm`
multiplication by the Ricci tensor, all on a common graded space. -/
def hansenSeq (C D Rm : V →ₗ[ℚ] V) (φ : V) : ℕ → V
  | 0 => φ
  | 1 => C (D φ)
  | (s + 2) => C (D (hansenSeq C D Rm φ (s + 1)) -
      ((1 / 2 : ℚ) * ((s + 1 : ℕ) : ℚ) * (2 * ((s + 1 : ℕ) : ℚ) - 1)) • Rm (hansenSeq C D Rm φ s))

variable (C D Rm : V →ₗ[ℚ] V)

/-- The recursion holds uniformly for every `s`, including `s = 0`. -/
theorem hansenSeq_succ (φ : V) (s : ℕ) :
    hansenSeq C D Rm φ (s + 1) =
      C (D (hansenSeq C D Rm φ s) -
        ((1 / 2 : ℚ) * (s : ℚ) * (2 * (s : ℚ) - 1)) • Rm (hansenSeq C D Rm φ (s - 1))) := by
  rcases s with _ | s
  · simp [hansenSeq]
  · rfl

/-- The Hansen sequence is linear in the potential. -/
theorem hansenSeq_linear (a : ℚ) (φ ψ : V) (s : ℕ) :
    hansenSeq C D Rm (a • φ + ψ) s = a • hansenSeq C D Rm φ s + hansenSeq C D Rm ψ s := by
  suffices h : ∀ s, hansenSeq C D Rm (a • φ + ψ) s = a • hansenSeq C D Rm φ s +
      hansenSeq C D Rm ψ s ∧ hansenSeq C D Rm (a • φ + ψ) (s + 1) =
      a • hansenSeq C D Rm φ (s + 1) + hansenSeq C D Rm ψ (s + 1) from (h s).1
  intro s
  induction s with
  | zero => exact ⟨rfl, by simp [hansenSeq]⟩
  | succ s ih =>
    refine ⟨ih.2, ?_⟩
    change C (D (hansenSeq C D Rm (a • φ + ψ) (s + 1)) - _ • Rm (hansenSeq C D Rm (a • φ + ψ) s))
      = a • C (D (hansenSeq C D Rm φ (s + 1)) - _ • Rm (hansenSeq C D Rm φ s)) +
        C (D (hansenSeq C D Rm ψ (s + 1)) - _ • Rm (hansenSeq C D Rm ψ s))
    rw [ih.1, ih.2]
    simp only [map_add, map_smul, map_sub, smul_sub, smul_add, smul_comm a]
    abel

theorem hansenSeq_zero (s : ℕ) : hansenSeq C D Rm 0 s = 0 := by
  have h := hansenSeq_linear C D Rm 1 0 0 s
  simp only [smul_zero, add_zero, one_smul] at h
  exact left_eq_add.mp h

/-- **Sign equivariance**: reflecting the potential reflects every moment. -/
theorem hansenSeq_neg (φ : V) (s : ℕ) : hansenSeq C D Rm (-φ) s = -hansenSeq C D Rm φ s := by
  have h := hansenSeq_linear C D Rm (-1) φ 0 s
  simpa [hansenSeq_zero] using h

end Hansen

/-! ### The factorial class -/

/-- The growth class `|T n| ≤ C Lⁿ n!` of (M1). -/
def FactorialBound (T : ℕ → ℝ) : Prop :=
  ∃ C L : ℝ, ∀ n, |T n| ≤ C * L ^ n * n.factorial

/-- **Closure under exponential rank scalings** `|c n| ≤ K^(n+1)` (signs, homotheties, changes of
the Hessian normalization, units). -/
theorem factorialBound_scale {T c : ℕ → ℝ} {K : ℝ} (hT : FactorialBound T)
    (hc : ∀ n, |c n| ≤ K ^ (n + 1)) : FactorialBound (fun n => c n * T n) := by
  obtain ⟨C, L, h⟩ := hT
  refine ⟨C * K, K * L, fun n => ?_⟩
  have hK : 0 ≤ K ^ (n + 1) := (abs_nonneg _).trans (hc n)
  calc |c n * T n| = |c n| * |T n| := abs_mul _ _
    _ ≤ K ^ (n + 1) * (C * L ^ n * n.factorial) := mul_le_mul (hc n) (h n) (abs_nonneg _) hK
    _ = C * K * (K * L) ^ n * n.factorial := by ring

/-- **Equality of classes under invertible exponential scalings.** -/
theorem factorialBound_scale_iff {T c : ℕ → ℝ} {K : ℝ} (hc : ∀ n, |c n| ≤ K ^ (n + 1))
    (hc' : ∀ n, c n ≠ 0) (hcinv : ∀ n, |(c n)⁻¹| ≤ K ^ (n + 1)) :
    FactorialBound (fun n => c n * T n) ↔ FactorialBound T := by
  refine ⟨fun h => ?_, fun h => factorialBound_scale h hc⟩
  have := factorialBound_scale h hcinv
  simpa [← mul_assoc, inv_mul_cancel₀ (hc' _)] using this

/-- The class of a sequence of tensors, measured in the Hilbert norm. -/
def FactorialClass (T : (n : ℕ) → Tensor n) : Prop := FactorialBound (fun n => ‖T n‖)

/-- Closure (in both directions) under rank-wise linear isometries. -/
theorem factorialClass_isometry (T : (n : ℕ) → Tensor n)
    (R : (n : ℕ) → Tensor n →ₗᵢ[ℝ] Tensor n) :
    FactorialClass (fun n => R n (T n)) ↔ FactorialClass T := by
  simp [FactorialClass]

/-- The normalization by `n!` leaves the class: `n!` is in it, `(n!)²` is not. -/
theorem factorial_rescale_leaves_class :
    FactorialBound (fun n => (n.factorial : ℝ)) ∧
      ¬ FactorialBound (fun n => (n.factorial : ℝ) * n.factorial) := by
  refine ⟨⟨1, 1, fun n => by simp⟩, ?_⟩
  rintro ⟨C, L, h⟩
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (|L|)
  have hε : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 _ hε).exists
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 := h n
  rw [abs_of_nonneg (by positivity)] at h1
  have h2 : (n.factorial : ℝ) ≤ C * L ^ n := by
    have := (mul_le_mul_iff_left₀ hf).mp (by linarith : (n.factorial : ℝ) * n.factorial ≤
      C * L ^ n * n.factorial)
    exact this
  have h3 : C * L ^ n ≤ |C| * |L| ^ n := by
    rw [← abs_pow, ← abs_mul]; exact le_abs_self _
  have h4 : |L| ^ n < n.factorial / (|C| + 1) := by
    rw [div_lt_iff₀ hf] at hn
    rw [lt_div_iff₀ (by positivity)]
    calc |L| ^ n * (|C| + 1) = (|C| + 1) * |L| ^ n := by ring
      _ < (|C| + 1) * (1 / (|C| + 1) * n.factorial) := by
          exact mul_lt_mul_of_pos_left hn (by positivity)
      _ = n.factorial := by field_simp
  have h5 : |C| * |L| ^ n < n.factorial := by
    have hL : 0 ≤ |L| ^ n := by positivity
    calc |C| * |L| ^ n ≤ (|C| + 1) * |L| ^ n := by nlinarith
      _ < (|C| + 1) * (n.factorial / (|C| + 1)) := mul_lt_mul_of_pos_left h4 (by positivity)
      _ = n.factorial := by field_simp
  linarith

/-! ### Rotations of tensors -/

/-- The action of a `3 × 3` matrix on rank-`n` tensors. -/
def rot (R : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) : Tensor n :=
  WithLp.toLp 2 (fun i => ∑ j, (∏ k, R (i k) (j k)) * T j)

@[simp] lemma rot_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) (i : Fin n → Fin 3) :
    rot R T i = ∑ j, (∏ k, R (i k) (j k)) * T j := rfl

lemma rot_kernel (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (j l : Fin n → Fin 3) :
    ∑ i : Fin n → Fin 3, (∏ k, R (i k) (j k)) * ∏ k, R (i k) (l k) = if j = l then 1 else 0 := by
  have hδ : ∀ a b : Fin 3, ∑ c, R c a * R c b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hR a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [← Finset.prod_mul_distrib]
  have hpi := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin 3)))
    (fun k c => R c (j k) * R c (l k))).symm
  rw [Fintype.piFinset_univ] at hpi
  rw [hpi]
  simp_rw [hδ]
  by_cases h : j = l
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (mem_univ k) (by simp [hk])

/-- **Orthogonal matrices act isometrically on tensors of every rank.** -/
theorem rot_inner (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (S T : Tensor n) :
    inner ℝ (rot R S) (rot R T) = inner ℝ S T := by
  rw [tensor_inner_eq, tensor_inner_eq]
  have hsplit : ∀ i : Fin n → Fin 3, rot R S i * rot R T i =
      ∑ j, ∑ l, ((∏ k, R (i k) (j k)) * ∏ k, R (i k) (l k)) * (S j * T l) := fun i => by
    rw [rot_apply, rot_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, rot_kernel R hR]
  simp

theorem norm_rot (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (T : Tensor n) :
    ‖rot R T‖ = ‖T‖ := by
  have h : ‖rot R T‖ ^ 2 = ‖T‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rot_inner R hR]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- **Closure under `O(3)`** (in particular `SO(3)`) acting simultaneously in every rank. -/
theorem factorialClass_rot (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (T : (n : ℕ) → Tensor n) :
    FactorialClass (fun n => rot R (T n)) ↔ FactorialClass T := by
  simp [FactorialClass, norm_rot R hR]

/-- Matrix action distributes over tensor products in every pair of ranks. -/
theorem rot_tprod (R : Matrix (Fin 3) (Fin 3) ℝ) (a : Tensor n) (b : Tensor m) :
    rot R (tprod a b) = tprod (rot R a) (rot R b) := by
  ext I
  simp only [rot_apply, tprod_apply]
  rw [sum_split, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [append_comp_castAdd, append_comp_natAdd]
  have hprod : (∏ k : Fin (n + m), R (I k) (Fin.append j₁ j₂ k)) =
      (∏ k₁ : Fin n, R (I (Fin.castAdd m k₁)) (j₁ k₁)) *
        ∏ k₂ : Fin m, R (I (Fin.natAdd n k₂)) (j₂ k₂) := by
    rw [Fin.prod_univ_add]
    simp
  rw [hprod]
  simp only [Function.comp_apply]
  ring

lemma rot_adjoint (R : Matrix (Fin 3) (Fin 3) ℝ) (S T : Tensor n) :
    inner ℝ (rot R S) T = inner ℝ S (rot R.transpose T) := by
  rw [tensor_inner_eq, tensor_inner_eq]
  simp only [rot_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma rot_isSymm (R : Matrix (Fin 3) (Fin 3) ℝ) {T : Tensor n} (hT : IsSymm T) :
    IsSymm (rot R T) := by
  intro σ i
  simp only [rot_apply]
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl (Fin 3))) _ _ fun j => ?_
  have hj : (σ.arrowCongr (Equiv.refl (Fin 3))) j = j ∘ σ.symm := rfl
  rw [hj, hT σ.symm j]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun k => by simp

lemma rot_isTraceFree (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    {T : Tensor n} (hT : IsTraceFree T) : IsTraceFree (rot R T) := by
  have hδ : ∀ a b : Fin 3, ∑ c : Fin 3, R c a * R c b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hR a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  intro i p q hpq
  simp only [rot_apply]
  rw [Finset.sum_comm]
  set S : Finset (Fin n) := (univ.erase q).erase p
  have h_factor_sum : ∀ j : Fin n → Fin 3,
      (∑ c : Fin 3, (∏ k : Fin n, R (Function.update (Function.update i p c) q c k) (j k)) * T j) =
        ((∏ k ∈ S, R (i k) (j k)) * (if j q = j p then 1 else 0)) * T j := by
    intro j
    rw [← Finset.sum_mul]
    congr 1
    have hsplit : ∀ c : Fin 3,
        (∏ k : Fin n, R (Function.update (Function.update i p c) q c k) (j k)) =
          (∏ k ∈ S, R (i k) (j k)) * (R c (j q) * R c (j p)) := by
      intro c
      set g : Fin n → ℝ := fun k => R (Function.update (Function.update i p c) q c k) (j k)
      rw [← Finset.mul_prod_erase univ g (mem_univ q),
        ← Finset.mul_prod_erase (univ.erase q) g (mem_erase.mpr ⟨hpq, mem_univ p⟩)]
      have hq : g q = R c (j q) := by simp [g]
      have hp : g p = R c (j p) := by simp [g, hpq]
      have hS : ∏ k ∈ S, g k = ∏ k ∈ S, R (i k) (j k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkp : k ≠ p := (mem_erase.mp hk).1
        have hkq : k ≠ q := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [g, hkp, hkq]
      rw [hq, hp, hS]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, hδ]
  rw [Finset.sum_congr rfl fun j _ => h_factor_sum j]
  set F : (Fin n → Fin 3) → ℝ := fun j =>
    ((∏ k ∈ S, R (i k) (j k)) * (if j q = j p then 1 else 0)) * T j
  let τ : Fin 3 → (Fin n → Fin 3) → (Fin n → Fin 3) := fun a j =>
    Function.update (Function.update j p (j p + a)) q (j q + a)
  have hτ_inv : ∀ (a : Fin 3) (j : Fin n → Fin 3), τ (-a) (τ a j) = j := by
    intro a j
    funext k
    by_cases hkq : k = q
    · subst hkq; simp [τ]
    · by_cases hkp : k = p
      · subst hkp; simp [τ, hpq]
      · simp [τ, hkq, hkp]
  have hshift : ∀ a : Fin 3, ∑ j, F j = ∑ j, F (τ a j) := by
    intro a
    let ea : Equiv.Perm (Fin n → Fin 3) :=
      ⟨τ a, τ (-a), hτ_inv a, fun j => by simpa using hτ_inv (-a) j⟩
    exact (Equiv.sum_comp ea F).symm
  have h3 : (3 : ℝ) * ∑ j, F j = ∑ j, ∑ a : Fin 3, F (τ a j) := by
    have hc : ∑ _a : Fin 3, ∑ j, F j = (3 : ℝ) * ∑ j, F j := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← hc, Finset.sum_congr rfl fun a _ => hshift a, Finset.sum_comm]
  have hinner : ∀ j : Fin n → Fin 3, ∑ a : Fin 3, F (τ a j) = 0 := by
    intro j
    have hS : ∀ a : Fin 3, ∏ k ∈ S, R (i k) (τ a j k) = ∏ k ∈ S, R (i k) (j k) := by
      intro a
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkp : k ≠ p := (mem_erase.mp hk).1
      have hkq : k ≠ q := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [τ, hkp, hkq]
    have hqp_eq : ∀ a : Fin 3, (τ a j q = τ a j p) ↔ (j q = j p) := by
      intro a
      simp [τ, hpq]
    by_cases hqp : j q = j p
    · have hterm : ∀ a : Fin 3, F (τ a j) =
          (∏ k ∈ S, R (i k) (j k)) *
            T (Function.update (Function.update j p (j p + a)) q (j p + a)) := by
        intro a
        have hcond : τ a j q = τ a j p := (hqp_eq a).mpr hqp
        simp only [F, hS a, hcond, ↓reduceIte, mul_one]
        simp [τ, hqp]
      simp_rw [hterm, ← Finset.mul_sum]
      have htr : ∑ a : Fin 3,
          T (Function.update (Function.update j p (j p + a)) q (j p + a)) = 0 :=
        (Equiv.sum_comp (Equiv.addLeft (j p))
          (fun c => T (Function.update (Function.update j p c) q c))).trans (hT j p q hpq)
      rw [htr, mul_zero]
    · refine Finset.sum_eq_zero fun a _ => ?_
      have hcond : ¬ (τ a j q = τ a j p) := mt (hqp_eq a).mp hqp
      simp only [F, hcond, ↓reduceIte, mul_zero, zero_mul]
  simp_rw [hinner, Finset.sum_const_zero] at h3
  linarith

/-- Orthogonal matrices preserve the STF subspace in every rank. -/
theorem rot_mem_stf (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    {T : Tensor n} (hT : T ∈ stf n) : rot R T ∈ stf n :=
  ⟨rot_isSymm R hT.1, rot_isTraceFree R hR hT.2⟩

/-- Orthogonal matrices commute with the orthogonal STF projection in every rank. -/
theorem rot_stfProj (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (T : Tensor n) :
    rot R (stfProj n T) = stfProj n (rot R T) := by
  have hRT : R.transpose.transpose * R.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hR
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (rot_mem_stf R hR (stfProj_mem T)) fun w hw => ?_
  rw [inner_sub_left, rot_adjoint, rot_adjoint, ← inner_sub_left]
  have hw' : rot R.transpose w ∈ stf n := rot_mem_stf R.transpose hRT hw
  rw [← stfProj_of_mem hw', ← inner_stfProj, map_sub, stfProj_idem, sub_self, inner_zero_left]

/-- Orthogonal matrices act by algebra homomorphisms on the STF product. -/
theorem rot_stfMul (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (a : Tensor n) (b : Tensor m) :
    rot R (stfMul a b) = stfMul (rot R a) (rot R b) := by
  unfold stfMul
  rw [rot_stfProj R hR, rot_tprod]

/-! ### Hilbert–Schmidt versus max norm -/

theorem abs_le_norm (T : Tensor n) (i : Fin n → Fin 3) : |T i| ≤ ‖T‖ := by
  have h : |T i| ^ 2 ≤ ‖T‖ ^ 2 := by
    rw [tensor_norm_sq, sq_abs]
    exact Finset.single_le_sum (f := fun j => T j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_le_of_abs_le (T : Tensor n) {M : ℝ} (hM : ∀ i, |T i| ≤ M) :
    ‖T‖ ≤ Real.sqrt 3 ^ n * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 0))
  have h : ‖T‖ ^ 2 ≤ (Real.sqrt 3 ^ n * M) ^ 2 := by
    rw [tensor_norm_sq, mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    calc ∑ i, T i ^ 2 ≤ ∑ _i : Fin n → Fin 3, M ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
      _ = 3 ^ n * M ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- **Hilbert–Schmidt versus max norm**: `|T|_max ≤ |T|_HS ≤ (√3)ⁿ |T|_max`, where the max norm is
the sup norm of the component function `(Fin n → Fin 3) → ℝ`. -/
theorem hs_max_equiv (T : Tensor n) :
    ‖T.ofLp‖ ≤ ‖T‖ ∧ ‖T‖ ≤ Real.sqrt 3 ^ n * ‖T.ofLp‖ := by
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_, ?_⟩
  · rw [Real.norm_eq_abs]; exact abs_le_norm T i
  · refine norm_le_of_abs_le T fun i => ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm T.ofLp i

end StationaryEnds
