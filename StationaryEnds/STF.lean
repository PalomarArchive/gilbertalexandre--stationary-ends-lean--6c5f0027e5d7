module

public import Mathlib

/-!
# The STF tensor algebra

Rank-`n` real tensors on three-space are modelled as `EuclideanSpace ℝ (Fin n → Fin 3)`, so the
norm is the Hilbert (Frobenius) norm in an orthonormal frame. The product of the paper is the
ordinary tensor product followed by the orthogonal projection onto the subspace of symmetric
trace-free (STF) tensors. This file proves:

* `norm_tprod`: `‖a ⊗ b‖ = ‖a‖ * ‖b‖`;
* the permutation-average symmetrizer is idempotent and self-adjoint, and the STF projection
  absorbs it (`symz_symz`, `inner_symz`, `stfProj_symz`);
* `norm_stfMul_le`: `‖stfMul a b‖ ≤ ‖a‖ * ‖b‖`;
* the insertion lemmas `stfMul_stfProj_left`, `stfMul_stfProj_right`, commutativity
  `stfMul_comm` and associativity `stfMul_assoc` (up to the canonical identification of the
  index sets `Fin (n + m)` and `Fin (m + n)`, resp. `Fin (n + m + k)` and `Fin (n + (m + k))`);
* the `ℓ¹` convolution bound `l1_norm_gmul_le` for the graded product over `Finset.antidiagonal`;
* the abstract projected-derivation Leibniz rule `projected_leibniz` and its iterated binomial
  form `projected_leibniz_iterate`: no commutator terms appear.
-/

@[expose] public section

namespace StationaryEnds

open Finset

/-- Real tensors of rank `n` on three-space with the Hilbert norm. -/
abbrev Tensor (n : ℕ) := EuclideanSpace ℝ (Fin n → Fin 3)

variable {n m k : ℕ}

lemma tensor_inner_eq (x y : Tensor n) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma tensor_norm_sq (x : Tensor n) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

/-- Tensor product of a rank-`n` and a rank-`m` tensor. -/
def tprod (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  WithLp.toLp 2 (fun i => a (i ∘ Fin.castAdd m) * b (i ∘ Fin.natAdd n))

@[simp] lemma tprod_apply (a : Tensor n) (b : Tensor m) (i : Fin (n + m) → Fin 3) :
    tprod a b i = a (i ∘ Fin.castAdd m) * b (i ∘ Fin.natAdd n) := rfl

@[simp] lemma append_comp_castAdd (i : Fin n → Fin 3) (j : Fin m → Fin 3) :
    Fin.append i j ∘ Fin.castAdd m = i := by
  funext x; simp

@[simp] lemma append_comp_natAdd (i : Fin n → Fin 3) (j : Fin m → Fin 3) :
    Fin.append i j ∘ Fin.natAdd n = j := by
  funext x; simp

/-- Splitting a sum over multi-indices of rank `n + m`. -/
lemma sum_split {M : Type*} [AddCommMonoid M] (f : (Fin (n + m) → Fin 3) → M) :
    ∑ I, f I = ∑ i : Fin n → Fin 3, ∑ j : Fin m → Fin 3, f (Fin.append i j) := by
  rw [← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Norm multiplicativity** of the tensor product. -/
theorem norm_tprod (a : Tensor n) (b : Tensor m) : ‖tprod a b‖ = ‖a‖ * ‖b‖ := by
  have h : ‖tprod a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, tensor_norm_sq, tensor_norm_sq, tensor_norm_sq, sum_split, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [mul_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-! ### Reindexing of slots -/

/-- Relabel the slots of a tensor along an equivalence of slot sets. -/
def reindex {p q : ℕ} (e : Fin p ≃ Fin q) (T : Tensor p) : Tensor q :=
  WithLp.toLp 2 (fun i => T (i ∘ e))

@[simp] lemma reindex_apply {p q : ℕ} (e : Fin p ≃ Fin q) (T : Tensor p) (i : Fin q → Fin 3) :
    reindex e T i = T (i ∘ e) := rfl

lemma sum_reindex {p q : ℕ} {M : Type*} [AddCommMonoid M] (e : Fin p ≃ Fin q)
    (f : (Fin p → Fin 3) → M) : ∑ i : Fin q → Fin 3, f (i ∘ e) = ∑ j, f j :=
  Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ (fun i => by
    congr 1)

lemma inner_reindex {p q : ℕ} (e : Fin p ≃ Fin q) (x : Tensor p) (v : Tensor q) :
    inner ℝ (reindex e x) v = inner ℝ x (reindex e.symm v) := by
  rw [tensor_inner_eq, tensor_inner_eq]
  have := sum_reindex e (fun j => x j * v (j ∘ e.symm))
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
  simpa using this

/-- Relabelling slots is an isometry. -/
theorem norm_reindex {p q : ℕ} (e : Fin p ≃ Fin q) (x : Tensor p) : ‖reindex e x‖ = ‖x‖ := by
  have h : ‖reindex e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [tensor_norm_sq, tensor_norm_sq]
    exact sum_reindex e (fun j => x j ^ 2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-! ### Symmetric and trace-free tensors -/

/-- Invariance under every permutation of the slots. -/
def IsSymm (T : Tensor n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n → Fin 3), T (i ∘ σ) = T i

/-- Vanishing of the metric trace over every pair of distinct slots. -/
def IsTraceFree (T : Tensor n) : Prop :=
  ∀ (i : Fin n → Fin 3) (p q : Fin n), p ≠ q →
    ∑ c : Fin 3, T (Function.update (Function.update i p c) q c) = 0

/-- The subspace of symmetric trace-free tensors of rank `n`. -/
def stf (n : ℕ) : Submodule ℝ (Tensor n) where
  carrier := {T | IsSymm T ∧ IsTraceFree T}
  add_mem' := by
    rintro S T ⟨hS, hS'⟩ ⟨hT, hT'⟩
    refine ⟨fun σ i => ?_, fun i p q hpq => ?_⟩
    · simp [hS σ i, hT σ i]
    · simp [Finset.sum_add_distrib, hS' i p q hpq, hT' i p q hpq]
  zero_mem' := ⟨fun σ i => by simp, fun i p q _ => by simp⟩
  smul_mem' := by
    rintro c T ⟨hT, hT'⟩
    refine ⟨fun σ i => ?_, fun i p q hpq => ?_⟩
    · simp [hT σ i]
    · simp [← Finset.mul_sum, hT' i p q hpq]

lemma mem_stf {T : Tensor n} : T ∈ stf n ↔ IsSymm T ∧ IsTraceFree T := Iff.rfl

/-- The orthogonal (Hermitian) projection onto the STF subspace. -/
noncomputable def stfProj (n : ℕ) : Tensor n →L[ℝ] Tensor n := (stf n).starProjection

lemma stfProj_mem (x : Tensor n) : stfProj n x ∈ stf n :=
  (stf n).starProjection_apply_mem x

lemma stfProj_of_mem {v : Tensor n} (hv : v ∈ stf n) : stfProj n v = v :=
  (Submodule.starProjection_eq_self_iff).mpr hv

/-- The STF projection is idempotent. -/
theorem stfProj_idem (x : Tensor n) : stfProj n (stfProj n x) = stfProj n x :=
  (Submodule.starProjection_eq_self_iff).mpr (stfProj_mem x)

/-- The STF projection is self-adjoint. -/
theorem inner_stfProj (x y : Tensor n) :
    inner ℝ (stfProj n x) y = inner ℝ x (stfProj n y) :=
  Submodule.inner_starProjection_left_eq_right _ x y

/-- The projection does not increase the Hilbert norm. -/
theorem norm_stfProj_le (x : Tensor n) : ‖stfProj n x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le _ x

/-- Two tensors with the same pairings against all STF tensors have the same projection. -/
lemma stfProj_eq_of_inner {x y : Tensor n} (h : ∀ v ∈ stf n, inner ℝ x v = inner ℝ y v) :
    stfProj n x = stfProj n y := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (stfProj_mem y) fun w hw => ?_
  rw [inner_sub_left, h w hw, inner_stfProj, stfProj_of_mem hw, sub_self]

lemma reindex_perm_of_mem {σ : Equiv.Perm (Fin n)} {v : Tensor n} (hv : v ∈ stf n) :
    reindex σ v = v := by
  ext i
  exact hv.1 σ i

/-- The STF projection commutes with every relabelling of slots. -/
theorem stfProj_reindex {p q : ℕ} (e : Fin p ≃ Fin q) (x : Tensor p) :
    stfProj q (reindex e x) = reindex e (stfProj p x) := by
  obtain rfl : p = q := by simpa using Fintype.card_congr e
  rw [reindex_perm_of_mem (stfProj_mem x)]
  refine stfProj_eq_of_inner fun v hv => ?_
  rw [inner_reindex, reindex_perm_of_mem hv]

/-! ### The symmetrizer -/

/-- Average over all permutations of the slots. -/
noncomputable def symz (T : Tensor n) : Tensor n :=
  WithLp.toLp 2 (fun i => ((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), T (i ∘ σ))

@[simp] lemma symz_apply (T : Tensor n) (i : Fin n → Fin 3) :
    symz T i = ((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), T (i ∘ σ) := rfl

lemma card_perm_fin : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
  simp [Fintype.card_perm]

/-- The symmetrizer is idempotent. -/
theorem symz_symz (T : Tensor n) : symz (symz T) = symz T := by
  ext i
  simp only [symz_apply]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ τ : Equiv.Perm (Fin n), T (i ∘ σ ∘ τ) = ∑ ρ : Equiv.Perm (Fin n), T (i ∘ ρ) := by
    intro σ
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => by simp)
  simp_rw [Function.comp_assoc, ← Finset.mul_sum, hinner, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_perm_fin]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The symmetrizer is self-adjoint. -/
theorem inner_symz (S T : Tensor n) : inner ℝ (symz S) T = inner ℝ S (symz T) := by
  rw [tensor_inner_eq, tensor_inner_eq]
  simp only [symz_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n → Fin 3, S (i ∘ σ) * T i = ∑ j : Fin n → Fin 3, S j * T (j ∘ σ.symm) := by
    intro σ
    rw [← sum_reindex σ (fun j => S j * T (j ∘ σ.symm))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Function.comp_assoc]
  calc ∑ σ : Equiv.Perm (Fin n), ∑ i, (n.factorial : ℝ)⁻¹ * S (i ∘ σ) * T i
      = ∑ σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * ∑ j, S j * T (j ∘ σ.symm) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← key, Finset.mul_sum]
        simp [mul_assoc]
    _ = ∑ j, ∑ σ : Equiv.Perm (Fin n), S j * ((n.factorial : ℝ)⁻¹ * T (j ∘ σ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun σ => by
          simp [Equiv.Perm.inv_def]; ring)

/-- The symmetrizer fixes symmetric tensors. -/
theorem symz_of_isSymm {T : Tensor n} (hT : IsSymm T) : symz T = T := by
  ext i
  simp only [symz_apply, hT _ i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The image of the symmetrizer is symmetric. -/
theorem isSymm_symz (T : Tensor n) : IsSymm (symz T) := by
  intro σ i
  simp only [symz_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => by simp [Function.comp_assoc])

/-- The STF projection factors through the symmetrizer: STF is the composite of two orthogonal
projections. -/
theorem stfProj_symz (T : Tensor n) : stfProj n (symz T) = stfProj n T := by
  refine stfProj_eq_of_inner fun v hv => ?_
  rw [inner_symz, symz_of_isSymm hv.1]

/-! ### Contraction and insertion -/

/-- Contraction of the last `m` slots of `v` against `b`. -/
def contrR (v : Tensor (n + m)) (b : Tensor m) : Tensor n :=
  WithLp.toLp 2 (fun i => ∑ j, v (Fin.append i j) * b j)

@[simp] lemma contrR_apply (v : Tensor (n + m)) (b : Tensor m) (i : Fin n → Fin 3) :
    contrR v b i = ∑ j, v (Fin.append i j) * b j := rfl

lemma inner_tprod (a : Tensor n) (b : Tensor m) (v : Tensor (n + m)) :
    inner ℝ (tprod a b) v = inner ℝ a (contrR v b) := by
  rw [tensor_inner_eq, tensor_inner_eq, sum_split]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contrR_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tprod_apply, append_comp_castAdd, append_comp_natAdd]
  ring

/-- Extension of a permutation of the first `n` slots to `n + m` slots. -/
def extPerm (σ : Equiv.Perm (Fin n)) (m : ℕ) : Equiv.Perm (Fin (n + m)) :=
  finSumFinEquiv.symm.trans ((σ.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv)

lemma append_comp_perm (σ : Equiv.Perm (Fin n)) (i : Fin n → Fin 3) (j : Fin m → Fin 3) :
    Fin.append (i ∘ σ) j = Fin.append i j ∘ extPerm σ m := by
  funext x
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x <;> simp [extPerm]

lemma append_update (i : Fin n → Fin 3) (j : Fin m → Fin 3) (p : Fin n) (c : Fin 3) :
    Fin.append (Function.update i p c) j = Function.update (Fin.append i j) (Fin.castAdd m p) c := by
  funext x
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · by_cases h : x = p
    · subst h; simp
    · have h' : Fin.castAdd m x ≠ Fin.castAdd m p := fun e => h (Fin.castAdd_inj.mp e)
      simp [Function.update_of_ne h, Function.update_of_ne h']
  · have h' : Fin.natAdd n x ≠ Fin.castAdd m p := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp [Function.update_of_ne h']

/-- Contracting an STF tensor against anything leaves an STF tensor. -/
theorem contrR_mem {v : Tensor (n + m)} (hv : v ∈ stf (n + m)) (b : Tensor m) :
    contrR v b ∈ stf n := by
  refine ⟨fun σ i => ?_, fun i p q hpq => ?_⟩
  · simp only [contrR_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [append_comp_perm, hv.1]
  · simp only [contrR_apply]
    rw [Finset.sum_comm]
    have hpq' : Fin.castAdd m p ≠ Fin.castAdd m q := fun e => hpq (Fin.castAdd_inj.mp e)
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul]
    simp_rw [append_update]
    rw [hv.2 _ _ _ hpq', zero_mul]

/-- The STF product. -/
noncomputable def stfMul (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  stfProj (n + m) (tprod a b)

/-- **Submultiplicativity** of the STF product, with constant one in every rank. -/
theorem norm_stfMul_le (a : Tensor n) (b : Tensor m) : ‖stfMul a b‖ ≤ ‖a‖ * ‖b‖ :=
  (norm_stfProj_le _).trans_eq (norm_tprod a b)

/-- STF product of STF tensors lands in the STF subspace. -/
theorem stfMul_mem (a : Tensor n) (b : Tensor m) : stfMul a b ∈ stf (n + m) := stfProj_mem _

/-- Left insertion: projecting a factor first makes no difference. -/
theorem stfMul_stfProj_left (a : Tensor n) (b : Tensor m) :
    stfMul (stfProj n a) b = stfMul a b := by
  refine stfProj_eq_of_inner fun v hv => ?_
  rw [inner_tprod, inner_tprod, inner_stfProj, stfProj_of_mem (contrR_mem hv b)]

lemma tprod_comm (a : Tensor n) (b : Tensor m) : tprod b a = reindex finAddFlip (tprod a b) := by
  ext i
  have h1 : (i ∘ ⇑finAddFlip) ∘ Fin.castAdd m = i ∘ Fin.natAdd m := by funext x; simp
  have h2 : (i ∘ ⇑finAddFlip) ∘ Fin.natAdd n = i ∘ Fin.castAdd n := by funext x; simp
  simp only [tprod_apply, reindex_apply, h1, h2]
  rw [mul_comm]

/-- **Commutativity** of the STF product. -/
theorem stfMul_comm (a : Tensor n) (b : Tensor m) :
    stfMul b a = reindex finAddFlip (stfMul a b) := by
  rw [stfMul, tprod_comm, stfProj_reindex, stfMul]

/-- Right insertion. -/
theorem stfMul_stfProj_right (a : Tensor n) (b : Tensor m) :
    stfMul a (stfProj m b) = stfMul a b := by
  rw [stfMul_comm (stfProj m b) a, stfMul_stfProj_left, ← stfMul_comm]

lemma tprod_assoc (a : Tensor n) (b : Tensor m) (c : Tensor k) :
    tprod (tprod a b) c = reindex (finCongr (add_assoc n m k).symm) (tprod a (tprod b c)) := by
  ext i
  have h1 : (i ∘ Fin.castAdd k) ∘ Fin.castAdd m =
      (i ∘ ⇑(finCongr (add_assoc n m k).symm)) ∘ Fin.castAdd (m + k) := by
    funext x; exact congrArg i (Fin.ext (by simp))
  have h2 : (i ∘ Fin.castAdd k) ∘ Fin.natAdd n =
      ((i ∘ ⇑(finCongr (add_assoc n m k).symm)) ∘ Fin.natAdd n) ∘ Fin.castAdd k := by
    funext x; exact congrArg i (Fin.ext (by simp))
  have h3 : i ∘ Fin.natAdd (n + m) =
      ((i ∘ ⇑(finCongr (add_assoc n m k).symm)) ∘ Fin.natAdd n) ∘ Fin.natAdd m := by
    funext x; exact congrArg i (Fin.ext (by simp; omega))
  simp only [tprod_apply, reindex_apply]
  rw [mul_assoc, h1, h2, h3]

/-- **Associativity** of the STF product. -/
theorem stfMul_assoc (a : Tensor n) (b : Tensor m) (c : Tensor k) :
    stfMul (stfMul a b) c = reindex (finCongr (add_assoc n m k).symm) (stfMul a (stfMul b c)) := by
  show stfMul (stfProj (n + m) (tprod a b)) c = _
  rw [stfMul_stfProj_left, stfMul, tprod_assoc, stfProj_reindex]
  congr 1
  exact (stfMul_stfProj_right a (tprod b c)).symm

/-! ### The graded `ℓ¹` algebra -/

/-- Graded sequences of tensors, one of each rank. -/
abbrev Graded := (n : ℕ) → Tensor n

/-- The graded (Cauchy) STF product. -/
noncomputable def gmul (a b : Graded) (n : ℕ) : Tensor n :=
  ∑ p ∈ (antidiagonal n).attach,
    reindex (finCongr (Finset.HasAntidiagonal.mem_antidiagonal.mp p.2)) (stfMul (a p.1.1) (b p.1.2))

theorem norm_gmul_le (a b : Graded) (n : ℕ) :
    ‖gmul a b n‖ ≤ ∑ p ∈ antidiagonal n, ‖a p.1‖ * ‖b p.2‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_attach (antidiagonal n) (fun p => ‖a p.1‖ * ‖b p.2‖)]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [norm_reindex]
  exact norm_stfMul_le _ _

/-- Scalar `ℓ¹` convolution inequality over `Finset.antidiagonal`. -/
theorem l1_convolution_le (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (N : ℕ) :
    ∑ n ∈ range N, ∑ p ∈ antidiagonal n, f p.1 * g p.2 ≤
      (∑ n ∈ range N, f n) * ∑ n ∈ range N, g n := by
  rw [← Finset.sum_biUnion]
  · rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => mul_nonneg (hf _) (hg _)
    intro p hp
    simp only [mem_biUnion, mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨x, hx, hpx⟩ := hp
    simp only [mem_product, mem_range]
    omega
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun p hp hq => hxy ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    omega

/-- **Truncated `ℓ¹` Banach-algebra bound** for the graded STF product: every finite truncated sum
norm is submultiplicative with constant `1`. -/
theorem l1_norm_gmul_le (a b : Graded) (N : ℕ) :
    ∑ n ∈ range N, ‖gmul a b n‖ ≤ (∑ n ∈ range N, ‖a n‖) * ∑ n ∈ range N, ‖b n‖ :=
  (Finset.sum_le_sum fun n _ => norm_gmul_le a b n).trans
    (l1_convolution_le _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) N)

/-! ### Projected derivations -/

section ProjectedDerivation

variable {A : Type*} [NonUnitalNonAssocRing A]

/-- The projected product `a ⋆ b := pr (a * b)`. -/
def pmul (pr : A →+ A) (a b : A) : A := pr (a * b)

variable (pr nab : A →+ A)

lemma pmul_pr_left (hidem : ∀ a, pr (pr a) = pr a)
    (hmul : ∀ a b, pr (a * b) = pr (pr a * pr b)) (a b : A) :
    pmul pr (pr a) b = pmul pr a b := by
  simp only [pmul]
  rw [hmul, hidem, ← hmul]

lemma pmul_pr_right (hidem : ∀ a, pr (pr a) = pr a)
    (hmul : ∀ a b, pr (a * b) = pr (pr a * pr b)) (a b : A) :
    pmul pr a (pr b) = pmul pr a b := by
  simp only [pmul]
  rw [hmul, hidem, ← hmul]

/-- **Projected Leibniz rule.** If `pr` is an idempotent projection absorbing inner projections
and `nab` is a derivation with `pr ∘ nab ∘ pr = pr ∘ nab`, then `D = pr ∘ nab` is a derivation of
the projected product. -/
theorem projected_leibniz (hidem : ∀ a, pr (pr a) = pr a)
    (hmul : ∀ a b, pr (a * b) = pr (pr a * pr b))
    (hder : ∀ a b, nab (a * b) = nab a * b + a * nab b)
    (hcomm : ∀ a, pr (nab (pr a)) = pr (nab a)) (a b : A) :
    (pr.comp nab) (pmul pr a b) =
      pmul pr ((pr.comp nab) a) b + pmul pr a ((pr.comp nab) b) := by
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  rw [pmul_pr_left pr hidem hmul, pmul_pr_right pr hidem hmul]
  simp only [pmul]
  rw [hcomm, hder, map_add]

/-- **Iterated binomial jet Leibniz rule**, with no commutator terms:
`D^[j] (a ⋆ b) = ∑ₖ (j choose k) • (D^[k] a ⋆ D^[j-k] b)`. -/
theorem projected_leibniz_iterate (hidem : ∀ a, pr (pr a) = pr a)
    (hmul : ∀ a b, pr (a * b) = pr (pr a * pr b))
    (hder : ∀ a b, nab (a * b) = nab a * b + a * nab b)
    (hcomm : ∀ a, pr (nab (pr a)) = pr (nab a)) (a b : A) (j : ℕ) :
    (⇑(pr.comp nab))^[j] (pmul pr a b) =
      ∑ i ∈ range (j + 1),
        j.choose i • pmul pr ((⇑(pr.comp nab))^[i] a) ((⇑(pr.comp nab))^[j - i] b) := by
  have hL := projected_leibniz pr nab hidem hmul hder hcomm
  set D := pr.comp nab
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_nsmul, hL, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_choose_succ_nsmul (fun i l => pmul pr (D^[i] a) (D^[l] b)) j, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [← Function.iterate_succ_apply' D, show (j - i).succ = j + 1 - i by omega]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Function.iterate_succ_apply' D]

end ProjectedDerivation

end StationaryEnds
