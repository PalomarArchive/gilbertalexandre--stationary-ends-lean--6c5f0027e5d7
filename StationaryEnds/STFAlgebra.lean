module

public import StationaryEnds.STF

/-!
# The graded `ℓ¹` STF Banach algebra `ℋ = ⨁_{k ≥ 0}^{ℓ¹} STF_k`

Appendix B of `Stationary-Ends.tex` uses the `ℓ¹` direct sum `ℋ` of the symmetric trace-free (STF)
tensor spaces of all ranks, with the graded STF (Cauchy) product, as a unital commutative Banach
algebra with product constant `1`. This module constructs it.

* **Rank casts.** `castT h : Tensor p → Tensor q` relabels slots along `h : p = q`
  (`reindex (finCongr h)`); casts compose, are linear isometries, preserve `stf`, and commute
  with `stfMul` (`stfMul_castL`, `stfMul_castR`). Every relabelling of an STF tensor is a cast
  (`reindex_eq_castT_of_mem`), so commutativity and associativity of `stfMul` take the cast form
  `stfMul_comm_castT`, `stfMul_assoc_castT`.
* **Graded identities.** With `gstf n i j x y = castT (stfMul x y)` if `i + j = n` (and `0`
  otherwise), the graded product `gmul` of `STF.lean` is `∑_{i+j=n} gstf n i j (a i) (b j)`
  (`gmul_eq_sum_gstf`), and it is associative and commutative for all graded sequences
  (`gmul_assoc`, `gmul_comm`), bilinear, and has the unit `gOne` on STF sequences (`gmul_gOne`).
* **The Banach algebra.** `STFAlg := lp (fun k ↦ stf k) 1` (so `NormedAddCommGroup`,
  `NormedSpace ℝ` and `CompleteSpace` come from Mathlib) with the multiplication
  `(a * b) n = ∑_{p ∈ antidiagonal n} reindex (finCongr _) (stfMul (a p.1) (b p.2))` is a
  `NormedCommRing` with `‖a * b‖ ≤ ‖a‖ * ‖b‖`, a `NormedAlgebra ℝ`, and `‖1‖ = 1`
  (`NormOneClass`): every typeclass required by the series algebra `SeriesL1 STFAlg r`.
* **Grading.** The rank-`k` inclusion `STFAlg.single k` and the projection `STFAlg.proj k`, the
  grading automorphisms `σ_λ (T_k) = λᵏ T_k` (`STFAlg.grade`, multiplicative for `|λ| ≤ 1`), and
  the characterization `x ∈ V_k ↔ ∀ λ, σ_λ x = λᵏ x`.
-/

@[expose] public section

namespace StationaryEnds

open Finset

/-! ### Casts between tensor ranks -/

/-- Relabel the slots of a tensor along an equality of ranks. -/
def castT {p q : ℕ} (h : p = q) (T : Tensor p) : Tensor q := reindex (finCongr h) T

theorem castT_apply {p q : ℕ} (h : p = q) (T : Tensor p) (i : Fin q → Fin 3) :
    castT h T i = T (i ∘ finCongr h) := rfl

@[simp] theorem castT_rfl {p : ℕ} (T : Tensor p) : castT rfl T = T := by
  ext i
  rw [castT_apply, finCongr_refl, Equiv.coe_refl, Function.comp_id]

theorem castT_castT {p q r : ℕ} (h : p = q) (h' : q = r) (T : Tensor p) :
    castT h' (castT h T) = castT (h.trans h') T := by
  subst h; subst h'; simp

theorem castT_eq_castT {p q : ℕ} (h h' : p = q) (T : Tensor p) : castT h T = castT h' T := rfl

@[simp] theorem castT_add {p q : ℕ} (h : p = q) (S T : Tensor p) :
    castT h (S + T) = castT h S + castT h T := by
  subst h; simp

@[simp] theorem castT_smul {p q : ℕ} (h : p = q) (c : ℝ) (T : Tensor p) :
    castT h (c • T) = c • castT h T := by
  subst h; simp

@[simp] theorem castT_zero {p q : ℕ} (h : p = q) : castT h (0 : Tensor p) = 0 := by
  subst h; simp

theorem castT_sum {p q : ℕ} (h : p = q) {ι : Type*} (s : Finset ι) (f : ι → Tensor p) :
    castT h (∑ i ∈ s, f i) = ∑ i ∈ s, castT h (f i) := by
  subst h; simp

@[simp] theorem norm_castT {p q : ℕ} (h : p = q) (T : Tensor p) : ‖castT h T‖ = ‖T‖ :=
  norm_reindex _ _

theorem castT_mem {p q : ℕ} (h : p = q) {T : Tensor p} (hT : T ∈ stf p) : castT h T ∈ stf q := by
  subst h; simpa using hT

theorem castT_stfProj {p q : ℕ} (h : p = q) (T : Tensor p) :
    castT h (stfProj p T) = stfProj q (castT h T) := by
  subst h; simp

/-- Every relabelling of an STF tensor is a rank cast. -/
theorem reindex_eq_castT_of_mem {p q : ℕ} (e : Fin p ≃ Fin q) {T : Tensor p} (hT : T ∈ stf p) :
    reindex e T = castT (by simpa using Fintype.card_congr e) T := by
  obtain rfl : p = q := by simpa using Fintype.card_congr e
  rw [castT_rfl]
  exact reindex_perm_of_mem hT

/-! ### Bilinearity of the STF product and its interaction with casts -/

theorem tprod_addL {n m : ℕ} (a a' : Tensor n) (b : Tensor m) :
    tprod (a + a') b = tprod a b + tprod a' b := by
  ext i; simp [add_mul]

theorem tprod_addR {n m : ℕ} (a : Tensor n) (b b' : Tensor m) :
    tprod a (b + b') = tprod a b + tprod a b' := by
  ext i; simp [mul_add]

theorem tprod_smulL {n m : ℕ} (c : ℝ) (a : Tensor n) (b : Tensor m) :
    tprod (c • a) b = c • tprod a b := by
  ext i; simp [mul_assoc]

theorem tprod_smulR {n m : ℕ} (c : ℝ) (a : Tensor n) (b : Tensor m) :
    tprod a (c • b) = c • tprod a b := by
  ext i; simp; ring

theorem stfMul_addL {n m : ℕ} (a a' : Tensor n) (b : Tensor m) :
    stfMul (a + a') b = stfMul a b + stfMul a' b := by
  simp [stfMul, tprod_addL]

theorem stfMul_addR {n m : ℕ} (a : Tensor n) (b b' : Tensor m) :
    stfMul a (b + b') = stfMul a b + stfMul a b' := by
  simp [stfMul, tprod_addR]

theorem stfMul_smulL {n m : ℕ} (c : ℝ) (a : Tensor n) (b : Tensor m) :
    stfMul (c • a) b = c • stfMul a b := by
  simp [stfMul, tprod_smulL]

theorem stfMul_smulR {n m : ℕ} (c : ℝ) (a : Tensor n) (b : Tensor m) :
    stfMul a (c • b) = c • stfMul a b := by
  simp [stfMul, tprod_smulR]

theorem stfMul_zeroL {n m : ℕ} (b : Tensor m) : stfMul (0 : Tensor n) b = 0 := by
  simpa using stfMul_smulL 0 (0 : Tensor n) b

theorem stfMul_zeroR {n m : ℕ} (a : Tensor n) : stfMul a (0 : Tensor m) = 0 := by
  simpa using stfMul_smulR 0 a (0 : Tensor m)

theorem stfMul_sumL {n m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Tensor n) (b : Tensor m) :
    stfMul (∑ i ∈ s, f i) b = ∑ i ∈ s, stfMul (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stfMul_zeroL]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, stfMul_addL, ih]

theorem stfMul_sumR {n m : ℕ} {ι : Type*} (s : Finset ι) (a : Tensor n) (f : ι → Tensor m) :
    stfMul a (∑ i ∈ s, f i) = ∑ i ∈ s, stfMul a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stfMul_zeroR]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, stfMul_addR, ih]

theorem stfMul_castL {p p' m : ℕ} (h : p = p') (x : Tensor p) (y : Tensor m) :
    stfMul (castT h x) y = castT (by rw [h]) (stfMul x y) := by
  subst h; simp

theorem stfMul_castR {n p p' : ℕ} (h : p = p') (x : Tensor n) (y : Tensor p) :
    stfMul x (castT h y) = castT (by rw [h]) (stfMul x y) := by
  subst h; simp

/-- **Commutativity** in cast form. -/
theorem stfMul_comm_castT {n m : ℕ} (a : Tensor n) (b : Tensor m) :
    stfMul b a = castT (Nat.add_comm n m) (stfMul a b) := by
  rw [stfMul_comm, reindex_eq_castT_of_mem _ (stfMul_mem a b)]

/-- **Associativity** in cast form. -/
theorem stfMul_assoc_castT {n m k : ℕ} (a : Tensor n) (b : Tensor m) (c : Tensor k) :
    stfMul (stfMul a b) c = castT (Nat.add_assoc n m k).symm (stfMul a (stfMul b c)) :=
  stfMul_assoc a b c

/-- The unit tensor of rank zero. -/
noncomputable def unitT : Tensor 0 := WithLp.toLp 2 (fun _ => 1)

theorem unitT_mem : unitT ∈ stf 0 :=
  ⟨fun _ _ => rfl, fun _ p => Fin.elim0 p⟩

theorem norm_unitT : ‖unitT‖ = 1 := by
  have h : ‖unitT‖ ^ 2 = 1 := by
    rw [tensor_norm_sq]
    simp [unitT]
  have := norm_nonneg unitT
  nlinarith

theorem tprod_unitT {m : ℕ} (y : Tensor m) : tprod unitT y = castT (Nat.zero_add m).symm y := by
  ext i
  rw [tprod_apply, castT_apply]
  show 1 * _ = _
  have e : i ∘ Fin.natAdd 0 = i ∘ finCongr (Nat.zero_add m).symm :=
    funext fun k => congrArg i (Fin.ext (by simp))
  rw [one_mul, e]

/-- The rank-zero unit acts as the identity on STF tensors. -/
theorem stfMul_unitT {m : ℕ} {y : Tensor m} (hy : y ∈ stf m) :
    stfMul unitT y = castT (Nat.zero_add m).symm y := by
  rw [stfMul, tprod_unitT, ← castT_stfProj, stfProj_of_mem hy]

/-! ### The graded product on graded sequences -/

/-- The rank-`n` component of the STF product of a rank-`i` and a rank-`j` tensor. -/
noncomputable def gstf (n i j : ℕ) (x : Tensor i) (y : Tensor j) : Tensor n :=
  if h : i + j = n then castT h (stfMul x y) else 0

theorem gstf_of_eq {n i j : ℕ} (h : i + j = n) (x : Tensor i) (y : Tensor j) :
    gstf n i j x y = castT h (stfMul x y) := dite_eq_left h

theorem gstf_mem (n i j : ℕ) (x : Tensor i) (y : Tensor j) : gstf n i j x y ∈ stf n := by
  unfold gstf
  split_ifs with h
  · exact castT_mem h (stfMul_mem x y)
  · exact (stf n).zero_mem

theorem gstf_addL (n i j : ℕ) (x x' : Tensor i) (y : Tensor j) :
    gstf n i j (x + x') y = gstf n i j x y + gstf n i j x' y := by
  unfold gstf; split_ifs <;> simp [stfMul_addL]

theorem gstf_addR (n i j : ℕ) (x : Tensor i) (y y' : Tensor j) :
    gstf n i j x (y + y') = gstf n i j x y + gstf n i j x y' := by
  unfold gstf; split_ifs <;> simp [stfMul_addR]

theorem gstf_smulL (n i j : ℕ) (c : ℝ) (x : Tensor i) (y : Tensor j) :
    gstf n i j (c • x) y = c • gstf n i j x y := by
  unfold gstf; split_ifs <;> simp [stfMul_smulL]

theorem gstf_smulR (n i j : ℕ) (c : ℝ) (x : Tensor i) (y : Tensor j) :
    gstf n i j x (c • y) = c • gstf n i j x y := by
  unfold gstf; split_ifs <;> simp [stfMul_smulR]

theorem gstf_zeroL (n i j : ℕ) (y : Tensor j) : gstf n i j 0 y = 0 := by
  simpa using gstf_smulL n i j 0 0 y

theorem gstf_zeroR (n i j : ℕ) (x : Tensor i) : gstf n i j x 0 = 0 := by
  simpa using gstf_smulR n i j 0 x 0

theorem gstf_negL (n i j : ℕ) (x : Tensor i) (y : Tensor j) : gstf n i j (-x) y = -gstf n i j x y := by
  simpa using gstf_smulL n i j (-1) x y

theorem gstf_negR (n i j : ℕ) (x : Tensor i) (y : Tensor j) : gstf n i j x (-y) = -gstf n i j x y := by
  simpa using gstf_smulR n i j (-1) x y

theorem gstf_sumL (n i j : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Tensor i) (y : Tensor j) :
    gstf n i j (∑ k ∈ s, f k) y = ∑ k ∈ s, gstf n i j (f k) y := by
  unfold gstf; split_ifs with h
  · rw [stfMul_sumL, castT_sum]
  · simp

theorem gstf_sumR (n i j : ℕ) {ι : Type*} (s : Finset ι) (x : Tensor i) (f : ι → Tensor j) :
    gstf n i j x (∑ k ∈ s, f k) = ∑ k ∈ s, gstf n i j x (f k) := by
  unfold gstf; split_ifs with h
  · rw [stfMul_sumR, castT_sum]
  · simp

theorem gstf_comm (n i j : ℕ) (x : Tensor i) (y : Tensor j) : gstf n j i y x = gstf n i j x y := by
  unfold gstf
  by_cases h : i + j = n
  · rw [dite_eq_left (by omega), dite_eq_left h, stfMul_comm_castT, castT_castT]
  · rw [dite_eq_right (by omega), dite_eq_right h]

theorem norm_gm_le (n i j : ℕ) (x : Tensor i) (y : Tensor j) : ‖gstf n i j x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold gstf; split_ifs
  · rw [norm_castT]; exact norm_stfMul_le x y
  · rw [norm_zero]; positivity

/-- The graded product of `STF.lean`, as a sum over the antidiagonal of `gstf`. -/
theorem gmul_eq_sum_gstf (a b : Graded) (n : ℕ) :
    gmul a b n = ∑ p ∈ antidiagonal n, gstf n p.1 p.2 (a p.1) (b p.2) := by
  rw [gmul, ← Finset.sum_attach (antidiagonal n) (fun p => gstf n p.1 p.2 (a p.1) (b p.2))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [gstf_of_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp p.2)]
  rfl

/-- Reassociation of iterated antidiagonal sums. -/
theorem sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, f q.1 q.2 p.2 =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, f p.1 q.1 q.2 := by
  simp only [Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) <;>
    aesop (add simp [add_assoc])

theorem gmul_addL (a a' b : Graded) (n : ℕ) :
    gmul (a + a') b n = gmul a b n + gmul a' b n := by
  simp only [gmul_eq_sum_gstf, Pi.add_apply, gstf_addL, sum_add_distrib]

theorem gmul_addR (a b b' : Graded) (n : ℕ) :
    gmul a (b + b') n = gmul a b n + gmul a b' n := by
  simp only [gmul_eq_sum_gstf, Pi.add_apply, gstf_addR, sum_add_distrib]

theorem gmul_smulL (c : ℝ) (a b : Graded) (n : ℕ) :
    gmul (c • a) b n = c • gmul a b n := by
  simp only [gmul_eq_sum_gstf, Pi.smul_apply, gstf_smulL, smul_sum]

theorem gmul_smulR (c : ℝ) (a b : Graded) (n : ℕ) :
    gmul a (c • b) n = c • gmul a b n := by
  simp only [gmul_eq_sum_gstf, Pi.smul_apply, gstf_smulR, smul_sum]

/-- **Commutativity** of the graded STF product. -/
theorem gmul_comm (a b : Graded) (n : ℕ) : gmul b a n = gmul a b n := by
  rw [gmul_eq_sum_gstf, gmul_eq_sum_gstf,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p => gstf n p.1 p.2 (a p.1) (b p.2))]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact gstf_comm n p.2 p.1 (a p.2) (b p.1)

/-- **Associativity** of the graded STF product. -/
theorem gmul_assoc (a b c : Graded) (n : ℕ) :
    gmul (fun i => gmul a b i) c n = gmul a (fun i => gmul b c i) n := by
  simp only [gmul_eq_sum_gstf, gstf_sumL, gstf_sumR]
  set T : ℕ → ℕ → ℕ → Tensor n := fun k l j =>
    if h : k + l + j = n then castT h (stfMul (stfMul (a k) (b l)) (c j)) else 0
  have hL : ∀ p ∈ antidiagonal n, ∀ q ∈ antidiagonal p.1,
      gstf n p.1 p.2 (gstf p.1 q.1 q.2 (a q.1) (b q.2)) (c p.2) = T q.1 q.2 p.2 := by
    intro p hp q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    have h : q.1 + q.2 + p.2 = n := by omega
    simp only [T, dite_eq_left h, gstf_of_eq hp, gstf_of_eq hq, stfMul_castL, castT_castT]
  have hR : ∀ p ∈ antidiagonal n, ∀ q ∈ antidiagonal p.2,
      gstf n p.1 p.2 (a p.1) (gstf p.2 q.1 q.2 (b q.1) (c q.2)) = T p.1 q.1 q.2 := by
    intro p hp q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    have h : p.1 + q.1 + q.2 = n := by omega
    simp only [T, dite_eq_left h, gstf_of_eq hp, gstf_of_eq hq, stfMul_castR, castT_castT,
      stfMul_assoc_castT]
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl (hL p hp),
    Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl (hR p hp)]
  exact sum_antidiagonal_assoc T n

/-- The graded unit: `unitT` in rank zero. -/
noncomputable def gOne : Graded := fun n => if h : n = 0 then castT h.symm unitT else 0

theorem gOne_mem (n : ℕ) : gOne n ∈ stf n := by
  unfold gOne; split_ifs with h
  · exact castT_mem _ unitT_mem
  · exact (stf n).zero_mem

theorem gOne_zero : gOne 0 = unitT := by simp [gOne]

theorem gOne_succ (n : ℕ) : gOne (n + 1) = 0 := by simp [gOne]

/-- **The unit** of the graded STF product on STF sequences. -/
theorem gmul_gOne {b : Graded} (hb : ∀ n, b n ∈ stf n) (n : ℕ) : gmul gOne b n = b n := by
  rw [gmul_eq_sum_gstf, Finset.sum_eq_single (0, n)]
  · rw [gOne_zero, gstf_of_eq (Nat.zero_add n), stfMul_unitT (hb n), castT_castT, castT_rfl]
  · intro p hp hp0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨k, hk⟩ : ∃ k, p.1 = k + 1 := by
      rcases h : p.1 with _ | k
      · exact absurd (Prod.ext h (by omega)) hp0
      · exact ⟨k, rfl⟩
    rw [hk, gOne_succ, gstf_zeroL]
  · intro h; exact absurd (by simp) h

theorem norm_gOne (n : ℕ) : ‖gOne n‖ = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp [gOne_zero, norm_unitT]
  · simp [gOne_succ]

theorem gmul_mem (a b : Graded) (n : ℕ) : gmul a b n ∈ stf n := by
  rw [gmul_eq_sum_gstf]
  exact Submodule.sum_mem _ fun p _ => gstf_mem _ _ _ _ _

theorem gmul_zeroL (b : Graded) (n : ℕ) : gmul 0 b n = 0 := by
  simpa using gmul_smulL 0 0 b n

theorem gmul_zeroR (a : Graded) (n : ℕ) : gmul a 0 n = 0 := by
  simpa using gmul_smulR 0 a 0 n

/-! ### The Banach algebra `STFAlg` -/

/-- **The graded `ℓ¹` STF algebra** `ℋ = ⨁^{ℓ¹}_{k ≥ 0} STF_k` of Appendix B. -/
def STFAlg : Type := lp (fun k : ℕ => ↥(stf k)) 1

namespace STFAlg

noncomputable instance : NormedAddCommGroup STFAlg :=
  inferInstanceAs (NormedAddCommGroup (lp (fun k : ℕ => ↥(stf k)) 1))

noncomputable instance : NormedSpace ℝ STFAlg :=
  inferInstanceAs (NormedSpace ℝ (lp (fun k : ℕ => ↥(stf k)) 1))

instance : CompleteSpace STFAlg :=
  inferInstanceAs (CompleteSpace (lp (fun k : ℕ => ↥(stf k)) 1))

/-- The underlying `ℓ¹` element. -/
def toLp (a : STFAlg) : lp (fun k : ℕ => ↥(stf k)) 1 := a

/-- The rank-`k` component, as a tensor. -/
def cmp (a : STFAlg) (k : ℕ) : Tensor k := (toLp a k : Tensor k)

theorem cmp_mem (a : STFAlg) (k : ℕ) : cmp a k ∈ stf k := (toLp a k).2

theorem ext {a b : STFAlg} (h : ∀ k, cmp a k = cmp b k) : a = b := by
  show toLp a = toLp b
  exact lp.ext (funext fun k => Subtype.ext (h k))

@[simp] theorem cmp_add (a b : STFAlg) (k : ℕ) : cmp (a + b) k = cmp a k + cmp b k := rfl
@[simp] theorem cmp_sub (a b : STFAlg) (k : ℕ) : cmp (a - b) k = cmp a k - cmp b k := rfl
@[simp] theorem cmp_neg (a : STFAlg) (k : ℕ) : cmp (-a) k = -cmp a k := rfl
@[simp] theorem cmp_zero (k : ℕ) : cmp (0 : STFAlg) k = 0 := rfl
@[simp] theorem cmp_smul (c : ℝ) (a : STFAlg) (k : ℕ) : cmp (c • a) k = c • cmp a k := rfl

theorem cmp_add' (a b : STFAlg) : cmp (a + b) = cmp a + cmp b := rfl
theorem cmp_smul' (c : ℝ) (a : STFAlg) : cmp (c • a) = c • cmp a := rfl
theorem cmp_zero' : cmp (0 : STFAlg) = 0 := rfl

theorem norm_cmp (a : STFAlg) (k : ℕ) : ‖toLp a k‖ = ‖cmp a k‖ := rfl

theorem summable_norm (a : STFAlg) : Summable fun k => ‖cmp a k‖ := by
  have h := (lp.memℓp (toLp a)).summable (by norm_num : 0 < (1 : ENNReal).toReal)
  simpa [cmp] using h

theorem norm_eq_tsum (a : STFAlg) : ‖a‖ = ∑' k, ‖cmp a k‖ := by
  rw [show ‖a‖ = ‖toLp a‖ from rfl,
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp [cmp]

theorem norm_cmp_le (a : STFAlg) (k : ℕ) : ‖cmp a k‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm (by norm_num) (toLp a) k

/-- Build an element from summable STF components. -/
def mk' (f : Graded) (hf : ∀ k, f k ∈ stf k) (hs : Summable fun k => ‖f k‖) : STFAlg :=
  ⟨fun k => ⟨f k, hf k⟩, memℓp_gen (by simpa using hs)⟩

@[simp] theorem cmp_mk' (f : Graded) (hf : ∀ k, f k ∈ stf k) (hs : Summable fun k => ‖f k‖)
    (k : ℕ) : cmp (mk' f hf hs) k = f k := rfl

/-! #### Multiplication -/

theorem summable_gmul (a b : STFAlg) : Summable fun n => ‖gmul (cmp a) (cmp b) n‖ := by
  have ha : Summable fun k => ‖‖cmp a k‖‖ := by simpa using summable_norm a
  have hb : Summable fun k => ‖‖cmp b k‖‖ := by simpa using summable_norm b
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb)
  refine (norm_gmul_le _ _ n).trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]

noncomputable instance : Mul STFAlg :=
  ⟨fun a b => mk' (fun n => gmul (cmp a) (cmp b) n) (gmul_mem _ _) (summable_gmul a b)⟩

theorem cmp_mul (a b : STFAlg) (n : ℕ) : cmp (a * b) n = gmul (cmp a) (cmp b) n := rfl

/-- The rank-`n` component of a product is the graded STF (Cauchy) product
`∑_{p ∈ antidiagonal n} reindex (finCongr _) (stfMul (a p.1) (b p.2))`. -/
theorem cmp_mul_eq (a b : STFAlg) (n : ℕ) :
    cmp (a * b) n = ∑ p ∈ (antidiagonal n).attach,
      reindex (finCongr (Finset.HasAntidiagonal.mem_antidiagonal.mp p.2))
        (stfMul (cmp a p.1.1) (cmp b p.1.2)) := rfl

noncomputable instance : One STFAlg :=
  ⟨mk' gOne gOne_mem (summable_of_ne_finset_zero (s := {0}) fun n hn => by
    rw [norm_gOne, ite_eq_right (Finset.mem_singleton.not.mp hn)])⟩

theorem cmp_one (n : ℕ) : cmp (1 : STFAlg) n = gOne n := rfl

theorem cmp_one' : cmp (1 : STFAlg) = gOne := rfl

theorem mul_comm' (a b : STFAlg) : a * b = b * a :=
  ext fun n => gmul_comm (cmp b) (cmp a) n

theorem mul_assoc' (a b c : STFAlg) : a * b * c = a * (b * c) :=
  ext fun n => gmul_assoc (cmp a) (cmp b) (cmp c) n

theorem one_mul' (a : STFAlg) : 1 * a = a :=
  ext fun n => gmul_gOne (cmp_mem a) n

theorem mul_add' (a b c : STFAlg) : a * (b + c) = a * b + a * c :=
  ext fun n => gmul_addR (cmp a) (cmp b) (cmp c) n

theorem add_mul' (a b c : STFAlg) : (a + b) * c = a * c + b * c :=
  ext fun n => gmul_addL (cmp a) (cmp b) (cmp c) n

theorem zero_mul' (a : STFAlg) : 0 * a = 0 :=
  ext fun n => gmul_zeroL (cmp a) n

theorem mul_zero' (a : STFAlg) : a * 0 = 0 :=
  ext fun n => gmul_zeroR (cmp a) n

noncomputable instance : CommRing STFAlg :=
  { (inferInstance : AddCommGroup STFAlg) with
    mul := (· * ·)
    one := 1
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := fun a => (mul_comm' a 1).trans (one_mul' a)
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := zero_mul'
    mul_zero := mul_zero'
    mul_comm := mul_comm' }

/-- **Submultiplicativity with constant one.** -/
theorem norm_mul_le' (a b : STFAlg) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  have ha : Summable fun n => ‖‖cmp a n‖‖ := by simpa using summable_norm a
  have hb : Summable fun n => ‖‖cmp b n‖‖ := by simpa using summable_norm b
  rw [norm_eq_tsum, norm_eq_tsum, norm_eq_tsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => ‖cmp a n‖)
      (g := fun n => ‖cmp b n‖) ha hb]
  refine (summable_gmul a b).tsum_le_tsum (fun n => norm_gmul_le _ _ n) ?_
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => ‖cmp a n‖)
      (g := fun n => ‖cmp b n‖) ha hb).of_norm

noncomputable instance : NormedCommRing STFAlg :=
  { (inferInstance : NormedAddCommGroup STFAlg), (inferInstance : CommRing STFAlg) with
    norm_mul_le := norm_mul_le' }

theorem norm_one' : ‖(1 : STFAlg)‖ = 1 := by
  rw [norm_eq_tsum, tsum_eq_single 0 (fun n hn => by
    rw [cmp_one, norm_gOne, ite_eq_right hn])]
  rw [cmp_one, norm_gOne, ite_eq_left rfl]

instance : NormOneClass STFAlg := ⟨norm_one'⟩

noncomputable instance : Algebra ℝ STFAlg :=
  Algebra.ofModule
    (fun c a b => ext fun n => gmul_smulL c (cmp a) (cmp b) n)
    (fun c a b => ext fun n => gmul_smulR c (cmp a) (cmp b) n)

noncomputable instance : NormedAlgebra ℝ STFAlg :=
  { (inferInstance : Algebra ℝ STFAlg) with
    norm_smul_le := fun c a => norm_smul_le c a }

/-- **`STFAlg` is a unital commutative Banach algebra with product constant one**: complete,
submultiplicative, with `‖1‖ = 1`. -/
theorem banach_algebra :
    CompleteSpace STFAlg ∧ (∀ a b : STFAlg, ‖a * b‖ ≤ ‖a‖ * ‖b‖) ∧ ‖(1 : STFAlg)‖ = 1 ∧
      (∀ a b : STFAlg, a * b = b * a) :=
  ⟨inferInstance, norm_mul_le', norm_one', mul_comm'⟩

/-! #### The grading -/

/-- `x` is homogeneous of rank `k`: `x ∈ V_k = STF_k ⊂ ℋ`. -/
def IsRank (k : ℕ) (x : STFAlg) : Prop := ∀ i, i ≠ k → cmp x i = 0

theorem summable_grade (l : ℝ) (hl : |l| ≤ 1) (a : STFAlg) :
    Summable fun k => ‖l ^ k • cmp a k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_norm a)
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hl)

/-- The grading map `σ_λ (T_k) = λᵏ T_k`. -/
noncomputable def gradeFun (l : ℝ) (hl : |l| ≤ 1) (a : STFAlg) : STFAlg :=
  mk' (fun k => l ^ k • cmp a k) (fun k => (stf k).smul_mem _ (cmp_mem a k)) (summable_grade l hl a)

@[simp] theorem cmp_gradeFun (l : ℝ) (hl : |l| ≤ 1) (a : STFAlg) (k : ℕ) :
    cmp (gradeFun l hl a) k = l ^ k • cmp a k := rfl

theorem gradeFun_mul (l : ℝ) (hl : |l| ≤ 1) (a b : STFAlg) :
    gradeFun l hl (a * b) = gradeFun l hl a * gradeFun l hl b := by
  refine ext fun n => ?_
  simp only [cmp_gradeFun, cmp_mul, gmul_eq_sum_gstf, smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [gstf_smulL, gstf_smulR, smul_smul, ← pow_add, hp]

theorem gradeFun_one (l : ℝ) (hl : |l| ≤ 1) : gradeFun l hl 1 = 1 := by
  refine ext fun k => ?_
  rw [cmp_gradeFun, cmp_one]
  rcases k with _ | k
  · simp
  · simp [gOne_succ]

/-- **The grading automorphisms** `σ_λ`, `|λ| ≤ 1`, as `ℝ`-algebra endomorphisms of `ℋ`. -/
noncomputable def grade (l : ℝ) (hl : |l| ≤ 1) : STFAlg →ₐ[ℝ] STFAlg where
  toFun := gradeFun l hl
  map_one' := gradeFun_one l hl
  map_mul' := gradeFun_mul l hl
  map_zero' := ext fun k => by simp
  map_add' := fun a b => ext fun k => by simp [smul_add]
  commutes' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    refine ext fun k => ?_
    rw [cmp_gradeFun, cmp_smul, cmp_one]
    rcases k with _ | k
    · simp
    · simp [gOne_succ]

@[simp] theorem cmp_grade (l : ℝ) (hl : |l| ≤ 1) (a : STFAlg) (k : ℕ) :
    cmp (grade l hl a) k = l ^ k • cmp a k := rfl

/-- **Homogeneity through the grading**: `x ∈ V_k` iff `σ_{1/2} x = (1/2)ᵏ x`. -/
theorem isRank_iff_grade (k : ℕ) (x : STFAlg) :
    IsRank k x ↔ grade (1 / 2) (by norm_num) x = (1 / 2 : ℝ) ^ k • x := by
  constructor
  · intro h
    refine ext fun i => ?_
    rw [cmp_grade, cmp_smul]
    by_cases hi : i = k
    · rw [hi]
    · rw [h i hi, smul_zero, smul_zero]
  · intro h i hi
    have e := congrArg (fun y => cmp y i) h
    simp only [cmp_grade, cmp_smul] at e
    have hne : (1 / 2 : ℝ) ^ i - (1 / 2) ^ k ≠ 0 := by
      rw [sub_ne_zero]
      intro he
      exact hi ((pow_right_inj₀ (by norm_num) (by norm_num)).mp he)
    have e2 : ((1 / 2 : ℝ) ^ i - (1 / 2) ^ k) • cmp x i = 0 := by rw [sub_smul, e, sub_self]
    exact (smul_eq_zero.mp e2).resolve_left hne

/-- The rank-`k` inclusion `V_k → ℋ`. -/
noncomputable def single (k : ℕ) (T : Tensor k) : STFAlg :=
  mk' (fun i => if h : i = k then castT h.symm (stfProj k T) else 0)
    (fun i => by
      split_ifs with h
      · exact castT_mem _ (stfProj_mem T)
      · exact (stf i).zero_mem)
    (summable_of_ne_finset_zero (s := {k}) fun i hi => by
      rw [dite_eq_right (Finset.mem_singleton.not.mp hi), norm_zero])

theorem cmp_single_self {k : ℕ} {T : Tensor k} (hT : T ∈ stf k) : cmp (single k T) k = T := by
  simp [single, stfProj_of_mem hT]

theorem isRank_single (k : ℕ) (T : Tensor k) : IsRank k (single k T) := fun i hi => by
  simp [single, hi]

theorem norm_single {k : ℕ} {T : Tensor k} (hT : T ∈ stf k) : ‖single k T‖ = ‖T‖ := by
  rw [norm_eq_tsum, tsum_eq_single k (fun i hi => by rw [isRank_single k T i hi, norm_zero]),
    cmp_single_self hT]

theorem single_zero (k : ℕ) : single k 0 = 0 :=
  ext fun i => by simp [single]

theorem single_smul (k : ℕ) (c : ℝ) (T : Tensor k) : single k (c • T) = c • single k T :=
  ext fun i => by
    simp only [single, cmp_mk', cmp_smul, map_smul]
    split_ifs <;> simp

theorem single_unitT : single 0 unitT = 1 :=
  ext fun i => by
    rcases i with _ | i
    · rw [cmp_single_self unitT_mem, cmp_one, gOne_zero]
    · rw [isRank_single 0 unitT _ (Nat.succ_ne_zero i), cmp_one, gOne_succ]

theorem single_ne_zero {k : ℕ} {T : Tensor k} (hT : T ∈ stf k) (h : T ≠ 0) : single k T ≠ 0 := by
  intro e
  have := norm_single hT
  rw [e, norm_zero] at this
  exact h (norm_eq_zero.mp this.symm)

end STFAlg

end StationaryEnds
