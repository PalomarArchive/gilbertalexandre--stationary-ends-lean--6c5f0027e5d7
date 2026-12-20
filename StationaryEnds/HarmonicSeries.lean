module

public import StationaryEnds.QuotientBanach
public import StationaryEnds.Normalization

/-!
# STF harmonic series in `X₂`, jets modulo `s`, and general-rank origin centering

* `stfProj_tprod_delta2`: a metric factor `δ` is killed by the STF projection.
* `sum_trace_eq_zero`, `lapA_stfWordPoly`: the polynomial `Σᵢ Tᵢ X_{i₁} ⋯ X_{iₙ}` of a trace-free
  tensor is annihilated by any flat Laplacian built from three coordinate derivations.
* `stfPoly`, `lapX_stfPoly`: the STF harmonic polynomial `(1/n!) Σᵢ Tᵢ x_{i₁} ⋯ x_{iₙ}` in `X₂`.
-/

@[expose] public section

namespace StationaryEnds

open Finset XSpace

/-! ### The metric tensor -/

/-- The Euclidean metric `δ` as a rank-two tensor. -/
noncomputable def delta2 : Tensor 2 := WithLp.toLp 2 (fun i => if i 0 = i 1 then 1 else 0)

@[simp] lemma delta2_apply (i : Fin 2 → Fin 3) : delta2 i = if i 0 = i 1 then 1 else 0 := rfl

lemma append_pair_eq_update {k : ℕ} (i : Fin k → Fin 3) (j : Fin 2 → Fin 3) (c : Fin 3) :
    Function.update (Function.update (Fin.append i j) (Fin.natAdd k 0) c) (Fin.natAdd k 1) c =
      Fin.append i ![c, c] := by
  funext x
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · have h0 : Fin.castAdd 2 x ≠ Fin.natAdd k 0 := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    have h1 : Fin.castAdd 2 x ≠ Fin.natAdd k 1 := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp [Function.update_of_ne h0, Function.update_of_ne h1]
  · have h01 : (Fin.natAdd k 0 : Fin (k + 2)) ≠ Fin.natAdd k 1 := by
      intro e; have := congrArg Fin.val e; simp at this
    fin_cases x
    · simp [h01]
    · simp

/-- Contracting the last two slots of a trace-free tensor against `δ` gives zero. -/
theorem contrR_delta2 {k : ℕ} {T : Tensor (k + 2)} (hT : IsTraceFree T) : contrR T delta2 = 0 := by
  ext i
  have hne : (Fin.natAdd k 0 : Fin (k + 2)) ≠ Fin.natAdd k 1 := by
    intro e; have := congrArg Fin.val e; simp at this
  have htr := hT (Fin.append i ![0, 0]) (Fin.natAdd k 0) (Fin.natAdd k 1) hne
  simp_rw [append_pair_eq_update] at htr
  simp only [contrR_apply, delta2_apply, mul_ite, mul_one, mul_zero]
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr]
  rfl

/-- **The STF projection kills a metric factor**: `STF(S ⊗ δ) = 0`. -/
theorem stfProj_tprod_delta2 {k : ℕ} (S : Tensor k) : stfProj (k + 2) (tprod S delta2) = 0 := by
  have h : stfProj (k + 2) (tprod S delta2) = stfProj (k + 2) 0 :=
    stfProj_eq_of_inner fun v hv => by
      rw [inner_tprod, contrR_delta2 hv.2, inner_zero_right, inner_zero_left]
  rw [h, map_zero]

lemma reindex_zero {p q : ℕ} (e : Fin p ≃ Fin q) : reindex e (0 : Tensor p) = 0 := by
  ext i; simp

/-- **The STF projection kills a metric factor**: `STF(δ ⊗ S) = 0`. -/
theorem stfProj_delta2_tprod {k : ℕ} (S : Tensor k) : stfProj (2 + k) (tprod delta2 S) = 0 := by
  rw [tprod_comm, stfProj_reindex, stfProj_tprod_delta2, reindex_zero]

/-! ### Trace cancellation -/

/-- **Trace cancellation.** If `T` is trace-free and `G` ignores the slots `p ≠ q`, then
`Σᵢ [iₚ = i_q] Tᵢ G(i) = 0`. -/
theorem sum_trace_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ} {T : Tensor n}
    (hT : IsTraceFree T) {p q : Fin n} (hpq : p ≠ q) (G : (Fin n → Fin 3) → M)
    (hG : ∀ i c c', G (Function.update (Function.update i p c) q c') = G i) :
    ∑ i, (if i p = i q then T i • G i else 0) = 0 := by
  let τ : Fin 3 → (Fin n → Fin 3) → (Fin n → Fin 3) := fun c i =>
    Function.update (Function.update i p (i p + c)) q (i q + c)
  have hτp : ∀ c i, τ c i p = i p + c := fun c i => by simp [τ, hpq]
  have hτq : ∀ c i, τ c i q = i q + c := fun c i => by simp [τ]
  have hτ_inv : ∀ c i, τ (-c) (τ c i) = i := by
    intro c i
    funext k
    by_cases hkq : k = q
    · subst hkq; simp [τ]
    · by_cases hkp : k = p
      · subst hkp; simp [τ, hpq]
      · simp [τ, hkq, hkp]
  let e : Fin 3 → Equiv.Perm (Fin n → Fin 3) := fun c =>
    ⟨τ c, τ (-c), hτ_inv c, fun i => by simpa using hτ_inv (-c) i⟩
  have h1 : ∀ i, (if i p = i q then T i • G i else 0) =
      ∑ c : Fin 3, if i p = c ∧ i q = c then T i • G i else 0 := by
    intro i
    by_cases h : i p = i q
    · rw [Finset.sum_eq_single (i p) (fun c _ hc => by simp [Ne.symm hc])
        (fun h' => absurd (Finset.mem_univ _) h')]
      simp [h]
    · rw [show (if i p = i q then T i • G i else 0) = 0 by simp [h]]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      simp only [ite_eq_right_iff, and_imp]
      intro h1 h2; exact absurd (h1.trans h2.symm) h
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  have h2 : ∀ c, (∑ i, if i p = c ∧ i q = c then T i • G i else 0) =
      ∑ i, if i p = 0 ∧ i q = 0 then T (τ c i) • G i else 0 := by
    intro c
    rw [← Equiv.sum_comp (e c)]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (if τ c i p = c ∧ τ c i q = c then T (τ c i) • G (τ c i) else 0) = _
    rw [hτp, hτq, show G (τ c i) = G i from hG i _ _]
    have hiff : (i p + c = c ∧ i q + c = c) ↔ (i p = 0 ∧ i q = 0) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1, by simpa using h2⟩
      · rintro ⟨h1, h2⟩; simp [h1, h2]
    simp only [hiff]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i p = 0 ∧ i q = 0
  · have hτ : ∀ c, τ c i = Function.update (Function.update i p c) q c := fun c => by
      simp [τ, h.1, h.2]
    simp only [h, and_self, ↓reduceIte, hτ]
    rw [← Finset.sum_smul, hT i p q hpq, zero_smul]
  · simp [h]

/-! ### Harmonicity of STF word polynomials for abstract coordinate derivations -/

section Abstract

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Leibniz rule for finite products. -/
theorem der_prod (d : Derivation ℝ A A) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → A) :
    d (∏ k ∈ s, f k) = ∑ k ∈ s, (∏ l ∈ s.erase k, f l) * d (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ k ∈ s, (∏ l ∈ (insert a s).erase k, f l) * d (f k) =
        f a * ((∏ l ∈ s.erase k, f l) * d (f k)) := fun k hk => by
      have hak : a ≠ k := by rintro rfl; exact ha hk
      rw [Finset.erase_insert_of_ne hak,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)), mul_assoc]
    rw [Finset.prod_insert ha, der_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.sum_congr rfl hs, Finset.mul_sum, add_comm]

theorem der_wordMono (D : Fin 3 → Derivation ℝ A A) (X : Fin 3 → A)
    (hDX : ∀ a b, D a (X b) = if a = b then 1 else 0) (a : Fin 3) {n : ℕ} (s : Finset (Fin n))
    (i : Fin n → Fin 3) :
    D a (∏ k ∈ s, X (i k)) = ∑ p ∈ s, if a = i p then ∏ k ∈ s.erase p, X (i k) else 0 := by
  rw [der_prod]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hDX]
  split_ifs <;> simp

theorem lapA_wordMono (D : Fin 3 → Derivation ℝ A A) (X : Fin 3 → A)
    (hDX : ∀ a b, D a (X b) = if a = b then 1 else 0) {n : ℕ} (i : Fin n → Fin 3) :
    lapA D (∏ k, X (i k)) = ∑ p, ∑ q ∈ univ.erase p,
      if i p = i q then ∏ k ∈ (univ.erase p).erase q, X (i k) else 0 := by
  unfold lapA
  have hinner : ∀ a : Fin 3, D a (D a (∏ k, X (i k))) = ∑ p, ∑ q ∈ univ.erase p,
      if a = i p ∧ a = i q then ∏ k ∈ (univ.erase p).erase q, X (i k) else 0 := by
    intro a
    rw [der_wordMono D X hDX a univ i, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : a = i p
    · simp only [hp, ↓reduceIte, true_and]
      rw [der_wordMono D X hDX]
    · simp [hp]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : i p = i q
  · rw [Finset.sum_eq_single (i p) (fun c _ hc => by simp [hc]) (by simp)]
    simp [h]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [ite_eq_right_iff, and_imp]
    intro h1 h2; exact absurd (h1.symm.trans h2) h

theorem lapA_sum_smul (D : Fin 3 → Derivation ℝ A A) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → A) : lapA D (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i • lapA D (F i) := by
  unfold lapA
  simp only [map_sum, Derivation.map_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]

/-- **The polynomial of a trace-free tensor is harmonic**: for any three coordinate derivations,
`Δ (Σᵢ Tᵢ X_{i₁} ⋯ X_{iₙ}) = 0`. -/
theorem lapA_stfWordPoly (D : Fin 3 → Derivation ℝ A A) (X : Fin 3 → A)
    (hDX : ∀ a b, D a (X b) = if a = b then 1 else 0) {n : ℕ} {T : Tensor n}
    (hT : IsTraceFree T) : lapA D (∑ i, T i • ∏ k, X (i k)) = 0 := by
  rw [lapA_sum_smul]
  simp_rw [lapA_wordMono D X hDX, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hpq : p ≠ q := Ne.symm (Finset.ne_of_mem_erase hq)
  have h := sum_trace_eq_zero hT hpq (fun i => ∏ k ∈ (univ.erase p).erase q, X (i k))
    (fun i c c' => Finset.prod_congr rfl fun k hk => by
      have hkq : k ≠ q := Finset.ne_of_mem_erase hk
      have hkp : k ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      rw [Function.update_of_ne hkq, Function.update_of_ne hkp])
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  split_ifs <;> simp

end Abstract

/-! ### Pure-`x` polynomials inside `X_p` -/

/-- Pure-`x` polynomials as elements of `X_p` (`x_a ↦ x^{e_a}`). -/
noncomputable def polyX (p : ℕ) : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] XSpace p :=
  MvPolynomial.aeval fun a => single p (ue a, 0) 1

theorem single_pow (m : QIdx) (k : ℕ) : (single p m 1 : XSpace p) ^ k = single p (k • m) 1 := by
  induction k with
  | zero => simp [one_def]
  | succ k ih => rw [pow_succ, ih, single_mul_single, succ_nsmul, mul_one]

theorem prod_single {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → QIdx) :
    ∏ k ∈ s, (single p (m k) 1 : XSpace p) = single p (∑ k ∈ s, m k) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [one_def]
  | insert a s ha ih => rw [Finset.prod_insert ha, ih, single_mul_single, Finset.sum_insert ha,
      mul_one]

theorem polyX_monomial (s : Fin 3 →₀ ℕ) (c : ℝ) :
    polyX p (MvPolynomial.monomial s c) = single p ((⇑s : Fin 3 → ℕ), 0) c := by
  rw [polyX, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [single_pow]
  rw [prod_single, Algebra.algebraMap_eq_smul_one, one_def, ← single_smul, mul_one,
    single_mul_single, zero_add, mul_one]
  congr 1
  rw [Prod.ext_iff]
  constructor
  · funext a
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [ue, hb]) (by simp)]
    simp [ue]
  · simp [Prod.snd_sum]

theorem pderivX_polyX (a : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    pderivX p a (polyX (p + 1) P) = polyX p (MvPolynomial.pderiv a P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [polyX_monomial, MvPolynomial.pderiv_monomial, polyX_monomial, single_eq_smul, map_smul,
      pderivX_single, one_smul, dcol]
    simp only [map_add, toX_single, Nat.cast_zero, mul_zero, single_zero, add_zero]
    rw [← single_smul, Finsupp.coe_tsub, Finsupp.single_eq_pi_single]
    congr 1
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]

theorem lapX_polyX (P : MvPolynomial (Fin 3) ℝ) :
    lapX (polyX 2 P) = polyX 0 (lapA (fun a => MvPolynomial.pderiv a) P) := by
  rw [lapX_apply, lapA, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (polyX 2 P : XSpace 2) = polyX (1 + 1) P from rfl, pderivX_polyX, pderivX_polyX]

theorem pderiv_X_eq (a b : Fin 3) :
    MvPolynomial.pderiv a (MvPolynomial.X b : MvPolynomial (Fin 3) ℝ) = if a = b then 1 else 0 := by
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-! ### STF harmonic polynomials -/

/-- The STF polynomial `Σᵢ Tᵢ X_{i₁} ⋯ X_{iₙ}` in `ℝ[x₀, x₁, x₂]`. -/
noncomputable def wordPoly {n : ℕ} (T : Tensor n) : MvPolynomial (Fin 3) ℝ :=
  ∑ i, T i • ∏ k, MvPolynomial.X (i k)

/-- The harmonic polynomial `(1/n!) Σᵢ Tᵢ x_{i₁} ⋯ x_{iₙ}` of a rank-`n` tensor, as an element of
`X₂` with every monomial free of `s`. -/
noncomputable def stfPoly (n : ℕ) (T : Tensor n) : XSpace 2 :=
  polyX 2 (((n.factorial : ℝ))⁻¹ • wordPoly T)

theorem lapA_wordPoly {n : ℕ} {T : Tensor n} (hT : T ∈ stf n) :
    lapA (fun a => MvPolynomial.pderiv a) (wordPoly T) = 0 :=
  lapA_stfWordPoly _ MvPolynomial.X pderiv_X_eq hT.2

/-- **STF polynomials are flat-harmonic**: `Δ (stfPoly n T) = 0` for `T ∈ stf n`. -/
theorem lapX_stfPoly {n : ℕ} {T : Tensor n} (hT : T ∈ stf n) : lapX (stfPoly n T) = 0 := by
  rw [stfPoly, lapX_polyX]
  have e : lapA (fun a => MvPolynomial.pderiv a) (((n.factorial : ℝ))⁻¹ • wordPoly T) =
      ((n.factorial : ℝ))⁻¹ • lapA (fun a => MvPolynomial.pderiv a) (wordPoly T) := by
    unfold lapA
    simp only [Derivation.map_smul, Finset.smul_sum]
  rw [e, lapA_wordPoly hT, smul_zero, map_zero]

theorem polyX_wordMono (p : ℕ) {n : ℕ} (i : Fin n → Fin 3) :
    polyX p (∏ k, MvPolynomial.X (i k)) = single p (∑ k, ue (i k), 0) 1 := by
  rw [map_prod]
  have h : ∀ k, polyX p (MvPolynomial.X (i k)) = single p (ue (i k), 0) 1 := fun k =>
    MvPolynomial.aeval_X _ _
  simp_rw [h]
  rw [prod_single]
  congr 1
  rw [Prod.ext_iff]
  exact ⟨by simp [Prod.fst_sum], by simp [Prod.snd_sum]⟩

theorem stfPoly_eq {n : ℕ} (T : Tensor n) :
    stfPoly n T = ∑ i, (T i / n.factorial) • single 2 (∑ k, ue (i k), 0) 1 := by
  rw [stfPoly, wordPoly, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, polyX_wordMono, smul_smul, div_eq_inv_mul]

/-! ### Taylor jets at the origin -/

/-- The canonical word `0^{α₀} 1^{α₁} 2^{α₂}` of length `|α|`. -/
def xword (α : Fin 3 → ℕ) (k : Fin (xdeg α)) : Fin 3 :=
  if (k : ℕ) < α 0 then 0 else if (k : ℕ) < α 0 + α 1 then 1 else 2

/-- The basis tensor `e_{u₁} ⊗ ⋯ ⊗ e_{uₙ}`. -/
noncomputable def basisT {n : ℕ} (u : Fin n → Fin 3) : Tensor n :=
  WithLp.toLp 2 (fun i => if i = u then 1 else 0)

theorem basisT_apply {n : ℕ} (u i : Fin n → Fin 3) : basisT u i = if i = u then 1 else 0 := rfl

/-- The tensor power `δ^{⊗ j}`. -/
noncomputable def deltaPow : (j : ℕ) → Tensor (2 * j)
  | 0 => WithLp.toLp 2 (fun _ => 1)
  | j + 1 => tprod (deltaPow j) delta2

theorem deltaPow_zero_apply (i : Fin (2 * 0) → Fin 3) : deltaPow 0 i = 1 := rfl

/-- The unsymmetrized jet `e_{word(α)} ⊗ δ^{⊗ j}` of `x^α s^j`. -/
noncomputable def rawJet (m : QIdx) : Tensor (qDeg m) := tprod (basisT (xword m.1)) (deltaPow m.2)

/-- The `n`-th derivative tensor at `0` of the monomial `x^α s^j` (zero unless `qDeg m = n`). -/
noncomputable def monoJet (n : ℕ) (m : QIdx) : Tensor n :=
  if h : qDeg m = n then ((n.factorial : ℕ) : ℝ) • reindex (finCongr h) (symz (rawJet m)) else 0

/-- Multi-indices of total degree `n`. -/
noncomputable def degSet (n : ℕ) : Finset QIdx :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
    (fun m => qDeg m = n)

theorem mem_degSet {n : ℕ} {m : QIdx} : m ∈ degSet n ↔ qDeg m = n := by
  simp only [degSet, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨fun i => ?_, ?_⟩, h⟩
    · have h1 := le_xdeg m.1 i
      unfold xdeg at h1
      unfold qDeg at h
      omega
    · unfold qDeg at h; omega

/-- **The degree-`n` Taylor jet at the origin**, a continuous linear map `X_p → Tensor n`. -/
noncomputable def jetL (p n : ℕ) : XSpace p →L[ℝ] Tensor n :=
  ∑ m ∈ degSet n, (coeffL p m).smulRight (monoJet n m)

/-- The degree-`n` Taylor jet of `g` at the origin. -/
noncomputable def jetAtZero {p : ℕ} (n : ℕ) (g : XSpace p) : Tensor n := jetL p n g

theorem jetAtZero_eq {p : ℕ} (n : ℕ) (g : XSpace p) :
    jetAtZero n g = ∑ m ∈ degSet n, coeff g m • monoJet n m := by
  simp [jetAtZero, jetL]

theorem jetAtZero_single {p : ℕ} (n : ℕ) (m : QIdx) :
    jetAtZero n (single p m 1) = if qDeg m = n then monoJet n m else 0 := by
  rw [jetAtZero_eq]
  simp only [coeff_single, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' (degSet n) m (fun m' => monoJet n m')]
  by_cases hm : qDeg m = n <;> simp [hm, mem_degSet]

theorem stfProj_rawJet_succ (α : Fin 3 → ℕ) (j : ℕ) :
    stfProj (qDeg (α, j + 1)) (rawJet (α, j + 1)) = 0 := by
  have e := tprod_assoc (basisT (xword α)) (deltaPow j) delta2
  have e' : tprod (basisT (xword α)) (tprod (deltaPow j) delta2) =
      reindex (finCongr (add_assoc (xdeg α) (2 * j) 2))
        (tprod (tprod (basisT (xword α)) (deltaPow j)) delta2) := by
    rw [e]; ext i; simp [Function.comp_def]
  show stfProj (xdeg α + (2 * j + 2)) (tprod (basisT (xword α)) (tprod (deltaPow j) delta2)) = 0
  rw [e', stfProj_reindex, stfProj_tprod_delta2, reindex_zero]

/-- Monomials carrying a factor `s` have STF-trivial jets. -/
theorem stfProj_monoJet (n : ℕ) {m : QIdx} (hm : m.2 ≠ 0) : stfProj n (monoJet n m) = 0 := by
  unfold monoJet
  split_ifs with h
  · obtain ⟨α, j⟩ := m
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp only at hm; omega⟩
    rw [map_smul, stfProj_reindex, stfProj_symz, stfProj_rawJet_succ, reindex_zero, smul_zero]
  · exact map_zero _

/-- **Mod-`s` STF jet invariance (Lemma 9)**: every `s`-divisible series has identically vanishing
STF Taylor jets at the origin. -/
theorem stfProj_jetAtZero_of_isSDivisible {p : ℕ} {g : XSpace p} (hg : IsSDivisible g) (n : ℕ) :
    stfProj n (jetAtZero n g) = 0 := by
  rw [jetAtZero_eq, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [map_smul]
  by_cases hm : m.2 = 0
  · rw [hg m hm, zero_smul]
  · rw [stfProj_monoJet n hm, smul_zero]

/-! #### Jet recovery for STF polynomials -/

/-- Number of occurrences of the letter `a` in the word `u`. -/
def wcount {n : ℕ} (u : Fin n → Fin 3) (a : Fin 3) : ℕ := (univ.filter fun k => u k = a).card

theorem sum_ue_apply {n : ℕ} (u : Fin n → Fin 3) (a : Fin 3) : (∑ k, ue (u k)) a = wcount u a := by
  simp only [Finset.sum_apply, ue, Pi.single_apply, wcount, Finset.card_filter]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp_all

theorem xdeg_sum_ue {n : ℕ} (u : Fin n → Fin 3) : xdeg (∑ k, ue (u k)) = n := by
  have hc : ∀ c : Fin 3, xdeg (ue c) = 1 := fun c => by
    unfold xdeg ue; fin_cases c <;> simp
  have h : ∀ k, xdeg (ue (u k)) = 1 := fun k => hc (u k)
  have hadd : ∀ (s : Finset (Fin n)), xdeg (∑ k ∈ s, ue (u k)) = ∑ k ∈ s, xdeg (ue (u k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp [xdeg]; ring
  rw [hadd, Finset.sum_congr rfl fun k _ => h k]
  simp

theorem qDeg_wordIdx {n : ℕ} (u : Fin n → Fin 3) : qDeg (∑ k, ue (u k), 0) = n := by
  rw [qDeg_mk, xdeg_sum_ue]; rfl

/-- Words with the same letter counts differ by a permutation of positions. -/
theorem exists_perm_of_wcount_eq {n : ℕ} (u v : Fin n → Fin 3) (h : ∀ a, wcount u a = wcount v a) :
    ∃ σ : Equiv.Perm (Fin n), v = u ∘ σ := by
  have e : ∀ a, {k // v k = a} ≃ {k // u k = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact (h a).symm)
  let σ : Fin n ≃ Fin n := (Equiv.sigmaFiberEquiv v).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine ⟨σ, funext fun k => ?_⟩
  exact ((e (v k)) ⟨k, rfl⟩).2.symm

theorem symz_reindex_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Tensor n) :
    symz (reindex σ X) = symz X := by
  ext i
  simp only [symz_apply, reindex_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun τ => by simp [Function.comp_assoc])

theorem reindex_finCongr_symz {p q : ℕ} (h : p = q) (X : Tensor p) :
    reindex (finCongr h) (symz X) = symz (reindex (finCongr h) X) := by
  subst h
  have : ∀ Y : Tensor p, reindex (finCongr rfl) Y = Y := fun Y => by ext i; simp
  rw [this, this]

theorem reindex_basisT {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 3) :
    reindex σ (basisT u) = basisT (u ∘ σ.symm) := by
  ext i
  simp only [reindex_apply, basisT]
  have : (i ∘ σ = u) ↔ (i = u ∘ σ.symm) := by
    constructor
    · rintro rfl; funext k; simp
    · rintro rfl; funext k; simp
  simp [this]

theorem symz_basisT_eq {n : ℕ} (u v : Fin n → Fin 3) (h : ∀ a, wcount u a = wcount v a) :
    symz (basisT v) = symz (basisT u) := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_wcount_eq u v h
  rw [← symz_reindex_perm σ.symm (basisT u), reindex_basisT]
  simp

theorem symz_sum_smul {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → Tensor n) :
    symz (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i • symz (X i) := by
  ext j
  simp only [symz_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

theorem sum_smul_basisT {n : ℕ} (T : Tensor n) : ∑ i, T i • basisT i = T := by
  ext j
  simp [basisT, WithLp.ofLp_sum, Finset.sum_apply]

/-- The letter counts of the canonical word. -/
theorem wcount_xword_cast (β : Fin 3 → ℕ) {n : ℕ} (h : n = xdeg β) (a : Fin 3) :
    wcount (fun k : Fin n => xword β (Fin.cast h k)) a = β a := by
  subst h
  simp only [Fin.cast_eq_self, wcount]
  rw [Finset.card_filter]
  set A := β 0
  set B := β 1
  set C := β 2
  let w : ℕ → ℕ := fun k => if (if k < A then (0 : Fin 3) else if k < A + B then 1 else 2) = a
    then 1 else 0
  have e : ∑ k : Fin (xdeg β), (if xword β k = a then 1 else 0) = ∑ k ∈ Finset.range (xdeg β), w k :=
    Fin.sum_univ_eq_sum_range w (xdeg β)
  rw [e, show xdeg β = A + B + C from rfl, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range A, w x = ∑ _x ∈ Finset.range A, (if (0 : Fin 3) = a then 1 else 0) :=
    Finset.sum_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      simp [w, this]
  have h1 : ∑ x ∈ Finset.range B, w (A + x) =
      ∑ _x ∈ Finset.range B, (if (1 : Fin 3) = a then 1 else 0) :=
    Finset.sum_congr rfl fun x hx => by
      have := Finset.mem_range.mp hx
      simp [w, show ¬ (A + x < A) by omega, show A + x < A + B by omega]
  have h2 : ∑ x ∈ Finset.range C, w (A + B + x) =
      ∑ _x ∈ Finset.range C, (if (2 : Fin 3) = a then 1 else 0) :=
    Finset.sum_congr rfl fun x _ => by
      simp [w, show ¬ (A + B + x < A) by omega, show ¬ (A + B + x < A + B) by omega]
  rw [h0, h1, h2]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  fin_cases a <;> simp [A, B, C]

theorem castWord_aux {β : Fin 3 → ℕ} {n : ℕ} (h : qDeg (β, 0) = n) : n = xdeg β := h.symm

/-- The canonical word of `β`, read in positions `Fin n` with `n = |β|`. -/
def castWord (β : Fin 3 → ℕ) {n : ℕ} (h : qDeg (β, 0) = n) (k : Fin n) : Fin 3 :=
  xword β (Fin.cast (castWord_aux h) k)

theorem reindex_rawJet_zero (β : Fin 3 → ℕ) {n : ℕ} (h : qDeg (β, 0) = n) :
    reindex (finCongr h) (rawJet (β, 0)) = basisT (castWord β h) := by
  subst h
  ext i
  have key : ((i ∘ ⇑(finCongr (rfl : qDeg (β, 0) = qDeg (β, 0)))) ∘ Fin.castAdd (2 * 0) =
      xword β) ↔ i = castWord β rfl := by
    constructor
    · intro hh
      funext k
      exact congrFun hh (Fin.cast (castWord_aux rfl) k)
    · rintro rfl
      rfl
  show basisT (xword β) ((i ∘ ⇑(finCongr (rfl : qDeg (β, 0) = qDeg (β, 0)))) ∘
      Fin.castAdd (2 * 0)) * deltaPow 0 ((i ∘ ⇑(finCongr (rfl : qDeg (β, 0) = qDeg (β, 0)))) ∘
      Fin.natAdd (xdeg β)) = basisT (castWord β rfl) i
  rw [deltaPow_zero_apply, mul_one, basisT_apply, basisT_apply]
  exact if_congr key rfl rfl

theorem wcount_castWord (β : Fin 3 → ℕ) {n : ℕ} (h : qDeg (β, 0) = n) (a : Fin 3) :
    wcount (castWord β h) a = β a :=
  wcount_xword_cast β (castWord_aux h) a

/-- `n! • symz(e_word)` at the canonical word equals `n! • symz(e_u)` for any word `u` with the
same counts. -/
theorem monoJet_of_eq {n : ℕ} {m : QIdx} (h : qDeg m = n) :
    monoJet n m = ((n.factorial : ℕ) : ℝ) • reindex (finCongr h) (symz (rawJet m)) := by
  unfold monoJet
  split_ifs
  rfl

theorem monoJet_word {n : ℕ} (u : Fin n → Fin 3) :
    monoJet n (∑ k, ue (u k), 0) = ((n.factorial : ℕ) : ℝ) • symz (basisT u) := by
  have h := qDeg_wordIdx u
  rw [monoJet_of_eq h, reindex_finCongr_symz, reindex_rawJet_zero,
    symz_basisT_eq u _ fun a => by rw [wcount_castWord, sum_ue_apply]]

/-- **Jet recovery**: the degree-`n` Taylor jet of `stfPoly n T` is `T` for symmetric `T`. -/
theorem jetAtZero_stfPoly {n : ℕ} {T : Tensor n} (hT : IsSymm T) : jetAtZero n (stfPoly n T) = T := by
  rw [stfPoly_eq]
  simp only [jetAtZero] at *
  rw [map_sum]
  simp only [map_smul]
  have h : ∀ i : Fin n → Fin 3, jetAtZero n (single 2 (∑ k, ue (i k), 0) 1) =
      ((n.factorial : ℕ) : ℝ) • symz (basisT i) := fun i => by
    rw [jetAtZero_single, ite_eq_left_of_eq_true _ _ (eq_true (qDeg_wordIdx i)), monoJet_word]
  simp only [jetAtZero] at h
  simp_rw [h, smul_smul]
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  simp_rw [div_mul_cancel₀ _ hf]
  rw [← symz_sum_smul, sum_smul_basisT, symz_of_isSymm hT]

/-- The degree-`n` jet of `stfPoly k T` vanishes for `k ≠ n`. -/
theorem jetAtZero_stfPoly_ne {n k : ℕ} (hkn : k ≠ n) (T : Tensor k) :
    jetAtZero n (stfPoly k T) = 0 := by
  rw [stfPoly_eq]
  simp only [jetAtZero] at *
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  have := jetAtZero_single (p := 2) n (∑ l, ue (i l), 0)
  simp only [jetAtZero] at this
  rw [this, ite_eq_right_of_eq_false _ _ (eq_false (by rw [qDeg_wordIdx]; exact hkn)), smul_zero]

/-! ### The harmonic potential with prescribed STF jets -/

theorem idxWeight_word {n : ℕ} (u : Fin n → Fin 3) :
    idxWeight 2 (∑ k, ue (u k), 0) = ((n : ℝ) + 1) ^ 2 := by
  unfold idxWeight qWeight
  rw [qDeg_wordIdx]
  simp

/-- `‖stfPoly n T‖ ≤ (n+1)² 3ⁿ ‖T‖ / n!`. -/
theorem norm_stfPoly_le {n : ℕ} (T : Tensor n) :
    ‖stfPoly n T‖ ≤ ((n : ℝ) + 1) ^ 2 * 3 ^ n / n.factorial * ‖T‖ := by
  rw [stfPoly_eq]
  calc ‖∑ i : Fin n → Fin 3, (T i / n.factorial) • single 2 (∑ k, ue (i k), 0) 1‖
      ≤ ∑ i : Fin n → Fin 3, ‖(T i / n.factorial) • single 2 (∑ k, ue (i k), 0) 1‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin n → Fin 3, ‖T‖ / n.factorial * ((n : ℝ) + 1) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, norm_single, abs_one, one_mul, idxWeight_word, Real.norm_eq_abs, abs_div,
          Nat.abs_cast]
        gcongr
        exact abs_le_norm T i
    _ = ((n : ℝ) + 1) ^ 2 * 3 ^ n / n.factorial * ‖T‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

theorem coeff_stfPoly_of_snd_ne {n : ℕ} (T : Tensor n) {m : QIdx} (hm : m.2 ≠ 0) :
    coeff (stfPoly n T) m = 0 := by
  rw [stfPoly_eq, ← coeffL_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, coeffL_apply, coeff_single]
  split_ifs with h
  · exact absurd (by rw [h]) hm
  · exact smul_zero _

theorem summable_sq_geom : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert (h2.add (h1.mul_left 2)).add h0 using 1
  funext n
  ring

theorem factorialClass_norm_le {M : (n : ℕ) → Tensor n} {C L : ℝ}
    (h : ∀ n, |‖M n‖| ≤ C * L ^ n * n.factorial) (n : ℕ) :
    ‖M n‖ ≤ |C| * |L| ^ n * n.factorial := by
  have := (le_abs_self ‖M n‖).trans ((h n).trans (le_abs_self _))
  rwa [abs_mul, abs_mul, abs_pow, Nat.abs_cast] at this

/-- The harmonic potential `Σₙ ρⁿ ⟨Mₙ, x^{⊗n}⟩ / n!` in `X₂` (meaningful when the series is
summable; see `harmonicPotential_spec`). -/
noncomputable def harmonicPotential (ρ : ℝ) (M : (n : ℕ) → Tensor n) : XSpace 2 :=
  ∑' n, ρ ^ n • stfPoly n (M n)

/-- **Harmonic potential with prescribed STF jets.** For an STF sequence of factorial class there
is `ρ₀ > 0` such that for every `0 < ρ ≤ ρ₀` the series converges unconditionally in `X₂`, is
annihilated by the flat Laplacian, has no `s`-dependence, and has `n`-th STF jet `ρⁿ Mₙ` at the
origin. -/
theorem harmonicPotential_spec {M : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hF : FactorialClass M) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      Summable (fun n => ρ ^ n • stfPoly n (M n)) ∧
      lapX (harmonicPotential ρ M) = 0 ∧
      (∀ m : QIdx, m.2 ≠ 0 → coeff (harmonicPotential ρ M) m = 0) ∧
      ∀ n, jetAtZero n (harmonicPotential ρ M) = ρ ^ n • M n := by
  obtain ⟨C, L, hCL⟩ := hF
  refine ⟨1 / (6 * (|L| + 1)), by positivity, fun ρ hρ hρ₀ => ?_⟩
  have hS : Summable (fun n => ρ ^ n • stfPoly n (M n)) := by
    have hr : 3 * ρ * |L| ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hρ₀
      nlinarith [abs_nonneg L]
    have hr0 : 0 ≤ 3 * ρ * |L| := by positivity
    refine Summable.of_norm_bounded (summable_sq_geom.mul_left |C|) fun n => ?_
    have hMn := factorialClass_norm_le hCL n
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hρ]
    calc ρ ^ n * ‖stfPoly n (M n)‖
        ≤ ρ ^ n * (((n : ℝ) + 1) ^ 2 * 3 ^ n / n.factorial * (|C| * |L| ^ n * n.factorial)) := by
          gcongr
          exact (norm_stfPoly_le _).trans (mul_le_mul_of_nonneg_left hMn (by positivity))
      _ = |C| * (((n : ℝ) + 1) ^ 2 * (3 * ρ * |L|) ^ n) := by
          have : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ |C| * (((n : ℝ) + 1) ^ 2 * (1 / 2) ^ n) := by gcongr
  refine ⟨hS, ?_, ?_, ?_⟩
  · have h0 : ∀ n, lapX (ρ ^ n • stfPoly n (M n)) = 0 := fun n => by
      rw [map_smul, lapX_stfPoly (hM n), smul_zero]
    rw [harmonicPotential, ContinuousLinearMap.map_tsum lapX hS]
    simp only [h0, tsum_zero]
  · intro m hm
    have h0 : ∀ n, coeffL 2 m (ρ ^ n • stfPoly n (M n)) = 0 := fun n => by
      rw [map_smul, coeffL_apply, coeff_stfPoly_of_snd_ne _ hm, smul_zero]
    rw [harmonicPotential, ← coeffL_apply, ContinuousLinearMap.map_tsum (coeffL 2 m) hS]
    simp only [h0, tsum_zero]
  · intro n
    have hk : ∀ k, jetL 2 n (ρ ^ k • stfPoly k (M k)) = ρ ^ k • jetAtZero n (stfPoly k (M k)) :=
      fun k => map_smul _ _ _
    rw [harmonicPotential, jetAtZero, ContinuousLinearMap.map_tsum (jetL 2 n) hS]
    simp only [hk]
    rw [tsum_eq_single n fun k hkn => by rw [jetAtZero_stfPoly_ne hkn, smul_zero],
      jetAtZero_stfPoly (hM n).1]

/-- The evaluated harmonic potential is a genuine harmonic function on the open quarter-cube. -/
theorem laplacian_evalX_eq_zero_of_lapX {g : XSpace 2} (hg : lapX g = 0) {x : Fin 3 → ℝ}
    (hx : ∀ i, |x i| < 1 / 4) :
    ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX g (Function.update x a u)) t) (x a) = 0 := by
  rw [laplacian_evalX g hx, hg]
  exact map_zero (evalL 0 x fun i => (hx i).le)

/-! ### General-rank injectivity of the centering map

The key fact (no nonzero STF tensor `M` has `stfProj (v ⊗ M) = 0` for `v ≠ 0`) is reduced, after
a reflection `v ↦ |v| e₀`, a tensor Fischer decomposition and the polynomial dictionary
`T ↦ Σᵢ Tᵢ x_{i₁} ⋯ x_{iₙ}`, to two facts in `ℝ[x₀, x₁, x₂]`: `x₀ ∣ b` whenever `x₀ a = r² b`, and
no nonzero harmonic homogeneous polynomial is divisible by `r²`. -/

/-! #### Polynomial facts -/

/-- The coordinate derivations of `ℝ[x₀, x₁, x₂]`. -/
noncomputable abbrev pD : Fin 3 → Derivation ℝ (MvPolynomial (Fin 3) ℝ) (MvPolynomial (Fin 3) ℝ) :=
  fun a => MvPolynomial.pderiv a

/-- `r² = x₀² + x₁² + x₂²` in `ℝ[x₀, x₁, x₂]`. -/
noncomputable abbrev rsq : MvPolynomial (Fin 3) ℝ := sA MvPolynomial.X

theorem isHomogeneous_rsq : rsq.IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    rw [sq]; exact (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ i)

theorem isHomogeneous_rsq_pow (m : ℕ) : (rsq ^ m).IsHomogeneous (2 * m) := by
  induction m with
  | zero => simpa using MvPolynomial.isHomogeneous_one (Fin 3) ℝ
  | succ m ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul isHomogeneous_rsq

theorem rsq_ne_zero : rsq ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ : Fin 3 => (1 : ℝ)) h
  norm_num [sA, Fin.sum_univ_three] at this

/-- Euler's identity for a cofactor of a homogeneous multiple of `r^{2m}`. -/
theorem euler_of_isHomogeneous {m d : ℕ} {g : MvPolynomial (Fin 3) ℝ}
    (h : (rsq ^ m * g).IsHomogeneous (d + 2 * m)) :
    eulerA pD MvPolynomial.X g = (d : ℝ) • g := by
  have e1 := h.sum_X_mul_pderiv
  have e2 := (isHomogeneous_rsq_pow m).sum_X_mul_pderiv
  have e3 : ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i (rsq ^ m * g) =
      rsq ^ m * eulerA pD MvPolynomial.X g +
        g * ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i (rsq ^ m) := by
    simp only [Derivation.leibniz, smul_eq_mul, eulerA, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e1, e2] at e3
  have key : rsq ^ m * (eulerA pD MvPolynomial.X g - (d : MvPolynomial (Fin 3) ℝ) * g) = 0 := by
    simp only [nsmul_eq_mul] at e3
    push_cast at e3
    linear_combination -e3
  have := (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ rsq_ne_zero)
  rw [sub_eq_zero] at this
  rw [this, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- A homogeneous multiple of `r^{2k}` of degree `< 2k` vanishes. -/
theorem eq_zero_of_isHomogeneous_lt {k n : ℕ} {f : MvPolynomial (Fin 3) ℝ}
    (h : (rsq ^ k * f).IsHomogeneous n) (hn : n < 2 * k) : f = 0 := by
  by_contra hf
  have hp : rsq ^ k ≠ 0 := pow_ne_zero _ rsq_ne_zero
  have h1 := h.totalDegree (mul_ne_zero hp hf)
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp hf,
    (isHomogeneous_rsq_pow k).totalDegree hp] at h1
  omega

/-- **No harmonic multiple of `r^{2m}`**: if `r^{2m} g` is homogeneous and harmonic (`m ≥ 1`), then
`g = 0`. -/
theorem eq_zero_of_harmonic_rsq_pow_mul (d : ℕ) : ∀ (m : ℕ) (g : MvPolynomial (Fin 3) ℝ), 1 ≤ m →
    (rsq ^ m * g).IsHomogeneous (d + 2 * m) → lapA pD (rsq ^ m * g) = 0 → g = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro m g hm hH hL
  have hlap := lap_radial_power_mul pD MvPolynomial.X pderiv_X_eq hm g (euler_of_isHomogeneous hH)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, hL] at hlap
  set c : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * (2 * (d : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) + 1) with hc_def
  have hc : c ≠ 0 := by positivity
  have key : rsq ^ k * (c • g + rsq * lapA pD g) = 0 := by
    rw [mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ]
    exact hlap.symm
  have h0 := (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ rsq_ne_zero)
  set g₁ := -(c⁻¹) • lapA pD g with hg₁
  have hg : g = rsq * g₁ := by
    have e : rsq * lapA pD g = -(c • g) := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)
    rw [hg₁, mul_smul_comm, e, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  have hH' : rsq ^ (k + 1 + 1) * g₁ = rsq ^ (k + 1) * g := by
    conv_rhs => rw [hg]
    ring
  by_cases hd : 2 ≤ d
  · have hrec := ih (d - 2) (by omega) (k + 1 + 1) g₁ (by omega)
      (by rw [hH']; convert hH using 1; omega) (by rw [hH']; exact hL)
    rw [hg, hrec, mul_zero]
  · have := eq_zero_of_isHomogeneous_lt (k := k + 1 + 1) (by rw [hH']; exact hH) (by omega)
    rw [hg, this, mul_zero]

/-- **Division by `x₀`**: `x₀ a = r² b` forces `x₀ ∣ b`. -/
theorem X0_dvd_of_mul_eq {a b : MvPolynomial (Fin 3) ℝ} (h : MvPolynomial.X 0 * a = rsq * b) :
    MvPolynomial.X 0 ∣ b := by
  set c : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 with hc_def
  have hX1 : MvPolynomial.finSuccEquiv ℝ 2 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, MvPolynomial.finSuccEquiv_X_succ]
  have hX2 : MvPolynomial.finSuccEquiv ℝ 2 (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := by
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, MvPolynomial.finSuccEquiv_X_succ]
  have hs : MvPolynomial.finSuccEquiv ℝ 2 rsq = Polynomial.X ^ 2 + Polynomial.C c := by
    simp only [rsq, sA, Fin.sum_univ_three, map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      hX1, hX2, hc_def]
    ring
  have h1 : Polynomial.X * MvPolynomial.finSuccEquiv ℝ 2 a =
      (Polynomial.X ^ 2 + Polynomial.C c) * MvPolynomial.finSuccEquiv ℝ 2 b := by
    have := congrArg (MvPolynomial.finSuccEquiv ℝ 2) h
    rwa [map_mul, map_mul, MvPolynomial.finSuccEquiv_X_zero, hs] at this
  have hc : c ≠ 0 := by
    intro hc
    have := congrArg (MvPolynomial.eval fun _ : Fin 2 => (1 : ℝ)) hc
    norm_num [hc_def] at this
  have h2 := congrArg (fun p : Polynomial (MvPolynomial (Fin 2) ℝ) => p.coeff 0) h1
  simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_zero] at h2
  have hb : (MvPolynomial.finSuccEquiv ℝ 2 b).coeff 0 = 0 := by
    have : c * (MvPolynomial.finSuccEquiv ℝ 2 b).coeff 0 = 0 := by simpa using h2.symm
    exact (mul_eq_zero.mp this).resolve_left hc
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hb
  refine ⟨(MvPolynomial.finSuccEquiv ℝ 2).symm q, (MvPolynomial.finSuccEquiv ℝ 2).injective ?_⟩
  rw [map_mul, AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero, hq]

/-- A harmonic homogeneous polynomial `h` with `x₀ h ∈ r² ℝ[x]` vanishes. -/
theorem eq_zero_of_harmonic_X0_mul {ℓ : ℕ} {h b : MvPolynomial (Fin 3) ℝ}
    (hh : h.IsHomogeneous ℓ) (hL : lapA pD h = 0) (hb : MvPolynomial.X 0 * h = rsq * b) :
    h = 0 := by
  obtain ⟨b₁, rfl⟩ := X0_dvd_of_mul_eq hb
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have e : h = rsq ^ 1 * b₁ := mul_left_cancel₀ hX (by rw [hb, pow_one]; ring)
  rw [e] at hh hL ⊢
  by_cases hℓ : 2 ≤ ℓ
  · rw [eq_zero_of_harmonic_rsq_pow_mul (ℓ - 2) 1 b₁ le_rfl (by convert hh using 1; omega) hL,
      mul_zero]
  · rw [eq_zero_of_isHomogeneous_lt hh (by omega), mul_zero]

/-! #### The polynomial dictionary -/

theorem sum_fun_fin_one {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Fin 3) → M) :
    ∑ i, f i = ∑ a, f (fun _ => a) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) f (fun a => f fun _ => a) fun i =>
    congrArg f (funext fun k => by fin_cases k; rfl)

theorem sum_fun_fin_two {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 3) → M) :
    ∑ i, f i = ∑ a, ∑ b, f ![a, b] := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 3) _ _ fun i =>
    congrArg f (funext fun k => by fin_cases k <;> rfl)

theorem wordPoly_tprod {n m : ℕ} (a : Tensor n) (b : Tensor m) :
    wordPoly (tprod a b) = wordPoly a * wordPoly b := by
  unfold wordPoly
  rw [sum_split, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tprod_apply, append_comp_castAdd, append_comp_natAdd, Fin.prod_univ_add,
    smul_mul_smul_comm]
  simp only [Fin.append_left, Fin.append_right]

theorem wordPoly_reindex {p q : ℕ} (e : Fin p ≃ Fin q) (T : Tensor p) :
    wordPoly (reindex e T) = wordPoly T := by
  unfold wordPoly
  calc ∑ i, reindex e T i • ∏ k, MvPolynomial.X (i k)
      = ∑ i : Fin q → Fin 3, T (i ∘ e) • ∏ k, MvPolynomial.X ((i ∘ e) (e.symm k)) := by
        simp [reindex_apply]
    _ = ∑ j, T j • ∏ k, MvPolynomial.X (j (e.symm k)) :=
        sum_reindex e (fun j => T j • ∏ k, MvPolynomial.X (j (e.symm k)))
    _ = ∑ j, T j • ∏ k, MvPolynomial.X (j k) :=
        Finset.sum_congr rfl fun j _ => by rw [e.symm.prod_comp (fun k => MvPolynomial.X (j k))]

theorem wordPoly_symz {n : ℕ} (T : Tensor n) : wordPoly (symz T) = wordPoly T := by
  have e : ∀ σ : Equiv.Perm (Fin n),
      ∑ i, T (i ∘ σ) • ∏ k, MvPolynomial.X (i k) = wordPoly T := fun σ => wordPoly_reindex σ T
  calc wordPoly (symz T)
      = ∑ i : Fin n → Fin 3, (((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), T (i ∘ σ)) •
          ∏ k, MvPolynomial.X (i k) := rfl
    _ = ((n.factorial : ℝ))⁻¹ • ∑ σ : Equiv.Perm (Fin n),
          ∑ i : Fin n → Fin 3, T (i ∘ σ) • ∏ k, MvPolynomial.X (i k) := by
        simp_rw [mul_smul, Finset.sum_smul]
        rw [← Finset.smul_sum, Finset.sum_comm]
    _ = wordPoly T := by
        simp_rw [e]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem wordPoly_delta2 : wordPoly delta2 = rsq := by
  unfold wordPoly
  rw [sum_fun_fin_two]
  simp [Fin.prod_univ_two, sA, sq]

/-- The rank-one tensor of a vector. -/
noncomputable def vecToTensor1 (v : EuclideanSpace ℝ (Fin 3)) : Tensor 1 :=
  WithLp.toLp 2 (fun i => v (i 0))

theorem wordPoly_vec (v : EuclideanSpace ℝ (Fin 3)) :
    wordPoly (vecToTensor1 v) = ∑ a, v a • MvPolynomial.X a := by
  unfold wordPoly
  rw [sum_fun_fin_one]
  simp [vecToTensor1]

theorem isHomogeneous_wordPoly {n : ℕ} (T : Tensor n) : (wordPoly T).IsHomogeneous n := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have hp : (∏ k, MvPolynomial.X (i k) : MvPolynomial (Fin 3) ℝ).IsHomogeneous n := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun k => MvPolynomial.X (i k))
      (fun _ => 1) fun k _ => MvPolynomial.isHomogeneous_X ℝ (i k)
  rw [MvPolynomial.smul_eq_C_mul]
  simpa using (MvPolynomial.isHomogeneous_C (σ := Fin 3) (T i)).mul hp

theorem prod_X_eq_monomial {n : ℕ} (i : Fin n → Fin 3) :
    (∏ k, MvPolynomial.X (i k) : MvPolynomial (Fin 3) ℝ) =
      MvPolynomial.monomial (∑ k, Finsupp.single (i k) 1) 1 := by
  rw [MvPolynomial.monomial_sum_one]
  rfl

theorem degFinsupp_apply {n : ℕ} (i : Fin n → Fin 3) (a : Fin 3) :
    (∑ k, Finsupp.single (i k) 1 : Fin 3 →₀ ℕ) a = wcount i a := by
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply, wcount, Finset.card_filter]

/-- **Polarization**: a symmetric tensor is determined by its polynomial. -/
theorem eq_zero_of_wordPoly_eq_zero {n : ℕ} {T : Tensor n} (hT : IsSymm T)
    (h : wordPoly T = 0) : T = 0 := by
  ext i₀
  set μ : Fin 3 →₀ ℕ := ∑ k, Finsupp.single (i₀ k) 1
  have hc : (wordPoly T).coeff μ = 0 := by rw [h]; simp
  simp only [wordPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, prod_X_eq_monomial,
    MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at hc
  have key : ∀ i : Fin n → Fin 3, (∑ k, Finsupp.single (i k) 1 : Fin 3 →₀ ℕ) = μ → T i = T i₀ := by
    intro i hi
    have hw : ∀ a, wcount i₀ a = wcount i a := fun a => by
      rw [← degFinsupp_apply, ← degFinsupp_apply, hi]
    obtain ⟨σ, rfl⟩ := exists_perm_of_wcount_eq i₀ i hw
    exact hT σ i₀
  have e : ∑ i : Fin n → Fin 3, (if (∑ k, Finsupp.single (i k) 1 : Fin 3 →₀ ℕ) = μ then T i else 0)
      = ∑ i : Fin n → Fin 3, (if (∑ k, Finsupp.single (i k) 1 : Fin 3 →₀ ℕ) = μ then T i₀ else 0) :=
    Finset.sum_congr rfl fun i _ => by
      split_ifs with hi
      · exact key i hi
      · rfl
  rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hc
  have hpos : (Finset.univ.filter fun i : Fin n → Fin 3 =>
      (∑ k, Finsupp.single (i k) 1 : Fin 3 →₀ ℕ) = μ).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨i₀, by simp [μ]⟩
  have := (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hpos)
  simpa using this

/-! #### Tensor Fischer decomposition -/

/-- `S ↦ sym(S ⊗ δ)`. -/
noncomputable def deltaLift (n : ℕ) : Tensor n →ₗ[ℝ] Tensor (n + 2) where
  toFun S := symz (tprod S delta2)
  map_add' S S' := by
    ext i
    simp only [symz_apply, tprod_apply, WithLp.ofLp_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, mul_add]
  map_smul' c S := by
    ext i
    simp only [symz_apply, tprod_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_perm_two {N : ℕ} {p q a b : Fin N} (hpq : p ≠ q) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin N), σ a = p ∧ σ b = q := by
  set q₁ := Equiv.swap p a q
  have hq₁ : a ≠ q₁ := by
    intro h
    have : Equiv.swap p a p = Equiv.swap p a q := by rw [Equiv.swap_apply_left]; exact h
    exact hpq ((Equiv.swap p a).injective this)
  let ρ : Equiv.Perm (Fin N) := Equiv.swap q₁ b * Equiv.swap p a
  have hρp : ρ p = a := by
    show Equiv.swap q₁ b (Equiv.swap p a p) = a
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hq₁ hab]
  have hρq : ρ q = b := by
    show Equiv.swap q₁ b (Equiv.swap p a q) = b
    exact Equiv.swap_apply_left _ _
  exact ⟨ρ.symm, (Equiv.symm_apply_eq ρ).mpr hρp.symm, (Equiv.symm_apply_eq ρ).mpr hρq.symm⟩

/-- A symmetric tensor whose last-pair trace vanishes is trace-free. -/
theorem isTraceFree_of_contrR_delta2 {n : ℕ} {w : Tensor (n + 2)} (hw : IsSymm w)
    (h : contrR w delta2 = 0) : IsTraceFree w := by
  intro i p q hpq
  have hab : (Fin.natAdd n (0 : Fin 2) : Fin (n + 2)) ≠ Fin.natAdd n 1 := by
    simp [Fin.ext_iff]
  obtain ⟨σ, hσp, hσq⟩ := exists_perm_two hpq hab
  have hsum : ∀ i' : Fin n → Fin 3, ∑ c : Fin 3, w (Fin.append i' (fun _ => c)) = 0 := by
    intro i'
    have e : contrR w delta2 i' = ∑ c : Fin 3, w (Fin.append i' (fun _ => c)) := by
      rw [contrR_apply, sum_fun_fin_two]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · have hk : (![a, a] : Fin 2 → Fin 3) = fun _ => a := by
          funext k; fin_cases k <;> rfl
        rw [hk, delta2_apply]
        simp
      · intro b _ hb
        rw [delta2_apply]
        simp [Ne.symm hb]
      · simp
    rw [← e, h]
    simp
  rw [← hsum (fun k => i (σ (Fin.castAdd 2 k)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← hw σ]
  refine congrArg (fun x => w x) (funext fun k => ?_)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · have h1 : σ (Fin.castAdd 2 k) ≠ p := by
      rw [← hσp]; exact fun e => by have h1 := congrArg Fin.val (σ.injective e); simp at h1; omega
    have h2 : σ (Fin.castAdd 2 k) ≠ q := by
      rw [← hσq]; exact fun e => by have h1 := congrArg Fin.val (σ.injective e); simp at h1; omega
    simp [Function.update_of_ne h1, Function.update_of_ne h2, Fin.append_left]
  · fin_cases k
    · simp [hσp, Function.update_of_ne hpq, Fin.append_right]
    · simp [hσq, Fin.append_right]

/-- **Tensor Fischer decomposition**: a symmetric tensor of rank `n + 2` with vanishing STF
projection is `sym(S ⊗ δ)` for some `S`. -/
theorem exists_eq_deltaLift_of_stfProj_eq_zero {n : ℕ} {W : Tensor (n + 2)} (hW : IsSymm W)
    (h : stfProj (n + 2) W = 0) : ∃ S : Tensor n, W = deltaLift n S := by
  set U := LinearMap.range (deltaLift n)
  have : FiniteDimensional ℝ U := inferInstance
  have : CompleteSpace U := inferInstance
  have : U.HasOrthogonalProjection := inferInstance
  obtain ⟨y, hy, w, hw, hWyw⟩ := U.exists_add_mem_mem_orthogonal W
  obtain ⟨S, rfl⟩ := LinearMap.mem_range.mp hy
  refine ⟨S, ?_⟩
  have hysymm : IsSymm (deltaLift n S) := isSymm_symz _
  have hew : w = W - deltaLift n S := by rw [hWyw]; abel
  have hwsymm : IsSymm w := by
    rw [hew]; intro σ i; simp [hW σ i, hysymm σ i]
  have hcontr : contrR w delta2 = 0 := by
    have h1 : ∀ S' : Tensor n, inner ℝ S' (contrR w delta2) = 0 := by
      intro S'
      rw [← inner_tprod, ← symz_of_isSymm hwsymm, ← inner_symz]
      rw [Submodule.mem_orthogonal] at hw
      exact hw _ (LinearMap.mem_range_self (deltaLift n) S')
    exact inner_self_eq_zero.mp (h1 _)
  have hwstf : w ∈ stf (n + 2) := ⟨hwsymm, isTraceFree_of_contrR_delta2 hwsymm hcontr⟩
  have hWperp : inner ℝ W w = 0 := by
    rw [← stfProj_of_mem hwstf, ← inner_stfProj, h, inner_zero_left]
  have hyperp : inner ℝ (deltaLift n S) w = 0 := by
    show inner ℝ (symz (tprod S delta2)) w = 0
    rw [inner_symz, symz_of_isSymm hwsymm, inner_tprod, contrR_delta2 hwstf.2, inner_zero_right]
  have hw0 : w = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    conv_lhs => arg 2; rw [hew]
    rw [inner_sub_left, hWperp, hyperp, sub_zero]
  rw [hWyw, hw0, add_zero]

/-! #### The axis case and reflection to the axis -/

/-- The unit vector `e₀`. -/
noncomputable abbrev e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

theorem wordPoly_vec_e0 : wordPoly (vecToTensor1 e0) = MvPolynomial.X 0 := by
  rw [wordPoly_vec]
  simp

/-- Every rank-one tensor is STF. -/
theorem mem_stf_one (X : Tensor 1) : X ∈ stf 1 :=
  ⟨fun σ i => by rw [Subsingleton.elim σ 1]; rfl,
    fun _ p q hpq => absurd (Subsingleton.elim p q) hpq⟩

theorem isSymm_reindex {p q : ℕ} (e : Fin p ≃ Fin q) {T : Tensor p} (hT : IsSymm T) :
    IsSymm (reindex e T) := by
  intro σ i
  simp only [reindex_apply]
  refine (congrArg (fun y => T y) ?_).trans (hT (e.trans (σ.trans e.symm)) (i ∘ e))
  funext x
  simp

theorem mem_stf_reindex {p q : ℕ} (e : Fin p ≃ Fin q) {T : Tensor p} (hT : T ∈ stf p) :
    reindex e T ∈ stf q := by
  have h : stfProj q (reindex e T) = reindex e T := by rw [stfProj_reindex, stfProj_of_mem hT]
  rw [← h]
  exact stfProj_mem _

/-- **Axis case**: `stfProj (e₀ ⊗ M) = 0` forces `M = 0` for STF `M`. -/
theorem eq_zero_of_stfMul_e0 {ℓ : ℕ} {M : Tensor ℓ} (hM : M ∈ stf ℓ)
    (h : stfMul (vecToTensor1 e0) M = 0) : M = 0 := by
  cases ℓ with
  | zero =>
    have h1 : tprod (vecToTensor1 e0) M = 0 := by
      rw [← stfProj_of_mem (mem_stf_one (tprod (vecToTensor1 e0) M))]
      exact h
    ext i
    have := congrArg (fun T : Tensor (1 + 0) => T (fun _ => 0)) h1
    simp only [tprod_apply, vecToTensor1] at this
    rw [Subsingleton.elim i ((fun _ => (0 : Fin 3)) ∘ Fin.natAdd 1)]
    simpa using this
  | succ n =>
    have hdim : 1 + (n + 1) = n + 2 := by omega
    set W : Tensor (n + 2) := reindex (finCongr hdim) (symz (tprod (vecToTensor1 e0) M)) with hWdef
    have hW : IsSymm W := isSymm_reindex _ (isSymm_symz _)
    have hP : stfProj (n + 2) W = 0 := by
      rw [hWdef, stfProj_reindex, stfProj_symz]
      unfold stfMul at h
      rw [h, reindex_zero]
    obtain ⟨S, hS⟩ := exists_eq_deltaLift_of_stfProj_eq_zero hW hP
    have hpoly : MvPolynomial.X 0 * wordPoly M = rsq * wordPoly S := by
      have := congrArg wordPoly hS
      rw [hWdef, wordPoly_reindex, wordPoly_symz, wordPoly_tprod, wordPoly_vec_e0] at this
      rw [this]
      show wordPoly (symz (tprod S delta2)) = _
      rw [wordPoly_symz, wordPoly_tprod, wordPoly_delta2, mul_comm]
    exact eq_zero_of_wordPoly_eq_zero hM.1
      (eq_zero_of_harmonic_X0_mul (isHomogeneous_wordPoly M) (lapA_wordPoly hM) hpoly)

/-- A reflection (or the identity) sending `v` to `‖v‖ e₀`. -/
theorem exists_orthogonal_to_e0 (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R.transpose * R = 1 ∧
      Matrix.mulVec R (fun i => v i) = ‖v‖ • Pi.single 0 1 := by
  have hr : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_three]
  by_cases hD : (v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0
  · have ha : v 0 = ‖v‖ := by nlinarith [sq_nonneg (v 0 - ‖v‖), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hb : v 1 = 0 := by nlinarith [sq_nonneg (v 0 - ‖v‖), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hc : v 2 = 0 := by nlinarith [sq_nonneg (v 0 - ‖v‖), sq_nonneg (v 1), sq_nonneg (v 2)]
    refine ⟨1, by simp, ?_⟩
    rw [Matrix.one_mulVec]
    funext i
    fin_cases i
    · simpa [Pi.single_apply] using ha
    · simpa [Pi.single_apply] using hb
    · simpa [Pi.single_apply] using hc
  · have hk : 2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
        ((v 0 - ‖v‖) * v 0 + v 1 * v 1 + v 2 * v 2) = 1 := by
      have huv : (v 0 - ‖v‖) * v 0 + v 1 * v 1 + v 2 * v 2 =
          ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 2 := by
        linear_combination (-1 / 2 : ℝ) * hr
      rw [huv]; field_simp
    refine ⟨!![1 - 2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (v 0 - ‖v‖) * (v 0 - ‖v‖),
        -(2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (v 0 - ‖v‖) * v 1),
        -(2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (v 0 - ‖v‖) * v 2);
      -(2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * v 1 * (v 0 - ‖v‖)),
        1 - 2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * v 1 * v 1,
        -(2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * v 1 * v 2);
      -(2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * v 2 * (v 0 - ‖v‖)),
        -(2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * v 2 * v 1),
        1 - 2 / ((v 0 - ‖v‖) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * v 2 * v 2], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp <;> ring
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · linear_combination (-(v 0 - ‖v‖)) * hk
      · linear_combination (-(v 1)) * hk
      · linear_combination (-(v 2)) * hk

theorem rot_vecToTensor1 (R : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rot R (vecToTensor1 v) = vecToTensor1 (WithLp.toLp 2 (Matrix.mulVec R (fun i => v i))) := by
  ext i
  rw [rot_apply, sum_fun_fin_one]
  simp [vecToTensor1, Matrix.mulVec, dotProduct]

theorem tprod_smul_left {n m : ℕ} (c : ℝ) (a : Tensor n) (b : Tensor m) :
    tprod (c • a) b = c • tprod a b := by
  ext i
  simp [tprod_apply, mul_assoc]

theorem stfMul_smul_left {n m : ℕ} (c : ℝ) (a : Tensor n) (b : Tensor m) :
    stfMul (c • a) b = c • stfMul a b := by
  unfold stfMul
  rw [tprod_smul_left, map_smul]

theorem rot_zero (R : Matrix (Fin 3) (Fin 3) ℝ) : rot R (0 : Tensor n) = 0 := by
  ext i
  simp [rot_apply]

/-- **Key nondegeneracy**: for `v ≠ 0` and a nonzero STF tensor `M`, `stfProj (v ⊗ M) ≠ 0`. -/
theorem stfMul_vec_ne_zero {ℓ : ℕ} {M : Tensor ℓ} (hM : M ∈ stf ℓ) (hM0 : M ≠ 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) : stfMul (vecToTensor1 v) M ≠ 0 := by
  intro h
  obtain ⟨R, hR, hRv⟩ := exists_orthogonal_to_e0 v
  have e : vecToTensor1 (WithLp.toLp 2 (‖v‖ • Pi.single 0 1)) = ‖v‖ • vecToTensor1 e0 := by
    ext i
    simp [vecToTensor1, Pi.single_apply]
  have h1 : stfMul (vecToTensor1 e0) (rot R M) = 0 := by
    have := congrArg (rot R) h
    rw [rot_stfMul R hR, rot_vecToTensor1, hRv, e, stfMul_smul_left, rot_zero] at this
    exact (smul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mpr hv)
  apply hM0
  rw [← norm_eq_zero, ← norm_rot R hR M, eq_zero_of_stfMul_e0 (rot_mem_stf R hR hM) h1,
    norm_zero]

/-! #### The centering map and unconditional unique centering -/

/-- `v ↦ v ⋆ M`, linear in `v`. -/
noncomputable def vecMulL {ℓ : ℕ} (M : Tensor ℓ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Tensor (1 + ℓ) where
  toFun v := stfMul (vecToTensor1 v) M
  map_add' v w := by
    have : vecToTensor1 (v + w) = vecToTensor1 v + vecToTensor1 w := by
      ext i; simp [vecToTensor1]
    unfold stfMul
    rw [this, ← map_add]
    congr 1
    ext i; simp [tprod_apply, add_mul]
  map_smul' c v := by
    have : vecToTensor1 (c • v) = c • vecToTensor1 v := by
      ext i; simp [vecToTensor1]
    rw [RingHom.id_apply, this, stfMul_smul_left]

/-- The centering map `v ↦ (v ⋆ M, v ⋆ J)` into the `L²` product. -/
noncomputable def centeringMap {ℓ : ℕ} (M J : Tensor ℓ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] WithLp 2 (Tensor (1 + ℓ) × Tensor (1 + ℓ)) :=
  (WithLp.linearEquiv 2 ℝ (Tensor (1 + ℓ) × Tensor (1 + ℓ))).symm.toLinearMap ∘ₗ
    (vecMulL M).prod (vecMulL J)

/-- **General-rank injectivity** of the centering map, for any nonzero pair of STF tensors. -/
theorem centeringMap_injective {ℓ : ℕ} {M J : Tensor ℓ} (hM : M ∈ stf ℓ) (hJ : J ∈ stf ℓ)
    (hMJ : M ≠ 0 ∨ J ≠ 0) : Function.Injective (centeringMap M J) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hv0
  have hpair : (vecMulL M v, vecMulL J v) = (0, 0) := by
    have := congrArg (WithLp.linearEquiv 2 ℝ (Tensor (1 + ℓ) × Tensor (1 + ℓ))) hv
    simpa [centeringMap] using this
  rcases hMJ with hM0 | hJ0
  · exact stfMul_vec_ne_zero hM hM0 hv0 (congrArg Prod.fst hpair)
  · exact stfMul_vec_ne_zero hJ hJ0 hv0 (congrArg Prod.snd hpair)

/-- **Unconditional unique origin centering in every rank** (H6): for STF data `(M_ℓ, J_ℓ)` not both
zero, the centering condition has a unique solution. -/
theorem unique_origin_centering_general_rank {ℓ : ℕ} {M J : Tensor ℓ} (hM : M ∈ stf ℓ)
    (hJ : J ∈ stf ℓ) (hMJ : M ≠ 0 ∨ J ≠ 0) (a_coeff : ℝ) (ha : a_coeff ≠ 0)
    (P_next : WithLp 2 (Tensor (1 + ℓ) × Tensor (1 + ℓ))) :
    ∃! v : EuclideanSpace ℝ (Fin 3), ∀ u : EuclideanSpace ℝ (Fin 3),
      inner ℝ (centeringMap M J u) (P_next - a_coeff • centeringMap M J v) = 0 :=
  unique_origin_centering (centeringMap M J) a_coeff ha P_next (centeringMap_injective hM hJ hMJ)

/-! ### Non-degeneracy of the domains -/

/-- The unit rank-`0` tensor. -/
noncomputable def unitTensor0 : Tensor 0 := WithLp.toLp 2 (fun _ => 1)

theorem unitTensor0_ne_zero : unitTensor0 ≠ 0 := by
  intro h
  have := congrArg (fun T : Tensor 0 => T Fin.elim0) h
  simp [unitTensor0] at this

/-- The monopole sequence `(1, 0, 0, …)`. -/
noncomputable def monopoleSeq : (n : ℕ) → Tensor n
  | 0 => unitTensor0
  | _ + 1 => 0

theorem monopoleSeq_mem_stf (n : ℕ) : monopoleSeq n ∈ stf n := by
  cases n with
  | zero => exact ⟨fun _ _ => congrArg _ (Subsingleton.elim _ _), fun _ p => Fin.elim0 p⟩
  | succ n => exact (stf _).zero_mem

theorem factorialClass_monopoleSeq : FactorialClass monopoleSeq := by
  refine ⟨‖unitTensor0‖, 1, fun n => ?_⟩
  cases n with
  | zero => simp [monopoleSeq]
  | succ n => simp only [monopoleSeq, norm_zero, abs_zero]; positivity

/-- The hypotheses of `harmonicPotential_spec` are satisfiable with a nonzero sequence. -/
theorem exists_stf_factorialClass :
    ∃ M : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) ∧ FactorialClass M ∧ M 0 ≠ 0 :=
  ⟨monopoleSeq, monopoleSeq_mem_stf, factorialClass_monopoleSeq, unitTensor0_ne_zero⟩

/-- The domain of `jetAtZero_stfPoly` contains nonzero symmetric tensors. -/
theorem exists_isSymm_ne_zero : ∃ T : Tensor 0, IsSymm T ∧ T ≠ 0 :=
  ⟨unitTensor0, (monopoleSeq_mem_stf 0).1, unitTensor0_ne_zero⟩

/-- A nonzero convergent harmonic potential exists. -/
theorem exists_harmonicPotential_ne_zero :
    ∃ (M : (n : ℕ) → Tensor n) (ρ : ℝ), 0 < ρ ∧ Summable (fun n => ρ ^ n • stfPoly n (M n)) ∧
      lapX (harmonicPotential ρ M) = 0 ∧ harmonicPotential ρ M ≠ 0 := by
  obtain ⟨ρ₀, hρ₀, h⟩ := harmonicPotential_spec monopoleSeq_mem_stf factorialClass_monopoleSeq
  obtain ⟨hS, hL, -, hJ⟩ := h ρ₀ hρ₀ le_rfl
  refine ⟨monopoleSeq, ρ₀, hρ₀, hS, hL, fun h0 => unitTensor0_ne_zero ?_⟩
  have := hJ 0
  rw [h0, jetAtZero, map_zero, pow_zero, one_smul] at this
  exact this.symm

/-- Nonzero STF tensors exist in every rank. -/
theorem exists_stf_ne_zero : ∀ ℓ : ℕ, ∃ M : Tensor ℓ, M ∈ stf ℓ ∧ M ≠ 0
  | 0 => ⟨unitTensor0, (monopoleSeq_mem_stf 0), unitTensor0_ne_zero⟩
  | ℓ + 1 => by
    obtain ⟨M, hM, hM0⟩ := exists_stf_ne_zero ℓ
    have hW := stfMul_vec_ne_zero hM hM0 (v := e0) (by simp)
    refine ⟨reindex (finCongr (Nat.add_comm 1 ℓ)) (stfMul (vecToTensor1 e0) M),
      mem_stf_reindex _ (stfMul_mem _ _), fun h0 => hW ?_⟩
    rw [← norm_eq_zero, ← norm_reindex (finCongr (Nat.add_comm 1 ℓ)), h0, norm_zero]

/-- The hypotheses of `unique_origin_centering_general_rank` are satisfiable in every rank. -/
theorem exists_centering_data (ℓ : ℕ) :
    ∃ M J : Tensor ℓ, M ∈ stf ℓ ∧ J ∈ stf ℓ ∧ (M ≠ 0 ∨ J ≠ 0) := by
  obtain ⟨M, hM, hM0⟩ := exists_stf_ne_zero ℓ
  exact ⟨M, 0, hM, (stf ℓ).zero_mem, Or.inl hM0⟩

end StationaryEnds
