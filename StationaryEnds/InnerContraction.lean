module

public import StationaryEnds.FactoredContraction

/-!
# Lemma 10 (`lem:common`): the inner factored-metric contraction

This module discharges the abstract hypothesis `OuterBounds` of Proposition 11 by constructing the
actual Einstein–Ernst nonlinearity `ℱ` of eq. (5.2) of `Stationary-Ends.tex`.

* **Inner contraction.** For potentials `U = (U_M, U_J)` in a small ball of `X₂ × X₂`, the
  factored radial metric map
  `(A, z) ↦ ((E + 1)⁻¹ (-2Π g - 4 𝒦(H) + ½ s A g⁻¹ A), (E + 1)⁻¹ (2Π - ½ s z²))`
  with `g = I + s (E + 2)⁻¹ A + ((E + 2)⁻¹ z) x xᵀ` is a `1/2`-contraction on a ball
  `‖(A, z)‖ ≤ β δ²` of symmetric `3 × 3` matrices over `X₁` times `X₁`, on the *unconstrained*
  space (the radial constraint `A x = -z x` is never imposed formally). The fixed point is
  Lipschitz in `U` with constant `O(δ)`.
* **Outer bounds.** The nonlinearity `ℱ(U) = (2τ - ½ Σ/s) U + (Δ_δ - Δ_g) U` built from the fixed
  point satisfies `‖ℱ(U)‖ = O(δ³)` and has Lipschitz constant `O(δ²)`, giving a genuine instance of
  `OuterBounds`, so Proposition 11 (`prescribed_moments`) holds for the Einstein–Ernst operator.
* **Constraint after evaluation.** Through the radial jet homomorphism `X_p → ℝ⟦t⟧`,
  `f ↦ Σₙ (degree-n part of f at y) tⁿ`, in which `s = |y|² t²` holds exactly, the defect
  `A x + z x` vanishes identically; after `evalX` this gives `A x = -z x`, `g x = x`, and the
  radial metric equation `(E - 1) W = -2 𝒦(T) + ½ W g⁻¹ W` for `W = s A + z x xᵀ`.

Estimates are organized by a small calculus `Est` of simultaneous size and Lipschitz bounds on the
joint domain `‖U‖ ≤ δ`, `‖(A, z)‖ ≤ β δ²`.
-/

@[expose] public section

namespace StationaryEnds

open XSpace Matrix

open scoped BigOperators

/-! ### Neumann inversion in a complete normed ring -/

section NeumannGeneric

variable {R : Type*} [NormedRing R] [CompleteSpace R]

/-- The Neumann series `Σ (-u)ᵏ`, the two-sided inverse of `1 + u` when `‖u‖ < 1`. -/
noncomputable def ninv (u : R) : R := ∑' k : ℕ, (-u) ^ k

theorem one_add_mul_ninv {u : R} (hu : ‖u‖ < 1) : (1 + u) * ninv u = 1 := by
  have h := mul_neg_geom_series (-u) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at h

theorem ninv_mul_one_add {u : R} (hu : ‖u‖ < 1) : ninv u * (1 + u) = 1 := by
  have h := geom_series_mul_neg (-u) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at h

omit [CompleteSpace R] in
theorem norm_ninv_le [NormOneClass R] {u : R} (hu : ‖u‖ < 1) : ‖ninv u‖ ≤ (1 - ‖u‖)⁻¹ := by
  have h := tsum_geometric_le_of_norm_lt_one (-u) (by rwa [norm_neg])
  rw [norm_one, sub_self, zero_add, norm_neg] at h
  exact h

theorem ninv_sub_ninv {u v : R} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ninv u - ninv v = ninv u * (v - u) * ninv v := by
  have h1 := ninv_mul_one_add hu
  have h2 := one_add_mul_ninv hv
  calc ninv u - ninv v = ninv u * ((1 + v) * ninv v) - (ninv u * (1 + u)) * ninv v := by
        rw [h1, h2, mul_one, one_mul]
    _ = ninv u * (v - u) * ninv v := by noncomm_ring

omit [CompleteSpace R] in
theorem norm_ninv_le_two [NormOneClass R] {u : R} (hu : ‖u‖ ≤ 1 / 2) : ‖ninv u‖ ≤ 2 := by
  have h := norm_ninv_le (u := u) (by linarith)
  have : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

theorem norm_ninv_sub_le [NormOneClass R] {u v : R} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖ninv u - ninv v‖ ≤ 4 * ‖u - v‖ := by
  rw [ninv_sub_ninv (by linarith) (by linarith)]
  have h1 := norm_ninv_le_two hu
  have h2 := norm_ninv_le_two hv
  calc ‖ninv u * (v - u) * ninv v‖ ≤ ‖ninv u‖ * ‖v - u‖ * ‖ninv v‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 2 * ‖v - u‖ * 2 := by gcongr
    _ = 4 * ‖u - v‖ := by rw [norm_sub_rev]; ring

omit [CompleteSpace R] in
theorem ninv_zero : ninv (0 : R) = 1 := by
  rw [ninv, neg_zero]
  rw [tsum_eq_single 0 (fun k hk => zero_pow hk)]
  simp

/-- Ring homomorphisms commute with Neumann inversion. -/
theorem map_ninv {S : Type*} [Ring S] (φ : R →+* S) {u : R} (hu : ‖u‖ < 1) :
    φ (1 + u) * φ (ninv u) = 1 ∧ φ (ninv u) * φ (1 + u) = 1 :=
  ⟨by rw [← map_mul, one_add_mul_ninv hu, map_one], by rw [← map_mul, ninv_mul_one_add hu, map_one]⟩

end NeumannGeneric

/-! ### `3 × 3` matrices over `X₁` with the `ℓ^∞`-operator norm -/

/-- `3 × 3` matrices over `X₁`. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) (XSpace 1)

/-- The inner unknown `(A, z)`. -/
abbrev Inn := Mat × XSpace 1

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra Matrix.linftyOpNormedSpace Matrix.linftyOpIsBoundedSMul

/-- Completeness of `Mat` for the `ℓ^∞`-operator ring structure (defeq to the product uniformity). -/
instance completeSpace_mat_ring : @CompleteSpace Mat (@PseudoMetricSpace.toUniformSpace Mat
    (@SeminormedRing.toPseudoMetricSpace Mat (@NormedRing.toSeminormedRing Mat
      Matrix.linftyOpNormedRing))) :=
  Matrix.instCompleteSpace (Fin 3) (Fin 3) (XSpace 1)

/-- Completeness of `Mat` for the `ℓ^∞`-operator group structure. -/
instance completeSpace_mat_group : @CompleteSpace Mat (@PseudoMetricSpace.toUniformSpace Mat
    (@SeminormedAddCommGroup.toPseudoMetricSpace Mat
      (@NormedAddCommGroup.toSeminormedAddCommGroup Mat Matrix.linftyOpNormedAddCommGroup))) :=
  Matrix.instCompleteSpace (Fin 3) (Fin 3) (XSpace 1)

instance completeSpace_inn : CompleteSpace Inn := CompleteSpace.prod

section MatNorm

theorem mat_entry_le (M : Mat) (i j : Fin 3) : ‖M i j‖ ≤ ‖M‖ :=
  Matrix.norm_apply_le_linfty_opNorm M i j

theorem mat_row_le (M : Mat) (i : Fin 3) : ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  have h' : ((∑ j, ‖M i j‖₊ : NNReal) : ℝ) ≤ ((Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ : NNReal) : ℝ) :=
    by exact_mod_cast h
  simpa using h'

theorem mat_norm_le {M : Mat} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ∑ j, ‖M i j‖ ≤ r) : ‖M‖ ≤ r := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ (⟨r, hr⟩ : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    have h' : ((∑ j, ‖M i j‖₊ : NNReal) : ℝ) ≤ ((⟨r, hr⟩ : NNReal) : ℝ) := by
      rw [NNReal.coe_sum]; simpa using h i
    exact NNReal.coe_le_coe.mp h'
  exact_mod_cast this

theorem mat_norm_le_three_mul {M : Mat} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, ‖M i j‖ ≤ r) :
    ‖M‖ ≤ 3 * r :=
  mat_norm_le (by positivity) fun i => by
    calc ∑ j, ‖M i j‖ ≤ ∑ _j : Fin 3, r := Finset.sum_le_sum fun j _ => h i j
      _ = 3 * r := by simp

theorem norm_mat_map_le (L : XSpace 1 → XSpace 1) {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ f, ‖L f‖ ≤ c * ‖f‖) (M : Mat) : ‖M.map L‖ ≤ c * ‖M‖ :=
  mat_norm_le (by positivity) fun i => by
    calc ∑ j, ‖M.map L i j‖ ≤ ∑ j, c * ‖M i j‖ := Finset.sum_le_sum fun j _ => hL _
      _ = c * ∑ j, ‖M i j‖ := by rw [Finset.mul_sum]
      _ ≤ c * ‖M‖ := mul_le_mul_of_nonneg_left (mat_row_le M i) hc

theorem norm_vec_le {v : Fin 3 → XSpace 1} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖v i‖ ≤ r) :
    ‖v‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr h

theorem norm_vecMulVec_le (u v : Fin 3 → XSpace 1) : ‖vecMulVec u v‖ ≤ 3 * (‖u‖ * ‖v‖) :=
  mat_norm_le (by positivity) fun i => by
    calc ∑ j, ‖vecMulVec u v i j‖ ≤ ∑ _j : Fin 3, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun j _ => by
          rw [vecMulVec_apply]
          exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v j)
            (norm_nonneg _) (norm_nonneg _))
      _ = 3 * (‖u‖ * ‖v‖) := by simp

theorem norm_dotProduct_le (u v : Fin 3 → XSpace 1) : ‖u ⬝ᵥ v‖ ≤ 3 * (‖u‖ * ‖v‖) := by
  rw [dotProduct]
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ =>
        (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
          (norm_nonneg _) (norm_nonneg _))
    _ = 3 * (‖u‖ * ‖v‖) := by simp

theorem norm_trace_le (M : Mat) : ‖M.trace‖ ≤ 3 * ‖M‖ := by
  rw [Matrix.trace]
  calc ‖∑ i, M.diag i‖ ≤ ∑ i, ‖M.diag i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖M‖ := Finset.sum_le_sum fun i _ => mat_entry_le M i i
    _ = 3 * ‖M‖ := by simp

theorem norm_mulVec_le (M : Mat) (v : Fin 3 → XSpace 1) : ‖M *ᵥ v‖ ≤ 1 * (‖M‖ * ‖v‖) := by
  rw [one_mul]; exact Matrix.linfty_opNorm_mulVec M v

theorem norm_smul_mat_le (a : XSpace 1) (M : Mat) : ‖a • M‖ ≤ 1 * (‖a‖ * ‖M‖) := by
  rw [one_mul]; exact norm_smul_le a M

theorem norm_mul_le_one_mul {R : Type*} [NonUnitalSeminormedRing R] (a b : R) :
    ‖a * b‖ ≤ 1 * (‖a‖ * ‖b‖) := by rw [one_mul]; exact norm_mul_le a b

end MatNorm

/-! ### The estimate calculus

`Est δ β f k l m Ks Kl` records, on the joint domain `‖U‖ ≤ δ`, `‖a‖ ≤ β δ²`, the size bound
`‖f U a‖ ≤ Ks δᵏ` and the Lipschitz bound
`‖f U a - f V b‖ ≤ Kl (δˡ ‖U - V‖ + δᵐ ‖a - b‖)`. -/

section EstCalculus

/-- The joint domain of potentials and inner unknowns. -/
def InDom (δ β : ℝ) (U : Pot2) (a : Inn) : Prop := ‖U‖ ≤ δ ∧ ‖a‖ ≤ β * δ ^ 2

/-- Simultaneous size and Lipschitz estimates on the joint domain. -/
structure Est {E : Type*} [SeminormedAddCommGroup E] (δ β : ℝ) (f : Pot2 → Inn → E)
    (k l m : ℕ) (Ks Kl : ℝ) : Prop where
  Ks_nonneg : 0 ≤ Ks
  Kl_nonneg : 0 ≤ Kl
  size : ∀ U a, InDom δ β U a → ‖f U a‖ ≤ Ks * δ ^ k
  lip : ∀ U a V b, InDom δ β U a → InDom δ β V b →
    ‖f U a - f V b‖ ≤ Kl * (δ ^ l * ‖U - V‖ + δ ^ m * ‖a - b‖)

variable {δ β : ℝ}
variable {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G]

theorem pow_le_pow_of_le' (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a b : ℕ} (h : a ≤ b) : δ ^ b ≤ δ ^ a :=
  pow_le_pow_of_le_one hδ.le hδ1 h

theorem Est.weaken {f : Pot2 → Inn → E} {k l m k' l' m' : ℕ} {Ks Kl Ks' Kl' : ℝ}
    (h : Est δ β f k l m Ks Kl) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : k' ≤ k) (hl : l' ≤ l)
    (hm : m' ≤ m) (hKs : Ks ≤ Ks') (hKl : Kl ≤ Kl') : Est δ β f k' l' m' Ks' Kl' where
  Ks_nonneg := h.Ks_nonneg.trans hKs
  Kl_nonneg := h.Kl_nonneg.trans hKl
  size U a hd := (h.size U a hd).trans (mul_le_mul hKs (pow_le_pow_of_le' hδ hδ1 hk)
    (by positivity) (h.Ks_nonneg.trans hKs))
  lip U a V b hd hd' := (h.lip U a V b hd hd').trans (by
    have h1 := pow_le_pow_of_le' hδ hδ1 hl
    have h2 := pow_le_pow_of_le' hδ hδ1 hm
    have h3 := norm_nonneg (U - V)
    have h4 := norm_nonneg (a - b)
    have h5 : δ ^ l * ‖U - V‖ + δ ^ m * ‖a - b‖ ≤ δ ^ l' * ‖U - V‖ + δ ^ m' * ‖a - b‖ := by
      gcongr
    exact mul_le_mul hKl h5 (by positivity) (h.Kl_nonneg.trans hKl))

/-- Trading powers of `δ` in the size bound for a constant. -/
theorem Est.lower {f : Pot2 → Inn → E} {k j l m : ℕ} {Ks Kl c : ℝ}
    (h : Est δ β f (k + j) l m Ks Kl) (hδ : 0 < δ) (hc : δ ^ j ≤ c) :
    Est δ β f k l m (Ks * c) Kl where
  Ks_nonneg := mul_nonneg h.Ks_nonneg ((pow_nonneg hδ.le j).trans hc)
  Kl_nonneg := h.Kl_nonneg
  size U a hd := (h.size U a hd).trans (by
    rw [pow_add]
    have := h.Ks_nonneg
    have h0 : 0 ≤ δ ^ k := pow_nonneg hδ.le k
    calc Ks * (δ ^ k * δ ^ j) = Ks * δ ^ k * δ ^ j := by ring
      _ ≤ Ks * δ ^ k * c := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = Ks * c * δ ^ k := by ring)
  lip := h.lip

theorem Est.const (c : E) (k l m : ℕ) {Ks : ℝ} (hKs : 0 ≤ Ks) (hc : ‖c‖ ≤ Ks * δ ^ k) :
    Est δ β (fun _ _ => c) k l m Ks 0 where
  Ks_nonneg := hKs
  Kl_nonneg := le_rfl
  size _ _ _ := hc
  lip _ _ _ _ _ _ := by simp

theorem Est.add {f g : Pot2 → Inn → E} {k l m : ℕ} {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ}
    (hf : Est δ β f k l m Ks₁ Kl₁) (hg : Est δ β g k l m Ks₂ Kl₂) :
    Est δ β (fun U a => f U a + g U a) k l m (Ks₁ + Ks₂) (Kl₁ + Kl₂) where
  Ks_nonneg := add_nonneg hf.Ks_nonneg hg.Ks_nonneg
  Kl_nonneg := add_nonneg hf.Kl_nonneg hg.Kl_nonneg
  size U a hd := (norm_add_le _ _).trans (by linarith [hf.size U a hd, hg.size U a hd])
  lip U a V b hd hd' := by
    have e : f U a + g U a - (f V b + g V b) = (f U a - f V b) + (g U a - g V b) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith [hf.lip U a V b hd hd', hg.lip U a V b hd hd'])

theorem Est.neg {f : Pot2 → Inn → E} {k l m : ℕ} {Ks Kl : ℝ} (hf : Est δ β f k l m Ks Kl) :
    Est δ β (fun U a => -f U a) k l m Ks Kl where
  Ks_nonneg := hf.Ks_nonneg
  Kl_nonneg := hf.Kl_nonneg
  size U a hd := by rw [norm_neg]; exact hf.size U a hd
  lip U a V b hd hd' := by
    rw [show -f U a - -f V b = -(f U a - f V b) by abel, norm_neg]
    exact hf.lip U a V b hd hd'

theorem Est.sub {f g : Pot2 → Inn → E} {k l m : ℕ} {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ}
    (hf : Est δ β f k l m Ks₁ Kl₁) (hg : Est δ β g k l m Ks₂ Kl₂) :
    Est δ β (fun U a => f U a - g U a) k l m (Ks₁ + Ks₂) (Kl₁ + Kl₂) := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

theorem Est.sum {ι : Type*} (s : Finset ι) {f : ι → Pot2 → Inn → E} {k l m : ℕ}
    {Ks Kl : ι → ℝ} (hf : ∀ i ∈ s, Est δ β (f i) k l m (Ks i) (Kl i)) :
    Est δ β (fun U a => ∑ i ∈ s, f i U a) k l m (∑ i ∈ s, Ks i) (∑ i ∈ s, Kl i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact { Ks_nonneg := by simp, Kl_nonneg := by simp, size := fun _ _ _ => by simp,
            lip := fun _ _ _ _ _ _ => by simp }
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Images under (bounded) additive maps. -/
theorem Est.lin (L : E → F) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ x, ‖L x‖ ≤ C * ‖x‖)
    (hLs : ∀ x y, L x - L y = L (x - y)) {f : Pot2 → Inn → E} {k l m : ℕ} {Ks Kl : ℝ}
    (hf : Est δ β f k l m Ks Kl) : Est δ β (fun U a => L (f U a)) k l m (C * Ks) (C * Kl) where
  Ks_nonneg := mul_nonneg hC hf.Ks_nonneg
  Kl_nonneg := mul_nonneg hC hf.Kl_nonneg
  size U a hd := (hL _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.size U a hd) hC)
  lip U a V b hd hd' := by
    rw [hLs]
    exact (hL _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.lip U a V b hd hd') hC)

theorem Est.clm [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ x, ‖L x‖ ≤ C * ‖x‖)
    {f : Pot2 → Inn → E} {k l m : ℕ} {Ks Kl : ℝ} (hf : Est δ β f k l m Ks Kl) :
    Est δ β (fun U a => L (f U a)) k l m (C * Ks) (C * Kl) :=
  hf.lin L hC hL fun x y => (map_sub L x y).symm

theorem Est.smul_const {R : Type*} [NormedField R] [NormedSpace R E] (c : R)
    {f : Pot2 → Inn → E} {k l m : ℕ} {Ks Kl : ℝ} (hf : Est δ β f k l m Ks Kl) :
    Est δ β (fun U a => c • f U a) k l m (‖c‖ * Ks) (‖c‖ * Kl) :=
  hf.lin (fun x => c • x) (norm_nonneg c) (fun x => by rw [norm_smul])
    (fun x y => (smul_sub c x y).symm)

/-- Images under bounded bi-additive maps (products, scalar actions, matrix-vector products). -/
theorem Est.bilin (B : E → F → G) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ x y, ‖B x y‖ ≤ C * (‖x‖ * ‖y‖))
    (hB₁ : ∀ x x' y, B x y - B x' y = B (x - x') y) (hB₂ : ∀ x y y', B x y - B x y' = B x (y - y'))
    {f : Pot2 → Inn → E} {g : Pot2 → Inn → F} {k₁ l₁ m₁ k₂ l₂ m₂ k l m : ℕ}
    {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ} (hf : Est δ β f k₁ l₁ m₁ Ks₁ Kl₁) (hg : Est δ β g k₂ l₂ m₂ Ks₂ Kl₂)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : k ≤ k₁ + k₂) (hl₁ : l ≤ l₁ + k₂) (hl₂ : l ≤ k₁ + l₂)
    (hm₁ : m ≤ m₁ + k₂) (hm₂ : m ≤ k₁ + m₂) :
    Est δ β (fun U a => B (f U a) (g U a)) k l m (C * (Ks₁ * Ks₂))
      (C * (Kl₁ * Ks₂ + Ks₁ * Kl₂)) where
  Ks_nonneg := mul_nonneg hC (mul_nonneg hf.Ks_nonneg hg.Ks_nonneg)
  Kl_nonneg := mul_nonneg hC (add_nonneg (mul_nonneg hf.Kl_nonneg hg.Ks_nonneg)
    (mul_nonneg hf.Ks_nonneg hg.Kl_nonneg))
  size U a hd := by
    refine (hB _ _).trans ?_
    have h1 := hf.size U a hd
    have h2 := hg.size U a hd
    have h3 : ‖f U a‖ * ‖g U a‖ ≤ Ks₁ * δ ^ k₁ * (Ks₂ * δ ^ k₂) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by have := hf.Ks_nonneg; positivity)
    have h4 : δ ^ (k₁ + k₂) ≤ δ ^ k := pow_le_pow_of_le' hδ hδ1 hk
    have h5 := hf.Ks_nonneg
    have h6 := hg.Ks_nonneg
    calc C * (‖f U a‖ * ‖g U a‖) ≤ C * (Ks₁ * δ ^ k₁ * (Ks₂ * δ ^ k₂)) :=
          mul_le_mul_of_nonneg_left h3 hC
      _ = C * (Ks₁ * Ks₂) * δ ^ (k₁ + k₂) := by rw [pow_add]; ring
      _ ≤ C * (Ks₁ * Ks₂) * δ ^ k := mul_le_mul_of_nonneg_left h4 (by positivity)
  lip U a V b hd hd' := by
    have e : B (f U a) (g U a) - B (f V b) (g V b) =
        B (f U a - f V b) (g U a) + B (f V b) (g U a - g V b) := by
      rw [← hB₁, ← hB₂]; abel
    rw [e]
    have h1 := hB (f U a - f V b) (g U a)
    have h2 := hB (f V b) (g U a - g V b)
    have hf1 := hf.lip U a V b hd hd'
    have hg1 := hg.lip U a V b hd hd'
    have hfs := hf.size V b hd'
    have hgs := hg.size U a hd
    have hK1 := hf.Ks_nonneg
    have hK2 := hg.Ks_nonneg
    have hL1 := hf.Kl_nonneg
    have hL2 := hg.Kl_nonneg
    set dU := ‖U - V‖
    set da := ‖a - b‖
    have hdU : 0 ≤ dU := norm_nonneg _
    have hda : 0 ≤ da := norm_nonneg _
    have p1 : δ ^ (l₁ + k₂) ≤ δ ^ l := pow_le_pow_of_le' hδ hδ1 hl₁
    have p2 : δ ^ (k₁ + l₂) ≤ δ ^ l := pow_le_pow_of_le' hδ hδ1 hl₂
    have p3 : δ ^ (m₁ + k₂) ≤ δ ^ m := pow_le_pow_of_le' hδ hδ1 hm₁
    have p4 : δ ^ (k₁ + m₂) ≤ δ ^ m := pow_le_pow_of_le' hδ hδ1 hm₂
    rw [pow_add] at p1 p2 p3 p4
    have q1 : ‖f U a - f V b‖ * ‖g U a‖ ≤
        Kl₁ * (δ ^ l₁ * dU + δ ^ m₁ * da) * (Ks₂ * δ ^ k₂) :=
      mul_le_mul hf1 hgs (norm_nonneg _) (by positivity)
    have q2 : ‖f V b‖ * ‖g U a - g V b‖ ≤
        Ks₁ * δ ^ k₁ * (Kl₂ * (δ ^ l₂ * dU + δ ^ m₂ * da)) :=
      mul_le_mul hfs hg1 (norm_nonneg _) (by positivity)
    have r1 : Kl₁ * (δ ^ l₁ * dU + δ ^ m₁ * da) * (Ks₂ * δ ^ k₂) ≤
        Kl₁ * Ks₂ * (δ ^ l * dU + δ ^ m * da) := by
      have : (δ ^ l₁ * dU + δ ^ m₁ * da) * δ ^ k₂ ≤ δ ^ l * dU + δ ^ m * da := by
        nlinarith [mul_le_mul_of_nonneg_right p1 hdU, mul_le_mul_of_nonneg_right p3 hda]
      calc Kl₁ * (δ ^ l₁ * dU + δ ^ m₁ * da) * (Ks₂ * δ ^ k₂)
          = Kl₁ * Ks₂ * ((δ ^ l₁ * dU + δ ^ m₁ * da) * δ ^ k₂) := by ring
        _ ≤ Kl₁ * Ks₂ * (δ ^ l * dU + δ ^ m * da) :=
            mul_le_mul_of_nonneg_left this (by positivity)
    have r2 : Ks₁ * δ ^ k₁ * (Kl₂ * (δ ^ l₂ * dU + δ ^ m₂ * da)) ≤
        Ks₁ * Kl₂ * (δ ^ l * dU + δ ^ m * da) := by
      have : δ ^ k₁ * (δ ^ l₂ * dU + δ ^ m₂ * da) ≤ δ ^ l * dU + δ ^ m * da := by
        nlinarith [mul_le_mul_of_nonneg_right p2 hdU, mul_le_mul_of_nonneg_right p4 hda]
      calc Ks₁ * δ ^ k₁ * (Kl₂ * (δ ^ l₂ * dU + δ ^ m₂ * da))
          = Ks₁ * Kl₂ * (δ ^ k₁ * (δ ^ l₂ * dU + δ ^ m₂ * da)) := by ring
        _ ≤ Ks₁ * Kl₂ * (δ ^ l * dU + δ ^ m * da) :=
            mul_le_mul_of_nonneg_left this (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    calc C * (‖f U a - f V b‖ * ‖g U a‖) + C * (‖f V b‖ * ‖g U a - g V b‖)
        ≤ C * (Kl₁ * Ks₂ * (δ ^ l * dU + δ ^ m * da)) +
          C * (Ks₁ * Kl₂ * (δ ^ l * dU + δ ^ m * da)) :=
          add_le_add (mul_le_mul_of_nonneg_left (q1.trans r1) hC)
            (mul_le_mul_of_nonneg_left (q2.trans r2) hC)
      _ = C * (Kl₁ * Ks₂ + Ks₁ * Kl₂) * (δ ^ l * dU + δ ^ m * da) := by ring

theorem Est.mul {R : Type*} [NonUnitalSeminormedRing R] {f g : Pot2 → Inn → R}
    {k₁ l₁ m₁ k₂ l₂ m₂ k l m : ℕ} {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ} (hf : Est δ β f k₁ l₁ m₁ Ks₁ Kl₁)
    (hg : Est δ β g k₂ l₂ m₂ Ks₂ Kl₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : k ≤ k₁ + k₂)
    (hl₁ : l ≤ l₁ + k₂) (hl₂ : l ≤ k₁ + l₂) (hm₁ : m ≤ m₁ + k₂) (hm₂ : m ≤ k₁ + m₂) :
    Est δ β (fun U a => f U a * g U a) k l m (1 * (Ks₁ * Ks₂)) (1 * (Kl₁ * Ks₂ + Ks₁ * Kl₂)) :=
  Est.bilin (· * ·) zero_le_one norm_mul_le_one_mul (fun x x' y => (sub_mul x x' y).symm)
    (fun x y y' => (mul_sub x y y').symm) hf hg hδ hδ1 hk hl₁ hl₂ hm₁ hm₂

/-- Neumann inversion of a small quantity. -/
theorem Est.nInv {R : Type*} [NormedRing R] [CompleteSpace R] [NormOneClass R]
    {u : Pot2 → Inn → R} {l m : ℕ} {Ks Kl : ℝ} (hu : Est δ β u 2 l m Ks Kl)
    (hsmall : Ks * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun U a => ninv (u U a)) 0 l m 2 (4 * Kl) where
  Ks_nonneg := by norm_num
  Kl_nonneg := by have := hu.Kl_nonneg; positivity
  size U a hd := by
    rw [pow_zero, mul_one]
    exact norm_ninv_le_two ((hu.size U a hd).trans hsmall)
  lip U a V b hd hd' := by
    refine (norm_ninv_sub_le ((hu.size U a hd).trans hsmall) ((hu.size V b hd').trans hsmall)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.lip U a V b hd hd') (by norm_num)

/-- `(1 + u)⁻¹ - 1 = -u (1 + u)⁻¹` keeps the order of `u`. -/
theorem Est.nInv_sub_one {R : Type*} [NormedRing R] [CompleteSpace R] [NormOneClass R]
    {u : Pot2 → Inn → R} {l m : ℕ} {Ks Kl : ℝ} (hu : Est δ β u 2 l m Ks Kl)
    (hsmall : Ks * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun U a => ninv (u U a) - 1) 2 l m (2 * Ks) (4 * Kl) where
  Ks_nonneg := by have := hu.Ks_nonneg; positivity
  Kl_nonneg := by have := hu.Kl_nonneg; positivity
  size U a hd := by
    have h1 := (hu.size U a hd).trans hsmall
    have e : ninv (u U a) - 1 = -(u U a * ninv (u U a)) := by
      have h := one_add_mul_ninv (u := u U a) (by linarith)
      calc ninv (u U a) - 1 = ninv (u U a) - (1 + u U a) * ninv (u U a) := by rw [h]
        _ = -(u U a * ninv (u U a)) := by noncomm_ring
    rw [e, norm_neg]
    refine (norm_mul_le _ _).trans ?_
    have h2 := norm_ninv_le_two h1
    have h3 := hu.size U a hd
    nlinarith [norm_nonneg (u U a), norm_nonneg (ninv (u U a))]
  lip U a V b hd hd' := by
    rw [sub_sub_sub_cancel_right]
    refine (norm_ninv_sub_le ((hu.size U a hd).trans hsmall) ((hu.size V b hd').trans hsmall)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.lip U a V b hd hd') (by norm_num)

theorem Est.one_add {R : Type*} [SeminormedRing R] [NormOneClass R] {u : Pot2 → Inn → R}
    {l m : ℕ} {Ks Kl : ℝ} (hu : Est δ β u 2 l m Ks Kl) (hsmall : Ks * δ ^ 2 ≤ 1) :
    Est δ β (fun U a => 1 + u U a) 0 l m 2 Kl where
  Ks_nonneg := by norm_num
  Kl_nonneg := hu.Kl_nonneg
  size U a hd := by
    rw [pow_zero, mul_one]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [hu.size U a hd])
  lip U a V b hd hd' := by
    rw [add_sub_add_left_eq_sub]
    exact hu.lip U a V b hd hd'

theorem Est.U1 (m : ℕ) : Est δ β (fun U _ => U.1) 1 0 m 1 1 where
  Ks_nonneg := zero_le_one
  Kl_nonneg := zero_le_one
  size U a hd := by rw [pow_one, one_mul]; exact (norm_fst_le U).trans hd.1
  lip U a V b hd hd' := by
    rw [pow_zero, one_mul, one_mul, ← Prod.fst_sub]
    exact (norm_fst_le _).trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg ((norm_nonneg _).trans hd.1) _) (norm_nonneg _)))

theorem Est.U2 (m : ℕ) : Est δ β (fun U _ => U.2) 1 0 m 1 1 where
  Ks_nonneg := zero_le_one
  Kl_nonneg := zero_le_one
  size U a hd := by rw [pow_one, one_mul]; exact (norm_snd_le U).trans hd.1
  lip U a V b hd hd' := by
    rw [pow_zero, one_mul, one_mul, ← Prod.snd_sub]
    exact (norm_snd_le _).trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg ((norm_nonneg _).trans hd.1) _) (norm_nonneg _)))

theorem Est.Afst (hδ : 0 < δ) (hβ : 0 ≤ β) (l : ℕ) : Est δ β (fun _ a => a.1) 2 l 0 β 1 where
  Ks_nonneg := hβ
  Kl_nonneg := zero_le_one
  size U a hd := (norm_fst_le a).trans hd.2
  lip U a V b hd hd' := by
    rw [pow_zero, one_mul, one_mul, ← Prod.fst_sub]
    exact (norm_fst_le _).trans (le_add_of_nonneg_left (by positivity))

theorem Est.Zsnd (hδ : 0 < δ) (hβ : 0 ≤ β) (l : ℕ) : Est δ β (fun _ a => a.2) 2 l 0 β 1 where
  Ks_nonneg := hβ
  Kl_nonneg := zero_le_one
  size U a hd := (norm_snd_le a).trans hd.2
  lip U a V b hd hd' := by
    rw [pow_zero, one_mul, one_mul, ← Prod.snd_sub]
    exact (norm_snd_le _).trans (le_add_of_nonneg_left (by positivity))

end EstCalculus

/-! ### Estimates depending on `U` only -/

/-- Simultaneous size and Lipschitz estimates on the ball `‖U‖ ≤ δ`. -/
structure Est1 {E : Type*} [SeminormedAddCommGroup E] (δ : ℝ) (f : Pot2 → E) (k l : ℕ)
    (Ks Kl : ℝ) : Prop where
  Ks_nonneg : 0 ≤ Ks
  Kl_nonneg : 0 ≤ Kl
  size : ∀ U, ‖U‖ ≤ δ → ‖f U‖ ≤ Ks * δ ^ k
  lip : ∀ U V, ‖U‖ ≤ δ → ‖V‖ ≤ δ → ‖f U - f V‖ ≤ Kl * δ ^ l * ‖U - V‖

/-- **Substituting an inner solution** `a(U)` with `‖a(U) - a(V)‖ ≤ Ka δʲ ‖U - V‖`. -/
theorem Est.comp {E : Type*} [SeminormedAddCommGroup E] {δ β : ℝ} {F : Pot2 → Inn → E}
    {k l m j l' : ℕ} {Ks Kl Ka : ℝ} (hF : Est δ β F k l m Ks Kl) (a : Pot2 → Inn)
    (ha : ∀ U, ‖U‖ ≤ δ → InDom δ β U (a U))
    (hlip : ∀ U V, ‖U‖ ≤ δ → ‖V‖ ≤ δ → ‖a U - a V‖ ≤ Ka * δ ^ j * ‖U - V‖)
    (hKa : 0 ≤ Ka) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hl : l' ≤ l) (hmj : l' ≤ m + j) :
    Est1 δ (fun U => F U (a U)) k l' Ks (Kl * (1 + Ka)) where
  Ks_nonneg := hF.Ks_nonneg
  Kl_nonneg := mul_nonneg hF.Kl_nonneg (by linarith)
  size U hU := hF.size U (a U) (ha U hU)
  lip U V hU hV := by
    refine (hF.lip U (a U) V (a V) (ha U hU) (ha V hV)).trans ?_
    have h1 : δ ^ l ≤ δ ^ l' := pow_le_pow_of_le' hδ hδ1 hl
    have h2 : δ ^ (m + j) ≤ δ ^ l' := pow_le_pow_of_le' hδ hδ1 hmj
    rw [pow_add] at h2
    have h3 := hlip U V hU hV
    have hd := norm_nonneg (U - V)
    have hK := hF.Kl_nonneg
    have h4 : δ ^ m * ‖a U - a V‖ ≤ Ka * δ ^ l' * ‖U - V‖ := by
      calc δ ^ m * ‖a U - a V‖ ≤ δ ^ m * (Ka * δ ^ j * ‖U - V‖) :=
            mul_le_mul_of_nonneg_left h3 (pow_nonneg hδ.le m)
        _ = Ka * (δ ^ m * δ ^ j) * ‖U - V‖ := by ring
        _ ≤ Ka * δ ^ l' * ‖U - V‖ := by gcongr
    have h5 : δ ^ l * ‖U - V‖ + δ ^ m * ‖a U - a V‖ ≤ (1 + Ka) * δ ^ l' * ‖U - V‖ := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hd]
    calc Kl * (δ ^ l * ‖U - V‖ + δ ^ m * ‖a U - a V‖) ≤ Kl * ((1 + Ka) * δ ^ l' * ‖U - V‖) :=
          mul_le_mul_of_nonneg_left h5 hK
      _ = Kl * (1 + Ka) * δ ^ l' * ‖U - V‖ := by ring

/-! ### Bi-additive operations as `Est` rules -/

section EstOps

variable {δ β : ℝ}

theorem Est.smulM {f : Pot2 → Inn → XSpace 1} {g : Pot2 → Inn → Mat}
    {k₁ l₁ m₁ k₂ l₂ m₂ k l m : ℕ} {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ} (hf : Est δ β f k₁ l₁ m₁ Ks₁ Kl₁)
    (hg : Est δ β g k₂ l₂ m₂ Ks₂ Kl₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : k ≤ k₁ + k₂)
    (hl₁ : l ≤ l₁ + k₂) (hl₂ : l ≤ k₁ + l₂) (hm₁ : m ≤ m₁ + k₂) (hm₂ : m ≤ k₁ + m₂) :
    Est δ β (fun U a => f U a • g U a) k l m (1 * (Ks₁ * Ks₂)) (1 * (Kl₁ * Ks₂ + Ks₁ * Kl₂)) :=
  Est.bilin (fun (x : XSpace 1) (M : Mat) => x • M) zero_le_one norm_smul_mat_le
    (fun x x' y => (sub_smul x x' y).symm) (fun x y y' => (smul_sub x y y').symm) hf hg hδ hδ1
    hk hl₁ hl₂ hm₁ hm₂

theorem Est.mulVec {f : Pot2 → Inn → Mat} {g : Pot2 → Inn → (Fin 3 → XSpace 1)}
    {k₁ l₁ m₁ k₂ l₂ m₂ k l m : ℕ} {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ} (hf : Est δ β f k₁ l₁ m₁ Ks₁ Kl₁)
    (hg : Est δ β g k₂ l₂ m₂ Ks₂ Kl₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : k ≤ k₁ + k₂)
    (hl₁ : l ≤ l₁ + k₂) (hl₂ : l ≤ k₁ + l₂) (hm₁ : m ≤ m₁ + k₂) (hm₂ : m ≤ k₁ + m₂) :
    Est δ β (fun U a => f U a *ᵥ g U a) k l m (1 * (Ks₁ * Ks₂)) (1 * (Kl₁ * Ks₂ + Ks₁ * Kl₂)) :=
  Est.bilin (fun (M : Mat) (v : Fin 3 → XSpace 1) => M *ᵥ v) zero_le_one norm_mulVec_le
    (fun x x' y => (Matrix.sub_mulVec x x' y).symm) (fun x y y' => (Matrix.mulVec_sub x y y').symm)
    hf hg hδ hδ1 hk hl₁ hl₂ hm₁ hm₂

theorem Est.vecMulVec {f g : Pot2 → Inn → (Fin 3 → XSpace 1)}
    {k₁ l₁ m₁ k₂ l₂ m₂ k l m : ℕ} {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ} (hf : Est δ β f k₁ l₁ m₁ Ks₁ Kl₁)
    (hg : Est δ β g k₂ l₂ m₂ Ks₂ Kl₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : k ≤ k₁ + k₂)
    (hl₁ : l ≤ l₁ + k₂) (hl₂ : l ≤ k₁ + l₂) (hm₁ : m ≤ m₁ + k₂) (hm₂ : m ≤ k₁ + m₂) :
    Est δ β (fun U a => (Matrix.vecMulVec (f U a) (g U a) : Mat)) k l m (3 * (Ks₁ * Ks₂))
      (3 * (Kl₁ * Ks₂ + Ks₁ * Kl₂)) :=
  Est.bilin (fun (u v : Fin 3 → XSpace 1) => (Matrix.vecMulVec u v : Mat)) (by norm_num)
    norm_vecMulVec_le (fun x x' y => (Matrix.sub_vecMulVec x x' y).symm)
    (fun x y y' => (Matrix.vecMulVec_sub x y y').symm) hf hg hδ hδ1 hk hl₁ hl₂ hm₁ hm₂

theorem Est.dot {f g : Pot2 → Inn → (Fin 3 → XSpace 1)}
    {k₁ l₁ m₁ k₂ l₂ m₂ k l m : ℕ} {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ} (hf : Est δ β f k₁ l₁ m₁ Ks₁ Kl₁)
    (hg : Est δ β g k₂ l₂ m₂ Ks₂ Kl₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : k ≤ k₁ + k₂)
    (hl₁ : l ≤ l₁ + k₂) (hl₂ : l ≤ k₁ + l₂) (hm₁ : m ≤ m₁ + k₂) (hm₂ : m ≤ k₁ + m₂) :
    Est δ β (fun U a => f U a ⬝ᵥ g U a) k l m (3 * (Ks₁ * Ks₂)) (3 * (Kl₁ * Ks₂ + Ks₁ * Kl₂)) :=
  Est.bilin (fun (u v : Fin 3 → XSpace 1) => u ⬝ᵥ v) (by norm_num) norm_dotProduct_le
    (fun x x' y => (sub_dotProduct x x' y).symm)
    (fun x y y' => (dotProduct_sub x y y').symm) hf hg hδ hδ1 hk hl₁ hl₂ hm₁ hm₂

theorem Est.trace {f : Pot2 → Inn → Mat} {k l m : ℕ} {Ks Kl : ℝ}
    (hf : Est δ β f k l m Ks Kl) : Est δ β (fun U a => (f U a).trace) k l m (3 * Ks) (3 * Kl) :=
  hf.lin Matrix.trace (by norm_num) norm_trace_le (fun x y => (Matrix.trace_sub x y).symm)

theorem Est.entry {f : Pot2 → Inn → Mat} {k l m : ℕ} {Ks Kl : ℝ}
    (hf : Est δ β f k l m Ks Kl) (i j : Fin 3) :
    Est δ β (fun U a => f U a i j) k l m (1 * Ks) (1 * Kl) :=
  hf.lin (fun M : Mat => M i j) zero_le_one (fun M => by rw [one_mul]; exact mat_entry_le M i j)
    (fun x y => rfl)

theorem Est.matMap (L : XSpace 1 →L[ℝ] XSpace 1) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ f, ‖L f‖ ≤ C * ‖f‖) {f : Pot2 → Inn → Mat} {k l m : ℕ} {Ks Kl : ℝ}
    (hf : Est δ β f k l m Ks Kl) : Est δ β (fun U a => (f U a).map L) k l m (C * Ks) (C * Kl) :=
  hf.lin (fun M : Mat => M.map L) hC (norm_mat_map_le L hC hL)
    (fun x y => by ext i j; simp [map_sub])

theorem Est.prod {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f : Pot2 → Inn → E} {g : Pot2 → Inn → F} {k l m : ℕ} {Ks₁ Kl₁ Ks₂ Kl₂ : ℝ}
    (hf : Est δ β f k l m Ks₁ Kl₁) (hg : Est δ β g k l m Ks₂ Kl₂) :
    Est δ β (fun U a => (f U a, g U a)) k l m (Ks₁ + Ks₂) (Kl₁ + Kl₂) where
  Ks_nonneg := add_nonneg hf.Ks_nonneg hg.Ks_nonneg
  Kl_nonneg := add_nonneg hf.Kl_nonneg hg.Kl_nonneg
  size U a hd := by
    have h1 := hf.size U a hd
    have h2 := hg.size U a hd
    have := hg.Ks_nonneg
    have := hf.Ks_nonneg
    have : 0 ≤ δ ^ k := pow_nonneg ((norm_nonneg _).trans hd.1) k
    exact norm_prod_le_iff.mpr ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩
  lip U a V b hd hd' := by
    rw [Prod.mk_sub_mk]
    have h1 := hf.lip U a V b hd hd'
    have h2 := hg.lip U a V b hd hd'
    have := hg.Kl_nonneg
    have := hf.Kl_nonneg
    have : 0 ≤ δ ^ l * ‖U - V‖ + δ ^ m * ‖a - b‖ := by
      have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd.1
      positivity
    exact norm_prod_le_iff.mpr ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩

end EstOps

/-! ### The objects of Lemma 10 -/

section Objects

/-- The coordinate vector `x = (x₁, x₂, x₃)` over `X₁`. -/
noncomputable def xv : Fin 3 → XSpace 1 := fun i => xcoord 1 i

theorem norm_xcoord_one (i : Fin 3) : ‖xcoord 1 i‖ = 2 := by
  rw [xcoord, norm_single, abs_one, one_mul, idxWeight_one_ue]

theorem norm_xv_le : ‖xv‖ ≤ 2 := norm_vec_le (by norm_num) fun i => (norm_xcoord_one i).le

/-- The radial matrix `x xᵀ`. -/
noncomputable def XX : Mat := vecMulVec xv xv

theorem norm_XX_le : ‖XX‖ ≤ 12 :=
  (norm_vecMulVec_le xv xv).trans (by nlinarith [norm_xv_le, norm_nonneg xv])

/-- The squared radius `s` in `X₁`. -/
noncomputable abbrev sE : XSpace 1 := sElem 1

/-- The radial averages `(E + 1)⁻¹` and `(E + 2)⁻¹` on `X₁`. -/
noncomputable def E1 : XSpace 1 →L[ℝ] XSpace 1 := eulerPlusInv 1 1 one_pos

noncomputable def E2 : XSpace 1 →L[ℝ] XSpace 1 := eulerPlusInv 1 2 two_pos

theorem norm_E1_le (f : XSpace 1) : ‖E1 f‖ ≤ 1 * ‖f‖ := by
  have := norm_eulerPlusInv_apply_le (p := 1) 1 one_pos f
  rw [div_one] at this
  exact this

theorem norm_E2_le (f : XSpace 1) : ‖E2 f‖ ≤ 1 * ‖f‖ :=
  (norm_eulerPlusInv_apply_le 2 two_pos f).trans (by nlinarith [norm_nonneg f])

/-- The density `p = U_M² + U_J²` in `X₂`. -/
noncomputable def pM (U : Pot2) : XSpace 2 := U.1 * U.1 + U.2 * U.2

/-- `p` in `X₁`. -/
noncomputable def pI (U : Pot2) : XSpace 1 := incl (by norm_num : 1 ≤ 2) (pM U)

/-- `E p` in `X₁`. -/
noncomputable def Ep (U : Pot2) : XSpace 1 := eulerX 1 (pM U)

/-- The Cartesian gradient `∂f : X₂ → X₁³`. -/
noncomputable def dvec (f : XSpace 2) : Fin 3 → XSpace 1 := fun i => pderivX 1 i f

theorem norm_dvec_le (f : XSpace 2) : ‖dvec f‖ ≤ 3 * ‖f‖ :=
  norm_vec_le (by positivity) fun i => norm_pderivX_apply_le i f

theorem dvec_sub (f g : XSpace 2) : dvec f - dvec g = dvec (f - g) := by
  funext i; simp [dvec, map_sub]

/-- `v = ½ dp`. -/
noncomputable def vv (U : Pot2) : Fin 3 → XSpace 1 := (1 / 2 : ℝ) • dvec (pM U)

/-- `d⁻¹ = (1 + 4 s p)⁻¹`. -/
noncomputable def dinv (U : Pot2) : XSpace 1 := ninv ((4 : ℝ) • (sE * pI U))

/-- `Π = (p + E p) / d`. -/
noncomputable def PiU (U : Pot2) : XSpace 1 := (pI U + Ep U) * dinv U

/-- `H = dU · dU - (4 s / d) v ⊗ v`. -/
noncomputable def Hm (U : Pot2) : Mat :=
  vecMulVec (dvec U.1) (dvec U.1) + vecMulVec (dvec U.2) (dvec U.2) -
    ((4 : ℝ) • (sE * dinv U)) • vecMulVec (vv U) (vv U)

/-- `g - I = s (E + 2)⁻¹ A + ((E + 2)⁻¹ z) x xᵀ`. -/
noncomputable def gG (a : Inn) : Mat := sE • a.1.map E2 + (E2 a.2) • XX

/-- The factored metric `g`. -/
noncomputable def gm (a : Inn) : Mat := 1 + gG a

/-- The inverse metric `g⁻¹` (Neumann series). -/
noncomputable def gi (a : Inn) : Mat := ninv (gG a)

/-- The radial operator
`𝒦(D) = s D + D(x, x) g - x ⊗ D x - D x ⊗ x - ½ (tr_g D) (s g - x xᵀ)`. -/
noncomputable def Kop (g ginv D : Mat) : Mat :=
  sE • D + (xv ⬝ᵥ (D *ᵥ xv)) • g - vecMulVec xv (D *ᵥ xv) - vecMulVec (D *ᵥ xv) xv -
    ((1 / 2 : ℝ) • (ginv * D).trace) • (sE • g - XX)

/-- Right-hand side of the `(E + 1) A` equation. -/
noncomputable def rhsA (U : Pot2) (a : Inn) : Mat :=
  (-(2 : ℝ) • PiU U) • gm a - (4 : ℝ) • Kop (gm a) (gi a) (Hm U) +
    ((1 / 2 : ℝ) • sE) • (a.1 * gi a * a.1)

/-- Right-hand side of the `(E + 1) z` equation. -/
noncomputable def rhsZ (U : Pot2) (a : Inn) : XSpace 1 :=
  (2 : ℝ) • PiU U - ((1 / 2 : ℝ) • sE) * (a.2 * a.2)

/-- **The inner fixed-point map** `Φ_U(A, z)`. -/
noncomputable def Phi (U : Pot2) (a : Inn) : Inn := ((rhsA U a).map E1, E1 (rhsZ U a))

end Objects

/-! ### Estimates for the objects of Lemma 10 -/

section ObjectEstimates

variable {δ β : ℝ}

theorem est_sE (l m : ℕ) : Est δ β (fun _ _ => sE) 0 l m (3 / 2) 0 :=
  Est.const _ 0 l m (by norm_num) (by rw [pow_zero, mul_one, norm_sElem_one])

theorem est_half_sE (l m : ℕ) : Est δ β (fun _ _ => (1 / 2 : ℝ) • sE) 0 l m (3 / 4) 0 :=
  Est.const _ 0 l m (by norm_num) (by rw [pow_zero, mul_one, norm_smul, norm_sElem_one]; norm_num)

theorem est_xv (l m : ℕ) : Est δ β (fun _ _ => xv) 0 l m 2 0 :=
  Est.const _ 0 l m (by norm_num) (by rw [pow_zero, mul_one]; exact norm_xv_le)

theorem est_XX (l m : ℕ) : Est δ β (fun _ _ => XX) 0 l m 12 0 :=
  Est.const _ 0 l m (by norm_num) (by rw [pow_zero, mul_one]; exact norm_XX_le)

variable (hδ : 0 < δ) (hδ1 : δ ≤ 1)
include hδ hδ1

theorem est_pM (m : ℕ) : Est δ β (fun U _ => pM U) 2 1 m 2 4 := by
  have h1 := Est.mul (k := 2) (l := 1) (m := m) (Est.U1 (δ := δ) (β := β) m) (Est.U1 m) hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 := Est.mul (k := 2) (l := 1) (m := m) (Est.U2 (δ := δ) (β := β) m) (Est.U2 m) hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (h1.add h2).weaken hδ hδ1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)

theorem est_pI (m : ℕ) : Est δ β (fun U _ => pI U) 2 1 m 2 4 :=
  ((est_pM hδ hδ1 m).clm (incl (by norm_num : 1 ≤ 2)) zero_le_one
    (fun x => by rw [one_mul]; exact norm_incl_le _ x)).weaken hδ hδ1 le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num)

theorem est_Ep (m : ℕ) : Est δ β (fun U _ => Ep U) 2 1 m 2 4 :=
  ((est_pM hδ hδ1 m).clm (eulerX 1) zero_le_one
    (fun x => by rw [one_mul]; exact norm_eulerX_apply_le x)).weaken hδ hδ1 le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num)

theorem est_u (m : ℕ) : Est δ β (fun U _ => (4 : ℝ) • (sE * pI U)) 2 1 m 12 24 := by
  have h := Est.mul (k := 2) (l := 1) (m := m) (est_sE (δ := δ) (β := β) 1 m) (est_pI hδ hδ1 m)
    hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (h.smul_const (4 : ℝ)).weaken hδ hδ1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)

theorem est_dinv (m : ℕ) (hs : 12 * δ ^ 2 ≤ 1 / 2) : Est δ β (fun U _ => dinv U) 0 1 m 2 96 :=
  ((est_u hδ hδ1 m).nInv hs).weaken hδ hδ1 le_rfl le_rfl le_rfl le_rfl (by norm_num)

theorem est_PiU (m : ℕ) (hs : 12 * δ ^ 2 ≤ 1 / 2) : Est δ β (fun U _ => PiU U) 2 1 m 8 400 := by
  have h := Est.mul (k := 2) (l := 1) (m := m) ((est_pI (β := β) hδ hδ1 m).add (est_Ep hδ hδ1 m))
    (est_dinv hδ hδ1 m hs) hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  exact h.weaken hδ hδ1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)

omit hδ hδ1 in
theorem est_dvec₁ (m : ℕ) : Est δ β (fun U _ => dvec U.1) 1 0 m 3 3 := by
  have h := (Est.U1 (δ := δ) (β := β) m).lin dvec (by norm_num) norm_dvec_le dvec_sub
  simpa using h

omit hδ hδ1 in
theorem est_dvec₂ (m : ℕ) : Est δ β (fun U _ => dvec U.2) 1 0 m 3 3 := by
  have h := (Est.U2 (δ := δ) (β := β) m).lin dvec (by norm_num) norm_dvec_le dvec_sub
  simpa using h

theorem est_vv (m : ℕ) : Est δ β (fun U _ => vv U) 2 1 m 3 6 := by
  have h := (est_pM (β := β) hδ hδ1 m).lin dvec (by norm_num) norm_dvec_le dvec_sub
  exact (h.smul_const (1 / 2 : ℝ)).weaken hδ hδ1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)

theorem est_Hm (m : ℕ) (hs : 12 * δ ^ 2 ≤ 1 / 2) : Est δ β (fun U _ => Hm U) 2 1 m 400 17000 := by
  have t1 := Est.vecMulVec (k := 2) (l := 1) (m := m) (est_dvec₁ (δ := δ) (β := β) m)
    (est_dvec₁ m) hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have t2 := Est.vecMulVec (k := 2) (l := 1) (m := m) (est_dvec₂ (δ := δ) (β := β) m)
    (est_dvec₂ m) hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have c1 := Est.mul (k := 0) (l := 1) (m := m) (est_sE (δ := δ) (β := β) 1 m)
    (est_dinv hδ hδ1 m hs) hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have w := Est.vecMulVec (k := 2) (l := 1) (m := m) (est_vv (β := β) hδ hδ1 m) (est_vv hδ hδ1 m)
    hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have t3 := Est.smulM (k := 2) (l := 1) (m := m) (c1.smul_const (4 : ℝ)) w hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ((t1.add t2).sub t3).weaken hδ hδ1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)

variable (hβ : 0 ≤ β)
include hβ

theorem est_A2 (l : ℕ) : Est δ β (fun _ a => a.1.map E2) 2 l 0 β 1 :=
  ((Est.Afst hδ hβ l).matMap E2 zero_le_one norm_E2_le).weaken hδ hδ1 le_rfl le_rfl le_rfl
    (by linarith) (by norm_num)

theorem est_gG (l : ℕ) : Est δ β (fun _ a => gG a) 2 l 0 (14 * β) 14 := by
  have t1 := Est.smulM (k := 2) (l := l) (m := 0) (est_sE (δ := δ) (β := β) l 0)
    (est_A2 hδ hδ1 hβ l) hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have t2 := Est.smulM (k := 2) (l := l) (m := 0) ((Est.Zsnd hδ hβ l).clm E2 zero_le_one norm_E2_le)
    (est_XX (δ := δ) (β := β) l 0) hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (t1.add t2).weaken hδ hδ1 le_rfl le_rfl le_rfl (by linarith) (by norm_num)

theorem est_gm (l : ℕ) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) : Est δ β (fun _ a => gm a) 0 l 0 2 14 :=
  (est_gG hδ hδ1 hβ l).one_add (by linarith)

theorem est_gi (l : ℕ) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) : Est δ β (fun _ a => gi a) 0 l 0 2 56 :=
  ((est_gG hδ hδ1 hβ l).nInv hg).weaken hδ hδ1 le_rfl le_rfl le_rfl le_rfl (by norm_num)

theorem est_gi_sub_one (l : ℕ) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun _ a => gi a - 1) 2 l 0 (28 * β) 56 :=
  ((est_gG hδ hδ1 hβ l).nInv_sub_one hg).weaken hδ hδ1 le_rfl le_rfl le_rfl (by linarith)
    (by norm_num)

theorem est_Kop (hs : 12 * δ ^ 2 ≤ 1 / 2) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun U a => Kop (gm a) (gi a) (Hm U)) 2 1 2 40000 2300000 := by
  have hH := est_Hm (β := β) hδ hδ1 2 hs
  have k1 := Est.smulM (k := 2) (l := 1) (m := 2) (est_sE (δ := δ) (β := β) 1 2) hH hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hx := Est.mulVec (k := 2) (l := 1) (m := 2) hH (est_xv 1 2) hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have kap := Est.dot (k := 2) (l := 1) (m := 2) (est_xv 1 2) hx hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have k2 := Est.smulM (k := 2) (l := 1) (m := 2) kap (est_gm hδ hδ1 hβ 1 hg) hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have k3 := Est.vecMulVec (k := 2) (l := 1) (m := 2) (est_xv 1 2) hx hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have k4 := Est.vecMulVec (k := 2) (l := 1) (m := 2) hx (est_xv 1 2) hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have gH := Est.mul (k := 2) (l := 1) (m := 2) (est_gi hδ hδ1 hβ 1 hg) hH hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have trh := gH.trace.smul_const (1 / 2 : ℝ)
  have sg := (Est.smulM (k := 0) (l := 1) (m := 0) (est_sE (δ := δ) (β := β) 1 0)
    (est_gm hδ hδ1 hβ 1 hg) hδ hδ1 (by omega) (by omega) (by omega) (by omega)
    (by omega)).sub (est_XX 1 0)
  have k5 := Est.smulM (k := 2) (l := 1) (m := 2) trh sg hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ((((k1.add k2).sub k3).sub k4).sub k5).weaken hδ hδ1 le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num)

theorem est_rhsA (hs : 12 * δ ^ 2 ≤ 1 / 2) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) {c : ℝ}
    (hc : δ ^ 2 ≤ c) :
    Est δ β (fun U a => rhsA U a) 2 1 2 (160032 + 2 * β ^ 2 * c) (9201824 + 3 * β + 42 * β ^ 2) := by
  have T1 := Est.smulM (k := 2) (l := 1) (m := 2) ((est_PiU (β := β) hδ hδ1 2 hs).smul_const
    (-(2 : ℝ))) (est_gm hδ hδ1 hβ 1 hg) hδ hδ1 (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have T2 := (est_Kop hδ hδ1 hβ hs hg).smul_const (4 : ℝ)
  have Agi := Est.mul (k := 2) (l := 1) (m := 0) (Est.Afst hδ hβ 1) (est_gi hδ hδ1 hβ 1 hg)
    hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have AgiA := Est.mul (k := 4) (l := 1) (m := 2) Agi (Est.Afst hδ hβ 1) hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have T3 := Est.smulM (k := 4) (l := 1) (m := 2) (est_half_sE (δ := δ) (β := β) 1 2) AgiA hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have T3' := T3.lower (k := 2) (j := 2) hδ hc
  have hc0 : 0 ≤ c := (pow_nonneg hδ.le 2).trans hc
  refine ((T1.sub T2).add T3').weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
  · norm_num; nlinarith [mul_nonneg (sq_nonneg β) hc0]
  · norm_num; nlinarith [sq_nonneg β]

theorem est_rhsZ (hs : 12 * δ ^ 2 ≤ 1 / 2) {c : ℝ} (hc : δ ^ 2 ≤ c) :
    Est δ β (fun U a => rhsZ U a) 2 1 2 (16 + β ^ 2 * c) (800 + 2 * β) := by
  have T1 := (est_PiU (β := β) hδ hδ1 2 hs).smul_const (2 : ℝ)
  have zz := Est.mul (k := 4) (l := 1) (m := 2) (Est.Zsnd hδ hβ 1) (Est.Zsnd hδ hβ 1) hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have T2 := Est.mul (k := 4) (l := 1) (m := 2) (est_half_sE (δ := δ) (β := β) 1 2) zz hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have T2' := T2.lower (k := 2) (j := 2) hδ hc
  have hc0 : 0 ≤ c := (pow_nonneg hδ.le 2).trans hc
  refine (T1.sub T2').weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
  · norm_num; nlinarith [mul_nonneg (sq_nonneg β) hc0]
  · norm_num; nlinarith

theorem est_Phi (hs : 12 * δ ^ 2 ≤ 1 / 2) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) {c : ℝ}
    (hc : δ ^ 2 ≤ c) :
    Est δ β (fun U a => Phi U a) 2 1 2 (160048 + 3 * β ^ 2 * c)
      (9202624 + 5 * β + 42 * β ^ 2) := by
  have hA := (est_rhsA hδ hδ1 hβ hs hg hc).matMap E1 zero_le_one norm_E1_le
  have hZ := (est_rhsZ hδ hδ1 hβ hs hc).clm E1 zero_le_one norm_E1_le
  refine (hA.prod hZ).weaken hδ hδ1 le_rfl le_rfl le_rfl (by linarith) (by linarith)

end ObjectEstimates

/-! ### Symmetry is preserved -/

section Symmetry

theorem XX_symm : XXᵀ = XX := by rw [XX, Matrix.transpose_vecMulVec]

theorem gG_symm {a : Inn} (ha : a.1ᵀ = a.1) : (gG a)ᵀ = gG a := by
  rw [gG, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    ← Matrix.transpose_map, ha, XX_symm]

theorem gm_symm {a : Inn} (ha : a.1ᵀ = a.1) : (gm a)ᵀ = gm a := by
  rw [gm, Matrix.transpose_add, Matrix.transpose_one, gG_symm ha]

theorem ninv_symm {u : Mat} (hu : uᵀ = u) (hn : ‖u‖ < 1) : (ninv u)ᵀ = ninv u := by
  have h1 : (ninv u)ᵀ * (1 + u) = 1 := by
    have := congrArg Matrix.transpose (one_add_mul_ninv hn)
    rwa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, hu] at this
  calc (ninv u)ᵀ = (ninv u)ᵀ * ((1 + u) * ninv u) := by rw [one_add_mul_ninv hn, mul_one]
    _ = ((ninv u)ᵀ * (1 + u)) * ninv u := by rw [mul_assoc]
    _ = ninv u := by rw [h1, one_mul]

theorem gi_symm {a : Inn} (ha : a.1ᵀ = a.1) (hn : ‖gG a‖ < 1) : (gi a)ᵀ = gi a :=
  ninv_symm (gG_symm ha) hn

theorem Hm_symm (U : Pot2) : (Hm U)ᵀ = Hm U := by
  simp only [Hm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

theorem Kop_symm {g ginv D : Mat} (hg : gᵀ = g) (hD : Dᵀ = D) : (Kop g ginv D)ᵀ = Kop g ginv D := by
  simp only [Kop, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, hg, hD, XX_symm]
  abel

theorem rhsA_symm (U : Pot2) {a : Inn} (ha : a.1ᵀ = a.1) (hn : ‖gG a‖ < 1) :
    (rhsA U a)ᵀ = rhsA U a := by
  simp only [rhsA, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, ha, gi_symm ha hn, gm_symm ha,
    Kop_symm (gm_symm ha) (Hm_symm U), mul_assoc]

theorem Phi_symm (U : Pot2) {a : Inn} (ha : a.1ᵀ = a.1) (hn : ‖gG a‖ < 1) :
    (Phi U a).1ᵀ = (Phi U a).1 := by
  change ((rhsA U a).map E1)ᵀ = (rhsA U a).map E1
  rw [← Matrix.transpose_map, rhsA_symm U ha hn]

theorem norm_transpose_le (M : Mat) : ‖Mᵀ‖ ≤ 3 * ‖M‖ :=
  mat_norm_le_three_mul (norm_nonneg _) fun i j => mat_entry_le M j i

theorem continuous_transpose_mat : Continuous fun M : Mat => Mᵀ :=
  AddMonoidHomClass.continuous_of_bound (Matrix.transposeAddEquiv (Fin 3) (Fin 3) (XSpace 1)) 3
    norm_transpose_le

end Symmetry

/-! ### The inner fixed point -/

section InnerFixedPoint

/-- The closed set of symmetric inner unknowns with `‖(A, z)‖ ≤ β δ²`. -/
def innerSet (δ β : ℝ) : Set Inn := {a | ‖a‖ ≤ β * δ ^ 2 ∧ a.1ᵀ = a.1}

theorem isClosed_innerSet (δ β : ℝ) : IsClosed (innerSet δ β) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_eq (continuous_transpose_mat.comp continuous_fst) continuous_fst)

theorem zero_mem_innerSet {δ β : ℝ} (hβ : 0 ≤ β) : (0 : Inn) ∈ innerSet δ β :=
  ⟨by rw [norm_zero]; positivity, by simp⟩

/-- **Smallness hypotheses of Lemma 10** (all satisfied for `β = 2·10⁵`, `δ ≤ 10⁻¹³`). -/
structure InnerParams (δ β c : ℝ) : Prop where
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hβ : 0 ≤ β
  hs : 12 * δ ^ 2 ≤ 1 / 2
  hg : 14 * β * δ ^ 2 ≤ 1 / 2
  hc : δ ^ 2 ≤ c
  hmap : 160048 + 3 * β ^ 2 * c ≤ β
  hcon : (9202624 + 5 * β + 42 * β ^ 2) * δ ^ 2 ≤ 1 / 2

variable {δ β c : ℝ}

theorem InnerParams.est (P : InnerParams δ β c) :
    Est δ β (fun U a => Phi U a) 2 1 2 (160048 + 3 * β ^ 2 * c)
      (9202624 + 5 * β + 42 * β ^ 2) :=
  est_Phi P.hδ P.hδ1 P.hβ P.hs P.hg P.hc

theorem InnerParams.norm_gG_lt (P : InnerParams δ β c) {U : Pot2} {a : Inn} (hU : ‖U‖ ≤ δ)
    (ha : ‖a‖ ≤ β * δ ^ 2) : ‖gG a‖ < 1 := by
  have := (est_gG P.hδ P.hδ1 P.hβ 0).size U a ⟨hU, ha⟩
  linarith [P.hg]

theorem Phi_mapsTo (P : InnerParams δ β c) {U : Pot2} (hU : ‖U‖ ≤ δ) :
    Set.MapsTo (Phi U) (innerSet δ β) (innerSet δ β) := by
  intro a ha
  refine ⟨(P.est.size U a ⟨hU, ha.1⟩).trans ?_, Phi_symm U ha.2 (P.norm_gG_lt hU ha.1)⟩
  exact mul_le_mul_of_nonneg_right P.hmap (pow_nonneg P.hδ.le 2)

theorem Phi_lip (P : InnerParams δ β c) {U : Pot2} (hU : ‖U‖ ≤ δ) {a b : Inn}
    (ha : a ∈ innerSet δ β) (hb : b ∈ innerSet δ β) :
    ‖Phi U a - Phi U b‖ ≤ 1 / 2 * ‖a - b‖ := by
  refine (P.est.lip U a U b ⟨hU, ha.1⟩ ⟨hU, hb.1⟩).trans ?_
  rw [sub_self, norm_zero, mul_zero, zero_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right P.hcon (norm_nonneg _)

/-- **Lemma 10, inner contraction**: `Φ_U` is `ContractingWith (1/2)` on `innerSet δ β`. -/
theorem Phi_contracting (P : InnerParams δ β c) {U : Pot2} (hU : ‖U‖ ≤ δ) :
    ContractingWith (1 / 2) ((Phi_mapsTo P hU).restrict (Phi U) (innerSet δ β) (innerSet δ β)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  simpa using Phi_lip P hU a.2 b.2

theorem exists_innerFix (P : InnerParams δ β c) {U : Pot2} (hU : ‖U‖ ≤ δ) :
    ∃ a, a ∈ innerSet δ β ∧ Phi U a = a := by
  obtain ⟨y, hys, hfix, -⟩ := ContractingWith.exists_fixedPoint' (isClosed_innerSet δ β).isComplete
    (Phi_mapsTo P hU) (Phi_contracting P hU) (zero_mem_innerSet P.hβ) (edist_ne_top _ _)
  exact ⟨y, hys, hfix⟩

theorem innerFix_unique (P : InnerParams δ β c) {U : Pot2} (hU : ‖U‖ ≤ δ) {a b : Inn}
    (ha : a ∈ innerSet δ β) (hb : b ∈ innerSet δ β) (hfa : Phi U a = a) (hfb : Phi U b = b) :
    a = b := by
  have h := Phi_lip P hU ha hb
  rw [hfa, hfb] at h
  have : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- **Lipschitz dependence on `U`**: `‖a(U) - a(V)‖ ≤ 2 K δ ‖U - V‖`. -/
theorem innerFix_lip (P : InnerParams δ β c) {U V : Pot2} (hU : ‖U‖ ≤ δ) (hV : ‖V‖ ≤ δ)
    {a b : Inn} (ha : a ∈ innerSet δ β) (hb : b ∈ innerSet δ β) (hfa : Phi U a = a)
    (hfb : Phi V b = b) :
    ‖a - b‖ ≤ 2 * (9202624 + 5 * β + 42 * β ^ 2) * δ * ‖U - V‖ := by
  have h := P.est.lip U a V b ⟨hU, ha.1⟩ ⟨hV, hb.1⟩
  rw [hfa, hfb, pow_one] at h
  have h2 := P.hcon
  have hK : 0 ≤ 9202624 + 5 * β + 42 * β ^ 2 := by have := P.hβ; positivity
  have h3 : (9202624 + 5 * β + 42 * β ^ 2) * (δ ^ 2 * ‖a - b‖) ≤ 1 / 2 * ‖a - b‖ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  nlinarith [norm_nonneg (a - b), norm_nonneg (U - V)]

/-- The explicit radius `β₀ = 2·10⁵` of the inner ball (in units of `δ²`). -/
noncomputable def beta0 : ℝ := 200000

/-- The explicit outer radius `δ₀ = 10⁻¹³`. -/
noncomputable def delta0 : ℝ := 1 / 10 ^ 13

theorem delta0_pos : 0 < delta0 := by unfold delta0; positivity

/-- All smallness hypotheses hold for `β₀` at every scale `0 < δ ≤ δ₀`. -/
theorem innerParams_of_le {δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ delta0) :
    InnerParams δ beta0 (delta0 ^ 2) := by
  have hsq : δ ^ 2 ≤ delta0 ^ 2 := pow_le_pow_left₀ hδ.le hδ0 2
  have hd : delta0 ^ 2 = 1 / 10 ^ 26 := by unfold delta0; norm_num
  rw [hd] at hsq
  refine ⟨hδ, hδ0.trans (by unfold delta0; norm_num), by unfold beta0; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · unfold beta0; nlinarith
  · rw [hd]; exact hsq
  · rw [hd]; unfold beta0; norm_num
  · unfold beta0; nlinarith

/-- **The inner solution** `a(U) = (A(U), z(U))`, the unique fixed point of `Φ_U` in the
`δ₀`-scaled ball (and `0` outside the ball). -/
noncomputable def aFix (U : Pot2) : Inn := by
  classical
  exact if h : ∃ a, a ∈ innerSet delta0 beta0 ∧ Phi U a = a then h.choose else 0

theorem innerSet_mono {δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ delta0) :
    innerSet δ beta0 ⊆ innerSet delta0 beta0 := fun a ha =>
  ⟨ha.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδ0 2) (by unfold beta0; norm_num)),
    ha.2⟩

/-- At every scale `δ ≤ δ₀`, `a(U)` is the fixed point of `Φ_U` in the `δ`-scaled ball. -/
theorem aFix_spec {δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ delta0) {U : Pot2} (hU : ‖U‖ ≤ δ) :
    aFix U ∈ innerSet δ beta0 ∧ Phi U (aFix U) = aFix U := by
  obtain ⟨a, ha, hfa⟩ := exists_innerFix (innerParams_of_le hδ hδ0) hU
  have hU0 : ‖U‖ ≤ delta0 := hU.trans hδ0
  have hex : ∃ a, a ∈ innerSet delta0 beta0 ∧ Phi U a = a := ⟨a, innerSet_mono hδ hδ0 ha, hfa⟩
  have hb := hex.choose_spec
  have heq : hex.choose = a := innerFix_unique (innerParams_of_le delta0_pos le_rfl) hU0 hb.1
    (innerSet_mono hδ hδ0 ha) hb.2 hfa
  have haF : aFix U = a := by
    unfold aFix
    rw [dite_eq_left_of_eq_true (eq_true hex), heq]
  rw [haF]
  exact ⟨ha, hfa⟩

/-- The Lipschitz constant `Ka = 2 K_Φ` of `U ↦ a(U)` (times `δ`). -/
noncomputable def Ka0 : ℝ := 2 * (9202624 + 5 * beta0 + 42 * beta0 ^ 2)

theorem aFix_lip {δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ delta0) {U V : Pot2} (hU : ‖U‖ ≤ δ)
    (hV : ‖V‖ ≤ δ) : ‖aFix U - aFix V‖ ≤ Ka0 * δ ^ 1 * ‖U - V‖ := by
  have hU' := aFix_spec hδ hδ0 hU
  have hV' := aFix_spec hδ hδ0 hV
  have := innerFix_lip (innerParams_of_le hδ hδ0) hU hV hU'.1 hV'.1 hU'.2 hV'.2
  rw [pow_one, Ka0]
  linarith

theorem Ka0_nonneg : 0 ≤ Ka0 := by unfold Ka0 beta0; norm_num

/-- **Lemma 10, size of the inner solution**: `‖(A(U), z(U))‖ ≤ β₀ δ²` and `A(U)ᵀ = A(U)`. -/
theorem norm_aFix_le {δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ delta0) {U : Pot2} (hU : ‖U‖ ≤ δ) :
    ‖aFix U‖ ≤ beta0 * δ ^ 2 ∧ (aFix U).1ᵀ = (aFix U).1 :=
  (aFix_spec hδ hδ0 hU).1

end InnerFixedPoint

/-! ### The Einstein–Ernst nonlinearity `ℱ` and `OuterBounds` -/

section Outer

/-- Christoffel symbols `Γᵏᵢⱼ = ½ gᵏˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ)` in `X₀`. -/
noncomputable def Gam (a : Inn) (k i j : Fin 3) : XSpace 0 :=
  (1 / 2 : ℝ) • ∑ l : Fin 3, inc0 (gi a k l) * (dX i (gG a j l) + dX j (gG a i l) - dX l (gG a i j))

/-- Second Cartesian derivatives `∂ᵢ ∂ⱼ f : X₂ → X₀`. -/
noncomputable def d2 (i j : Fin 3) (f : XSpace 2) : XSpace 0 := pderivX 0 i (pderivX 1 j f)

/-- The Laplace–Beltrami operator `Δ_g f = gⁱʲ (∂ᵢ∂ⱼ f - Γᵏᵢⱼ ∂ₖ f)` of the factored metric. -/
noncomputable def lapG (a : Inn) (f : XSpace 2) : XSpace 0 :=
  ∑ i : Fin 3, ∑ j : Fin 3, inc0 (gi a i j) * (d2 i j f - ∑ k : Fin 3, Gam a k i j * inc0 (pderivX 1 k f))

/-- The defect `(Δ_δ - Δ_g) f`, written so that every term is visibly small. -/
noncomputable def lapDefect (a : Inn) (f : XSpace 2) : XSpace 0 :=
  ∑ i : Fin 3, ∑ j : Fin 3, (inc0 ((1 - gi a) i j) * d2 i j f +
    inc0 (gi a i j) * ∑ k : Fin 3, Gam a k i j * inc0 (pderivX 1 k f))

theorem inc0_one : inc0 (1 : XSpace 1) = 1 :=
  XSpace.ext fun m => by rw [coeff_incl, one_def, one_def, coeff_single, coeff_single]

theorem inc0_mat_one_apply (i j : Fin 3) :
    inc0 ((1 : Mat) i j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [inc0_one]
  · simp [Matrix.one_apply_ne h, h]

/-- **`lapDefect` is exactly `Δ_δ - Δ_g`.** -/
theorem lapX_sub_lapG (a : Inn) (f : XSpace 2) : lapX f - lapG a f = lapDefect a f := by
  rw [lapX_apply, lapG, lapDefect]
  have hdiag : ∑ x : Fin 3, pderivX 0 x (pderivX 1 x f) =
      ∑ i : Fin 3, ∑ j : Fin 3, inc0 ((1 : Mat) i j) * d2 i j f := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inc0_mat_one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, d2]
  rw [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, map_sub]
  ring

/-- `τ = 2 (Π + s tr_g H)`. -/
noncomputable def tauU (U : Pot2) (a : Inn) : XSpace 1 := (2 : ℝ) • (PiU U + sE * (gi a * Hm U).trace)

/-- `Σ / s = tr(g⁻¹ A) + z`, computed without dividing by `s`. -/
noncomputable def sigS (a : Inn) : XSpace 1 := (gi a * a.1).trace + a.2

/-- The potential coefficient `2τ - Σ/(2s)` in `X₀`. -/
noncomputable def coefF (U : Pot2) (a : Inn) : XSpace 0 :=
  inc0 ((2 : ℝ) • tauU U a - (1 / 2 : ℝ) • sigS a)

/-- The inclusion `X₂ → X₀`. -/
noncomputable abbrev inc20 : XSpace 2 →L[ℝ] XSpace 0 := incl (Nat.zero_le 2)

/-- `ℱ` with the inner unknown frozen. -/
noncomputable def FF (U : Pot2) (a : Inn) : Src0 :=
  (coefF U a * inc20 U.1 + lapDefect a U.1, coefF U a * inc20 U.2 + lapDefect a U.2)

/-- **The Einstein–Ernst nonlinearity** `ℱ(U) = (2τ - Σ/(2s)) U + (Δ_δ - Δ_g) U` of eq. (5.2),
with `(g, Σ/s, τ)` built from the inner solution `a(U)`. -/
noncomputable def calF (U : Pot2) : Src0 := FF U (aFix U)

theorem calF_eq (U : Pot2) :
    calF U = (coefF U (aFix U) * inc20 U.1 + (lapX U.1 - lapG (aFix U) U.1),
      coefF U (aFix U) * inc20 U.2 + (lapX U.2 - lapG (aFix U) U.2)) := by
  rw [calF, FF, lapX_sub_lapG, lapX_sub_lapG]

section OuterEst

variable {δ β : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β)
include hδ hδ1 hβ

theorem est_giEntry0 (l' : ℕ) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) (i j : Fin 3) :
    Est δ β (fun _ a => inc0 (gi a i j)) 0 l' 0 2 56 :=
  (((est_gi hδ hδ1 hβ l' hg).entry i j).clm inc0 zero_le_one
    (fun x => by rw [one_mul]; exact norm_incl_le _ x)).weaken hδ hδ1 le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num)

theorem est_oneSubGi0 (l' : ℕ) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) (i j : Fin 3) :
    Est δ β (fun _ a => inc0 ((1 - gi a) i j)) 2 l' 0 (28 * β) 56 := by
  have h := (((est_gi_sub_one hδ hδ1 hβ l' hg).neg.entry i j).clm inc0 zero_le_one
    (fun x => by rw [one_mul]; exact norm_incl_le _ x))
  have e : ∀ a : Inn, inc0 ((1 - gi a) i j) = inc0 ((-(gi a - 1)) i j) := fun a => by
    rw [neg_sub]
  simp only [e]
  exact h.weaken hδ hδ1 le_rfl le_rfl le_rfl (by linarith) (by norm_num)

theorem est_dG (l' : ℕ) (i j l : Fin 3) :
    Est δ β (fun _ a => dX i (gG a j l)) 2 l' 0 (42 * β) 42 :=
  (((est_gG hδ hδ1 hβ l').entry j l).clm (dX i) (by norm_num)
    (fun x => norm_pderivX_apply_le i x)).weaken hδ hδ1 le_rfl le_rfl le_rfl (by linarith)
    (by norm_num)

theorem est_Gam (l' : ℕ) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) (k i j : Fin 3) :
    Est δ β (fun _ a => Gam a k i j) 2 l' 0 (400 * β) (11000 * β + 400) := by
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin 3)), Est δ β (fun _ a => inc0 (gi a k l) *
      (dX i (gG a j l) + dX j (gG a i l) - dX l (gG a i j))) 2 l' 0 (252 * β) (7056 * β + 252) :=
    fun l _ => (Est.mul (k := 2) (l := l') (m := 0) (est_giEntry0 hδ hδ1 hβ l' hg k l)
      (((est_dG hδ hδ1 hβ l' i j l).add (est_dG hδ hδ1 hβ l' j i l)).sub (est_dG hδ hδ1 hβ l' l i j))
      hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)).weaken hδ hδ1 le_rfl le_rfl
      le_rfl (by linarith) (by nlinarith)
  have hs := (Est.sum Finset.univ hterm).smul_const (1 / 2 : ℝ)
  refine hs.weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
  · simp; nlinarith
  · simp; nlinarith

theorem est_lapDefect (φ : Pot2 → XSpace 2) (hφ : ∀ m, Est δ β (fun U _ => φ U) 1 0 m 1 1)
    (hg : 14 * β * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun U a => lapDefect a (φ U)) 3 2 1 (70000 * β) (3700000 * β + 70000) := by
  have hd2 : ∀ i j : Fin 3, Est δ β (fun U _ => d2 i j (φ U)) 1 0 1 9 9 := fun i j => by
    have h := ((hφ 1).clm (pderivX 1 j) (by norm_num) (fun x => norm_pderivX_apply_le j x)).clm
      (pderivX 0 i) (by norm_num) (fun x => norm_pderivX_apply_le i x)
    exact h.weaken hδ hδ1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
  have hd1 : ∀ k : Fin 3, Est δ β (fun U _ => inc0 (pderivX 1 k (φ U))) 1 0 1 3 3 := fun k => by
    have h := ((hφ 1).clm (pderivX 1 k) (by norm_num) (fun x => norm_pderivX_apply_le k x)).clm
      inc0 zero_le_one (fun x => by rw [one_mul]; exact norm_incl_le _ x)
    exact h.weaken hδ hδ1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Est δ β (fun U a => inc0 ((1 - gi a) i j) * d2 i j (φ U) +
        inc0 (gi a i j) * ∑ k : Fin 3, Gam a k i j * inc0 (pderivX 1 k (φ U))) 3 2 1
        (7452 * β) (407052 * β + 7704) := by
    intro i _ j _
    have t1 := Est.mul (k := 3) (l := 2) (m := 1) (est_oneSubGi0 hδ hδ1 hβ 2 hg i j) (hd2 i j)
      hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have tk : ∀ k ∈ (Finset.univ : Finset (Fin 3)), Est δ β (fun U a => Gam a k i j *
        inc0 (pderivX 1 k (φ U))) 3 2 1 (1200 * β) (34200 * β + 1200) := fun k _ =>
      (Est.mul (k := 3) (l := 2) (m := 1) (est_Gam hδ hδ1 hβ 2 hg k i j) (hd1 k) hδ hδ1
        (by omega) (by omega) (by omega) (by omega) (by omega)).weaken hδ hδ1 le_rfl le_rfl le_rfl
        (by linarith) (by nlinarith)
    have t2 := Est.mul (k := 3) (l := 2) (m := 1) (est_giEntry0 hδ hδ1 hβ 2 hg i j)
      (Est.sum Finset.univ tk) hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
    refine (t1.add t2).weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
    · simp; nlinarith
    · simp; nlinarith
  have h := Est.sum Finset.univ fun i hi => Est.sum Finset.univ (hterm i hi)
  refine h.weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
  · simp; nlinarith
  · simp; nlinarith

theorem est_tau (hs : 12 * δ ^ 2 ≤ 1 / 2) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun U a => tauU U a) 2 1 2 7216 508400 := by
  have gH := Est.mul (k := 2) (l := 1) (m := 2) (est_gi hδ hδ1 hβ 1 hg)
    (est_Hm (β := β) hδ hδ1 2 hs) hδ hδ1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have sT := Est.mul (k := 2) (l := 1) (m := 2) (est_sE (δ := δ) (β := β) 1 2) gH.trace hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have h := ((est_PiU (β := β) hδ hδ1 2 hs).add sT).smul_const (2 : ℝ)
  exact h.weaken hδ hδ1 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)

theorem est_sig (hg : 14 * β * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun _ a => sigS a) 2 1 0 (7 * β) (168 * β + 7) := by
  have gA := Est.mul (k := 2) (l := 1) (m := 0) (est_gi hδ hδ1 hβ 1 hg) (Est.Afst hδ hβ 1) hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine (gA.trace.add (Est.Zsnd hδ hβ 1)).weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
  · nlinarith
  · nlinarith

theorem est_coefF (hs : 12 * δ ^ 2 ≤ 1 / 2) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun U a => coefF U a) 2 1 0 (14432 + 4 * β) (1016804 + 84 * β) := by
  have t := (est_tau hδ hδ1 hβ hs hg).weaken hδ hδ1 le_rfl le_rfl (Nat.zero_le 2) le_rfl le_rfl
  have h := ((t.smul_const (2 : ℝ)).sub ((est_sig hδ hδ1 hβ hg).smul_const (1 / 2 : ℝ))).clm inc0
    zero_le_one (fun x => by rw [one_mul]; exact norm_incl_le _ x)
  refine h.weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
  · norm_num; nlinarith
  · norm_num; nlinarith

theorem est_FFcomp (φ : Pot2 → XSpace 2) (hφ : ∀ m, Est δ β (fun U _ => φ U) 1 0 m 1 1)
    (hs : 12 * δ ^ 2 ≤ 1 / 2) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun U a => coefF U a * inc20 (φ U) + lapDefect a (φ U)) 3 2 1
      (14432 + 70004 * β) (1101236 + 3700088 * β) := by
  have hφ0 := (hφ 1).clm inc20 zero_le_one (fun x => by rw [one_mul]; exact norm_incl_le _ x)
  have t := Est.mul (k := 3) (l := 2) (m := 1) (est_coefF hδ hδ1 hβ hs hg) hφ0 hδ hδ1
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine (t.add (est_lapDefect hδ hδ1 hβ φ hφ hg)).weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
  · nlinarith
  · nlinarith

theorem est_FF (hs : 12 * δ ^ 2 ≤ 1 / 2) (hg : 14 * β * δ ^ 2 ≤ 1 / 2) :
    Est δ β (fun U a => FF U a) 3 2 1 (28864 + 140008 * β) (2202472 + 7400176 * β) := by
  have h1 := est_FFcomp hδ hδ1 hβ (fun U => U.1) (fun m => Est.U1 m) hs hg
  have h2 := est_FFcomp hδ hδ1 hβ (fun U => U.2) (fun m => Est.U2 m) hs hg
  refine (h1.prod h2).weaken hδ hδ1 le_rfl le_rfl le_rfl ?_ ?_
  · nlinarith
  · nlinarith

end OuterEst

/-- The size constant `C₁` of `ℱ`. -/
noncomputable def C1F : ℝ := 28864 + 140008 * beta0

/-- The Lipschitz constant `C₂` of `ℱ`. -/
noncomputable def C2F : ℝ := (2202472 + 7400176 * beta0) * (1 + Ka0)

/-- **Lemma 10, outer estimates at every scale**: for `0 < δ ≤ δ₀`, the Einstein–Ernst
nonlinearity satisfies `‖ℱ(U)‖ ≤ C₁ δ³` and `‖ℱ(U) - ℱ(V)‖ ≤ C₂ δ² ‖U - V‖` on `‖U‖, ‖V‖ ≤ δ`. -/
theorem calF_est {δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ delta0) : Est1 δ calF 3 2 C1F C2F := by
  have P := innerParams_of_le hδ hδ0
  have h := est_FF P.hδ P.hδ1 P.hβ P.hs P.hg
  exact h.comp aFix (fun U hU => ⟨hU, (aFix_spec hδ hδ0 hU).1.1⟩)
    (fun U V hU hV => aFix_lip hδ hδ0 hU hV) Ka0_nonneg hδ P.hδ1 le_rfl (by omega)

/-- **Lemma 10 discharges `OuterBounds`**: the actual Einstein–Ernst nonlinearity `ℱ` satisfies
the hypotheses of Proposition 11 with `δ = δ₀ = 10⁻¹³`. -/
theorem calF_outerBounds : OuterBounds calF delta0 C1F C2F where
  pos := delta0_pos
  size U hU := (calF_est delta0_pos le_rfl).size U hU
  lip U V hU hV := (calF_est delta0_pos le_rfl).lip U V hU hV
  small₁ := by unfold C1F beta0 delta0; norm_num
  small₂ := by unfold C2F Ka0 beta0 delta0; norm_num

/-- **Proposition 11 for the Einstein–Ernst operator, with no abstract hypothesis on `ℱ`.** For
STF sequences of factorial class there is a dilation `ρ > 0` and a unique potential pair `U` in
the `δ₀`-ball with `U = U⁰_ρ + 𝓛 ℱ(U)`; it is real analytic on the open quarter-cube, solves
`Δ U = ℱ(U)` there, and has STF jets `ρⁿ⁺¹ Mₙ`, `ρⁿ⁺¹ Jₙ`. -/
theorem prescribed_moments_einsteinErnst {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) :
    ∃ ρ > 0, ∃ U : Pot2, ‖U‖ ≤ delta0 ∧ outerMap (harmonicSeed ρ M J) calF U = U ∧
      (∀ V : Pot2, ‖V‖ ≤ delta0 → outerMap (harmonicSeed ρ M J) calF V = V → V = U) ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
      (∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
        ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
          evalX (calF U).1 x ∧
        ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
          evalX (calF U).2 x) ∧
      AnalyticOnNhd ℝ (evalX U.1) {y | ∀ i, |y i| < 1 / 4} ∧
      AnalyticOnNhd ℝ (evalX U.2) {y | ∀ i, |y i| < 1 / 4} :=
  prescribed_moments hM hJ hFM hFJ calF_outerBounds

end Outer

/-! ### The radial jet homomorphism `X_p → ℝ⟦t⟧`

For a fixed point `y`, `f ↦ Σₙ (Σ_{deg m = n} coeff f m · mono y m) tⁿ` is an `ℝ`-algebra
homomorphism. Its value at `t = 1` is `evalX f y`, it sends `xᵢ ↦ yᵢ t` and `s ↦ |y|² t²` (so the
relation `s = xᵀx` holds *exactly*), the Euler operator to `t d/dt`, and `(E + c)⁻¹` to division of
the `n`-th coefficient by `n + c`. -/

section RadialJet

variable {p : ℕ}

/-- The degree-`n` part of `f`, evaluated at `y`. -/
noncomputable def radCoeffL (p n : ℕ) (y : Fin 3 → ℝ) : XSpace p →L[ℝ] ℝ :=
  ∑ m ∈ degSet n, mono y m • coeffL p m

theorem radCoeffL_apply (n : ℕ) (y : Fin 3 → ℝ) (f : XSpace p) :
    radCoeffL p n y f = ∑ m ∈ degSet n, coeff f m * mono y m := by
  simp [radCoeffL, mul_comm]

theorem radCoeffL_single (n : ℕ) (y : Fin 3 → ℝ) (a : QIdx) (c : ℝ) :
    radCoeffL p n y (XSpace.single p a c) = if qDeg a = n then c * mono y a else 0 := by
  rw [radCoeffL_apply]
  simp only [coeff_single, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  by_cases h : qDeg a = n
  · rw [ite_eq_left (mem_degSet.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (mem_degSet.mp h')), ite_eq_right h]

theorem radCoeffL_mul (n : ℕ) (y : Fin 3 → ℝ) (f g : XSpace p) :
    radCoeffL p n y (f * g) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, radCoeffL p q.1 y f * radCoeffL p q.2 y g := by
  have key : ∀ a b : QIdx, radCoeffL p n y (XSpace.single p a 1 * XSpace.single p b 1) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, radCoeffL p q.1 y (XSpace.single p a 1) *
        radCoeffL p q.2 y (XSpace.single p b 1) := by
    intro a b
    rw [XSpace.single_mul_single, radCoeffL_single, mul_one, one_mul, qDeg_add, mono_add]
    simp only [radCoeffL_single, one_mul]
    by_cases h : qDeg a + qDeg b = n
    · rw [ite_eq_left h, Finset.sum_eq_single (qDeg a, qDeg b)]
      · simp
      · intro q _ hq
        by_cases h1 : qDeg a = q.1
        · by_cases h2 : qDeg b = q.2
          · exact absurd (Prod.ext h1.symm h2.symm) hq
          · simp [h2]
        · simp [h1]
      · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hn
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun q hq => ?_).symm
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      by_cases h1 : qDeg a = q.1
      · by_cases h2 : qDeg b = q.2
        · exact absurd (by rw [h1, h2]; exact hq') h
        · simp [h2]
      · simp [h1]
  -- extend by continuity in `g`, then in `f`
  have hg : ∀ a : QIdx, ∀ g : XSpace p, radCoeffL p n y (XSpace.single p a 1 * g) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, radCoeffL p q.1 y (XSpace.single p a 1) * radCoeffL p q.2 y g := by
    intro a
    have : (radCoeffL p n y).comp (mulL p (XSpace.single p a 1)) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, radCoeffL p q.1 y (XSpace.single p a 1) • radCoeffL p q.2 y :=
      clm_ext fun b => by
        rw [ContinuousLinearMap.comp_apply, mulL_single_single, ← XSpace.single_mul_single, key]
        simp
    intro g
    have h := congrArg (fun T : XSpace p →L[ℝ] ℝ => T g) this
    simpa [mul_def] using h
  have : (radCoeffL p n y).comp ((mulL p).flip g) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, radCoeffL p q.2 y g • radCoeffL p q.1 y :=
    clm_ext fun a => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ← mul_def, hg]
      simp [mul_comm]
  have h := congrArg (fun T : XSpace p →L[ℝ] ℝ => T f) this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h
  rw [mul_def, h]
  simp [mul_comm]

theorem radCoeffL_one (n : ℕ) (y : Fin 3 → ℝ) :
    radCoeffL p n y 1 = if n = 0 then 1 else 0 := by
  rw [one_def, radCoeffL_single, qDeg_zero, mono_zero, one_mul]
  by_cases h : n = 0
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- **The radial jet homomorphism** at `y`. -/
noncomputable def radJet (p : ℕ) (y : Fin 3 → ℝ) : XSpace p →ₐ[ℝ] PowerSeries ℝ where
  toFun f := PowerSeries.mk fun n => radCoeffL p n y f
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, radCoeffL_one, PowerSeries.coeff_one]
  map_mul' f g := by
    ext n
    rw [PowerSeries.coeff_mk, radCoeffL_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp
  commutes' r := by
    ext n
    rw [Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_mk, map_smul, radCoeffL_one,
      Algebra.algebraMap_eq_smul_one, map_smul, PowerSeries.coeff_one]

theorem coeff_radJet (y : Fin 3 → ℝ) (f : XSpace p) (n : ℕ) :
    PowerSeries.coeff n (radJet p y f) = radCoeffL p n y f := by
  simp [radJet]

theorem coeff_radJet_eulerX (y : Fin 3 → ℝ) (f : XSpace (p + 1)) (n : ℕ) :
    PowerSeries.coeff n (radJet p y (eulerX p f)) = n * PowerSeries.coeff n (radJet (p + 1) y f) := by
  rw [coeff_radJet, coeff_radJet, radCoeffL_apply, radCoeffL_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_eulerX, mem_degSet.mp hm]
  ring

theorem coeff_radJet_eulerPlusInv (y : Fin 3 → ℝ) (c : ℝ) (hc : 0 < c) (f : XSpace p) (n : ℕ) :
    PowerSeries.coeff n (radJet p y (eulerPlusInv p c hc f)) =
      PowerSeries.coeff n (radJet p y f) / (n + c) := by
  rw [coeff_radJet, coeff_radJet, radCoeffL_apply, radCoeffL_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_eulerPlusInv, mem_degSet.mp hm]
  ring

theorem radJet_incl {q : ℕ} (hpq : p ≤ q) (y : Fin 3 → ℝ) (f : XSpace q) :
    radJet p y (incl hpq f) = radJet q y f := by
  ext n
  rw [coeff_radJet, coeff_radJet, radCoeffL_apply, radCoeffL_apply]
  simp only [coeff_incl]

theorem radJet_xcoord (y : Fin 3 → ℝ) (i : Fin 3) :
    radJet p y (xcoord p i) = PowerSeries.C (y i) * PowerSeries.X := by
  ext n
  rw [coeff_radJet, xcoord, radCoeffL_single, one_mul, mono_ue, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  have : qDeg (ue i, 0) = 1 := by fin_cases i <;> simp [qDeg, ue]
  rw [this]
  by_cases h : n = 1
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

theorem radJet_sElem (y : Fin 3 → ℝ) :
    radJet p y (sElem p) = PowerSeries.C (radS y) * PowerSeries.X ^ 2 := by
  ext n
  rw [coeff_radJet, sElem, radCoeffL_single, one_mul, PowerSeries.coeff_C_mul_X_pow]
  have h1 : qDeg ((0 : Fin 3 → ℕ), 1) = 2 := by simp [qDeg]
  have h2 : mono y ((0 : Fin 3 → ℕ), 1) = radS y := by simp [mono]
  rw [h1, h2]
  by_cases h : n = 2
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- **Evaluation is the sum of the radial jet.** -/
theorem hasSum_radJet (f : XSpace p) {y : Fin 3 → ℝ} (hy : InBox y) :
    HasSum (fun n => PowerSeries.coeff n (radJet p y f)) (evalX f y) := by
  have h := (summable_evalX f hy).hasSum.tsum_fiberwise qDeg
  convert h using 2 with n
  rw [coeff_radJet, radCoeffL_apply]
  have e : qDeg ⁻¹' {n} = ↑(degSet n) := by
    ext m; simp [mem_degSet]
  rw [e]
  exact (Finset.tsum_subtype (degSet n) (fun m => coeff f m * mono y m)).symm
  rfl

theorem evalX_eq_zero_of_radJet {f : XSpace p} {y : Fin 3 → ℝ} (hy : InBox y)
    (h : radJet p y f = 0) : evalX f y = 0 := by
  have := hasSum_radJet f hy
  rw [h] at this
  simpa using this.unique hasSum_zero

end RadialJet

/-! ### The factored radial algebra over an arbitrary commutative `ℝ`-algebra -/

section RadialAlgebra

variable {K : Type*} [CommRing K] [Algebra ℝ K]

/-- The radial operator `𝒦` over `K`, with `s` and `x` as parameters. -/
noncomputable def KopR (s : K) (x : Fin 3 → K) (g ginv D : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K :=
  s • D + (x ⬝ᵥ (D *ᵥ x)) • g - vecMulVec x (D *ᵥ x) - vecMulVec (D *ᵥ x) x -
    ((1 / 2 : ℝ) • (ginv * D).trace) • (s • g - vecMulVec x x)

/-- The factored metric `I + s A₂ + z₂ x xᵀ` over `K`. -/
noncomputable def gmR (s : K) (x : Fin 3 → K) (A2 : Matrix (Fin 3) (Fin 3) K) (z2 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  1 + s • A2 + z2 • vecMulVec x x

/-- The right-hand side of the `(E + 1) A` equation over `K`. -/
noncomputable def rhsAR (s : K) (x : Fin 3 → K) (P : K) (A g ginv H : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K :=
  (-(2 : ℝ) • P) • g - (4 : ℝ) • KopR s x g ginv H + ((1 / 2 : ℝ) • s) • (A * ginv * A)

/-- The right-hand side of the `(E + 1) z` equation over `K`. -/
noncomputable def rhsZR (s P z : K) : K := (2 : ℝ) • P - ((1 / 2 : ℝ) • s) * (z * z)

theorem Kop_eq_KopR (g ginv D : Mat) : Kop g ginv D = KopR sE xv g ginv D := rfl

theorem gm_eq_gmR (a : Inn) : gm a = gmR sE xv (a.1.map E2) (E2 a.2) := by
  rw [gm, gG, gmR, XX, add_assoc]

theorem rhsA_eq_rhsAR (U : Pot2) (a : Inn) :
    rhsA U a = rhsAR sE xv (PiU U) a.1 (gm a) (gi a) (Hm U) := rfl

theorem rhsZ_eq_rhsZR (U : Pot2) (a : Inn) : rhsZ U a = rhsZR sE (PiU U) a.2 := rfl

variable {L : Type*} [CommRing L] [Algebra ℝ L]

theorem map_KopR (φ : K →ₐ[ℝ] L) (s : K) (x : Fin 3 → K) (g ginv D : Matrix (Fin 3) (Fin 3) K) :
    (KopR s x g ginv D).map φ = KopR (φ s) (φ ∘ x) (g.map φ) (ginv.map φ) (D.map φ) := by
  ext i j
  simp [KopR, Matrix.mulVec, dotProduct, vecMulVec, Matrix.trace, Matrix.mul_apply, map_sum]

theorem map_gmR (φ : K →ₐ[ℝ] L) (s : K) (x : Fin 3 → K) (A2 : Matrix (Fin 3) (Fin 3) K) (z2 : K) :
    (gmR s x A2 z2).map φ = gmR (φ s) (φ ∘ x) (A2.map φ) (φ z2) := by
  ext i j
  simp only [gmR, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, map_add, map_mul, Function.comp_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem map_rhsAR (φ : K →ₐ[ℝ] L) (s : K) (x : Fin 3 → K) (P : K)
    (A g ginv H : Matrix (Fin 3) (Fin 3) K) :
    (rhsAR s x P A g ginv H).map φ =
      rhsAR (φ s) (φ ∘ x) (φ P) (A.map φ) (g.map φ) (ginv.map φ) (H.map φ) := by
  rw [rhsAR, rhsAR, ← map_KopR]
  ext i j
  simp [Matrix.mul_apply, map_sum]

theorem map_rhsZR (φ : K →ₐ[ℝ] L) (s P z : K) :
    φ (rhsZR s P z) = rhsZR (φ s) (φ P) (φ z) := by
  simp [rhsZR]

/-- `𝒦` applied to the radial vector. -/
theorem KopR_mulVec (s : K) (x : Fin 3 → K) (g ginv D : Matrix (Fin 3) (Fin 3) K)
    (hxx : x ⬝ᵥ x = s) (D2 : Fin 3 → K) (hg : g *ᵥ x = x + s • D2) :
    KopR s x g ginv D *ᵥ x =
      s • ((x ⬝ᵥ (D *ᵥ x) - ((1 / 2 : ℝ) • (ginv * D).trace) * s) • D2) := by
  have h1 : vecMulVec x (D *ᵥ x) *ᵥ x = (x ⬝ᵥ (D *ᵥ x)) • x := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_comm]
  have h2 : vecMulVec (D *ᵥ x) x *ᵥ x = s • (D *ᵥ x) := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, hxx]
  have h3 : vecMulVec x x *ᵥ x = s • x := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, hxx]
  simp only [KopR, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, h1, h2, h3, hg]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def]
  ring

omit [Algebra ℝ K] in
theorem gmR_mulVec (s z2 : K) (x : Fin 3 → K) (A2 : Matrix (Fin 3) (Fin 3) K) (hxx : x ⬝ᵥ x = s) :
    gmR s x A2 z2 *ᵥ x = x + s • (A2 *ᵥ x + z2 • x) := by
  have h3 : vecMulVec x x *ᵥ x = s • x := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, hxx]
  simp only [gmR, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h3]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The constraint-defect identity.** With `D = A x + z x` and `D₂ = A₂ x + z₂ x`, the
right-hand sides applied to `x` are `s` times a linear expression in `(D, D₂)`. -/
theorem radial_defect_identity (s P z z2 : K) (x : Fin 3 → K)
    (A A2 ginv H : Matrix (Fin 3) (Fin 3) K) (hxx : x ⬝ᵥ x = s)
    (hgi : ginv * gmR s x A2 z2 = 1) :
    rhsAR s x P A (gmR s x A2 z2) ginv H *ᵥ x + rhsZR s P z • x =
      s • (((1 / 2 : ℝ) • (A * ginv) - ((1 / 2 : ℝ) • z) • (1 : Matrix (Fin 3) (Fin 3) K)) *ᵥ
          (A *ᵥ x + z • x) +
        (((-(2 : ℝ) • P) - (4 : ℝ) • (x ⬝ᵥ (H *ᵥ x) - ((1 / 2 : ℝ) • (ginv * H).trace) * s)) •
          (1 : Matrix (Fin 3) (Fin 3) K) + (((1 / 2 : ℝ) • z) * s) • (A * ginv)) *ᵥ
          (A2 *ᵥ x + z2 • x)) := by
  set D := A *ᵥ x + z • x
  set D2 := A2 *ᵥ x + z2 • x
  have hG : gmR s x A2 z2 *ᵥ x = x + s • D2 := by
    have h3 : vecMulVec x x *ᵥ x = s • x := by
      rw [vecMulVec_mulVec, op_smul_eq_smul, hxx]
    simp only [gmR, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h3, D2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hGi : ginv *ᵥ x = x - s • (ginv *ᵥ D2) := by
    have h := congrArg (fun v => ginv *ᵥ v) hG
    simp only [Matrix.mulVec_mulVec, hgi, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul] at h
    rw [eq_sub_iff_add_eq]; exact h.symm
  have hA : A *ᵥ x = D - z • x := by simp only [D]; abel
  have hK := KopR_mulVec s x (gmR s x A2 z2) ginv H hxx D2 hG
  have hAgiA : (A * ginv * A) *ᵥ x =
      (A * ginv) *ᵥ D - z • D + (z * z) • x + (z * s) • ((A * ginv) *ᵥ D2) := by
    rw [← Matrix.mulVec_mulVec, hA, Matrix.mulVec_sub, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hGi, Matrix.mulVec_sub, Matrix.mulVec_smul, hA, Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [rhsAR, rhsZR, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hK,
    hAgiA, hG, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, map_neg]
  ring

omit [Algebra ℝ K] in
/-- **Factored quadratic term** over any commutative ring (cf. `factoredW_quad_eq`). -/
theorem factoredW_quad_eqR (s z : K) (x : Fin 3 → K) (A ginv : Matrix (Fin 3) (Fin 3) K)
    (hxx : x ⬝ᵥ x = s) (hA : A *ᵥ x = -z • x) (hAs : Aᵀ = A) (hgi : ginv *ᵥ x = x)
    (hgis : ginvᵀ = ginv) :
    (s • A + z • vecMulVec x x) * ginv * (s • A + z • vecMulVec x x) =
      (s * s) • (A * ginv * A) - (s * (z * z)) • vecMulVec x x := by
  have hxg : x ᵥ* ginv = x := by rw [← hgis, vecMul_transpose, hgi]
  have hxA : x ᵥ* A = -z • x := by rw [← hAs, vecMul_transpose, hA]
  have F1 : A * (ginv * vecMulVec x x) = (-z) • vecMulVec x x := by
    rw [mul_vecMulVec, hgi, mul_vecMulVec, hA, neg_smul, neg_smul]
    ext i j; simp [vecMulVec_apply, mul_assoc]
  have F2 : vecMulVec x x * (ginv * A) = (-z) • vecMulVec x x := by
    rw [vecMulVec_mul, ← Matrix.vecMul_vecMul, hxg, hxA]
    ext i j; simp [vecMulVec_apply]; ring
  have F3 : vecMulVec x x * (ginv * vecMulVec x x) = s • vecMulVec x x := by
    rw [mul_vecMulVec, hgi, vecMulVec_mul_vecMulVec, hxx]
    ext i j; simp [vecMulVec_apply]; ring
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, F1, F2, F3]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  ring

/-- **The radial metric identity**: once `A x = -z x`, `g x = x`, `g⁻¹ x = x` and the symmetries
hold, `s · rhs_A + rhs_z · x xᵀ = -2 (Π (s g - x xᵀ) + 2 s 𝒦(H)) + ½ W g⁻¹ W`
for `W = s A + z x xᵀ`. -/
theorem radial_metric_identity (s P z : K) (x : Fin 3 → K) (A g ginv H : Matrix (Fin 3) (Fin 3) K)
    (hxx : x ⬝ᵥ x = s) (hA : A *ᵥ x = -z • x) (hAs : Aᵀ = A) (hgi : ginv *ᵥ x = x)
    (hgis : ginvᵀ = ginv) :
    s • rhsAR s x P A g ginv H + rhsZR s P z • vecMulVec x x =
      -(2 : ℝ) • (P • (s • g - vecMulVec x x) + (2 : ℝ) • (s • KopR s x g ginv H)) +
        (1 / 2 : ℝ) • ((s • A + z • vecMulVec x x) * ginv * (s • A + z • vecMulVec x x)) := by
  rw [factoredW_quad_eqR s z x A ginv hxx hA hAs hgi hgis]
  ext i j
  simp only [rhsAR, rhsZR, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, map_neg, map_ofNat]
  ring

end RadialAlgebra

/-! ### The coefficient induction killing the defect -/

section DefectInduction


theorem coeff_mulVec_eq_zero (M : Matrix (Fin 3) (Fin 3) (PowerSeries ℝ))
    (v : Fin 3 → PowerSeries ℝ) {m : ℕ} (hv : ∀ b ≤ m, ∀ j, PowerSeries.coeff b (v j) = 0) (i : Fin 3) :
    PowerSeries.coeff m ((M *ᵥ v) i) = 0 := by
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [hv q.2 (by omega) j, mul_zero]

/-- **Defect induction.** If `d = (E + 1)⁻¹ (σ t² W)`, `d₂ = (E + 2)⁻¹ d` coefficientwise and
`W = M₁ d + M₂ d₂`, then `d = 0`. -/
theorem defect_eq_zero (d d2 : Fin 3 → PowerSeries ℝ) (M1 M2 : Matrix (Fin 3) (Fin 3) (PowerSeries ℝ))
    (σ : ℝ)
    (h1 : ∀ n i, PowerSeries.coeff n (d i) =
      PowerSeries.coeff n (PowerSeries.C σ * PowerSeries.X ^ 2 * (M1 *ᵥ d + M2 *ᵥ d2) i) / (n + 1))
    (h2 : ∀ n i, PowerSeries.coeff n (d2 i) = PowerSeries.coeff n (d i) / (n + 2)) : d = 0 := by
  have key : ∀ n, ∀ i, PowerSeries.coeff n (d i) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i
      rw [h1 n i, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs with hn
      · have hd : ∀ b ≤ n - 2, ∀ j, PowerSeries.coeff b (d j) = 0 := fun b hb j => ih b (by omega) j
        have hd2 : ∀ b ≤ n - 2, ∀ j, PowerSeries.coeff b (d2 j) = 0 := fun b hb j => by
          rw [h2, hd b hb j, zero_div]
        rw [Pi.add_apply, map_add, coeff_mulVec_eq_zero M1 d hd i,
          coeff_mulVec_eq_zero M2 d2 hd2 i]
        simp
      · simp
  funext i
  ext n
  rw [key n i]
  simp

end DefectInduction

/-! ### The radial constraint holds after evaluation -/

section ConstraintEval

theorem evalX_xcoord_one (y : Fin 3 → ℝ) (j : Fin 3) : evalX (xcoord 1 j) y = y j := by
  rw [xcoord, evalX_single, one_mul, mono_ue]

theorem radJet_xv (y : Fin 3 → ℝ) :
    (radJet 1 y) ∘ xv = (PowerSeries.X : PowerSeries ℝ) • fun j => (PowerSeries.C (y j) : PowerSeries ℝ) := by
  funext j
  simp only [Function.comp_apply, xv, radJet_xcoord, Pi.smul_apply, smul_eq_mul]
  ring

theorem radJet_xv_dot (y : Fin 3 → ℝ) :
    ((radJet 1 y) ∘ xv) ⬝ᵥ ((radJet 1 y) ∘ xv) = radJet 1 y sE := by
  rw [radJet_xv, radJet_sElem, radS_eq_sum]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, map_add, map_pow]
  ring

theorem coeff_radJet_E1 (y : Fin 3 → ℝ) (f : XSpace 1) (n : ℕ) :
    PowerSeries.coeff n (radJet 1 y (E1 f)) = PowerSeries.coeff n (radJet 1 y f) / (n + 1) :=
  coeff_radJet_eulerPlusInv y 1 one_pos f n

theorem coeff_radJet_E2 (y : Fin 3 → ℝ) (f : XSpace 1) (n : ℕ) :
    PowerSeries.coeff n (radJet 1 y (E2 f)) = PowerSeries.coeff n (radJet 1 y f) / (n + 2) :=
  coeff_radJet_eulerPlusInv y 2 two_pos f n

theorem coeff_mulVec_const (M : Matrix (Fin 3) (Fin 3) (PowerSeries ℝ)) (z : PowerSeries ℝ)
    (y : Fin 3 → ℝ) (c : Fin 3 → PowerSeries ℝ) (hc : c = fun j => PowerSeries.C (y j)) (n : ℕ)
    (i : Fin 3) :
    PowerSeries.coeff n ((M *ᵥ c + z • c) i) =
      ∑ j, PowerSeries.coeff n (M i j) * y j + PowerSeries.coeff n z * y i := by
  subst hc
  simp [Matrix.mulVec, dotProduct, map_sum, PowerSeries.coeff_mul_C]

/-- **The defect of the radial constraint vanishes identically in the radial jet.** For any
fixed point of `Φ_U` with `g⁻¹ g = 1`, at every `y` the radial jets of `A x + z x` and of
`g x - x` vanish. -/
theorem radJet_constraint {U : Pot2} {a : Inn} (hfix : Phi U a = a) (hgi : gi a * gm a = 1)
    (y : Fin 3 → ℝ) :
    (∀ i, radJet 1 y (∑ j, a.1 i j * xv j + a.2 * xv i) = 0) ∧
      (∀ i, radJet 1 y (∑ j, gm a i j * xv j - xv i) = 0) := by
  set φ := radJet 1 y
  set c : Fin 3 → PowerSeries ℝ := fun j => PowerSeries.C (y j)
  set xh := φ ∘ xv
  have hxh : xh = PowerSeries.X • c := radJet_xv y
  have hxx : xh ⬝ᵥ xh = φ sE := radJet_xv_dot y
  have hA1 : (rhsA U a).map E1 = a.1 := congrArg Prod.fst hfix
  have hz1 : E1 (rhsZ U a) = a.2 := congrArg Prod.snd hfix
  set Ah := a.1.map φ
  set zh := φ a.2
  set A2h := (a.1.map E2).map φ
  set z2h := φ (E2 a.2)
  set Gi := (gi a).map φ
  have hgm : (gm a).map φ = gmR (φ sE) xh A2h z2h := by rw [gm_eq_gmR, map_gmR]
  have hgi' : Gi * gmR (φ sE) xh A2h z2h = 1 := by
    have h1 : (gi a * gm a).map φ = Gi * (gm a).map φ := by
      ext i j; simp [Gi, Matrix.mul_apply, map_sum]
    rw [← hgm, ← h1, hgi]
    exact Matrix.map_one _ (map_zero φ) (map_one φ)
  have hid := radial_defect_identity (φ sE) (φ (PiU U)) zh z2h xh Ah A2h Gi ((Hm U).map φ) hxx hgi'
  rw [← hgm] at hid
  have hR : (rhsA U a).map φ = rhsAR (φ sE) xh (φ (PiU U)) Ah ((gm a).map φ) Gi ((Hm U).map φ) := by
    rw [rhsA_eq_rhsAR, map_rhsAR]
  have hr : φ (rhsZ U a) = rhsZR (φ sE) (φ (PiU U)) zh := by rw [rhsZ_eq_rhsZR, map_rhsZR]
  rw [← hR, ← hr] at hid
  set M1 := (1 / 2 : ℝ) • (Ah * Gi) - ((1 / 2 : ℝ) • zh) • (1 : Matrix (Fin 3) (Fin 3) (PowerSeries ℝ))
  set M2 := ((-(2 : ℝ) • φ (PiU U)) - (4 : ℝ) • (xh ⬝ᵥ ((Hm U).map φ *ᵥ xh) -
    ((1 / 2 : ℝ) • (Gi * (Hm U).map φ).trace) * φ sE)) •
      (1 : Matrix (Fin 3) (Fin 3) (PowerSeries ℝ)) + (((1 / 2 : ℝ) • zh) * φ sE) • (Ah * Gi)
  set d := Ah *ᵥ c + zh • c
  set d2 := A2h *ᵥ c + z2h • c
  set e := (rhsA U a).map φ *ᵥ c + φ (rhsZ U a) • c
  have hD : Ah *ᵥ xh + zh • xh = (PowerSeries.X : PowerSeries ℝ) • d := by
    rw [hxh, Matrix.mulVec_smul, smul_comm, ← smul_add]
  have hD2 : A2h *ᵥ xh + z2h • xh = (PowerSeries.X : PowerSeries ℝ) • d2 := by
    rw [hxh, Matrix.mulVec_smul, smul_comm, ← smul_add]
  have hE : (rhsA U a).map φ *ᵥ xh + φ (rhsZ U a) • xh = (PowerSeries.X : PowerSeries ℝ) • e := by
    rw [hxh, Matrix.mulVec_smul, smul_comm, ← smul_add]
  rw [hE, hD, hD2, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, smul_comm] at hid
  have he : ∀ i, e i = PowerSeries.C (radS y) * PowerSeries.X ^ 2 * (M1 *ᵥ d + M2 *ᵥ d2) i := by
    intro i
    have hi := congrFun hid i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [radJet_sElem] at hi
    have := mul_left_cancel₀ PowerSeries.X_ne_zero hi
    rw [this]
  have h1 : ∀ n i, PowerSeries.coeff n (d i) =
      PowerSeries.coeff n (PowerSeries.C (radS y) * PowerSeries.X ^ 2 * (M1 *ᵥ d + M2 *ᵥ d2) i) /
        (n + 1) := by
    intro n i
    rw [← he i]
    rw [show d = Ah *ᵥ c + zh • c from rfl, show e = (rhsA U a).map φ *ᵥ c + φ (rhsZ U a) • c from rfl,
      coeff_mulVec_const _ _ y c rfl, coeff_mulVec_const _ _ y c rfl]
    have hA : ∀ j, PowerSeries.coeff n (Ah i j) =
        PowerSeries.coeff n (((rhsA U a).map φ) i j) / (n + 1) := fun j => by
      simp only [Ah, Matrix.map_apply]
      rw [← hA1, Matrix.map_apply, coeff_radJet_E1]
    have hz : PowerSeries.coeff n zh = PowerSeries.coeff n (φ (rhsZ U a)) / (n + 1) := by
      simp only [zh]; rw [← hz1, coeff_radJet_E1]
    simp only [hA, hz, Finset.sum_div, add_div]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  have h2 : ∀ n i, PowerSeries.coeff n (d2 i) = PowerSeries.coeff n (d i) / (n + 2) := by
    intro n i
    rw [show d = Ah *ᵥ c + zh • c from rfl, show d2 = A2h *ᵥ c + z2h • c from rfl,
      coeff_mulVec_const _ _ y c rfl, coeff_mulVec_const _ _ y c rfl]
    simp only [A2h, Ah, z2h, zh, φ, Matrix.map_apply, coeff_radJet_E2, Finset.sum_div, add_div]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  have hd0 : d = 0 := defect_eq_zero d d2 M1 M2 (radS y) h1 h2
  have hd20 : d2 = 0 := by
    funext i; ext n; rw [h2, hd0]; simp
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h := congrFun hD i
    rw [hd0, smul_zero] at h
    rw [map_add, map_sum]
    simpa [Matrix.mulVec, dotProduct, Ah, zh, xh] using h
  · have h := congrFun (gmR_mulVec (φ sE) z2h xh A2h hxx) i
    rw [hD2, hd20, smul_zero, smul_zero, add_zero, ← hgm] at h
    rw [map_sub, map_sum]
    simp only [map_mul]
    have h' : ∑ j, (gm a).map φ i j * xh j = xh i := by simpa [Matrix.mulVec, dotProduct] using h
    simpa [xh] using sub_eq_zero.mpr h'

theorem gi_mul_gm_aFix {U : Pot2} (hU : ‖U‖ ≤ delta0) : gi (aFix U) * gm (aFix U) = 1 :=
  ninv_mul_one_add ((innerParams_of_le delta0_pos le_rfl).norm_gG_lt hU
    (aFix_spec delta0_pos le_rfl hU).1.1)

/-- **Lemma 10, radial constraint after evaluation**: `A(y) y = -z(y) y` on the closed
quarter-cube. -/
theorem aFix_constraint_eval {U : Pot2} (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : InBox y) :
    (Matrix.of fun i j => evalX ((aFix U).1 i j) y) *ᵥ y = -(evalX (aFix U).2 y) • y := by
  have h := (radJet_constraint (aFix_spec delta0_pos le_rfl hU).2 (gi_mul_gm_aFix hU) y).1
  ext i
  have e := evalX_eq_zero_of_radJet hy (h i)
  rw [← evalRingHom_apply hy, map_add, map_sum] at e
  simp only [map_mul, evalRingHom_apply, xv, evalX_xcoord_one] at e
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **Lemma 10, `g x = x` after evaluation.** -/
theorem gFix_radial_eval {U : Pot2} (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : InBox y) :
    (Matrix.of fun i j => evalX (gm (aFix U) i j) y) *ᵥ y = y := by
  have h := (radJet_constraint (aFix_spec delta0_pos le_rfl hU).2 (gi_mul_gm_aFix hU) y).2
  ext i
  have e := evalX_eq_zero_of_radJet hy (h i)
  rw [← evalRingHom_apply hy, map_sub, map_sum] at e
  simp only [map_mul, evalRingHom_apply, xv, evalX_xcoord_one] at e
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  linarith

end ConstraintEval

/-! ### The radial metric equation after evaluation -/

section MetricEval

/-- The factored `W = s A + z x xᵀ`. -/
noncomputable def Wf (a : Inn) : Mat := sE • a.1 + a.2 • XX

/-- The regular right-hand side `-2 (Π (s g - x xᵀ) + 2 s 𝒦(H)) + ½ W g⁻¹ W` of the radial metric
equation (`𝒦(T) = Π (s g - x xᵀ) + 2 s 𝒦(H)`, eq. (4.3)). -/
noncomputable def Qf (U : Pot2) (a : Inn) : Mat :=
  -(2 : ℝ) • (PiU U • (sE • gm a - XX) + (2 : ℝ) • (sE • Kop (gm a) (gi a) (Hm U))) +
    (1 / 2 : ℝ) • (Wf a * gi a * Wf a)

theorem coeff_C_X2_mul (c : ℝ) (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ 2 * f) =
      if 2 ≤ n then c * PowerSeries.coeff (n - 2) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

/-- **Radial metric equation in the radial jet.** For the inner solution, at every `y` and in
every degree `n`, `(n - 1) Wₙ = Qₙ`. -/
theorem radJet_metric {U : Pot2} (hU : ‖U‖ ≤ delta0) (y : Fin 3 → ℝ) (i j : Fin 3) (n : ℕ) :
    ((n : ℝ) - 1) * PowerSeries.coeff n (radJet 1 y (Wf (aFix U) i j)) =
      PowerSeries.coeff n (radJet 1 y (Qf U (aFix U) i j)) := by
  set a := aFix U
  have hspec := aFix_spec delta0_pos le_rfl hU
  have hfix : Phi U a = a := hspec.2
  have hgi : gi a * gm a = 1 := gi_mul_gm_aFix hU
  have hn : ‖gG a‖ < 1 := (innerParams_of_le delta0_pos le_rfl).norm_gG_lt hU hspec.1.1
  have hcon := radJet_constraint hfix hgi y
  set φ := radJet 1 y
  set xh := φ ∘ xv
  have hxx : xh ⬝ᵥ xh = φ sE := radJet_xv_dot y
  set Ah := a.1.map φ
  set zh := φ a.2
  set Gi := (gi a).map φ
  set Gh := (gm a).map φ
  -- the constraint in the jet
  have hA : Ah *ᵥ xh = -zh • xh := by
    funext k
    have h := hcon.1 k
    rw [map_add, map_sum] at h
    simp only [map_mul] at h
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, neg_mul]
    simp only [Ah, zh, xh, Matrix.map_apply, Function.comp_apply]
    linear_combination h
  have hG : Gh *ᵥ xh = xh := by
    funext k
    have h := hcon.2 k
    rw [map_sub, map_sum] at h
    simp only [map_mul] at h
    simp only [Matrix.mulVec, dotProduct, Gh, xh, Matrix.map_apply, Function.comp_apply]
    linear_combination h
  have hGiG : Gi * Gh = 1 := by
    have h1 : (gi a * gm a).map φ = Gi * Gh := by
      ext k l; simp [Gi, Gh, Matrix.mul_apply, map_sum]
    rw [← h1, hgi]
    exact Matrix.map_one _ (map_zero φ) (map_one φ)
  have hGi : Gi *ᵥ xh = xh := by
    calc Gi *ᵥ xh = Gi *ᵥ (Gh *ᵥ xh) := by rw [hG]
      _ = xh := by rw [Matrix.mulVec_mulVec, hGiG, Matrix.one_mulVec]
  have hAs : Ahᵀ = Ah := by rw [← Matrix.transpose_map, hspec.1.2]
  have hGis : Giᵀ = Gi := by rw [← Matrix.transpose_map, gi_symm hspec.1.2 hn]
  -- the identity of matrices over `ℝ⟦t⟧`
  have hW : (Wf a).map φ = φ sE • Ah + zh • vecMulVec xh xh := by
    ext k l; simp [Wf, XX, Ah, zh, xh, vecMulVec_apply]
  have hQ : (Qf U a).map φ = -(2 : ℝ) • (φ (PiU U) • (φ sE • Gh - vecMulVec xh xh) +
      (2 : ℝ) • (φ sE • KopR (φ sE) xh Gh Gi ((Hm U).map φ))) +
      (1 / 2 : ℝ) • ((φ sE • Ah + zh • vecMulVec xh xh) * Gi * (φ sE • Ah + zh • vecMulVec xh xh)) := by
    rw [← hW, ← map_KopR, ← Kop_eq_KopR]
    ext k l
    simp [Qf, Wf, XX, Gh, Gi, xh, Matrix.mul_apply, map_sum, vecMulVec_apply]
  have hR : (rhsA U a).map φ = rhsAR (φ sE) xh (φ (PiU U)) Ah Gh Gi ((Hm U).map φ) := by
    rw [rhsA_eq_rhsAR, map_rhsAR]
  have hr : φ (rhsZ U a) = rhsZR (φ sE) (φ (PiU U)) zh := by rw [rhsZ_eq_rhsZR, map_rhsZR]
  have hid := radial_metric_identity (φ sE) (φ (PiU U)) zh xh Ah Gh Gi ((Hm U).map φ) hxx hA hAs
    hGi hGis
  rw [← hR, ← hr, ← hQ] at hid
  have hQij := congrFun (congrFun hid i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    vecMulVec_apply] at hQij
  -- coefficients of the left-hand side
  have hA1 : (rhsA U a).map E1 = a.1 := congrArg Prod.fst hfix
  have hz1 : E1 (rhsZ U a) = a.2 := congrArg Prod.snd hfix
  have hs : φ sE = PowerSeries.C (radS y) * PowerSeries.X ^ 2 := radJet_sElem y
  have hxij : xh i * xh j = PowerSeries.C (y i * y j) * PowerSeries.X ^ 2 := by
    simp only [xh, φ, Function.comp_apply, xv, radJet_xcoord, map_mul]; ring
  have hWij : φ (Wf a i j) = φ sE * φ (a.1 i j) + zh * (xh i * xh j) := by
    have := congrFun (congrFun hW i) j
    simpa [Ah, vecMulVec_apply, mul_assoc] using this
  show ((n : ℝ) - 1) * PowerSeries.coeff n (φ (Wf a i j)) = PowerSeries.coeff n (φ (Qf U a i j))
  rw [← hQij, hWij, map_add, map_add, hs, hxij]
  rw [show zh * (PowerSeries.C (y i * y j) * PowerSeries.X ^ 2) =
      PowerSeries.C (y i * y j) * PowerSeries.X ^ 2 * zh by ring,
    show φ (rhsZ U a) * (PowerSeries.C (y i * y j) * PowerSeries.X ^ 2) =
      PowerSeries.C (y i * y j) * PowerSeries.X ^ 2 * φ (rhsZ U a) by ring]
  rw [coeff_C_X2_mul, coeff_C_X2_mul, coeff_C_X2_mul, coeff_C_X2_mul]
  split_ifs with h2
  · have e1 : PowerSeries.coeff (n - 2) (φ (a.1 i j)) =
        PowerSeries.coeff (n - 2) (φ ((rhsA U a) i j)) / ((n - 2 : ℕ) + 1) := by
      rw [← hA1, Matrix.map_apply, coeff_radJet_E1]
    have e2 : PowerSeries.coeff (n - 2) zh =
        PowerSeries.coeff (n - 2) (φ (rhsZ U a)) / ((n - 2 : ℕ) + 1) := by
      simp only [zh]; rw [← hz1, coeff_radJet_E1]
    rw [e1, e2]
    have hn1 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
      rw [Nat.cast_sub h2]; push_cast; ring
    rw [hn1]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    field_simp
  · simp

/-- **Lemma 10, the radial metric equation after evaluation.** On the open quarter-cube,
`W = s A + z x xᵀ` built from the inner solution satisfies, with genuine coordinate derivatives,
`(E - 1) W = -2 (Π (s g - x xᵀ) + 2 s 𝒦(H)) + ½ W g⁻¹ W`. -/
theorem radial_metric_eq_eval {U : Pot2} (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ}
    (hy : ∀ k, |y k| < 1 / 4) (i j : Fin 3) :
    ∑ b : Fin 3, y b * pdiff (evalX (Wf (aFix U) i j)) y b - evalX (Wf (aFix U) i j) y =
      evalX (Qf U (aFix U) i j) y := by
  have hb := inBox_of_open hy
  have hE : ∑ b : Fin 3, y b * pdiff (evalX (Wf (aFix U) i j)) y b =
      evalX (eulerX 0 (Wf (aFix U) i j)) y := by
    rw [evalX_eulerX _ hb]
    exact Finset.sum_congr rfl fun b _ => by rw [pdiff_evalX (p := 0) _ hy]
  rw [hE]
  have h1 := hasSum_radJet (eulerX 0 (Wf (aFix U) i j)) hb
  have h2 := hasSum_radJet (Wf (aFix U) i j) hb
  have h3 := hasSum_radJet (Qf U (aFix U) i j) hb
  have h4 := h1.sub h2
  have e : (fun n => PowerSeries.coeff n (radJet 0 y (eulerX 0 (Wf (aFix U) i j))) -
      PowerSeries.coeff n (radJet 1 y (Wf (aFix U) i j))) =
      fun n => PowerSeries.coeff n (radJet 1 y (Qf U (aFix U) i j)) := by
    funext n
    rw [coeff_radJet_eulerX, ← radJet_metric hU y i j n]
    ring
  rw [e] at h4
  exact h4.unique h3

end MetricEval

/-! ### Non-vacuity witnesses -/

/-- The parameters of the inner contraction are realized. -/
theorem innerParams_witness : ∃ δ β c : ℝ, 0 < δ ∧ InnerParams δ β c :=
  ⟨delta0, beta0, delta0 ^ 2, delta0_pos, innerParams_of_le delta0_pos le_rfl⟩

/-- A nonzero map with an estimate of the calculus. -/
theorem est_witness :
    ∃ f : Pot2 → Inn → XSpace 1, Est delta0 beta0 f 0 1 1 (3 / 2) 0 ∧ f 0 0 ≠ 0 :=
  ⟨fun _ _ => sE, est_sE 1 1, fun h => by
    have := congrArg norm h
    rw [norm_sElem_one, norm_zero] at this
    norm_num at this⟩

/-- The outer map has the `Est1` estimate on the radius `δ₀`. -/
theorem est1_witness : ∃ f : Pot2 → Src0, Est1 delta0 f 3 2 C1F C2F :=
  ⟨calF, calF_est delta0_pos le_rfl⟩

/-- A nonzero potential in the ball and its inner fixed point. -/
theorem innerFix_witness :
    ∃ U : Pot2, U ≠ 0 ∧ ‖U‖ ≤ delta0 ∧ aFix U ∈ innerSet delta0 beta0 ∧ Phi U (aFix U) = aFix U := by
  have hU : ‖((delta0 • (1 : XSpace 2), (0 : XSpace 2)) : Pot2)‖ = delta0 := by
    rw [Prod.norm_def, norm_smul, norm_one, mul_one, norm_zero, Real.norm_eq_abs,
      abs_of_pos delta0_pos, max_eq_left delta0_pos.le]
  refine ⟨(delta0 • (1 : XSpace 2), 0), fun h => ?_, hU.le, aFix_spec delta0_pos le_rfl hU.le⟩
  rw [h, norm_zero] at hU
  exact delta0_pos.ne' hU.symm

/-- The radial constraint is evaluated at a nonzero point of the box for a nonzero potential. -/
theorem constraint_witness :
    ∃ (U : Pot2) (y : Fin 3 → ℝ), U ≠ 0 ∧ ‖U‖ ≤ delta0 ∧ y ≠ 0 ∧ InBox y ∧
      (Matrix.of fun i j => evalX ((aFix U).1 i j) y) *ᵥ y = -(evalX (aFix U).2 y) • y ∧
      (Matrix.of fun i j => evalX (gm (aFix U) i j) y) *ᵥ y = y := by
  obtain ⟨U, hU0, hU, -⟩ := innerFix_witness
  have hy : ∀ k, |(![1 / 8, 0, 0] : Fin 3 → ℝ) k| < 1 / 4 := by
    intro k; fin_cases k <;> norm_num
  refine ⟨U, ![1 / 8, 0, 0], hU0, hU, fun h => ?_, inBox_of_open hy,
    aFix_constraint_eval hU (inBox_of_open hy), gFix_radial_eval hU (inBox_of_open hy)⟩
  have := congrFun h 0
  norm_num at this

end StationaryEnds
