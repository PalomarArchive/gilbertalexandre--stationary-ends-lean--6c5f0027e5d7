module

public import StationaryEnds.UndilatedAndADM
public import StationaryEnds.Theorem1Classification
public import StationaryEnds.RadialGauge

/-!
# Full four-dimensional Theorem 1: the literal recursion `(1.5)`, the 4D end, centering, `O(3)`

This module assembles Theorem 1 of `Stationary-Ends.tex` (Sections 1, 2, 5, 6) in four
dimensions, with the Geroch–Hansen moments computed by the **literal** iterative-STF recursion
`(1.5)`, which projects to the metric-dependent STF part at every step.

**The metric STF projection.** For a symmetric `G` with positive Cholesky radicands (`CholPos`),
`cholL G` is the explicit lower-triangular factor with `L Lᵀ = G` (`cholL_mul_transpose`) and
explicit inverse `cholInv G`. `stfGT G T = L^{⊗m} STF_δ (L⁻¹)^{⊗m} T` is the `G`-STF projection:
its values are symmetric and `G⁻¹`-trace-free (`stfGT_mem_gSTF`, via `rot_isGTraceFree`), it is
idempotent (`stfGT_idem`), equals `STF_δ` at `G = I` (`stfGT_one`), and its defect is a `G`-trace
term: `(T - STF_G T)(v, …, v) = G(v, v) Q(v, …, v)` with `Q` linear in `T` (`symT_sub_stfGT`, from
the linear Fischer quotient `quotL`).

**Eq. `(1.5)`.** `ghTensorSTF g gi φ`: `P₀ = φ`, `P₁ = STF_g ∇φ`,
`P_{n+1} = STF_g (∇P_n - aₙ S ⊗ P_{n-1})`, with `STF_g` applied pointwise (`stfGF`).
`ghTensorSTF_at_zero_eq_ghMoment`: for every real-analytic radial-gauge metric of Lemma 9
(`RadialRicciData`) and analytic `φ`, `P^{STF}_n(0) = STF_δ P_n(0) = ghMoment`, the deferred
moments of `CoordinateHansen`; hence `P^{STF}_n(0) = STF ∂ⁿφ(0)`
(`ghTensorSTF_at_zero_eq_stf_taylor`), for every radial Einstein–Ernst solution as well
(`ghTensorSTF_of_isRadialEESolution`). The proof works with symbols `Q(x)(v, …, v)` (`symF`):
* `symF_covDeriv`: `(∇Q)(v, …) = ∂_v[Q(v, …)] - D_v[Q(v, …)](Γ(v, v))`;
* `metric_compat_sym`: `2 g(v, Γ(v, v)) = (∂_v g)(v, v)` (`∇g = 0` in symbol form);
* the `g`-trace ideal `Negl` (fields with symbol `g(v, v) R(v, …)`, `R` smooth) is closed under
  `∇` (`negl_covDeriv`: `R ↦ ∇R`), under `S ⊗ ·` (`negl_ricciMul`), and contains every defect
  `W - STF_g W` (`negl_stf`); at the origin, where `g(0) = I`, `STF_δ` annihilates it
  (`negl_stfProj_zero`). By induction (`main_pair`) `P_n - P^{STF}_n` lies in the ideal.
The standing hypotheses (`FrameData`) hold on a small ball for every metric of Lemma 9
(`exists_frameData`).

**The four-dimensional end** (`theorem1_4d_full_marked`, from `realize_4d_exact`): for every
factorial-class STF pair with `J₀ = 0` the undilated end has literal moments `(Mₙ, Jₙ)`
(`endMoment`), is Ricci flat, Lorentzian, strictly stationary, asymptotically flat, with the paper
twist sign and ADM mass `M₀`; for `J₀ ≠ 0` the twist flux tends to `8π J₀` and no `C¹` shift
exists; analytic radial-gauge solutions are determined by their literal moments, shifts by `dα` up
to an exact decaying `df`, flatness is equivalent to vanishing moments; Kerr and the zero-mass
orthogonal dipole are non-vacuity witnesses with ADM masses `m` and `0`.

**Origin centering** (`theorem1_origin_centering`): for every nonzero STF list, with least occupied
rank `ℓ`, the shift map is injective and exactly one origin change `v` makes the shifted moments
`P_{ℓ+1}(v) = P_{ℓ+1} - a_{ℓ+1} (STF(v ⊗ M_ℓ), STF(v ⊗ J_ℓ))` satisfy `(1.7)` in contracted form
(`IsCentered`).

**`O(3) × {±1}` covariance** (`theorem1_o3_covariance`): `Mₙ ↦ O^* Mₙ`,
`Jₙ ↦ ε_t (det O) O^* Jₙ` preserves the STF property, the factorial class, `J₀ = 0`, the least
occupied rank and the centering (`v ↦ Oᵀ v`); it is realized on compact data by `x ↦ O x`, which
preserves the hypotheses of Lemma 9 on `B(0, r/3)` and transforms the literal moments exactly
(`ghTensorSTF_rot`); on the constructed end, the pullback by `(t̃, ỹ) ↦ (ε_t t̃, O ỹ)` is Ricci
flat, Lorentzian and strictly stationary beyond a radius (`pullMetric4_vacuum`).

Not formalized here: the ADM mass of the literal `t = 0` slice `Ṽ⁻¹ γ̃ - Ṽ α̃ ⊗ α̃` (it needs
`‖Dα̃‖ = O(|ỹ|⁻³)` for the constructed shift, which the exported theorems do not provide), and the
transformation law `(eq:trans)` of the moments under conformal origin changes, which enters the
centering statement through its integrated form `shiftedNext`.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Set XSpace CoordinateHansen
open scoped ContDiff

namespace Full4D

/-! ### The Cholesky frame of a positive definite `3 × 3` matrix -/

section Cholesky

variable (G : Matrix (Fin 3) (Fin 3) ℝ)

/-- `L₀₀ = √G₀₀`. -/
noncomputable def c00 : ℝ := √(G 0 0)
/-- `L₁₀ = G₁₀ / L₀₀`. -/
noncomputable def c10 : ℝ := G 1 0 / c00 G
/-- `L₂₀ = G₂₀ / L₀₀`. -/
noncomputable def c20 : ℝ := G 2 0 / c00 G
/-- `L₁₁ = √(G₁₁ - L₁₀²)`. -/
noncomputable def c11 : ℝ := √(G 1 1 - c10 G ^ 2)
/-- `L₂₁ = (G₂₁ - L₂₀ L₁₀) / L₁₁`. -/
noncomputable def c21 : ℝ := (G 2 1 - c20 G * c10 G) / c11 G
/-- `L₂₂ = √(G₂₂ - L₂₀² - L₂₁²)`. -/
noncomputable def c22 : ℝ := √(G 2 2 - c20 G ^ 2 - c21 G ^ 2)

/-- **The Cholesky factor** `L` (lower triangular, `L Lᵀ = G`). -/
noncomputable def cholL : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c00 G, 0, 0; c10 G, c11 G, 0; c20 G, c21 G, c22 G]

/-- The explicit inverse of the Cholesky factor. -/
noncomputable def cholInv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / c00 G, 0, 0;
    -c10 G / (c00 G * c11 G), 1 / c11 G, 0;
    (c10 G * c21 G - c11 G * c20 G) / (c00 G * c11 G * c22 G), -c21 G / (c11 G * c22 G),
      1 / c22 G]

/-- The three radicands of the Cholesky factorization are positive. -/
def CholPos : Prop :=
  0 < G 0 0 ∧ 0 < G 1 1 - c10 G ^ 2 ∧ 0 < G 2 2 - c20 G ^ 2 - c21 G ^ 2

variable {G}

theorem CholPos.c00_pos (h : CholPos G) : 0 < c00 G := Real.sqrt_pos.2 h.1
theorem CholPos.c11_pos (h : CholPos G) : 0 < c11 G := Real.sqrt_pos.2 h.2.1
theorem CholPos.c22_pos (h : CholPos G) : 0 < c22 G := Real.sqrt_pos.2 h.2.2

theorem cholL_mul_cholInv (h : CholPos G) : cholL G * cholInv G = 1 := by
  have h0 := h.c00_pos.ne'
  have h1 := h.c11_pos.ne'
  have h2 := h.c22_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cholL, cholInv, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

theorem cholInv_mul_cholL (h : CholPos G) : cholInv G * cholL G = 1 :=
  mul_eq_one_comm.mp (cholL_mul_cholInv h)

/-- **Cholesky factorization**: `L Lᵀ = G` for symmetric `G` with positive radicands. -/
theorem cholL_mul_transpose (h : CholPos G) (hs : Gᵀ = G) : cholL G * (cholL G)ᵀ = G := by
  have h0 := h.c00_pos.ne'
  have h1 := h.c11_pos.ne'
  have e00 : c00 G * c00 G = G 0 0 := Real.mul_self_sqrt h.1.le
  have e11 : c11 G * c11 G = G 1 1 - c10 G ^ 2 := Real.mul_self_sqrt h.2.1.le
  have e22 : c22 G * c22 G = G 2 2 - c20 G ^ 2 - c21 G ^ 2 := Real.mul_self_sqrt h.2.2.le
  have s01 : G 0 1 = G 1 0 := symm_apply_of_transpose hs 0 1
  have s02 : G 0 2 = G 2 0 := symm_apply_of_transpose hs 0 2
  have s12 : G 1 2 = G 2 1 := symm_apply_of_transpose hs 1 2
  have d10 : c00 G * c10 G = G 1 0 := by rw [c10]; field_simp
  have d20 : c00 G * c20 G = G 2 0 := by rw [c20]; field_simp
  have d21 : c11 G * c21 G = G 2 1 - c20 G * c10 G := by rw [c21]; field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cholL, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination e00
  · linear_combination d10 - s01
  · linear_combination d20 - s02
  · linear_combination d10
  · linear_combination e11
  · linear_combination d21 - s12
  · linear_combination d20
  · linear_combination d21
  · linear_combination e22

theorem c00_one : c00 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by simp [c00]
theorem c10_one : c10 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [c10]
theorem c20_one : c20 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [c20]
theorem c11_one : c11 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by simp [c11, c10_one]
theorem c21_one : c21 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [c21, c10_one, c20_one]

theorem cholPos_one : CholPos (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨by simp, ?_, ?_⟩ <;> simp [c10, c20, c21, c00, c11]

theorem cholL_one : cholL (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cholL, c00, c10, c20, c11, c21, c22]

theorem cholInv_one : cholInv (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cholInv, c00, c10, c20, c11, c21, c22]

end Cholesky

/-! ### Tensor algebra: `rot`, symbols and the Fischer quotient -/

section TensorAlg

variable {m : ℕ}

theorem prod_one_apply (i j : Fin m → Fin 3) :
    ∏ k, (1 : Matrix (Fin 3) (Fin 3) ℝ) (i k) (j k) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem rot_one (T : Tensor m) : rot 1 T = T := by
  ext i
  simp only [rot_apply, prod_one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

theorem rot_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor m) :
    rot A (rot B T) = rot (A * B) T := by
  ext i
  simp only [rot_apply, Matrix.mul_apply]
  have e : ∀ l : Fin m → Fin 3, (∏ k, ∑ c, A (i k) c * B c (l k)) =
      ∑ j : Fin m → Fin 3, ∏ k, (A (i k) (j k) * B (j k) (l k)) := fun l => by
    rw [Fintype.prod_sum]
  simp only [e, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem rot_sub (A : Matrix (Fin 3) (Fin 3) ℝ) (X Y : Tensor m) :
    rot A (X - Y) = rot A X - rot A Y := by
  ext i
  simp [rot_apply, mul_sub, Finset.sum_sub_distrib]

theorem mem_stf_of_le_one (hm : m ≤ 1) (T : Tensor m) : T ∈ stf m := by
  interval_cases m
  · exact ⟨fun σ i => congrArg T (Subsingleton.elim _ _), fun _ p => Fin.elim0 p⟩
  · exact mem_stf_one T

/-- The symbol `T(v, …, v) = Σᵢ Tᵢ v_{i₁} ⋯ v_{iₘ}` of a tensor. -/
noncomputable def symT (T : Tensor m) (v : Fin 3 → ℝ) : ℝ := ∑ i, T i * ∏ q, v (i q)

theorem symT_eq_eval (T : Tensor m) (v : Fin 3 → ℝ) :
    symT T v = MvPolynomial.eval v (wordPoly T) := by
  simp [symT, wordPoly, map_sum, MvPolynomial.smul_eval]

theorem symT_sub (X Y : Tensor m) (v : Fin 3 → ℝ) : symT (X - Y) v = symT X v - symT Y v := by
  simp [symT, sub_mul, Finset.sum_sub_distrib]

theorem symT_symz (T : Tensor m) (v : Fin 3 → ℝ) : symT (symz T) v = symT T v := by
  rw [symT_eq_eval, symT_eq_eval, wordPoly_symz]

theorem symT_tprod {k : ℕ} (a : Tensor m) (b : Tensor k) (v : Fin 3 → ℝ) :
    symT (tprod a b) v = symT a v * symT b v := by
  rw [symT_eq_eval, symT_eq_eval, symT_eq_eval, wordPoly_tprod, map_mul]

theorem symT_delta2 (v : Fin 3 → ℝ) : symT delta2 v = ∑ i, v i ^ 2 := by
  rw [symT_eq_eval, wordPoly_delta2, eval_rsq, radS_eq_sum]

/-- **Symbols under `rot`**: `(A T)(v, …, v) = T(Aᵀ v, …, Aᵀ v)`. -/
theorem symT_rot (A : Matrix (Fin 3) (Fin 3) ℝ) (Y : Tensor m) (v : Fin 3 → ℝ) :
    symT (rot A Y) v = symT Y (Aᵀ *ᵥ v) := by
  simp only [symT, rot_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∏ q, (Aᵀ *ᵥ v) (j q) = ∑ i : Fin m → Fin 3, ∏ q, (A (i q) (j q) * v (i q)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Fintype.prod_sum]
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- `|Mᵀ v|² = vᵀ (M Mᵀ) v`. -/
theorem sum_sq_transpose_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ∑ i, (Mᵀ *ᵥ v) i ^ 2 = ∑ a, ∑ b, (M * Mᵀ) a b * v a * v b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, sq,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring

/-- The symmetrizer as a linear map. -/
noncomputable def symzL (n : ℕ) : Tensor n →ₗ[ℝ] Tensor n where
  toFun := symz
  map_add' S T := by
    ext i
    simp [symz_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c T := by
    ext i
    simp only [symz_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring

theorem stf_defect_mem_range (k : ℕ) (T : Tensor (k + 2)) :
    symz T - stfProj (k + 2) T ∈ LinearMap.range (deltaLift k) := by
  obtain ⟨S, hS⟩ := exists_eq_deltaLift_of_stfProj_eq_zero (W := symz T - stfProj (k + 2) T)
    (fun σ i => by
      have h1 := isSymm_symz T σ i
      have h2 := (stfProj_mem T).1 σ i
      simp only [PiLp.sub_apply, h1, h2])
    (by rw [map_sub, stfProj_symz, stfProj_idem, sub_self])
  exact ⟨S, hS.symm⟩

/-- The defect `T ↦ sym T - STF T` as a linear map. -/
noncomputable def defectL (k : ℕ) : Tensor (k + 2) →ₗ[ℝ] Tensor (k + 2) :=
  symzL (k + 2) - (stfProj (k + 2)).toLinearMap

theorem exists_quotL (k : ℕ) : ∃ Ψ : Tensor (k + 2) →ₗ[ℝ] Tensor k,
    ∀ T, deltaLift k (Ψ T) = symz T - stfProj (k + 2) T := by
  obtain ⟨D', hD'⟩ := (deltaLift k).rangeRestrict.exists_rightInverse_of_surjective
    (deltaLift k).range_rangeRestrict
  refine ⟨D' ∘ₗ (defectL k).codRestrict (LinearMap.range (deltaLift k))
    (fun T => stf_defect_mem_range k T), fun T => ?_⟩
  have h := congrArg (fun f => ((f ((defectL k).codRestrict (LinearMap.range (deltaLift k))
    (fun T => stf_defect_mem_range k T) T) : LinearMap.range (deltaLift k)) : Tensor (k + 2))) hD'
  simpa [defectL, symzL] using h

/-- **The linear Fischer quotient**: `sym T - STF T = sym(Ψ T ⊗ δ)`. -/
noncomputable def quotL (k : ℕ) : Tensor (k + 2) →ₗ[ℝ] Tensor k :=
  Classical.choose (exists_quotL k)

theorem deltaLift_quotL (k : ℕ) (T : Tensor (k + 2)) :
    deltaLift k (quotL k T) = symz T - stfProj (k + 2) T :=
  Classical.choose_spec (exists_quotL k) T

/-- **Flat kernel identity**: `(T - STF T)(w, …, w) = |w|² (Ψ T)(w, …, w)`. -/
theorem symT_sub_stfProj (k : ℕ) (T : Tensor (k + 2)) (w : Fin 3 → ℝ) :
    symT (T - stfProj (k + 2) T) w = (∑ i, w i ^ 2) * symT (quotL k T) w := by
  have e : symT (T - stfProj (k + 2) T) w = symT (symz T - stfProj (k + 2) T) w := by
    rw [symT_sub, symT_sub, symT_symz]
  rw [e, ← deltaLift_quotL]
  show symT (symz (tprod (quotL k T) delta2)) w = _
  rw [symT_symz, symT_tprod, symT_delta2, mul_comm]

end TensorAlg

/-! ### The metric-dependent STF projection -/

section MetricSTF

variable {m : ℕ} {G : Matrix (Fin 3) (Fin 3) ℝ}

/-- **The `G`-STF projection** `STF_G T = L^{⊗m} STF_δ (L^{-1})^{⊗m} T`, computed in the
`G`-orthonormal Cholesky frame `L Lᵀ = G`. -/
noncomputable def stfGT (G : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor m) : Tensor m :=
  rot (cholL G) (stfProj m (rot (cholInv G) T))

/-- The quadratic form `G(v, v)`. -/
noncomputable def gqM (G : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ a, ∑ b, G a b * v a * v b

theorem stfGT_one (T : Tensor m) : stfGT 1 T = stfProj m T := by
  simp [stfGT, cholL_one, cholInv_one, rot_one]

theorem stfGT_isSymm (T : Tensor m) : IsSymm (stfGT G T) :=
  rot_isSymm _ (stfProj_mem _).1

theorem stfGT_idem (h : CholPos G) (T : Tensor m) : stfGT G (stfGT G T) = stfGT G T := by
  simp only [stfGT, rot_mul, cholInv_mul_cholL h, rot_one, stfProj_idem]

theorem stfGT_of_le_one (h : CholPos G) (hm : m ≤ 1) (T : Tensor m) : stfGT G T = T := by
  rw [stfGT, stfProj_of_mem (mem_stf_of_le_one hm _), rot_mul, cholL_mul_cholInv h, rot_one]

/-- The quotient of `T - STF_G T` by the quadratic form `G(v, v)`. -/
noncomputable def quotG (k : ℕ) (G : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor (k + 2)) : Tensor k :=
  rot (cholL G) (quotL k (rot (cholInv G) T))

/-- **Kernel of `STF_G`**: `(T - STF_G T)(v, …, v) = G(v, v) Q(v, …, v)`, i.e. `T - STF_G T` is a
`G`-trace term (its symmetric part is `sym(G ⊗ Q)`). -/
theorem symT_sub_stfGT (h : CholPos G) (hs : Gᵀ = G) (k : ℕ) (T : Tensor (k + 2))
    (v : Fin 3 → ℝ) :
    symT (T - stfGT G T) v = gqM G v * symT (quotG k G T) v := by
  have eT : T = rot (cholL G) (rot (cholInv G) T) := by
    rw [rot_mul, cholL_mul_cholInv h, rot_one]
  have e : T - stfGT G T = rot (cholL G) (rot (cholInv G) T - stfProj (k + 2)
      (rot (cholInv G) T)) := by
    rw [rot_sub, ← eT]; rfl
  rw [e, symT_rot, symT_sub_stfProj, quotG, symT_rot, sum_sq_transpose_mulVec,
    cholL_mul_transpose h hs]
  rfl

end MetricSTF

/-! ### `STF_G` takes values in the `G`-symmetric trace-free tensors -/

section GTraceFree

variable {n : ℕ}

/-- Vanishing of the `G⁻¹`-trace over every pair of distinct slots. -/
def IsGTraceFree (Gi : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) : Prop :=
  ∀ (i : Fin n → Fin 3) (p q : Fin n), p ≠ q →
    ∑ c : Fin 3, ∑ d : Fin 3, Gi c d * T (Function.update (Function.update i p c) q d) = 0

/-- **`R^{⊗n}` maps `δ`-trace-free tensors to `G⁻¹`-trace-free tensors when `Rᵀ G⁻¹ R = I`.** -/
theorem rot_isGTraceFree (R Gi : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * Gi * R = 1)
    {T : Tensor n} (hT : IsTraceFree T) : IsGTraceFree Gi (rot R T) := by
  have hδ : ∀ a b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, Gi c d * (R c b * R d a) =
      if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hR b) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    rw [show (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 from by
      by_cases h : a = b <;> simp [h, eq_comm], ← this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  intro i p q hpq
  simp only [rot_apply, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  set S : Finset (Fin n) := (univ.erase q).erase p
  have h_factor_sum : ∀ j : Fin n → Fin 3,
      (∑ c : Fin 3, ∑ d : Fin 3, Gi c d *
        ((∏ k : Fin n, R (Function.update (Function.update i p c) q d k) (j k)) * T j)) =
        ((∏ k ∈ S, R (i k) (j k)) * (if j q = j p then 1 else 0)) * T j := by
    intro j
    have hsplit : ∀ c d : Fin 3,
        (∏ k : Fin n, R (Function.update (Function.update i p c) q d k) (j k)) =
          (∏ k ∈ S, R (i k) (j k)) * (R c (j p) * R d (j q)) := by
      intro c d
      set g : Fin n → ℝ := fun k => R (Function.update (Function.update i p c) q d k) (j k)
      rw [← Finset.mul_prod_erase univ g (mem_univ q),
        ← Finset.mul_prod_erase (univ.erase q) g (mem_erase.mpr ⟨hpq, mem_univ p⟩)]
      have hq : g q = R d (j q) := by simp [g]
      have hp : g p = R c (j p) := by simp [g, hpq]
      have hS : ∏ k ∈ S, g k = ∏ k ∈ S, R (i k) (j k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkp : k ≠ p := (mem_erase.mp hk).1
        have hkq : k ≠ q := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [g, hkp, hkq]
      rw [hq, hp, hS]
      ring
    have e : ∀ c d : Fin 3, Gi c d *
        ((∏ k : Fin n, R (Function.update (Function.update i p c) q d k) (j k)) * T j) =
        ((∏ k ∈ S, R (i k) (j k)) * T j) * (Gi c d * (R c (j p) * R d (j q))) :=
      fun c d => by rw [hsplit]; ring
    simp only [e, ← Finset.mul_sum, hδ]
    ring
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

/-- `Lᵀ G⁻¹ L = I` for the Cholesky factor. -/
theorem cholL_transpose_inv_mul {G Gi : Matrix (Fin 3) (Fin 3) ℝ} (h : CholPos G) (hs : Gᵀ = G)
    (hGi : G * Gi = 1) : (cholL G)ᵀ * Gi * cholL G = 1 := by
  have e : (cholL G)ᵀ * Gi = cholInv G := by
    calc (cholL G)ᵀ * Gi = cholInv G * (cholL G * (cholL G)ᵀ * Gi) := by
          simp only [← Matrix.mul_assoc, cholInv_mul_cholL h, Matrix.one_mul]
      _ = cholInv G := by rw [cholL_mul_transpose h hs, hGi, Matrix.mul_one]
  rw [e, cholInv_mul_cholL h]

/-- **`STF_G` is the `G`-STF projection**: its values are symmetric and `G⁻¹`-trace-free, it is
idempotent (`stfGT_idem`), it reduces to `STF_δ` at `G = I` (`stfGT_one`), and its defect
`T - STF_G T` is a `G`-trace term (`symT_sub_stfGT`). -/
theorem stfGT_mem_gSTF {G Gi : Matrix (Fin 3) (Fin 3) ℝ} (h : CholPos G) (hs : Gᵀ = G)
    (hGi : G * Gi = 1) (T : Tensor n) :
    IsSymm (stfGT G T) ∧ IsGTraceFree Gi (stfGT G T) :=
  ⟨stfGT_isSymm T, rot_isGTraceFree _ Gi (cholL_transpose_inv_mul h hs hGi) (stfProj_mem _).2⟩

end GTraceFree

/-! ### Tensor fields, symbols and the iterative-STF recursion -/

section Fields

variable {m : ℕ}

/-- The value `Q(x)` of a tensor field as a tensor. -/
noncomputable def atPt (Q : TField m) (x : Fin 3 → ℝ) : Tensor m := WithLp.toLp 2 fun i => Q i x

theorem atPt_zero (Q : TField m) : atPt Q 0 = atZero Q := rfl

/-- The symbol `Q(x)(v, …, v)` of a tensor field. -/
noncomputable def symF (Q : TField m) (x v : Fin 3 → ℝ) : ℝ := ∑ i, Q i x * ∏ q, v (i q)

theorem symF_eq_symT (Q : TField m) (x v : Fin 3 → ℝ) : symF Q x v = symT (atPt Q x) v := rfl

theorem symF_sub_mul (A B : TField m) (c : ℝ) (x v : Fin 3 → ℝ) :
    symF (fun i y => A i y - c * B i y) x v = symF A x v - c * symF B x v := by
  simp only [symF, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- **The field `G`-STF projection** `(STF_g Q)(x) = STF_{g(x)} Q(x)`. -/
noncomputable def stfGF (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Q : TField m) : TField m :=
  fun i x => stfGT (g x) (atPt Q x) i

variable (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)

/-- **The literal iterative-STF Geroch–Hansen recursion `(1.5)`**: `P₀ = φ`, `P₁ = STF_g ∇φ`,
`P_{n+1} = STF_g (∇P_n - aₙ S ⊗ P_{n-1})`, with the `g(x)`-STF projection at every point. -/
noncomputable def ghTensorSTF (φ : (Fin 3 → ℝ) → ℝ) : (n : ℕ) → TField n
  | 0 => fun _ => φ
  | 1 => stfGF g (covDeriv g gi (fun _ => φ))
  | n + 2 => stfGF g (fun i x => covDeriv g gi (ghTensorSTF φ (n + 1)) i x -
      ghCoef (n + 1) * ricciMul g gi (ghTensorSTF φ n) i x)

/-- The partial-derivative field `∂ₐ Q`. -/
noncomputable def pdF (a : Fin 3) (Q : TField m) : TField m := fun j y => pd a (Q j) y

/-- The polarized symbol `Σⱼ Qⱼ Σₚ u_{jₚ} Π_{q ≠ p} v_{j_q}` (the `v`-derivative of the symbol
along `u`). -/
noncomputable def dsymF (Q : TField m) (x v u : Fin 3 → ℝ) : ℝ :=
  ∑ j, Q j x * ∑ p, u (j p) * ∏ q ∈ Finset.univ.erase p, v (j q)

/-- The quadratic Christoffel vector `Γᵏ(v, v)`. -/
noncomputable def chrV (x v : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ∑ a, ∑ b, christoffel g gi k a b x * v a * v b

/-- The connection term in one slot, reindexed by `(j, k) ↦ (j[p ↦ k], j p)`. -/
theorem slot_reindex (p : Fin m) (a : Fin 3) (Q : TField m) (x v : Fin 3 → ℝ) :
    ∑ j : Fin m → Fin 3, ∑ k, christoffel g gi k a (j p) x * Q (Function.update j p k) x *
        ∏ q, v (j q) =
      ∑ j, Q j x * ((∑ b, christoffel g gi (j p) a b x * v b) *
        ∏ q ∈ Finset.univ.erase p, v (j q)) := by
  rw [← Fintype.sum_prod_type' (f := fun (j : Fin m → Fin 3) (k : Fin 3) =>
      christoffel g gi k a (j p) x * Q (Function.update j p k) x * ∏ q, v (j q)),
    ← (slotSwap p).sum_comp]
  simp only [slotSwap, Equiv.coe_fn_mk, Function.update_self, Function.update_idem,
    Function.update_eq_self]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ b, ∏ q, v (Function.update j p b q) = v b * ∏ q ∈ Finset.univ.erase p, v (j q) :=
    fun b => by
      rw [show (∏ q, v (Function.update j p b q)) =
          ∏ q, Function.update (fun q => v (j q)) p (v b) q from
        Finset.prod_congr rfl fun q _ => Function.apply_update (fun _ => v) j p b q,
        Finset.prod_update_of_mem (Finset.mem_univ p), Finset.sdiff_singleton_eq_erase]
  simp only [e, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The symbol of the covariant derivative**:
`(∇Q)(x)(v, …, v) = Σₐ vₐ (∂ₐQ)(x)(v, …, v) - D_v[Q(x)(v, …, v)](Γ(v, v))`. -/
theorem symF_covDeriv (Q : TField m) (x v : Fin 3 → ℝ) :
    symF (covDeriv g gi Q) x v =
      ∑ a, v a * symF (pdF a Q) x v - dsymF Q x v (chrV g gi x v) := by
  unfold symF
  rw [sum_fun_succ]
  simp only [covDeriv, Fin.cons_zero, Fin.tail_cons, prod_cons, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [pdF, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  · have e1 : ∀ a, ∑ j : Fin m → Fin 3, (∑ p, ∑ k, christoffel g gi k a (j p) x *
        Q (Function.update j p k) x) * (v a * ∏ q, v (j q)) =
        ∑ p, v a * ∑ j : Fin m → Fin 3, ∑ k, christoffel g gi k a (j p) x *
          Q (Function.update j p k) x * ∏ q, v (j q) := fun a => by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    simp only [e1, slot_reindex]
    unfold dsymF chrV
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring

/-- **The symbol of the curvature product**: `(S ⊗ Q)(v, …) = S(v, v) Q(v, …)`. -/
theorem symF_ricciMul (Q : TField m) (x v : Fin 3 → ℝ) :
    symF (ricciMul g gi Q) x v = (∑ a, ∑ b, tfRicci g gi a b x * v a * v b) * symF Q x v := by
  have e : ∀ a b (j : Fin m → Fin 3), tfRicci g gi a b x * Q j x * (v a * (v b * ∏ q, v (j q))) =
      tfRicci g gi a b x * v a * v b * (Q j x * ∏ q, v (j q)) := fun a b j => by ring
  unfold symF ricciMul
  rw [sum_fun_succ]
  simp only [sum_fun_succ, Fin.cons_zero, Fin.cons_one, Fin.tail_cons, prod_cons, e]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]

/-- **The polarized symbol is the line derivative of the symbol.** -/
theorem hasDerivAt_symF_line (Q : TField m) (x v u : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => symF Q x (v + t • u)) (dsymF Q x v u) 0 := by
  unfold symF dsymF
  refine HasDerivAt.fun_sum fun j _ => ?_
  refine HasDerivAt.const_mul (Q j x) ?_
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun q (t : ℝ) => v (j q) + t * u (j q)) (f' := fun q => u (j q)) (x := (0 : ℝ))
    fun q _ => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u (j q))).const_add (v (j q))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  convert h using 1
  simp [mul_comm]

theorem hasDerivAt_gqM_line (G : Matrix (Fin 3) (Fin 3) ℝ) (v u : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => gqM G (v + t • u))
      (∑ a, ∑ b, G a b * (u a * v b + v a * u b)) 0 := by
  unfold gqM
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  have ha : HasDerivAt (fun t : ℝ => v a + t * u a) (u a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u a)).const_add (v a)
  have hb : HasDerivAt (fun t : ℝ => v b + t * u b) (u b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u b)).const_add (v b)
  have h := ((ha.const_mul (G a b)).mul hb)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  convert h using 1
  ring

theorem pd_mul_const {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) (c : ℝ)
    (a : Fin 3) : pd a (fun y => f y * c) x = pd a f x * c := by
  rw [pd_mul hf (differentiableAt_const c), uu_pd_const_fun, mul_zero, add_zero]

theorem symF_pdF {Q : TField m} {x : Fin 3 → ℝ} (hQ : ∀ i, DifferentiableAt ℝ (Q i) x)
    (a : Fin 3) (v : Fin 3 → ℝ) : symF (pdF a Q) x v = pd a (fun y => symF Q y v) x := by
  unfold symF pdF
  rw [pd_sum (f := fun i y => Q i y * ∏ q, v (i q)) _ (fun i _ => (hQ i).mul_const _)]
  exact Finset.sum_congr rfl fun i _ => (pd_mul_const (hQ i) _ a).symm

/-- **Metric compatibility in symbol form**: `2 g(v, Γ(v, v)) = (∂_v g)(v, v)`, from
`gₗₖ Γᵏᵢⱼ = ½ (∂ᵢ g_{lj} + ∂ⱼ g_{li} - ∂ₗ g_{ij})`. -/
theorem metric_compat_sym {x : Fin 3 → ℝ} (hinv : g x * gi x = 1) (v : Fin 3 → ℝ) :
    2 * ∑ b, ∑ c, g x b c * v b * chrV g gi x v c =
      ∑ a, v a * ∑ b, ∑ c, pd a (fun y => g y b c) x * v b * v c := by
  set P : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c => pd a (fun y => g y b c) x with hP
  have hδ : ∀ b l, ∑ c, g x b c * gi x c l = if b = l then 1 else 0 := fun b l => by
    have := congrFun (congrFun hinv b) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  have key : ∀ b d e, ∑ c, g x b c * christoffel g gi c d e x =
      (1 / 2) * (P d b e + P e b d - P b d e) := fun b d e => by
    simp only [christoffel, chrAt, dMat, Matrix.of_apply, Finset.mul_sum]
    have : ∀ c l, g x b c * (1 / 2 * (gi x c l * (pd d (fun y => g y l e) x +
        pd e (fun y => g y l d) x - pd l (fun y => g y d e) x))) =
        1 / 2 * (g x b c * gi x c l) * (P d l e + P e l d - P l d e) := fun c l => by
      simp only [hP]; ring
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hδ]
    simp [hP]
  have lhs : 2 * ∑ b, ∑ c, g x b c * v b * chrV g gi x v c =
      ∑ b, ∑ d, ∑ e, v b * v d * v e * (P d b e + P e b d - P b d e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e2 : ∀ d e, v b * v d * v e * (P d b e + P e b d - P b d e) =
        2 * (v b * v d * v e * ∑ c, g x b c * christoffel g gi c d e x) := fun d e => by
      rw [key]; ring
    simp only [e2, chrV, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
  rw [lhs]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ b, ∑ d, ∑ e, v b * v d * v e * P d b e =
      ∑ a, v a * ∑ b, ∑ c, P a b c * v b * v c := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have t2 : ∑ b, ∑ d, ∑ e, v b * v d * v e * P e b d =
      ∑ a, v a * ∑ b, ∑ c, P a b c * v b * v c := by
    conv_lhs => enter [2, b]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have t3 : ∑ b, ∑ d, ∑ e, v b * v d * v e * P b d e =
      ∑ a, v a * ∑ b, ∑ c, P a b c * v b * v c := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [t1, t2, t3]
  ring

end Fields

/-! ### Smoothness on a ball -/

section Smooth

variable {ε : ℝ} {m : ℕ}

/-- Componentwise `C^∞` regularity of a tensor field on the ball `B(0, ε)`. -/
def SmoothF (ε : ℝ) (Q : TField m) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (Q i) (Metric.ball (0 : Fin 3 → ℝ) ε)

/-- Componentwise `C^∞` regularity of a tensor-valued map on the ball `B(0, ε)`. -/
def TSmooth (ε : ℝ) (Y : (Fin 3 → ℝ) → Tensor m) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun x => Y x i) (Metric.ball (0 : Fin 3 → ℝ) ε)

theorem contDiffOn_pd {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : Fin 3 → ℝ) ε)) (a : Fin 3) :
    ContDiffOn ℝ ∞ (pd a f) (Metric.ball (0 : Fin 3 → ℝ) ε) := by
  have h := ((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).1 hf).2
  exact h.clm_apply contDiffOn_const

theorem smoothF_sub_mul {A B : TField m} (hA : SmoothF ε A) (hB : SmoothF ε B) (c : ℝ) :
    SmoothF ε (fun i x => A i x - c * B i x) := fun i =>
  (hA i).sub (contDiffOn_const.mul (hB i))

theorem tSmooth_rot {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ a b, ContDiffOn ℝ ∞ (fun x => A x a b) (Metric.ball (0 : Fin 3 → ℝ) ε))
    {Y : (Fin 3 → ℝ) → Tensor m} (hY : TSmooth ε Y) : TSmooth ε (fun x => rot (A x) (Y x)) :=
  fun i => by
    simp only [rot_apply]
    exact ContDiffOn.sum fun j _ => (contDiffOn_prod fun k _ => hA _ _).mul (hY j)

theorem linear_apply_eq_sum {m' : ℕ} (Φ : Tensor m →ₗ[ℝ] Tensor m') (T : Tensor m)
    (j : Fin m' → Fin 3) : Φ T j = ∑ l, T l * Φ (basisT l) j := by
  conv_lhs => rw [← sum_smul_basisT T, map_sum]
  simp [WithLp.ofLp_sum, Finset.sum_apply]

theorem tSmooth_lin {m' : ℕ} (Φ : Tensor m →ₗ[ℝ] Tensor m') {Y : (Fin 3 → ℝ) → Tensor m}
    (hY : TSmooth ε Y) : TSmooth ε (fun x => Φ (Y x)) := fun j => by
  show ContDiffOn ℝ ∞ (fun x => Φ (Y x) j) _
  rw [show (fun x => Φ (Y x) j) = fun x => ∑ l, Y x l * Φ (basisT l) j from
    funext fun x => linear_apply_eq_sum Φ (Y x) j]
  exact ContDiffOn.sum fun l _ => (hY l).mul contDiffOn_const

end Smooth

/-! ### Standing hypotheses on a ball and the `G`-trace ideal -/

section Ideal

variable {ε : ℝ} {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {m : ℕ}

/-- **Standing hypotheses** on `B(0, ε)`: a `C^∞` metric with `C^∞` inverse and `C^∞` trace-free
Ricci tensor, symmetric, with positive Cholesky radicands. -/
structure FrameData (ε : ℝ) (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  pos : 0 < ε
  smooth_g : ∀ a b, ContDiffOn ℝ ∞ (fun y => g y a b) (Metric.ball (0 : Fin 3 → ℝ) ε)
  smooth_gi : ∀ a b, ContDiffOn ℝ ∞ (fun y => gi y a b) (Metric.ball (0 : Fin 3 → ℝ) ε)
  smooth_S : ∀ a b, ContDiffOn ℝ ∞ (tfRicci g gi a b) (Metric.ball (0 : Fin 3 → ℝ) ε)
  inv : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, g x * gi x = 1
  symm : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, (g x)ᵀ = g x
  chol : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, CholPos (g x)

namespace FrameData

variable (hD : FrameData ε g gi)
include hD

theorem smooth_chr (k i j : Fin 3) :
    ContDiffOn ℝ ∞ (christoffel g gi k i j) (Metric.ball (0 : Fin 3 → ℝ) ε) := by
  have e : christoffel g gi k i j = fun x => (1 / 2) * ∑ l, gi x k l *
      (pd i (fun y => g y l j) x + pd j (fun y => g y l i) x - pd l (fun y => g y i j) x) := by
    funext x; rfl
  rw [e]
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ => (hD.smooth_gi k l).mul ?_)
  exact ((contDiffOn_pd (hD.smooth_g l j) i).add (contDiffOn_pd (hD.smooth_g l i) j)).sub
    (contDiffOn_pd (hD.smooth_g i j) l)

theorem smoothF_covDeriv {Q : TField m} (hQ : SmoothF ε Q) : SmoothF ε (covDeriv g gi Q) :=
  fun i => (contDiffOn_pd (hQ (Fin.tail i)) (i 0)).sub
    (ContDiffOn.sum fun p _ => ContDiffOn.sum fun k _ =>
      (hD.smooth_chr k (i 0) (Fin.tail i p)).mul (hQ (Function.update (Fin.tail i) p k)))

theorem smoothF_ricciMul {Q : TField m} (hQ : SmoothF ε Q) : SmoothF ε (ricciMul g gi Q) :=
  fun i => (hD.smooth_S (i 0) (i 1)).mul (hQ (Fin.tail (Fin.tail i)))

theorem smooth_cholL : ∀ a b, ContDiffOn ℝ ∞ (fun x => cholL (g x) a b)
      (Metric.ball (0 : Fin 3 → ℝ) ε) ∧
    ContDiffOn ℝ ∞ (fun x => cholInv (g x) a b) (Metric.ball (0 : Fin 3 → ℝ) ε) := by
  have p0 : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, c00 (g x) ≠ 0 := fun x hx =>
    (hD.chol x hx).c00_pos.ne'
  have p1 : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, c11 (g x) ≠ 0 := fun x hx =>
    (hD.chol x hx).c11_pos.ne'
  have p2 : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, c22 (g x) ≠ 0 := fun x hx =>
    (hD.chol x hx).c22_pos.ne'
  have h00 : ContDiffOn ℝ ∞ (fun x => c00 (g x)) (Metric.ball (0 : Fin 3 → ℝ) ε) :=
    (hD.smooth_g 0 0).sqrt fun x hx => (hD.chol x hx).1.ne'
  have h10 : ContDiffOn ℝ ∞ (fun x => c10 (g x)) (Metric.ball (0 : Fin 3 → ℝ) ε) :=
    (hD.smooth_g 1 0).div h00 p0
  have h20 : ContDiffOn ℝ ∞ (fun x => c20 (g x)) (Metric.ball (0 : Fin 3 → ℝ) ε) :=
    (hD.smooth_g 2 0).div h00 p0
  have h11 : ContDiffOn ℝ ∞ (fun x => c11 (g x)) (Metric.ball (0 : Fin 3 → ℝ) ε) :=
    ((hD.smooth_g 1 1).sub (h10.pow 2)).sqrt fun x hx => (hD.chol x hx).2.1.ne'
  have h21 : ContDiffOn ℝ ∞ (fun x => c21 (g x)) (Metric.ball (0 : Fin 3 → ℝ) ε) :=
    ((hD.smooth_g 2 1).sub (h20.mul h10)).div h11 p1
  have h22 : ContDiffOn ℝ ∞ (fun x => c22 (g x)) (Metric.ball (0 : Fin 3 → ℝ) ε) :=
    (((hD.smooth_g 2 2).sub (h20.pow 2)).sub (h21.pow 2)).sqrt fun x hx => (hD.chol x hx).2.2.ne'
  have k0 : ContDiffOn ℝ ∞ (fun _ : Fin 3 → ℝ => (0 : ℝ)) (Metric.ball (0 : Fin 3 → ℝ) ε) :=
    contDiffOn_const
  have k1 : ContDiffOn ℝ ∞ (fun _ : Fin 3 → ℝ => (1 : ℝ)) (Metric.ball (0 : Fin 3 → ℝ) ε) :=
    contDiffOn_const
  have p01 : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, c00 (g x) * c11 (g x) ≠ 0 := fun x hx =>
    mul_ne_zero (p0 x hx) (p1 x hx)
  have p12 : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, c11 (g x) * c22 (g x) ≠ 0 := fun x hx =>
    mul_ne_zero (p1 x hx) (p2 x hx)
  have p012 : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, c00 (g x) * c11 (g x) * c22 (g x) ≠ 0 :=
    fun x hx => mul_ne_zero (p01 x hx) (p2 x hx)
  intro a b
  fin_cases a <;> fin_cases b
  · exact ⟨h00, k1.div h00 p0⟩
  · exact ⟨k0, k0⟩
  · exact ⟨k0, k0⟩
  · exact ⟨h10, h10.neg.div (h00.mul h11) p01⟩
  · exact ⟨h11, k1.div h11 p1⟩
  · exact ⟨k0, k0⟩
  · exact ⟨h20, ((h10.mul h21).sub (h11.mul h20)).div ((h00.mul h11).mul h22) p012⟩
  · exact ⟨h21, h21.neg.div (h11.mul h22) p12⟩
  · exact ⟨h22, k1.div h22 p2⟩

theorem smoothF_stfGF {Q : TField m} (hQ : SmoothF ε Q) : SmoothF ε (stfGF g Q) :=
  tSmooth_rot (fun a b => (hD.smooth_cholL a b).1)
    (tSmooth_lin (stfProj m).toLinearMap (tSmooth_rot (fun a b => (hD.smooth_cholL a b).2) hQ))

end FrameData

/-- **The `G`-trace ideal** on `B(0, ε)`: in ranks `0, 1` the zero fields; in rank `k + 2` the
fields whose symbol is `g(x)(v, v)` times the symbol of a `C^∞` rank-`k` field, i.e. whose
symmetric part is a `g`-trace term `sym(g ⊗ R)`. -/
def Negl (ε : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : (m : ℕ) → TField m → Prop
  | 0, Q => ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ i, Q i x = 0
  | 1, Q => ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ i, Q i x = 0
  | k + 2, Q => ∃ R : TField k, SmoothF ε R ∧
      ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ v, symF Q x v = gqM (g x) v * symF R x v

theorem negl_of_zero {Q : TField m} (hQ : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ i, Q i x = 0) :
    Negl ε g m Q := by
  rcases m with _ | _ | k
  · exact hQ
  · exact hQ
  · refine ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun x hx v => ?_⟩
    simp [symF, hQ x hx]

theorem negl_congr {Q Q' : TField m} (hN : Negl ε g m Q)
    (hQ : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ i, Q' i x = Q i x) : Negl ε g m Q' := by
  rcases m with _ | _ | k
  · exact fun x hx i => (hQ x hx i).trans (hN x hx i)
  · exact fun x hx i => (hQ x hx i).trans (hN x hx i)
  · obtain ⟨R, hR, hQR⟩ := hN
    refine ⟨R, hR, fun x hx v => ?_⟩
    rw [← hQR x hx v]
    exact Finset.sum_congr rfl fun i _ => by rw [hQ x hx i]

theorem negl_sub_mul {A B : TField m} (hA : Negl ε g m A) (hB : Negl ε g m B) (c : ℝ) :
    Negl ε g m (fun i x => A i x - c * B i x) := by
  rcases m with _ | _ | k
  · exact fun x hx i => by simp [hA x hx i, hB x hx i]
  · exact fun x hx i => by simp [hA x hx i, hB x hx i]
  · obtain ⟨R₁, hR₁, h₁⟩ := hA
    obtain ⟨R₂, hR₂, h₂⟩ := hB
    refine ⟨fun i x => R₁ i x - c * R₂ i x, smoothF_sub_mul hR₁ hR₂ c, fun x hx v => ?_⟩
    rw [symF_sub_mul, symF_sub_mul, h₁ x hx v, h₂ x hx v]
    ring

theorem covDeriv_eq_zero_of {Q : TField m}
    (hQ : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ i, Q i x = 0) :
    ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ i, covDeriv g gi Q i x = 0 := fun x hx i => by
  have hev : Q (Fin.tail i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy => hQ y hy _
  simp [covDeriv, pd_eventually_const hev, hQ x hx]

theorem ricciMul_eq_zero_of {Q : TField m}
    (hQ : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ i, Q i x = 0) :
    ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) ε, ∀ i, ricciMul g gi Q i x = 0 := fun x hx i => by
  simp [ricciMul, hQ x hx]

theorem negl_ricciMul {Q : TField m} (hN : Negl ε g m Q) (hS : ∀ a b,
    ContDiffOn ℝ ∞ (tfRicci g gi a b) (Metric.ball (0 : Fin 3 → ℝ) ε)) :
    Negl ε g (m + 2) (ricciMul g gi Q) := by
  rcases m with _ | _ | k
  · exact negl_of_zero (ricciMul_eq_zero_of hN)
  · exact negl_of_zero (ricciMul_eq_zero_of hN)
  · obtain ⟨R, hR, hQR⟩ := hN
    refine ⟨ricciMul g gi R, fun i => (hS _ _).mul (hR _), fun x hx v => ?_⟩
    rw [symF_ricciMul, symF_ricciMul, hQR x hx v]
    ring

/-- **Closure of the `g`-trace ideal under `∇`** (`∇g = 0`): if `Q(v, …) = g(v, v) R(v, …)` near
`x`, then `(∇Q)(v, …) = g(v, v) (∇R)(v, …)`. -/
theorem negl_covDeriv (hD : FrameData ε g gi) {Q : TField m} (hQ : SmoothF ε Q)
    (hN : Negl ε g m Q) : Negl ε g (m + 1) (covDeriv g gi Q) := by
  rcases m with _ | _ | k
  · exact negl_of_zero (covDeriv_eq_zero_of hN)
  · exact negl_of_zero (covDeriv_eq_zero_of hN)
  · obtain ⟨R, hR, hQR⟩ := hN
    refine ⟨covDeriv g gi R, hD.smoothF_covDeriv hR, fun x hx v => ?_⟩
    have hB := Metric.isOpen_ball.mem_nhds hx
    have hQd : ∀ i, DifferentiableAt ℝ (Q i) x := fun i =>
      ((hQ i).contDiffAt hB).differentiableAt (by simp)
    have hRd : ∀ i, DifferentiableAt ℝ (R i) x := fun i =>
      ((hR i).contDiffAt hB).differentiableAt (by simp)
    have hgd : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
      ((hD.smooth_g a b).contDiffAt hB).differentiableAt (by simp)
    have hGd : DifferentiableAt ℝ (fun y => gqM (g y) v) x := by
      unfold gqM
      exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hgd a b).mul_const _).mul_const _
    have hsRd : DifferentiableAt ℝ (fun y => symF R y v) x := by
      unfold symF
      exact DifferentiableAt.fun_sum fun i _ => (hRd i).mul_const _
    -- the coordinate derivative of the quadratic form
    have hdG : ∀ a, pd a (fun y => gqM (g y) v) x =
        ∑ b, ∑ c, pd a (fun y => g y b c) x * v b * v c := fun a => by
      unfold gqM
      rw [pd_sum (f := fun b y => ∑ c, g y b c * v b * v c) _
        (fun b _ => DifferentiableAt.fun_sum fun c _ => ((hgd b c).mul_const _).mul_const _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pd_sum (f := fun c y => g y b c * v b * v c) _
        (fun c _ => ((hgd b c).mul_const _).mul_const _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [pd_mul_const ((hgd b c).mul_const _), pd_mul_const (hgd b c)]
    -- `x`-derivatives
    have hx_der : ∀ a, symF (pdF a Q) x v = (∑ b, ∑ c, pd a (fun y => g y b c) x * v b * v c) *
        symF R x v + gqM (g x) v * symF (pdF a R) x v := fun a => by
      have hev : (fun y => symF Q y v) =ᶠ[𝓝 x] fun y => gqM (g y) v * symF R y v :=
        Filter.eventually_of_mem hB fun y hy => hQR y hy v
      rw [symF_pdF hQd, pd_congr hev, pd_mul hGd hsRd, hdG, symF_pdF hRd]
    -- `v`-derivatives
    have hv_der : dsymF Q x v (chrV g gi x v) = (∑ a, ∑ b, g x a b *
        (chrV g gi x v a * v b + v a * chrV g gi x v b)) * symF R x v +
        gqM (g x) v * dsymF R x v (chrV g gi x v) := by
      have h1 := hasDerivAt_symF_line Q x v (chrV g gi x v)
      have h2 := (hasDerivAt_gqM_line (g x) v (chrV g gi x v)).mul
        (hasDerivAt_symF_line R x v (chrV g gi x v))
      have e : (fun t : ℝ => symF Q x (v + t • chrV g gi x v)) =
          fun t => gqM (g x) (v + t • chrV g gi x v) * symF R x (v + t • chrV g gi x v) :=
        funext fun t => hQR x hx _
      rw [e] at h1
      rw [h1.unique h2]
      simp
    have hsym : ∀ a b, g x a b = g x b a := fun a b => symm_apply_of_transpose (hD.symm x hx) a b
    have hcomp := metric_compat_sym g gi (hD.inv x hx) v
    have hsplit : ∑ a, ∑ b, g x a b * (chrV g gi x v a * v b + v a * chrV g gi x v b) =
        2 * ∑ b, ∑ c, g x b c * v b * chrV g gi x v c := by
      have hswap : ∑ a, ∑ b, g x a b * (chrV g gi x v a * v b) =
          ∑ b, ∑ c, g x b c * v b * chrV g gi x v c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [hsym]; ring
      simp only [mul_add, Finset.sum_add_distrib, hswap]
      rw [two_mul]
      congr 1
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hx_sum : ∑ a, v a * symF (pdF a Q) x v =
        (∑ a, v a * ∑ b, ∑ c, pd a (fun y => g y b c) x * v b * v c) * symF R x v +
          gqM (g x) v * ∑ a, v a * symF (pdF a R) x v := by
      simp only [hx_der, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    rw [symF_covDeriv, symF_covDeriv, hv_der, hsplit, hcomp, hx_sum]
    ring

/-- **The defect of the `g`-STF projection lies in the `g`-trace ideal.** -/
theorem negl_stf (hD : FrameData ε g gi) {W : TField m} (hW : SmoothF ε W) :
    Negl ε g m (fun i x => W i x - stfGF g W i x) := by
  rcases m with _ | _ | k
  · intro x hx i
    simp [stfGF, stfGT_of_le_one (m := 0) (hD.chol x hx) (by norm_num), atPt]
  · intro x hx i
    simp [stfGF, stfGT_of_le_one (m := 1) (hD.chol x hx) (by norm_num), atPt]
  · refine ⟨fun i x => quotG k (g x) (atPt W x) i, ?_, fun x hx v => ?_⟩
    · exact tSmooth_rot (fun a b => (hD.smooth_cholL a b).1)
        (tSmooth_lin (quotL k) (tSmooth_rot (fun a b => (hD.smooth_cholL a b).2) hW))
    · exact symT_sub_stfGT (hD.chol x hx) (hD.symm x hx) k (atPt W x) v

/-- At the origin, with `g(0) = I`, the STF projection annihilates the `g`-trace ideal. -/
theorem negl_stfProj_zero (hε : 0 < ε) (h0 : g 0 = 1) {Q : TField m} (hN : Negl ε g m Q) :
    stfProj m (atZero Q) = 0 := by
  have h0B : (0 : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) ε := Metric.mem_ball_self hε
  rcases m with _ | _ | k
  · have : atZero Q = 0 := by ext i; exact hN 0 h0B i
    rw [this, map_zero]
  · have : atZero Q = 0 := by ext i; exact hN 0 h0B i
    rw [this, map_zero]
  · obtain ⟨R, -, hQR⟩ := hN
    have hpoly : wordPoly (atZero Q) = wordPoly (tprod (atZero R) delta2) := by
      refine MvPolynomial.funext fun v => ?_
      rw [← symT_eq_eval, ← symT_eq_eval, symT_tprod, symT_delta2]
      have := hQR 0 h0B v
      rw [h0] at this
      rw [← atPt_zero, ← atPt_zero, ← symF_eq_symT, ← symF_eq_symT, this]
      simp only [gqM, Matrix.one_apply]
      simp [Finset.sum_ite_eq, sq, mul_comm]
    have hsub : wordPoly (symz (atZero Q) - symz (tprod (atZero R) delta2)) = 0 := by
      have e : ∀ A B : Tensor (k + 2), wordPoly (A - B) = wordPoly A - wordPoly B := fun A B => by
        simp [wordPoly, sub_smul, Finset.sum_sub_distrib]
      rw [e, wordPoly_symz, wordPoly_symz, hpoly, sub_self]
    have hsymm : IsSymm (symz (atZero Q) - symz (tprod (atZero R) delta2)) := fun σ i => by
      have h1 := isSymm_symz (atZero Q) σ i
      have h2 := isSymm_symz (tprod (atZero R) delta2) σ i
      simp only [PiLp.sub_apply, h1, h2]
    have heq := sub_eq_zero.mp (eq_zero_of_wordPoly_eq_zero hsymm hsub)
    rw [← stfProj_symz, heq, stfProj_symz, stfProj_tprod_delta2]

end Ideal

/-! ### The iterative-STF recursion at the origin -/

section Main

variable {ε : ℝ} {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {φ : (Fin 3 → ℝ) → ℝ} {m : ℕ}

theorem smoothF_sub {A B : TField m} (hA : SmoothF ε A) (hB : SmoothF ε B) :
    SmoothF ε (fun i x => A i x - B i x) := fun i => (hA i).sub (hB i)

theorem covDeriv_sub {A B : TField m} {x : Fin 3 → ℝ} (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) (i : Fin (m + 1) → Fin 3) :
    covDeriv g gi (fun j y => A j y - B j y) i x = covDeriv g gi A i x - covDeriv g gi B i x := by
  simp only [covDeriv, mul_sub, Finset.sum_sub_distrib]
  rw [pd_sub (hA _) (hB _)]
  ring

theorem ricciMul_sub {A B : TField m} (x : Fin 3 → ℝ) (i : Fin (m + 2) → Fin 3) :
    ricciMul g gi (fun j y => A j y - B j y) i x = ricciMul g gi A i x - ricciMul g gi B i x := by
  simp only [ricciMul]
  ring

/-- **The inductive comparison**: the unprojected and the iterative-STF tensors are `C^∞` and
differ by an element of the `g`-trace ideal in every rank. -/
theorem main_pair (hD : FrameData ε g gi) (hφ : ContDiffOn ℝ ∞ φ (Metric.ball 0 ε)) (n : ℕ) :
    (SmoothF ε (ghTensor g gi φ n) ∧ SmoothF ε (ghTensorSTF g gi φ n) ∧
      Negl ε g n (fun i x => ghTensor g gi φ n i x - ghTensorSTF g gi φ n i x)) ∧
    (SmoothF ε (ghTensor g gi φ (n + 1)) ∧ SmoothF ε (ghTensorSTF g gi φ (n + 1)) ∧
      Negl ε g (n + 1)
        (fun i x => ghTensor g gi φ (n + 1) i x - ghTensorSTF g gi φ (n + 1) i x)) := by
  induction n with
  | zero =>
    have h0 : SmoothF ε (fun _ : Fin 0 → Fin 3 => φ) := fun _ => hφ
    have h1 := hD.smoothF_covDeriv h0
    exact ⟨⟨h0, h0, negl_of_zero fun x _ i => sub_self _⟩,
      ⟨h1, hD.smoothF_stfGF h1, negl_stf hD h1⟩⟩
  | succ n ih =>
    obtain ⟨⟨hU0, hD0, hN0⟩, ⟨hU1, hD1, hN1⟩⟩ := ih
    refine ⟨⟨hU1, hD1, hN1⟩, ?_⟩
    have hW : SmoothF ε (fun i x => covDeriv g gi (ghTensorSTF g gi φ (n + 1)) i x -
        ghCoef (n + 1) * ricciMul g gi (ghTensorSTF g gi φ n) i x) :=
      smoothF_sub_mul (hD.smoothF_covDeriv hD1) (hD.smoothF_ricciMul hD0) _
    have hUn : SmoothF ε (ghTensor g gi φ (n + 2)) :=
      smoothF_sub_mul (hD.smoothF_covDeriv hU1) (hD.smoothF_ricciMul hU0) _
    refine ⟨hUn, hD.smoothF_stfGF hW, ?_⟩
    have hA := negl_sub_mul (negl_covDeriv hD (smoothF_sub hU1 hD1) hN1)
      (negl_ricciMul hN0 hD.smooth_S) (ghCoef (n + 1))
    have hC := negl_sub_mul hA (negl_stf hD hW) (-1)
    refine negl_congr hC fun x hx i => ?_
    have hB := Metric.isOpen_ball.mem_nhds hx
    have hU1d : ∀ j, DifferentiableAt ℝ (ghTensor g gi φ (n + 1) j) x := fun j =>
      ((hU1 j).contDiffAt hB).differentiableAt (by simp)
    have hD1d : ∀ j, DifferentiableAt ℝ (ghTensorSTF g gi φ (n + 1) j) x := fun j =>
      ((hD1 j).contDiffAt hB).differentiableAt (by simp)
    show (covDeriv g gi (ghTensor g gi φ (n + 1)) i x -
        ghCoef (n + 1) * ricciMul g gi (ghTensor g gi φ n) i x) -
      stfGF g (fun i x => covDeriv g gi (ghTensorSTF g gi φ (n + 1)) i x -
        ghCoef (n + 1) * ricciMul g gi (ghTensorSTF g gi φ n) i x) i x = _
    rw [covDeriv_sub hU1d hD1d, ricciMul_sub]
    ring

theorem atZero_ghTensorSTF_mem (h0 : g 0 = 1) (n : ℕ) :
    atZero (ghTensorSTF g gi φ n) ∈ stf n := by
  rcases n with _ | n
  · exact mem_stf_of_le_one (by norm_num) _
  · have hW : ∃ W : TField (n + 1), ghTensorSTF g gi φ (n + 1) = stfGF g W := by
      rcases n with _ | n
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨W, hW⟩ := hW
    rw [hW]
    have e : atZero (stfGF g W) = stfGT (g 0) (atPt W 0) := rfl
    rw [e, h0, stfGT_one]
    exact stfProj_mem _

/-- **Iterative-STF versus deferred projection** under the standing hypotheses on a ball with
`g(0) = I`: `P^{STF}_n(0) = STF_δ P_n(0)`. -/
theorem atZero_ghTensorSTF_eq (hD : FrameData ε g gi) (h0 : g 0 = 1)
    (hφ : ContDiffOn ℝ ∞ φ (Metric.ball 0 ε)) (n : ℕ) :
    atZero (ghTensorSTF g gi φ n) = ghMoment g gi φ n := by
  have hz := negl_stfProj_zero hD.pos h0 (main_pair hD hφ n).1.2.2
  have e : atZero (fun i x => ghTensor g gi φ n i x - ghTensorSTF g gi φ n i x) =
      atZero (ghTensor g gi φ n) - atZero (ghTensorSTF g gi φ n) := rfl
  rw [e, map_sub, sub_eq_zero] at hz
  rw [ghMoment, hz, stfProj_of_mem (atZero_ghTensorSTF_mem h0 n)]

/-- The Cholesky radicands of a radial-gauge metric are positive near the origin. -/
theorem exists_frameData {r : ℝ} {σ : (Fin 3 → ℝ) → ℝ} (h : RadialRicciData r g gi σ) :
    ∃ ε, 0 < ε ∧ ε ≤ r ∧ FrameData ε g gi := by
  have h0 := h.g_zero_of_gauge
  have hc : ∀ a b, ContinuousAt (fun y => g y a b) 0 := fun a b =>
    (h.analytic_g a b 0 h.zero_mem).continuousAt
  have hc00 : ContinuousAt (fun y => c00 (g y)) 0 := (hc 0 0).sqrt
  have e00 : c00 (g 0) = 1 := by rw [h0, c00_one]
  have hc10 : ContinuousAt (fun y => c10 (g y)) 0 := (hc 1 0).div hc00 (by rw [e00]; norm_num)
  have hc20 : ContinuousAt (fun y => c20 (g y)) 0 := (hc 2 0).div hc00 (by rw [e00]; norm_num)
  have e10 : c10 (g 0) = 0 := by rw [h0, c10_one]
  have e20 : c20 (g 0) = 0 := by rw [h0, c20_one]
  have hr1 : ContinuousAt (fun y => g y 1 1 - c10 (g y) ^ 2) 0 := (hc 1 1).sub (hc10.pow 2)
  have hc11 : ContinuousAt (fun y => c11 (g y)) 0 := hr1.sqrt
  have e11 : c11 (g 0) = 1 := by rw [h0, c11_one]
  have hc21 : ContinuousAt (fun y => c21 (g y)) 0 :=
    ((hc 2 1).sub (hc20.mul hc10)).div hc11 (by rw [e11]; norm_num)
  have e21 : c21 (g 0) = 0 := by rw [h0, c21_one]
  have hr2 : ContinuousAt (fun y => g y 2 2 - c20 (g y) ^ 2 - c21 (g y) ^ 2) 0 :=
    ((hc 2 2).sub (hc20.pow 2)).sub (hc21.pow 2)
  have p1 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), 0 < g y 0 0 :=
    (hc 0 0).eventually (lt_mem_nhds (by simp [h0]))
  have p2 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), 0 < g y 1 1 - c10 (g y) ^ 2 :=
    hr1.eventually (lt_mem_nhds (by show 0 < g 0 1 1 - c10 (g 0) ^ 2; rw [e10, h0]; simp))
  have p3 : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), 0 < g y 2 2 - c20 (g y) ^ 2 - c21 (g y) ^ 2 :=
    hr2.eventually (lt_mem_nhds (by
      show 0 < g 0 2 2 - c20 (g 0) ^ 2 - c21 (g 0) ^ 2; rw [e20, e21, h0]; simp))
  have ev : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), CholPos (g y) := by
    filter_upwards [p1, p2, p3] with y h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp ev
  have hsub : Metric.ball (0 : Fin 3 → ℝ) (min r δ) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsubδ : Metric.ball (0 : Fin 3 → ℝ) (min r δ) ⊆ Metric.ball 0 δ :=
    Metric.ball_subset_ball (min_le_right _ _)
  exact ⟨min r δ, lt_min h.pos hδ, min_le_left _ _,
    { pos := lt_min h.pos hδ
      smooth_g := fun a b => ((h.analytic_g a b).mono hsub).contDiffOn_of_completeSpace
      smooth_gi := fun a b => ((h.analytic_gi a b).mono hsub).contDiffOn_of_completeSpace
      smooth_S := fun a b => ((h.analytic_tfRicci a b).mono hsub).contDiffOn_of_completeSpace
      inv := fun x hx => h.inv x (hsub hx)
      symm := fun x hx => h.symm x (hsub hx)
      chol := fun x hx => hball x (hsubδ hx) }⟩

/-- **Eq. `(1.5)` with the STF projection at every step equals the deferred recursion at the
point at infinity**: for every real-analytic radial-gauge metric of Lemma 9 and every analytic
potential, `P^{STF}_n(0) = STF_δ P_n(0) = ghMoment`. -/
theorem ghTensorSTF_at_zero_eq_ghMoment {r : ℝ} {σ : (Fin 3 → ℝ) → ℝ}
    (h : RadialRicciData r g gi σ) (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (n : ℕ) :
    atZero (ghTensorSTF g gi φ n) = ghMoment g gi φ n := by
  obtain ⟨ε, -, hεr, hD⟩ := exists_frameData h
  exact atZero_ghTensorSTF_eq hD h.g_zero_of_gauge
    ((hφ.mono (Metric.ball_subset_ball hεr)).contDiffOn_of_completeSpace) n

/-- **Lemma 9 for the literal recursion `(1.5)`**: `P^{STF}_n(0) = STF ∂ⁿ φ(0)`. -/
theorem ghTensorSTF_at_zero_eq_stf_taylor {r : ℝ} {σ : (Fin 3 → ℝ) → ℝ}
    (h : RadialRicciData r g gi σ) (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (n : ℕ) :
    atZero (ghTensorSTF g gi φ n) = stfProj n (taylorTensor n φ) :=
  (ghTensorSTF_at_zero_eq_ghMoment h hφ n).trans (h.ghMoment_eq_stf_taylor hφ n)

/-- **For every radial Einstein–Ernst solution**, the literal iterative-STF Geroch–Hansen moments
of `(1.5)` at the origin are the STF Taylor tensors of the potential. -/
theorem ghTensorSTF_of_isRadialEESolution {r : ℝ} {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {uM uJ : (Fin 3 → ℝ) → ℝ} (h : IsRadialEESolution r g uM uJ) (hr : 0 < r)
    (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (n : ℕ) :
    atZero (ghTensorSTF g (fun y => (g y)⁻¹) φ n) = stfProj n (taylorTensor n φ) ∧
      atZero (ghTensorSTF g (fun y => (g y)⁻¹) φ n) = ghMoment g (fun y => (g y)⁻¹) φ n := by
  obtain ⟨σ₀, hRD⟩ := Theorem1.radialRicciData_of_isRadialEESolution h hr
  exact ⟨ghTensorSTF_at_zero_eq_stf_taylor hRD hφ n, ghTensorSTF_at_zero_eq_ghMoment hRD hφ n⟩

end Main

/-! ### The full four-dimensional assembly -/

section Assembly

/-- **The literal iterative-STF Geroch–Hansen moments** `P^{STF}_n(0)` of the undilated end
`(ρ, U)` for a potential `φ`, computed with the undilated compact metric `g̃ = g(ρ⁻¹ ·)`. -/
noncomputable def endMoment (ρ : ℝ) (U : Pot2) (φ : (Fin 3 → ℝ) → ℝ) (n : ℕ) : Tensor n :=
  atZero (ghTensorSTF (undilMat ρ (gEv U)) (fun y => (undilMat ρ (gEv U) y)⁻¹) φ n)

/-- On every undilated end, the literal iterative-STF moments of the undilated potentials are their
STF Taylor tensors and coincide with the deferred covariant moments. -/
theorem endMoment_undilPot {U : Pot2} {ρ : ℝ} (hU : ‖U‖ ≤ delta0) (hρ : 0 < ρ) {p : ℕ}
    (f : XSpace p) (n : ℕ) :
    endMoment ρ U (undilPot ρ (evalX f)) n = stfProj n (taylorTensor n (undilPot ρ (evalX f))) ∧
      endMoment ρ U (undilPot ρ (evalX f)) n =
        ghMoment (undilMat ρ (gEv U)) (fun y => (undilMat ρ (gEv U) y)⁻¹)
          (undilPot ρ (evalX f)) n :=
  ⟨ghTensorSTF_at_zero_eq_stf_taylor (Theorem1.radialRicciData_undil hU hρ)
      (Theorem1.analyticOnNhd_homPot_undil hρ (analyticOnNhd_evalX f)) n,
    ghTensorSTF_at_zero_eq_ghMoment (Theorem1.radialRicciData_undil hU hρ)
      (Theorem1.analyticOnNhd_homPot_undil hρ (analyticOnNhd_evalX f)) n⟩

/-- **Realization with exact ADM mass and literal moments** (`J₀ = 0`). -/
theorem realize_4d_exact {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 = 0)
    {M₀ : ℝ} (hM0 : M 0 = M₀ • unitTensor0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      RadialRicciData (ρ / 4) (undilMat ρ (gEv U)) (fun y => (undilMat ρ (gEv U) y)⁻¹)
        (Theorem1.undilSigma ρ U) ∧
      (∀ n, endMoment ρ U (undilPot ρ (evalX U.1)) n = M n ∧
        endMoment ρ U (undilPot ρ (evalX U.2)) n = J n) ∧
      ∃ Rext C : ℝ, 0 < Rext ∧ 0 ≤ C ∧
        ∃ αt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        ContDiffOn ℝ 3 αt (exterior Rext) ∧
        (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (undilMetric4 ρ U αt p) ∧ undilMetric4 ρ U αt p 0 0 < 0 ∧
          (∀ q : Fin 4 → ℝ, spat q = spat p → undilMetric4 ρ U αt q = undilMetric4 ρ U αt p) ∧
          ∀ μ ν, |undilMetric4 ρ U αt p μ ν - eta4 μ ν| ≤ C / eucR (spat p)) ∧
        (∀ y ∈ exterior Rext, ∀ u v,
          fderiv ℝ αt y u v - fderiv ℝ αt y v u = undilTwistPaper ρ U y u v) ∧
        Tendsto (admFlux (restMetric ρ U)) atTop (𝓝 M₀) := by
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, C, hR, hC, αt, hαt, hpt, htw, -, hadm⟩ :=
    constructed_end_adm_mass_eq_M0 hM hJ hFM hFJ hJ0 hM0
  refine ⟨ρ, hρ, U, hU, Theorem1.radialRicciData_undil hU hρ, fun n => ⟨?_, ?_⟩, Rext, C, hR, hC,
    αt, hαt, fun p hp => ?_, htw, hadm⟩
  · rw [(endMoment_undilPot hU hρ U.1 n).1, hjM n]
  · rw [(endMoment_undilPot hU hρ U.2 n).1, hjJ n]
  · obtain ⟨hric, hL, hη⟩ := hpt p hp
    refine ⟨hric, hL, ?_, fun q hq => by simp only [undilMetric4, stat4, hq], hη⟩
    show -undilV ρ U (spat p) < 0
    exact neg_lt_zero.2 (ernstV_pos _ _)

/-- **Theorem 1, full four-dimensional marked form.**

1. **Realization** (`J₀ = 0`): every factorial-class STF pair `(Mₙ, Jₙ)` with `M₀ = M₀ · 1` is the
   list of **literal iterative-STF** Geroch–Hansen moments `P^{STF}_n(0)` of eq. `(1.5)` of a
   real-analytic radial-gauge compact metric satisfying Lemma 9, whose four-dimensional end
   `g̃₄ = -Ṽ (dt̃ + α̃)² + Ṽ⁻¹ γ̃` is Ricci flat (literal inverse), Lorentzian, strictly stationary
   (`g̃₀₀ = -Ṽ < 0`, `t`-independent), asymptotically flat (`|g̃₄ - η₄| ≤ C/|ỹ|`), has the paper
   twist sign `dα̃ = -Ṽ⁻² ⋆ dω̃` and exact ADM mass `M₀`.
2. **NUT obstruction** (`J₀ ≠ 0`): the moments are still realized exactly, the outward twist flux
   tends to `8π J₀` and no `C¹` shift primitive exists on any exterior region.
3. **Uniqueness by the literal moments**: two analytic radial-gauge Einstein–Ernst solutions on a
   ball with equal literal moments coincide on that ball.
4. **Shifts** with the same `dα` and decay differ by an exact `df` with `|f(y)| ≤ K/‖y‖`.
5. **Flatness**: all literal moments vanish iff the solution is flat.
6. **Non-vacuity**: Kerr (`m > 0`, `a ≠ 0`) with literal moments `m (Mₙ^{Kerr}, Jₙ^{Kerr})(a)` and
   ADM mass `m`; the zero-mass orthogonal dipole with ADM mass `0`. -/
theorem theorem1_4d_full_marked :
    (∀ (M J : (n : ℕ) → Tensor n) (M₀ : ℝ), (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
      FactorialClass M → FactorialClass J → J 0 = 0 → M 0 = M₀ • unitTensor0 →
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
        RadialRicciData (ρ / 4) (undilMat ρ (gEv U)) (fun y => (undilMat ρ (gEv U) y)⁻¹)
          (Theorem1.undilSigma ρ U) ∧
        (∀ n, endMoment ρ U (undilPot ρ (evalX U.1)) n = M n ∧
          endMoment ρ U (undilPot ρ (evalX U.2)) n = J n) ∧
        ∃ Rext C : ℝ, 0 < Rext ∧ 0 ≤ C ∧
          ∃ αt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
          ContDiffOn ℝ 3 αt (exterior Rext) ∧
          (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
            (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
            IsLorentzian (undilMetric4 ρ U αt p) ∧ undilMetric4 ρ U αt p 0 0 < 0 ∧
            (∀ q : Fin 4 → ℝ, spat q = spat p → undilMetric4 ρ U αt q = undilMetric4 ρ U αt p) ∧
            ∀ μ ν, |undilMetric4 ρ U αt p μ ν - eta4 μ ν| ≤ C / eucR (spat p)) ∧
          (∀ y ∈ exterior Rext, ∀ u v,
            fderiv ℝ αt y u v - fderiv ℝ αt y v u = undilTwistPaper ρ U y u v) ∧
          Tendsto (admFlux (restMetric ρ U)) atTop (𝓝 M₀)) ∧
    (∀ (M J : (n : ℕ) → Tensor n) (J₀ : ℝ), (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
      FactorialClass M → FactorialClass J → J 0 = J₀ • unitTensor0 → J₀ ≠ 0 →
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
        (∀ n, endMoment ρ U (undilPot ρ (evalX U.1)) n = M n ∧
          endMoment ρ U (undilPot ρ (evalX U.2)) n = J n) ∧
        ∃ Rext : ℝ, 0 < Rext ∧
          Tendsto (fun R => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            fluxG (undilTwistPaper ρ U) R θ φ) atTop (𝓝 (8 * Real.pi * J₀)) ∧
          ∀ R₀ : ℝ, Rext ≤ R₀ →
            ¬ ∃ α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
              ContDiffOn ℝ 1 α (exterior R₀) ∧ ∀ y ∈ exterior R₀, ∀ u v,
                fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v) ∧
    (∀ (r : ℝ) (g₁ g₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
        (uM₁ uJ₁ uM₂ uJ₂ : (Fin 3 → ℝ) → ℝ), 0 < r →
      IsRadialEESolution r g₁ uM₁ uJ₁ → IsRadialEESolution r g₂ uM₂ uJ₂ →
      (∀ n, atZero (ghTensorSTF g₁ (fun y => (g₁ y)⁻¹) uM₁ n) =
        atZero (ghTensorSTF g₂ (fun y => (g₂ y)⁻¹) uM₂ n)) →
      (∀ n, atZero (ghTensorSTF g₁ (fun y => (g₁ y)⁻¹) uJ₁ n) =
        atZero (ghTensorSTF g₂ (fun y => (g₂ y)⁻¹) uJ₂ n)) →
      ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g₁ x = g₂ x ∧ uM₁ x = uM₂ x ∧ uJ₁ x = uJ₂ x) ∧
    (∀ (α₁ α₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (R₀ K : ℝ),
      0 < R₀ → 0 ≤ K → ContDiffOn ℝ 1 α₁ (exterior R₀) → ContDiffOn ℝ 1 α₂ (exterior R₀) →
      (∀ y ∈ exterior R₀, ∀ u v,
        fderiv ℝ α₁ y u v - fderiv ℝ α₁ y v u = fderiv ℝ α₂ y u v - fderiv ℝ α₂ y v u) →
      (∀ y ∈ exterior R₀, ‖α₁ y - α₂ y‖ ≤ K / ‖y‖ ^ 2) →
      (∀ y ∈ exterior R₀, ‖fderiv ℝ α₁ y - fderiv ℝ α₂ y‖ ≤ K / ‖y‖ ^ 3) →
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ∀ y ∈ exterior R₀,
        HasFDerivAt f (α₁ y - α₂ y) y ∧ |f y| ≤ K / ‖y‖) ∧
    (∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ), 0 < r →
      IsRadialEESolution r g uM uJ →
      ((∀ n, atZero (ghTensorSTF g (fun y => (g y)⁻¹) uM n) = 0 ∧
          atZero (ghTensorSTF g (fun y => (g y)⁻¹) uJ n) = 0) ↔
        ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g x = 1 ∧ uM x = 0 ∧ uJ x = 0)) ∧
    (∀ m a : ℝ, 0 < m → a ≠ 0 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, endMoment ρ U (undilPot ρ (evalX U.1)) n = kerrMm m a n ∧
        endMoment ρ U (undilPot ρ (evalX U.2)) n = kerrJm m a n) ∧
      ∃ Rext : ℝ, 0 < Rext ∧
        ∃ αt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (undilMetric4 ρ U αt p)) ∧
        Tendsto (admFlux (restMetric ρ U)) atTop (𝓝 m)) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, endMoment ρ U (undilPot ρ (evalX U.1)) n = dipoleM n ∧
        endMoment ρ U (undilPot ρ (evalX U.2)) n = dipoleJ n) ∧
      ∃ Rext : ℝ, 0 < Rext ∧
        ∃ αt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (undilMetric4 ρ U αt p)) ∧
        Tendsto (admFlux (restMetric ρ U)) atTop (𝓝 0)) := by
  -- the literal moments of a radial Einstein–Ernst solution are its STF jets
  have hconv : ∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ),
      0 < r → IsRadialEESolution r g uM uJ → ∀ n,
        atZero (ghTensorSTF g (fun y => (g y)⁻¹) uM n) = stfProj n (taylorTensor n uM) ∧
        atZero (ghTensorSTF g (fun y => (g y)⁻¹) uJ n) = stfProj n (taylorTensor n uJ) :=
    fun r g uM uJ hr h n => ⟨(ghTensorSTF_of_isRadialEESolution h hr h.analytic_uM n).1,
      (ghTensorSTF_of_isRadialEESolution h hr h.analytic_uJ n).1⟩
  obtain ⟨-, hconvGH, -, hflat⟩ := Theorem1.theorem1_marked_classification
  refine ⟨fun M J M₀ hM hJ hFM hFJ hJ0 hM0 => realize_4d_exact hM hJ hFM hFJ hJ0 hM0, ?_, ?_,
    fun α₁ α₂ R₀ K hR₀ hK h₁ h₂ hd hdec hdec' =>
      shift_unique_up_to_exact hR₀ hK h₁ h₂ hd hdec hdec', ?_, ?_, ?_⟩
  · -- the NUT obstruction with literal moments
    intro M J J₀ hM hJ hFM hFJ hJ0 hJ0'
    obtain ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, K, hR, -, -, hflux, hno⟩ :=
      prescribed_moments_nut_obstruction_exact hM hJ hFM hFJ hJ0 hJ0'
    refine ⟨ρ, hρ, U, hU, fun n => ⟨?_, ?_⟩, Rext, hR, hflux, hno⟩
    · rw [(endMoment_undilPot hU hρ U.1 n).1, hjM n]
    · rw [(endMoment_undilPot hU hρ U.2 n).1, hjJ n]
  · -- uniqueness by the literal moments
    intro r g₁ g₂ uM₁ uJ₁ uM₂ uJ₂ hr h₁ h₂ hM hJ
    refine analytic_radial_solution_unique h₁ h₂ (fun n => ?_) (fun n => ?_)
    · rw [← (hconv r g₁ uM₁ uJ₁ hr h₁ n).1, ← (hconv r g₂ uM₂ uJ₂ hr h₂ n).1, hM n]
    · rw [← (hconv r g₁ uM₁ uJ₁ hr h₁ n).2, ← (hconv r g₂ uM₂ uJ₂ hr h₂ n).2, hJ n]
  · -- flatness
    intro r g uM uJ hr h
    rw [← hflat r g uM uJ hr h]
    refine forall_congr' fun n => ?_
    rw [(hconv r g uM uJ hr h n).1, (hconv r g uM uJ hr h n).2,
      ← (hconvGH r g uM uJ hr h).1 n |>.1, ← (hconvGH r g uM uJ hr h).1 n |>.2.1]
  · -- Kerr
    intro m a hm ha
    obtain ⟨hM, hJ, hFM, hFJ, hMm0, -, hJm0, -⟩ := kerr_stationary_end_witness hm ha
    obtain ⟨ρ, hρ, U, hU, -, hmom, Rext, C, hR, -, αt, -, hpt, -, hadm⟩ :=
      realize_4d_exact hM hJ hFM hFJ hJm0 hMm0
    exact ⟨ρ, hρ, U, hU, hmom, Rext, hR, αt, fun p hp => ⟨(hpt p hp).1, (hpt p hp).2.1⟩, hadm⟩
  · -- the zero-mass orthogonal dipole
    obtain ⟨hM, hJ, hFM, hFJ, hM0, hJ0, -⟩ := zero_mass_orthogonal_dipole_witness
    obtain ⟨ρ, hρ, U, hU, -, hmom, Rext, C, hR, -, αt, -, hpt, -, hadm⟩ :=
      realize_4d_exact hM hJ hFM hFJ hJ0 (M₀ := 0) (by rw [hM0, zero_smul])
    exact ⟨ρ, hρ, U, hU, hmom, Rext, hR, αt, fun p hp => ⟨(hpt p hp).1, (hpt p hp).2.1⟩, hadm⟩

end Assembly

/-! ### Canonical origin centering -/

section Centering

/-- The rank cast `Tensor (ℓ + 1) → Tensor (1 + ℓ)`. -/
abbrev castS (ℓ : ℕ) : Tensor (ℓ + 1) → Tensor (1 + ℓ) := castT (Nat.add_comm ℓ 1)

/-- **The rank-`(ℓ+1)` moments after the origin change `dκ(i) = v`** (integrated `(eq:trans)`):
`P_{ℓ+1}(v) = P_{ℓ+1} - a_{ℓ+1} (STF(v ⊗ M_ℓ), STF(v ⊗ J_ℓ))`. -/
noncomputable def shiftedNext (M J : (n : ℕ) → Tensor n) (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    Tensor (1 + ℓ) × Tensor (1 + ℓ) :=
  (castS ℓ (M (ℓ + 1)) - ghCoef (ℓ + 1) • vecMulL (M ℓ) v,
    castS ℓ (J (ℓ + 1)) - ghCoef (ℓ + 1) • vecMulL (J ℓ) v)

/-- **The centering condition `(1.7)`** `M_ℓ^I M_{ℓ+1, I a} + J_ℓ^I J_{ℓ+1, I a} = 0` (for every
`a`) on the shifted moments. -/
def IsCentered (M J : (n : ℕ) → Tensor n) (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ a : Fin 3, ∑ I : Fin ℓ → Fin 3,
    (M ℓ I * (shiftedNext M J ℓ v).1 (Fin.append (fun _ : Fin 1 => a) I) +
      J ℓ I * (shiftedNext M J ℓ v).2 (Fin.append (fun _ : Fin 1 => a) I)) = 0

theorem ghCoef_succ_ne_zero (ℓ : ℕ) : ghCoef (ℓ + 1) ≠ 0 := by
  have h : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  unfold ghCoef
  push_cast
  have : (0 : ℝ) < ((ℓ : ℝ) + 1) * (2 * ((ℓ : ℝ) + 1) - 1) / 2 := by
    apply div_pos _ two_pos
    exact mul_pos (by linarith) (by linarith)
  exact this.ne'

/-- `⟨STF(u ⊗ A), T⟩ = uᵃ A^I T_{a I}` for an STF tensor `T`. -/
theorem inner_vecMulL {ℓ : ℕ} (A : Tensor ℓ) (u : EuclideanSpace ℝ (Fin 3)) {T : Tensor (1 + ℓ)}
    (hT : T ∈ stf (1 + ℓ)) :
    inner ℝ (vecMulL A u) T =
      ∑ a, u a * ∑ I : Fin ℓ → Fin 3, A I * T (Fin.append (fun _ : Fin 1 => a) I) := by
  show inner ℝ (stfProj (1 + ℓ) (tprod (vecToTensor1 u) A)) T = _
  rw [inner_stfProj, stfProj_of_mem hT, tensor_inner_eq, sum_split, sum_fun_fin_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [tprod_apply, vecToTensor1]
  ring

theorem shiftedNext_mem {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    (shiftedNext M J ℓ v).1 ∈ stf (1 + ℓ) ∧ (shiftedNext M J ℓ v).2 ∈ stf (1 + ℓ) :=
  ⟨sub_mem (castT_mem _ (hM _)) (Submodule.smul_mem _ _ (stfMul_mem _ _)),
    sub_mem (castT_mem _ (hJ _)) (Submodule.smul_mem _ _ (stfMul_mem _ _))⟩

theorem centeringMap_eq {ℓ : ℕ} (A B : Tensor ℓ) (u : EuclideanSpace ℝ (Fin 3)) :
    centeringMap A B u = WithLp.toLp 2 (vecMulL A u, vecMulL B u) := rfl

/-- The inner product of the centering map with the shifted moments. -/
theorem inner_centeringMap_shifted {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (ℓ : ℕ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (centeringMap (M ℓ) (J ℓ) u) (WithLp.toLp 2 (shiftedNext M J ℓ v)) =
      ∑ a, u a * ∑ I : Fin ℓ → Fin 3,
        (M ℓ I * (shiftedNext M J ℓ v).1 (Fin.append (fun _ : Fin 1 => a) I) +
          J ℓ I * (shiftedNext M J ℓ v).2 (Fin.append (fun _ : Fin 1 => a) I)) := by
  obtain ⟨h1, h2⟩ := shiftedNext_mem hM hJ ℓ v
  rw [centeringMap_eq, WithLp.prod_inner_apply]
  rw [inner_vecMulL _ _ h1, inner_vecMulL _ _ h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]

theorem isCentered_iff_inner {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    IsCentered M J ℓ v ↔ ∀ u, inner ℝ (centeringMap (M ℓ) (J ℓ) u)
      (WithLp.toLp 2 (shiftedNext M J ℓ v)) = 0 := by
  simp only [inner_centeringMap_shifted hM hJ]
  constructor
  · intro h u
    simp [IsCentered] at h
    simp [h]
  · intro h a
    have := h (EuclideanSpace.single a 1)
    simpa [PiLp.single_apply] using this

theorem shiftedNext_eq (M J : (n : ℕ) → Tensor n) (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (shiftedNext M J ℓ v) =
      WithLp.toLp 2 (castS ℓ (M (ℓ + 1)), castS ℓ (J (ℓ + 1))) -
        ghCoef (ℓ + 1) • centeringMap (M ℓ) (J ℓ) v := by
  rfl

/-- **Canonical origin centering.** For every nonzero list of STF moments with least occupied
rank `ℓ`, the shift map `v ↦ (STF(v ⊗ M_ℓ), STF(v ⊗ J_ℓ))` is injective and there is a **unique**
origin change `v` after which the moments satisfy the centering condition `(1.7)`. -/
theorem theorem1_origin_centering {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hne : ∃ n, M n ≠ 0 ∨ J n ≠ 0) :
    ∃ ℓ, (M ℓ ≠ 0 ∨ J ℓ ≠ 0) ∧ (∀ k < ℓ, M k = 0 ∧ J k = 0) ∧
      Function.Injective (centeringMap (M ℓ) (J ℓ)) ∧ ∃! v, IsCentered M J ℓ v := by
  classical
  set ℓ := Nat.find hne with hℓ
  have hℓne : M ℓ ≠ 0 ∨ J ℓ ≠ 0 := Nat.find_spec hne
  refine ⟨ℓ, hℓne, fun k hk => ?_, centeringMap_injective (hM ℓ) (hJ ℓ) hℓne, ?_⟩
  · have := Nat.find_min hne hk
    push Not at this
    exact this
  · obtain ⟨v, hv, huniq⟩ := unique_origin_centering_general_rank (hM ℓ) (hJ ℓ) hℓne
      (ghCoef (ℓ + 1)) (ghCoef_succ_ne_zero ℓ)
      (WithLp.toLp 2 (castS ℓ (M (ℓ + 1)), castS ℓ (J (ℓ + 1))))
    refine ⟨v, (isCentered_iff_inner hM hJ ℓ v).2 fun u => by rw [shiftedNext_eq]; exact hv u,
      fun w hw => huniq w fun u => ?_⟩
    rw [← shiftedNext_eq]
    exact (isCentered_iff_inner hM hJ ℓ w).1 hw u

end Centering

/-! ### `O(3) × {±1}` covariance -/

section Covariance

variable {O : Matrix (Fin 3) (Fin 3) ℝ}

/-- The action of `O ∈ O(3)` on vectors of `E₀`. -/
noncomputable def rotE (O : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (O *ᵥ fun i => v i)

/-- `Mₙ ↦ O^* Mₙ`. -/
noncomputable def actM (O : Matrix (Fin 3) (Fin 3) ℝ) (M : (n : ℕ) → Tensor n) :
    (n : ℕ) → Tensor n :=
  fun n => rot Oᵀ (M n)

/-- `Jₙ ↦ ε_t (det O) O^* Jₙ`. -/
noncomputable def actJ (O : Matrix (Fin 3) (Fin 3) ℝ) (εt : ℝ) (J : (n : ℕ) → Tensor n) :
    (n : ℕ) → Tensor n :=
  fun n => (εt * O.det) • rot Oᵀ (J n)

theorem orth_transpose (hO : Oᵀ * O = 1) : Oᵀᵀ * Oᵀ = 1 := by
  rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hO

theorem abs_sign_det (hO : Oᵀ * O = 1) {εt : ℝ} (hε : εt = 1 ∨ εt = -1) :
    |εt * O.det| = 1 := by
  have hd : O.det * O.det = 1 := by
    have := congrArg Matrix.det hO
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hd' : |O.det| = 1 := by
    have h2 : |O.det| * |O.det| = 1 := by rw [← abs_mul, hd, abs_one]
    nlinarith [abs_nonneg O.det]
  rcases hε with rfl | rfl <;> simp [hd']

theorem sq_sign_det (hO : Oᵀ * O = 1) {εt : ℝ} (hε : εt = 1 ∨ εt = -1) :
    (εt * O.det) * (εt * O.det) = 1 := by
  have h := abs_sign_det hO hε
  rw [← abs_mul_self, abs_mul, h, one_mul]

theorem rot_smul (A : Matrix (Fin 3) (Fin 3) ℝ) {m : ℕ} (c : ℝ) (T : Tensor m) :
    rot A (c • T) = c • rot A T := by
  ext i
  simp only [rot_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem castT_rot (A : Matrix (Fin 3) (Fin 3) ℝ) {p q : ℕ} (h : p = q) (T : Tensor p) :
    castT h (rot A T) = rot A (castT h T) := by
  subst h
  simp

theorem rot_rotE (hO : Oᵀ * O = 1) (u : EuclideanSpace ℝ (Fin 3)) :
    rot Oᵀ (vecToTensor1 (rotE O u)) = vecToTensor1 u := by
  rw [rot_vecToTensor1]
  congr 1
  ext i
  simp only [rotE, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

theorem vecMulL_rot (hO : Oᵀ * O = 1) {ℓ : ℕ} (A : Tensor ℓ) (u : EuclideanSpace ℝ (Fin 3)) :
    vecMulL (rot Oᵀ A) u = rot Oᵀ (vecMulL A (rotE O u)) := by
  show stfMul (vecToTensor1 u) (rot Oᵀ A) = rot Oᵀ (stfMul (vecToTensor1 (rotE O u)) A)
  rw [rot_stfMul Oᵀ (orth_transpose hO), rot_rotE hO]

theorem vecMulL_smul {ℓ : ℕ} (c : ℝ) (A : Tensor ℓ) (u : EuclideanSpace ℝ (Fin 3)) :
    vecMulL (c • A) u = c • vecMulL A u :=
  stfMul_smulR _ _ _

theorem shiftedNext_act (hO : Oᵀ * O = 1) (εt : ℝ) (M J : (n : ℕ) → Tensor n) (ℓ : ℕ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    shiftedNext (actM O M) (actJ O εt J) ℓ v =
      (rot Oᵀ (shiftedNext M J ℓ (rotE O v)).1,
        (εt * O.det) • rot Oᵀ (shiftedNext M J ℓ (rotE O v)).2) := by
  simp only [shiftedNext, actM, actJ, castS, vecMulL_smul, vecMulL_rot hO, castT_smul, castT_rot,
    rot_sub, rot_smul]
  refine Prod.ext rfl ?_
  simp only
  module

theorem actM_mem (hO : Oᵀ * O = 1) {M : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n) (n : ℕ) :
    actM O M n ∈ stf n :=
  rot_mem_stf Oᵀ (orth_transpose hO) (hM n)

theorem actJ_mem (hO : Oᵀ * O = 1) (εt : ℝ) {J : (n : ℕ) → Tensor n} (hJ : ∀ n, J n ∈ stf n)
    (n : ℕ) : actJ O εt J n ∈ stf n :=
  Submodule.smul_mem _ _ (rot_mem_stf Oᵀ (orth_transpose hO) (hJ n))

theorem inner_act (hO : Oᵀ * O = 1) {εt : ℝ} (hε : εt = 1 ∨ εt = -1) (M J : (n : ℕ) → Tensor n)
    (ℓ : ℕ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (centeringMap (actM O M ℓ) (actJ O εt J ℓ) u)
        (WithLp.toLp 2 (shiftedNext (actM O M) (actJ O εt J) ℓ v)) =
      inner ℝ (centeringMap (M ℓ) (J ℓ) (rotE O u))
        (WithLp.toLp 2 (shiftedNext M J ℓ (rotE O v))) := by
  have hR := orth_transpose hO
  rw [centeringMap_eq, centeringMap_eq, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    shiftedNext_act hO]
  simp only [actM, actJ, vecMulL_smul, vecMulL_rot hO, real_inner_smul_left,
    real_inner_smul_right, rot_inner Oᵀ hR]
  rw [← mul_assoc, mul_comm (εt * O.det), sq_sign_det hO hε, one_mul]

theorem rotE_rotE_transpose (hO : Oᵀ * O = 1) (w : EuclideanSpace ℝ (Fin 3)) :
    rotE O (rotE Oᵀ w) = w := by
  have h : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  ext i
  simp [rotE, Matrix.mulVec_mulVec, h]

theorem rotE_transpose_rotE (hO : Oᵀ * O = 1) (w : EuclideanSpace ℝ (Fin 3)) :
    rotE Oᵀ (rotE O w) = w := by
  ext i
  simp [rotE, Matrix.mulVec_mulVec, hO]

/-- **The centering condition is `O(3) × {±1}`-equivariant**: `v` centers the transformed list iff
`O v` centers the original one. -/
theorem isCentered_act (hO : Oᵀ * O = 1) {εt : ℝ} (hε : εt = 1 ∨ εt = -1)
    {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n) (hJ : ∀ n, J n ∈ stf n) (ℓ : ℕ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    IsCentered (actM O M) (actJ O εt J) ℓ v ↔ IsCentered M J ℓ (rotE O v) := by
  rw [isCentered_iff_inner (actM_mem hO hM) (actJ_mem hO εt hJ),
    isCentered_iff_inner hM hJ]
  simp only [inner_act hO hε]
  constructor
  · intro h w
    have := h (rotE Oᵀ w)
    rwa [rotE_rotE_transpose hO] at this
  · intro h u
    exact h _

end Covariance

/-! ### The rotated and time-reversed compact data -/

section RotatedData

variable {O : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ} {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
  {σ : (Fin 3 → ℝ) → ℝ}

/-- The pulled-back compact metric `Oᵀ g(O x) O` (spatial pullback by `x ↦ O x`). -/
noncomputable def rotMat (O : Matrix (Fin 3) (Fin 3) ℝ)
    (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Oᵀ * g (O *ᵥ x) * O

/-- Its inverse field `O⁻¹ g⁻¹(O x) O⁻ᵀ`. -/
noncomputable def rotInv (O : Matrix (Fin 3) (Fin 3) ℝ)
    (gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  O⁻¹ * gi (O *ᵥ x) * O⁻¹ᵀ

theorem abs_orth_entry_le (hO : Oᵀ * O = 1) (i j : Fin 3) : |O i j| ≤ 1 := by
  have h := congrFun (congrFun hO j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have hsq : O i j ^ 2 ≤ 1 := by
    rw [← h, sq]
    exact Finset.single_le_sum (f := fun k => O k j * O k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [← abs_one, ← sq_le_sq]
  simpa using hsq

theorem norm_mulVec_le (hO : Oᵀ * O = 1) (x : Fin 3 → ℝ) : ‖O *ᵥ x‖ ≤ 3 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j, O i j * x j| ≤ ∑ j, |O i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        calc |O i j| * |x j| ≤ 1 * ‖x‖ :=
              mul_le_mul (abs_orth_entry_le hO i j) (norm_le_pi_norm x j) (abs_nonneg _)
                zero_le_one
          _ = ‖x‖ := one_mul _
    _ = 3 * ‖x‖ := by simp

theorem mulVec_mem_ball (hO : Oᵀ * O = 1) {x : Fin 3 → ℝ}
    (hx : x ∈ Metric.ball (0 : Fin 3 → ℝ) (r / 3)) : O *ᵥ x ∈ Metric.ball (0 : Fin 3 → ℝ) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  linarith [norm_mulVec_le hO x]

theorem sqR_orth (hO : Oᵀ * O = 1) (x : Fin 3 → ℝ) : sqR (O *ᵥ x) = sqR x := by
  rw [sqR_eq_dot, sqR_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

theorem analyticAt_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    AnalyticAt ℝ (fun y : Fin 3 → ℝ => A *ᵥ y) x :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).analyticAt x

theorem metricC3_of_radialRicciData (h : RadialRicciData r g gi σ) {y : Fin 3 → ℝ}
    (hy : y ∈ Metric.ball (0 : Fin 3 → ℝ) r) : MetricC3 g gi y where
  smooth a b := (h.analytic_g a b y hy).contDiffAt
  smoothInv a b := (h.analytic_gi a b y hy).contDiffAt
  inv := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) h.inv
  symm := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) h.symm

/-- **Spatial orthogonal pullback preserves the hypotheses of Lemma 9** (on `B(0, r/3)`, the sup-norm
ball being mapped into `B(0, r)`). -/
theorem radialRicciData_rot (hO : Oᵀ * O = 1) (h : RadialRicciData r g gi σ) :
    RadialRicciData (r / 3) (rotMat O g) (rotInv O gi) (fun x => σ (O *ᵥ x)) := by
  have hOi : O⁻¹ = Oᵀ := Matrix.inv_eq_left_inv hO
  have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hgA : ∀ a b x, x ∈ Metric.ball (0 : Fin 3 → ℝ) (r / 3) →
      AnalyticAt ℝ (fun y => g (O *ᵥ y) a b) x := fun a b x hx =>
    (h.analytic_g a b _ (mulVec_mem_ball hO hx)).comp (analyticAt_mulVec O x)
  have hgiA : ∀ a b x, x ∈ Metric.ball (0 : Fin 3 → ℝ) (r / 3) →
      AnalyticAt ℝ (fun y => gi (O *ᵥ y) a b) x := fun a b x hx =>
    (h.analytic_gi a b _ (mulVec_mem_ball hO hx)).comp (analyticAt_mulVec O x)
  exact
  { pos := by have := h.pos; positivity
    analytic_g := fun a b x hx => by
      show AnalyticAt ℝ (fun y => (Oᵀ * g (O *ᵥ y) * O) a b) x
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun j _ => (Finset.analyticAt_fun_sum _ fun k _ =>
        analyticAt_const.mul (hgA k j x hx)).mul analyticAt_const
    analytic_gi := fun a b x hx => by
      show AnalyticAt ℝ (fun y => (O⁻¹ * gi (O *ᵥ y) * O⁻¹ᵀ) a b) x
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun j _ => (Finset.analyticAt_fun_sum _ fun k _ =>
        analyticAt_const.mul (hgiA k j x hx)).mul analyticAt_const
    inv := fun x hx => by
      have hm := mulVec_mem_ball hO hx
      simp only [rotMat, rotInv, hOi, Matrix.transpose_transpose]
      calc Oᵀ * g (O *ᵥ x) * O * (Oᵀ * gi (O *ᵥ x) * O)
          = Oᵀ * (g (O *ᵥ x) * (O * Oᵀ) * gi (O *ᵥ x)) * O := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hOOt, Matrix.mul_one, h.inv _ hm, Matrix.mul_one, hO]
    symm := fun x hx => by
      simp only [rotMat, Matrix.transpose_mul, Matrix.transpose_transpose,
        h.symm _ (mulVec_mem_ball hO hx), Matrix.mul_assoc]
    gauge := fun x hx => by
      show (Oᵀ * g (O *ᵥ x) * O) *ᵥ x = x
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.gauge _ (mulVec_mem_ball hO hx),
        Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
    analytic_σ := h.analytic_σ.comp_of_eq (analyticAt_mulVec O 0) (by simp)
    ricci_radial := fun x hx => by
      have hm := mulVec_mem_ball hO hx
      have hdet : IsUnit O.det := Matrix.isUnit_det_of_left_inverse hO
      have key : ∀ b d, ricci (rotMat O g) (rotInv O gi) b d x =
          ∑ l, ∑ j, O l b * O j d * ricci g gi l j (O *ᵥ x) := fun b d =>
        ricci_linear_pull hdet (metricC3_of_radialRicciData h hm) b d
      rw [← sqR_orth hO x, ← h.ricci_radial _ hm]
      simp only [key, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => enter [2, a]; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      conv_lhs => enter [2, a]; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring }

/-- **Taylor tensors under a linear change of variables**: `∂ⁿ(φ ∘ A)(0) = (Aᵀ)^{⊗n} ∂ⁿ φ(0)`. -/
theorem taylorTensor_comp_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : AnalyticAt ℝ φ 0) (n : ℕ) :
    taylorTensor n (fun x => φ (A *ᵥ x)) = rot Aᵀ (taylorTensor n φ) := by
  have hφA : AnalyticAt ℝ (fun x => φ (A *ᵥ x)) 0 :=
    hφ.comp_of_eq (analyticAt_mulVec A 0) (by simp)
  refine eq_of_diag (Unrestricted.isSymm_taylorTensor hφA n)
    (rot_isSymm _ (Unrestricted.isSymm_taylorTensor hφ n)) fun v => ?_
  rw [tensorML_taylorTensor_ray hφA, tensorML_diag_eq_eval, ← symT_eq_eval, symT_rot,
    Matrix.transpose_transpose, symT_eq_eval, ← tensorML_diag_eq_eval,
    tensorML_taylorTensor_ray hφ]
  congr 1
  funext t
  rw [Matrix.mulVec_smul]

theorem taylorTensor_const_mul (c : ℝ) {φ : (Fin 3 → ℝ) → ℝ} (hφ : AnalyticAt ℝ φ 0) (n : ℕ) :
    taylorTensor n (fun x => c * φ x) = c • taylorTensor n φ := by
  have h := taylorTensor_sub_smul (F := fun _ => (0 : ℝ)) analyticAt_const hφ (-c) n
  have e : (fun x => (0 : ℝ) - -c * φ x) = fun x => c * φ x := funext fun x => by ring
  rw [e] at h
  rw [h, show (fun _ : Fin 3 → ℝ => (0 : ℝ)) = 0 from rfl, taylorTensor_zero_fun]
  simp

/-- **The literal moments of the rotated, rescaled potential** `c φ(O x)` with the pulled-back
metric are `c O^* P^{STF}_n(0)`. -/
theorem ghTensorSTF_rot (hO : Oᵀ * O = 1) (h : RadialRicciData r g gi σ) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (c : ℝ) (n : ℕ) :
    atZero (ghTensorSTF (rotMat O g) (rotInv O gi) (fun x => c * φ (O *ᵥ x)) n) =
      c • rot Oᵀ (atZero (ghTensorSTF g gi φ n)) := by
  have hφ0 : AnalyticAt ℝ φ 0 := hφ 0 h.zero_mem
  have hrot : AnalyticOnNhd ℝ (fun x => c * φ (O *ᵥ x)) (Metric.ball 0 (r / 3)) :=
    fun x hx => analyticAt_const.mul ((hφ _ (mulVec_mem_ball hO hx)).comp (analyticAt_mulVec O x))
  rw [ghTensorSTF_at_zero_eq_stf_taylor (radialRicciData_rot hO h) hrot,
    ghTensorSTF_at_zero_eq_stf_taylor h hφ,
    taylorTensor_const_mul c (φ := fun x => φ (O *ᵥ x))
      (hφ0.comp_of_eq (analyticAt_mulVec O 0) (by simp)),
    taylorTensor_comp_mulVec O hφ0, map_smul, ← rot_stfProj Oᵀ (orth_transpose hO)]

end RotatedData

/-! ### Spatial orthogonal pullback and time reversal of the four-dimensional end -/

section FourD

variable {O : Matrix (Fin 3) (Fin 3) ℝ} {εt : ℝ}

/-- The linear map `(t, y) ↦ (ε_t t, O y)` of spacetime. -/
noncomputable def A4 (εt : ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  blk4 εt 0 O

theorem spat_A4 (p : Fin 4 → ℝ) : spat (A4 εt O *ᵥ p) = O *ᵥ spat p := by
  funext i
  fin_cases i <;>
    simp [A4, blk4, spat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]

theorem A4_col_zero (μ : Fin 4) : A4 εt O μ 0 = if μ = 0 then εt else 0 := by
  fin_cases μ <;> simp [A4, blk4]

theorem A4_transpose_mul (hO : Oᵀ * O = 1) (hε : εt = 1 ∨ εt = -1) :
    (A4 εt O)ᵀ * A4 εt O = 1 := by
  have hε2 : εt * εt = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h' : ∀ i j, O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    have := congrFun (congrFun hO i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have e00 := h' 0 0; have e01 := h' 0 1; have e02 := h' 0 2
  have e10 := h' 1 0; have e11 := h' 1 1; have e12 := h' 1 2
  have e20 := h' 2 0; have e21 := h' 2 1; have e22 := h' 2 2
  simp only [Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.one_apply_ne] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [A4, blk4, Matrix.mul_apply, Fin.sum_univ_four, hε2] <;>
    linarith

theorem isUnit_det_A4 (hO : Oᵀ * O = 1) (hε : εt = 1 ∨ εt = -1) : IsUnit (A4 εt O).det :=
  Matrix.isUnit_det_of_left_inverse (A4_transpose_mul hO hε)

theorem eucR_orth (hO : Oᵀ * O = 1) (y : Fin 3 → ℝ) : eucR (O *ᵥ y) = eucR y := by
  simp only [eucR, radS_eq_sqR, sqR_orth hO]

theorem quad_congr (A G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    x ⬝ᵥ ((Aᵀ * G * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (G *ᵥ (A *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- **Congruence preserves the Lorentzian signature.** -/
theorem isLorentzian_congr {G A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsUnit A.det)
    (hG : IsLorentzian G) : IsLorentzian (Aᵀ * G * A) := by
  obtain ⟨hs, ⟨t, ht⟩, L, hL⟩ := hG
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
    Matrix.mul_assoc], ⟨A⁻¹ *ᵥ t, ?_⟩, (Matrix.toLin' A⁻¹) ∘ₗ L, fun u hu => ?_⟩
  · rw [quad_congr, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
    exact ht
  · rw [LinearMap.comp_apply, Matrix.toLin'_apply, quad_congr, Matrix.mulVec_mulVec, hAA,
      Matrix.one_mulVec]
    exact hL u hu

theorem metricC3_comp_smul {n : ℕ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    {x : Fin n → ℝ} (h : MetricC3 g gi (s • x)) :
    MetricC3 (fun z => g (s • z)) (fun z => gi (s • z)) x where
  smooth a b := (h.smooth a b).comp x (contDiff_const_smul s).contDiffAt
  smoothInv a b := (h.smoothInv a b).comp x (contDiff_const_smul s).contDiffAt
  inv := ((continuous_const_smul s).tendsto x).eventually h.inv
  symm := ((continuous_const_smul s).tendsto x).eventually h.symm

/-- The undilated end is a `C³` metric field with its literal inverse beyond `max(R, 4/ρ)`. -/
theorem metricC3_undilMetric4 {U : Pot2} {ρ : ℝ} (hU : ‖U‖ ≤ delta0) (hρ : 0 < ρ)
    {αt : E3 → E3 →L[ℝ] ℝ} {Rext : ℝ} (hαt : ContDiffOn ℝ 3 αt (exterior Rext))
    {p : Fin 4 → ℝ} (hp : max Rext (4 / ρ) < eucR (spat p)) :
    MetricC3 (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) p := by
  set α' : E3 → E3 →L[ℝ] ℝ := fun y => αt (ρ⁻¹ • y) with hα'
  have hsh : undilShift ρ α' = αt := funext fun y => by
    simp only [undilShift, hα', smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hm := undilMetric4_eq U hρ α'
  rw [hsh] at hm
  set R := max (ρ * Rext) 4 with hRdef
  have hα'R : ContDiffOn ℝ 3 α' (exterior R) := by
    refine hαt.comp (contDiff_const_smul ρ⁻¹).contDiffOn fun y hy => ?_
    show Rext < ‖ρ⁻¹ • y‖
    have hy' : max (ρ * Rext) 4 < ‖y‖ := hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), inv_mul_eq_div,
      lt_div_iff₀ hρ, mul_comm]
    exact (le_max_left _ _).trans_lt hy'
  have hpR : R < eucR (spat (ρ • p)) := by
    rw [eucR_spat_smul hρ]
    have h1 : Rext < eucR (spat p) := (le_max_left _ _).trans_lt hp
    have h2 : 4 / ρ < eucR (spat p) := (le_max_right _ _).trans_lt hp
    refine max_lt (by nlinarith) ?_
    rw [div_lt_iff₀ hρ] at h2
    linarith
  have hC := metricC3_vacuumMetric4 hU (le_max_right _ _) hα'R hpR
  rw [hm]
  exact metricC3_comp_smul hC

/-- **The pulled-back four-metric** `A4ᵀ g̃₄(A4 p) A4` of `(t̃, ỹ) ↦ (ε_t t̃, O ỹ)`. -/
noncomputable def pullMetric4 (εt : ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (A4 εt O)ᵀ * G (A4 εt O *ᵥ p) * A4 εt O

/-- Its inverse field. -/
noncomputable def pullInv4 (εt : ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (A4 εt O)⁻¹ * (G (A4 εt O *ᵥ p))⁻¹ * (A4 εt O)⁻¹ᵀ

/-- **Spatial orthogonal pullback and time reversal of the constructed end.** For `O ∈ O(3)` and
`ε_t = ±1`, the pullback of the undilated vacuum end by `(t̃, ỹ) ↦ (ε_t t̃, O ỹ)` is Ricci flat
(with the pulled-back inverse), Lorentzian, stationary and strictly stationary beyond a radius. -/
theorem pullMetric4_vacuum {U : Pot2} {ρ : ℝ} (hU : ‖U‖ ≤ delta0) (hρ : 0 < ρ)
    {αt : E3 → E3 →L[ℝ] ℝ} {Rext : ℝ} (hαt : ContDiffOn ℝ 3 αt (exterior Rext))
    (hvac : ∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
      (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
      IsLorentzian (undilMetric4 ρ U αt p))
    (hO : Oᵀ * O = 1) (hε : εt = 1 ∨ εt = -1) {p : Fin 4 → ℝ}
    (hp : max Rext (4 / ρ) < eucR (spat p)) :
    (∀ μ ν, ricci (pullMetric4 εt O (undilMetric4 ρ U αt))
        (pullInv4 εt O (undilMetric4 ρ U αt)) μ ν p = 0) ∧
      IsLorentzian (pullMetric4 εt O (undilMetric4 ρ U αt) p) ∧
      pullMetric4 εt O (undilMetric4 ρ U αt) p 0 0 < 0 ∧
      ∀ q : Fin 4 → ℝ, spat q = spat p →
        pullMetric4 εt O (undilMetric4 ρ U αt) q = pullMetric4 εt O (undilMetric4 ρ U αt) p := by
  have hA := isUnit_det_A4 hO hε
  have hAp : eucR (spat (A4 εt O *ᵥ p)) = eucR (spat p) := by rw [spat_A4, eucR_orth hO]
  have hp' : max Rext (4 / ρ) < eucR (spat (A4 εt O *ᵥ p)) := by rwa [hAp]
  have hpR : Rext < eucR (spat (A4 εt O *ᵥ p)) := (le_max_left _ _).trans_lt hp'
  obtain ⟨hric, hL⟩ := hvac _ hpR
  refine ⟨fun μ ν => ?_, isLorentzian_congr hA hL, ?_, fun q hq => ?_⟩
  · have := ricci_linear_pull hA (metricC3_undilMetric4 hU hρ hαt hp') μ ν
    refine this.trans ?_
    simp [hric]
  · have hε2 : εt * εt = 1 := by rcases hε with rfl | rfl <;> norm_num
    have h00 : pullMetric4 εt O (undilMetric4 ρ U αt) p 0 0 =
        εt * εt * undilMetric4 ρ U αt (A4 εt O *ᵥ p) 0 0 := by
      simp only [pullMetric4, Matrix.mul_apply, Matrix.transpose_apply, A4_col_zero]
      simp
      ring
    rw [h00, hε2, one_mul]
    show -undilV ρ U (spat (A4 εt O *ᵥ p)) < 0
    exact neg_lt_zero.2 (ernstV_pos _ _)
  · have hs : spat (A4 εt O *ᵥ q) = spat (A4 εt O *ᵥ p) := by rw [spat_A4, spat_A4, hq]
    simp only [pullMetric4, undilMetric4, stat4, hs]

end FourD

/-! ### `O(3) × {±1}` covariance of Theorem 1 -/

section CovarianceTheorem

variable {O : Matrix (Fin 3) (Fin 3) ℝ} {εt : ℝ}

theorem norm_actM (hO : Oᵀ * O = 1) (M : (n : ℕ) → Tensor n) (n : ℕ) :
    ‖actM O M n‖ = ‖M n‖ :=
  norm_rot Oᵀ (orth_transpose hO) (M n)

theorem norm_actJ (hO : Oᵀ * O = 1) (hε : εt = 1 ∨ εt = -1) (J : (n : ℕ) → Tensor n) (n : ℕ) :
    ‖actJ O εt J n‖ = ‖J n‖ := by
  rw [actJ, norm_smul, Real.norm_eq_abs, abs_sign_det hO hε, one_mul,
    norm_rot Oᵀ (orth_transpose hO)]

/-- **`O(3) × {±1}` covariance of Theorem 1.** For `O ∈ O(3)` and a time sign `ε_t = ±1`, the
action `Mₙ ↦ O^* Mₙ`, `Jₙ ↦ ε_t (det O) O^* Jₙ`:

1. preserves the STF property, the factorial class, `J₀ = 0`, the vanishing pattern (hence the
   least occupied rank), and the centering condition `(1.7)` equivariantly (`v ↦ Oᵀ v`), so the
   unique centered origin is carried to the unique centered origin;
2. is realized on the compact data by the spatial pullback `x ↦ O x` (with the current potential
   multiplied by `ε_t det O`), which preserves the hypotheses of Lemma 9 and transforms the literal
   iterative-STF Geroch–Hansen moments exactly;
3. lifts to the pullback of the constructed four-dimensional end by `(t̃, ỹ) ↦ (ε_t t̃, O ỹ)`,
   which is Ricci flat, Lorentzian, stationary and strictly stationary beyond a radius. -/
theorem theorem1_o3_covariance (hO : Oᵀ * O = 1) (hε : εt = 1 ∨ εt = -1) :
    (∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
      (∀ n, actM O M n ∈ stf n) ∧ (∀ n, actJ O εt J n ∈ stf n) ∧
      (FactorialClass (actM O M) ↔ FactorialClass M) ∧
      (FactorialClass (actJ O εt J) ↔ FactorialClass J) ∧
      (actJ O εt J 0 = 0 ↔ J 0 = 0) ∧
      (∀ n, (actM O M n = 0 ∧ actJ O εt J n = 0) ↔ (M n = 0 ∧ J n = 0)) ∧
      (∀ ℓ v, IsCentered (actM O M) (actJ O εt J) ℓ v ↔ IsCentered M J ℓ (rotE O v)) ∧
      (∀ ℓ v, IsCentered M J ℓ v → (∀ w, IsCentered M J ℓ w → w = v) →
        IsCentered (actM O M) (actJ O εt J) ℓ (rotE Oᵀ v) ∧
          ∀ w, IsCentered (actM O M) (actJ O εt J) ℓ w → w = rotE Oᵀ v)) ∧
    (∀ (r : ℝ) (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (σ φM φJ : (Fin 3 → ℝ) → ℝ),
      RadialRicciData r g gi σ → AnalyticOnNhd ℝ φM (Metric.ball 0 r) →
      AnalyticOnNhd ℝ φJ (Metric.ball 0 r) →
      RadialRicciData (r / 3) (rotMat O g) (rotInv O gi) (fun x => σ (O *ᵥ x)) ∧
      ∀ n, atZero (ghTensorSTF (rotMat O g) (rotInv O gi) (fun x => φM (O *ᵥ x)) n) =
          actM O (fun k => atZero (ghTensorSTF g gi φM k)) n ∧
        atZero (ghTensorSTF (rotMat O g) (rotInv O gi)
          (fun x => (εt * O.det) * φJ (O *ᵥ x)) n) =
          actJ O εt (fun k => atZero (ghTensorSTF g gi φJ k)) n) ∧
    (∀ (U : Pot2) (ρ Rext : ℝ) (αt : E3 → E3 →L[ℝ] ℝ), ‖U‖ ≤ delta0 → 0 < ρ →
      ContDiffOn ℝ 3 αt (exterior Rext) →
      (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
        (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
        IsLorentzian (undilMetric4 ρ U αt p)) →
      ∀ p : Fin 4 → ℝ, max Rext (4 / ρ) < eucR (spat p) →
        (∀ μ ν, ricci (pullMetric4 εt O (undilMetric4 ρ U αt))
          (pullInv4 εt O (undilMetric4 ρ U αt)) μ ν p = 0) ∧
        IsLorentzian (pullMetric4 εt O (undilMetric4 ρ U αt) p) ∧
        pullMetric4 εt O (undilMetric4 ρ U αt) p 0 0 < 0 ∧
        ∀ q : Fin 4 → ℝ, spat q = spat p →
          pullMetric4 εt O (undilMetric4 ρ U αt) q = pullMetric4 εt O (undilMetric4 ρ U αt) p) := by
  refine ⟨fun M J hM hJ => ?_, fun r g gi σ φM φJ h hφM hφJ => ?_,
    fun U ρ Rext αt hU hρ hαt hvac p hp => pullMetric4_vacuum hU hρ hαt hvac hO hε hp⟩
  · have hc : εt * O.det ≠ 0 := by
      intro h0
      have := abs_sign_det hO hε
      rw [h0, abs_zero] at this
      exact zero_ne_one this
    have hzM : ∀ n, actM O M n = 0 ↔ M n = 0 := fun n => by
      rw [← norm_eq_zero, norm_actM hO, norm_eq_zero]
    have hzJ : ∀ n, actJ O εt J n = 0 ↔ J n = 0 := fun n => by
      rw [← norm_eq_zero, norm_actJ hO hε, norm_eq_zero]
    refine ⟨actM_mem hO hM, actJ_mem hO εt hJ, ?_, ?_, hzJ 0,
      fun n => by rw [hzM n, hzJ n], isCentered_act hO hε hM hJ, fun ℓ v hv huniq => ?_⟩
    · show FactorialBound (fun n => ‖actM O M n‖) ↔ FactorialBound (fun n => ‖M n‖)
      simp only [norm_actM hO]
    · show FactorialBound (fun n => ‖actJ O εt J n‖) ↔ FactorialBound (fun n => ‖J n‖)
      simp only [norm_actJ hO hε]
    · refine ⟨(isCentered_act hO hε hM hJ ℓ _).2 (by rwa [rotE_rotE_transpose hO]),
        fun w hw => ?_⟩
      have h1 := huniq _ ((isCentered_act hO hε hM hJ ℓ w).1 hw)
      rw [← h1, rotE_transpose_rotE hO]
  · refine ⟨radialRicciData_rot hO h, fun n => ⟨?_, ghTensorSTF_rot hO h hφJ _ n⟩⟩
    have := ghTensorSTF_rot hO h hφM 1 n
    simp only [one_mul, one_smul] at this
    exact this

end CovarianceTheorem

end Full4D

end StationaryEnds
