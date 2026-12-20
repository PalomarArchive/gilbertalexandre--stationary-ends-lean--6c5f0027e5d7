module

public import StationaryEnds.UnrestrictedUniqueness

/-!
# The coordinate Geroch–Hansen recursion and Lemma 9

This file defines the Geroch–Hansen recursion `(1.5)` of `Stationary-Ends.tex` on an actual
coordinate metric field `g` near `0 ∈ ℝ³`, using the coordinate Christoffel symbols
`christoffel` and the Ricci tensor `ricci` of `Bianchi`, and proves Lemma 9 (`lem:highest`)
geometrically.

* `covDeriv g gi Q`: the coordinate covariant derivative
  `(∇Q)_{a i₁…iₘ} = ∂ₐ Q_{i₁…iₘ} - Σₚ Γᵏ_{a iₚ} Q_{i₁…k…iₘ}` of a covariant tensor field.
* `tfRicci g gi = Ric - ⅓ R g`: the trace-free Ricci tensor `S` of `(1.5)`.
* `ghTensor g gi φ n`: the recursion `P₀ = φ`, `P₁ = ∇P₀`,
  `P_{n+1} = ∇P_n - aₙ S ⊗ P_{n-1}` with `aₙ = n(n - ½) = ½ n(2n - 1)` (`ghCoef`).
* `ghMoment g gi φ n = STF P_n(0)`: the Geroch–Hansen moment at the point `i = 0`.

**Deferred projection.** The manuscript projects to the `h`-STF part at every step
(`𝒟 = STF ∇`, and products are STF products). Since `∇g = 0`, the covariant derivative commutes
with symmetrization and with `g`-traces, and the STF projection annihilates every tensor carrying
an antisymmetric pair or a metric factor; hence the projected recursion equals the STF part of the
unprojected one at every point (this pointwise equivalence is the only step argued here rather
than formalized). `ghTensor` therefore keeps the unprojected tensors, and the single STF projection
is taken at the origin, where the radial gauge forces `g(0) = I` (`g_zero_of_gauge`), so that
`STF_g = STF_δ = stfProj`.

**Lemma 9.** For a real-analytic metric in the radial gauge `g x = x` on a ball whose Ricci tensor
satisfies `Ric(x)(x, x) = s σ` with `σ` analytic (`RadialRicciData`):

* `ghMoment_eq_stf_taylor`: `STF P_n(0) = STF ∂ⁿ φ(0)` for every analytic potential `φ`;
* `stf_ricci_jet_zero`: `STF (∇ʲ S)(0) = 0` for every `j`;
* `covDeriv_apply_zero`, `dg_zero_of_gauge`: at the origin `∇ = ∂` because `∂g(0) = 0`;
* `ghMoment_low_rank`: the explicit ranks `n ≤ 3`, with `a₁ = ½` and `a₂ = 3`;
* `radialRicciData_flat`: the flat witness.

The proof contracts the rank-`m` field with `x^{⊗m}` (`cfun`). Since the radial lines are
geodesics, `Γ(x)(x, x) = 0`, so `cfun (∇Q) = (E - m) cfun Q` with `E` the Euler operator
(`cfun_covDeriv`), while `cfun (S ⊗ Q) = S(x)(x, x) cfun Q` is divisible by `s`. On Taylor tensors,
`E` acts on degree `k` by `k`, and `s`-divisible germs have STF-free Taylor tensors
(`stfProj_taylorTensor_sqR_mul`), so by induction
`STF ∂ᵏ cfun(P_n)(0) = k(k-1)⋯(k-n+1) STF ∂ᵏ φ(0)`; at `k = n` the left side is `n! STF P_n(0)`.

**The Einstein–Ernst instance.** `radialRicciData_gEv`: for the evaluated solution `gEv U`,
`Ric(x)(x, x) = s (2Π + 2 xᵀHx - tr(g⁻¹A) - z)` by the radial Jacobi identity
`tr_g 𝒦(Ric) = Ric(X, X)`, the metric equation and the factorization `W = sA + z x xᵀ`. Hence
`ghTensor_gEv_eq_prescribed_moments`: for every STF pair of factorial class, the constructed
solution has coordinate Geroch–Hansen moments exactly `ρⁿ⁺¹ (Mₙ, Jₙ)`.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix XSpace

namespace CoordinateHansen

local notation "E3" => Fin 3 → ℝ

/-! ### Taylor tensors along rays -/

section Ray

/-- **Leibniz at the origin**: `(tᵐ h)⁽ᵏ⁾(0) = k(k - 1)⋯(k - m + 1) h⁽ᵏ⁻ᵐ⁾(0)`. -/
theorem iteratedDeriv_pow_mul_zero {h : ℝ → ℝ} {k : ℕ} (hh : ContDiffAt ℝ k h 0) (m : ℕ) :
    iteratedDeriv k (fun t => t ^ m * h t) 0 =
      (k.descFactorial m : ℝ) * iteratedDeriv (k - m) h 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hh]
  simp only [iteratedDeriv_pow]
  by_cases hmk : m ≤ k
  · rw [Finset.sum_eq_single_of_mem m (by simp; omega)]
    · rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hi | hi
      · simp [zero_pow (by omega : m - i ≠ 0)]
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : i < m := by simp at hi; omega
    simp [zero_pow (by omega : m - i ≠ 0)]

theorem tendsto_ray (v : E3) : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
  exact (continuous_id.smul continuous_const : Continuous fun t : ℝ => t • v).tendsto' 0 0
    (by simp)

theorem analyticAt_ray {F : E3 → ℝ} (hF : AnalyticAt ℝ F 0) (v : E3) :
    AnalyticAt ℝ (fun t : ℝ => F (t • v)) 0 := by
  have hL : AnalyticAt ℝ (fun t : ℝ => t • v) 0 := by fun_prop
  have hF' : AnalyticAt ℝ F ((0 : ℝ) • v) := by rwa [zero_smul]
  exact AnalyticAt.comp (g := F) (f := fun t : ℝ => t • v) (x := 0) hF' hL

/-- **Taylor tensors along rays**: `∂ᵏF(0)(v, …, v) = (d/dt)ᵏ F(t v)|₀`. -/
theorem iteratedDeriv_ray {F : E3 → ℝ} (hF : AnalyticAt ℝ F 0) (k : ℕ) (v : E3) :
    iteratedDeriv k (fun t : ℝ => F (t • v)) 0 = iteratedFDeriv ℝ k F 0 (fun _ => v) := by
  obtain ⟨U, hUF, hUo, hU0⟩ := eventually_nhds_iff.mp hF.eventually_analyticAt
  set L : ℝ →L[ℝ] E3 := (ContinuousLinearMap.id ℝ ℝ).smulRight v with hLdef
  have hL : ∀ t, L t = t • v := fun t => by simp [L]
  have hc : ContDiffOn ℝ k F U := fun y hy => (hUF y hy).contDiffAt.contDiffWithinAt
  have hpre : IsOpen (L ⁻¹' U) := hUo.preimage L.continuous
  have h0 : (0 : ℝ) ∈ L ⁻¹' U := by simp [Set.mem_preimage, hL, hU0]
  have hL0 : L 0 ∈ U := by simpa [hL] using hU0
  have h := L.iteratedFDerivWithin_comp_right hc hUo.uniqueDiffOn hpre.uniqueDiffOn hL0
    (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hpre h0, map_zero,
    iteratedFDerivWithin_of_isOpen k hUo hU0] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have e : (fun t : ℝ => F (t • v)) = F ∘ L := funext fun t => by simp [hL]
  rw [e, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [hL]

/-- The diagonal of a Taylor tensor is the diagonal of the iterated derivative. -/
theorem tensorML_taylorTensor (k : ℕ) (F : E3 → ℝ) (v : E3) :
    tensorML (taylorTensor k F) (fun _ => v) = iteratedFDeriv ℝ k F 0 (fun _ => v) := by
  have hv : (fun _ : Fin k => v) = fun _ => ∑ c, v c • (Pi.single c (1 : ℝ) : E3) := by
    funext _ a; simp [Pi.single_apply]
  conv_rhs => rw [hv, ContinuousMultilinearMap.map_sum]
  rw [tensorML_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  rfl

theorem tensorML_smul {k : ℕ} (c : ℝ) (T : Tensor k) (w : Fin k → E3) :
    tensorML (c • T) w = c * tensorML T w := by
  simp only [tensorML_apply, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, mul_assoc]

theorem tensorML_zero {k : ℕ} (w : Fin k → E3) : tensorML (0 : Tensor k) w = 0 := by
  simp [tensorML_apply]

theorem tensorML_symz_diag {k : ℕ} (T : Tensor k) (v : E3) :
    tensorML (symz T) (fun _ => v) = tensorML T (fun _ => v) := by
  rw [tensorML_diag_eq_eval, tensorML_diag_eq_eval, wordPoly_symz]

theorem tensorML_tprod_diag {k l : ℕ} (a : Tensor k) (b : Tensor l) (v : E3) :
    tensorML (tprod a b) (fun _ => v) = tensorML a (fun _ => v) * tensorML b (fun _ => v) := by
  rw [tensorML_diag_eq_eval, tensorML_diag_eq_eval, tensorML_diag_eq_eval, wordPoly_tprod,
    map_mul]

theorem tensorML_delta2_diag (v : E3) : tensorML delta2 (fun _ => v) = sqR v := by
  rw [tensorML_diag_eq_eval, wordPoly_delta2, eval_rsq, radS_eq_sqR]

theorem isSymm_smul {k : ℕ} (c : ℝ) {T : Tensor k} (hT : IsSymm T) : IsSymm (c • T) :=
  fun σ i => by simp [hT σ i]

theorem isSymm_zero (k : ℕ) : IsSymm (0 : Tensor k) := fun _ _ => rfl

/-- **Polarization**: symmetric tensors with the same diagonal coincide. -/
theorem eq_of_diag {k : ℕ} {S T : Tensor k} (hS : IsSymm S) (hT : IsSymm T)
    (h : ∀ v : E3, tensorML S (fun _ => v) = tensorML T (fun _ => v)) : S = T := by
  rw [← sub_eq_zero]
  refine eq_zero_of_wordPoly_eq_zero (fun σ i => by simp [hS σ i, hT σ i]) ?_
  have e : wordPoly (S - T) = wordPoly S - wordPoly T := by
    simp [wordPoly, sub_smul, Finset.sum_sub_distrib]
  rw [e, sub_eq_zero]
  exact MvPolynomial.funext fun v => by rw [← tensorML_diag_eq_eval, ← tensorML_diag_eq_eval, h]

/-- The diagonal of a Taylor tensor along rays. -/
theorem tensorML_taylorTensor_ray {F : E3 → ℝ} (hF : AnalyticAt ℝ F 0) (k : ℕ) (v : E3) :
    tensorML (taylorTensor k F) (fun _ => v) = iteratedDeriv k (fun t : ℝ => F (t • v)) 0 := by
  rw [tensorML_taylorTensor, iteratedDeriv_ray hF]

/-- **The Euler operator on Taylor tensors**: `∂ᵏ(E F)(0) = k ∂ᵏF(0)`. -/
theorem taylorTensor_eulerF {F : E3 → ℝ} (hF : AnalyticAt ℝ F 0) (k : ℕ) :
    taylorTensor k (Unrestricted.eulerF F) = (k : ℝ) • taylorTensor k F := by
  have hE := Unrestricted.analyticAt_eulerF hF
  refine eq_of_diag (Unrestricted.isSymm_taylorTensor hE k)
    (isSymm_smul _ (Unrestricted.isSymm_taylorTensor hF k)) fun v => ?_
  rw [tensorML_smul, tensorML_taylorTensor_ray hE, tensorML_taylorTensor_ray hF]
  set h : ℝ → ℝ := fun t => F (t • v) with hhdef
  have hh : AnalyticAt ℝ h 0 := analyticAt_ray hF v
  have hev : (fun t : ℝ => Unrestricted.eulerF F (t • v)) =ᶠ[𝓝 0]
      fun t => t ^ 1 * deriv h t := by
    filter_upwards [(tendsto_ray v).eventually hF.eventually_analyticAt] with t ht
    have hd : HasDerivAt h (fderiv ℝ F (t • v) v) t := by
      have := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const v)
      rw [one_smul] at this
      exact this
    rw [hd.deriv, Unrestricted.eulerF_eq_fderiv, map_smul, smul_eq_mul, pow_one]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_pow_mul_zero hh.deriv.contDiffAt]
  rcases k with _ | k
  · simp
  · rw [iteratedDeriv_succ', Nat.descFactorial_one, Nat.add_sub_cancel]

/-- **`s`-divisible germs have STF-free Taylor tensors**: `STF ∂ᵏ(s H)(0) = 0`. -/
theorem stfProj_taylorTensor_sqR_mul {H : E3 → ℝ} (hH : AnalyticAt ℝ H 0) (k : ℕ) :
    stfProj k (taylorTensor k (fun x => sqR x * H x)) = 0 := by
  have hsH : AnalyticAt ℝ (fun x => sqR x * H x) 0 := (analyticAt_sqR 0).mul hH
  have hdiag : ∀ v : E3, tensorML (taylorTensor k (fun x => sqR x * H x)) (fun _ => v) =
      (k.descFactorial 2 : ℝ) * (sqR v * iteratedDeriv (k - 2) (fun t : ℝ => H (t • v)) 0) := by
    intro v
    rw [tensorML_taylorTensor_ray hsH]
    have e : (fun t : ℝ => sqR (t • v) * H (t • v)) =
        fun t => t ^ 2 * (sqR v * H (t • v)) := funext fun t => by
      simp only [sqR, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
    have hc : ContDiffAt ℝ k (fun t : ℝ => sqR v * H (t • v)) 0 :=
      ((analyticAt_ray hH v).contDiffAt).const_smul (sqR v)
    rw [e, iteratedDeriv_pow_mul_zero hc,
      iteratedDeriv_const_mul _ (analyticAt_ray hH v).contDiffAt]
  match k with
  | 0 =>
    have h0 : taylorTensor 0 (fun x => sqR x * H x) = 0 :=
      eq_of_diag (Unrestricted.isSymm_taylorTensor hsH 0) (isSymm_zero 0) fun v => by
        rw [hdiag, tensorML_zero]; simp
    rw [h0, map_zero]
  | 1 =>
    have h0 : taylorTensor 1 (fun x => sqR x * H x) = 0 :=
      eq_of_diag (Unrestricted.isSymm_taylorTensor hsH 1) (isSymm_zero 1) fun v => by
        rw [hdiag, tensorML_zero]; simp
    rw [h0, map_zero]
  | j + 2 =>
    have h0 : taylorTensor (j + 2) (fun x => sqR x * H x) =
        ((j + 2).descFactorial 2 : ℝ) • symz (tprod (taylorTensor j H) delta2) := by
      refine eq_of_diag (Unrestricted.isSymm_taylorTensor hsH _)
        (isSymm_smul _ (isSymm_symz _)) fun v => ?_
      rw [hdiag, tensorML_smul, tensorML_symz_diag, tensorML_tprod_diag, tensorML_delta2_diag,
        tensorML_taylorTensor_ray hH, Nat.add_sub_cancel]
      ring
    rw [h0, map_smul, stfProj_symz, stfProj_tprod_delta2, smul_zero]

end Ray

/-! ### Coordinate tensor fields and the Geroch–Hansen recursion -/

section Recursion

/-- Covariant rank-`m` tensor fields on `ℝ³`, by components `Q_{i₁…iₘ}(x)`. -/
abbrev TField (m : ℕ) := (Fin m → Fin 3) → E3 → ℝ

variable (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ)

/-- **The coordinate covariant derivative**, new slot first:
`(∇Q)_{a i₁…iₘ} = ∂ₐ Q_{i₁…iₘ} - Σₚ Σₖ Γᵏ_{a iₚ} Q_{i₁…k…iₘ}`. -/
noncomputable def covDeriv {m : ℕ} (Q : TField m) : TField (m + 1) :=
  fun i x => pd (i 0) (Q (Fin.tail i)) x -
    ∑ p : Fin m, ∑ k, christoffel g gi k (i 0) (Fin.tail i p) x *
      Q (Function.update (Fin.tail i) p k) x

/-- The trace-free Ricci tensor `S = Ric - ⅓ R g`. -/
noncomputable def tfRicci (a b : Fin 3) (x : E3) : ℝ :=
  ricci g gi a b x - (1 / 3) * scalarCurv g gi x * g x a b

/-- The product `(S ⊗ Q)_{a b i₁…iₘ} = S_{ab} Q_{i₁…iₘ}`. -/
noncomputable def ricciMul {m : ℕ} (Q : TField m) : TField (m + 2) :=
  fun i x => tfRicci g gi (i 0) (i 1) x * Q (Fin.tail (Fin.tail i)) x

/-- The Geroch–Hansen coefficient `aₙ = ½ n (2n - 1)`. -/
noncomputable def ghCoef (n : ℕ) : ℝ := n * (2 * n - 1) / 2

/-- **The coordinate Geroch–Hansen recursion `(1.5)`**, with the STF projection deferred to the
point of evaluation: `P₀ = φ`, `P₁ = ∇P₀`, `P_{n+1} = ∇P_n - aₙ S ⊗ P_{n-1}`. -/
noncomputable def ghTensor (φ : E3 → ℝ) : (n : ℕ) → TField n
  | 0 => fun _ => φ
  | 1 => covDeriv g gi (fun _ => φ)
  | n + 2 => fun i x => covDeriv g gi (ghTensor φ (n + 1)) i x -
      ghCoef (n + 1) * ricciMul g gi (ghTensor φ n) i x

/-- The value of a tensor field at the origin. -/
noncomputable def atZero {m : ℕ} (Q : TField m) : Tensor m := WithLp.toLp 2 fun i => Q i 0

/-- **The coordinate Geroch–Hansen moment** `STF P_n(0)` of the potential `φ`. -/
noncomputable def ghMoment (φ : E3 → ℝ) (n : ℕ) : Tensor n :=
  stfProj n (atZero (ghTensor g gi φ n))

/-- Iterated covariant derivatives `∇ʲ Q`. -/
noncomputable def covDerivIter {m : ℕ} (Q : TField m) : (j : ℕ) → TField (m + j)
  | 0 => Q
  | j + 1 => covDeriv g gi (covDerivIter Q j)

/-- The trace-free Ricci tensor as a rank-two field. -/
noncomputable def tfRicciField : TField 2 := fun i => tfRicci g gi (i 0) (i 1)

theorem ghCoef_eq (n : ℕ) : ghCoef n = n * (n - 1 / 2) := by unfold ghCoef; ring

theorem ghCoef_one : ghCoef 1 = 1 / 2 := by norm_num [ghCoef]

theorem ghCoef_two : ghCoef 2 = 3 := by norm_num [ghCoef]

theorem ghCoef_three : ghCoef 3 = 15 / 2 := by norm_num [ghCoef]

theorem ghTensor_zero (φ : E3 → ℝ) : ghTensor g gi φ 0 = fun _ => φ := rfl

theorem ghTensor_one (φ : E3 → ℝ) : ghTensor g gi φ 1 = covDeriv g gi (fun _ => φ) := rfl

/-- `P₂ = ∇∇φ - ½ S φ`. -/
theorem ghTensor_two (φ : E3 → ℝ) : ghTensor g gi φ 2 = fun i x =>
    covDeriv g gi (covDeriv g gi (fun _ => φ)) i x - 1 / 2 * (tfRicci g gi (i 0) (i 1) x * φ x) := by
  funext i x
  simp only [ghTensor, ricciMul, zero_add, ghCoef_one]

/-- `P₃ = ∇P₂ - 3 S ⊗ ∇φ`. -/
theorem ghTensor_three (φ : E3 → ℝ) : ghTensor g gi φ 3 = fun i x =>
    covDeriv g gi (ghTensor g gi φ 2) i x -
      3 * (tfRicci g gi (i 0) (i 1) x * covDeriv g gi (fun _ => φ) (Fin.tail (Fin.tail i)) x) := by
  funext i x
  simp only [ghTensor, ricciMul, Nat.reduceAdd, ghCoef_two]

end Recursion

/-! ### Contraction with the position vector -/

section Contraction

variable {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ}

/-- The full contraction `Q(x)(x, …, x)` of a rank-`m` field with the position vector. -/
noncomputable def cfun {m : ℕ} (Q : TField m) (x : E3) : ℝ :=
  ∑ i : Fin m → Fin 3, Q i x * ∏ q, x (i q)

theorem sum_fun_succ {m : ℕ} (f : (Fin (m + 1) → Fin 3) → ℝ) :
    ∑ i, f i = ∑ a, ∑ j : Fin m → Fin 3, f (Fin.cons a j) := by
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]

theorem prod_cons {m : ℕ} (x : E3) (a : Fin 3) (j : Fin m → Fin 3) :
    ∏ q, x ((Fin.cons a j : Fin (m + 1) → Fin 3) q) = x a * ∏ q, x (j q) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem cfun_const (φ : E3 → ℝ) : cfun (fun _ : Fin 0 → Fin 3 => φ) = φ := by
  funext x
  simp [cfun]

/-- The monomial `x ↦ Π_q x_{j q}` as the diagonal of a multilinear map. -/
noncomputable def monoML {m : ℕ} (j : Fin m → Fin 3) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => E3) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap
    fun q => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (j q)

theorem monoML_diag {m : ℕ} (j : Fin m → Fin 3) :
    (fun y : E3 => monoML j fun _ => y) = fun y => ∏ q, y (j q) := by
  funext y
  simp [monoML]

theorem eulerF_mono {m : ℕ} (j : Fin m → Fin 3) (x : E3) :
    Unrestricted.eulerF (fun y : E3 => ∏ q, y (j q)) x = m * ∏ q, x (j q) := by
  have h := Unrestricted.eulerF_diag (monoML j) x
  rw [monoML_diag] at h
  rw [h]
  simp [monoML]

theorem analyticAt_mono {m : ℕ} (j : Fin m → Fin 3) (x : E3) :
    AnalyticAt ℝ (fun y : E3 => ∏ q, y (j q)) x := by
  rw [← monoML_diag]; exact Unrestricted.analyticAt_diag _ x

/-- The involution `(j, k) ↦ (j[p ↦ k], j p)`. -/
def slotSwap {m : ℕ} (p : Fin m) : (Fin m → Fin 3) × Fin 3 ≃ (Fin m → Fin 3) × Fin 3 where
  toFun z := (Function.update z.1 p z.2, z.1 p)
  invFun z := (Function.update z.1 p z.2, z.1 p)
  left_inv z := by simp
  right_inv z := by simp

/-- **A connection term in one slot vanishes on the diagonal** when `Σ_b G_{kb} x_b = 0`. -/
theorem slot_sum_eq_zero {m : ℕ} (p : Fin m) (G : Fin 3 → Fin 3 → ℝ)
    (Q : (Fin m → Fin 3) → ℝ) (x : E3) (hG : ∀ k, ∑ b, G k b * x b = 0) :
    ∑ j : Fin m → Fin 3, ∑ k, G k (j p) * Q (Function.update j p k) * ∏ q, x (j q) = 0 := by
  rw [← Fintype.sum_prod_type'
    (f := fun j k => G k (j p) * Q (Function.update j p k) * ∏ q, x (j q)),
    ← (slotSwap p).sum_comp]
  simp only [slotSwap, Equiv.coe_fn_mk, Function.update_self, Function.update_idem,
    Function.update_eq_self]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : ∀ b, G (j p) b * Q j * ∏ q, x (Function.update j p b q) =
      Q j * (∏ q ∈ univ \ {p}, x (j q)) * (G (j p) b * x b) := fun b => by
    rw [show (∏ q, x (Function.update j p b q)) =
        ∏ q, Function.update (fun q => x (j q)) p (x b) q from
      Finset.prod_congr rfl fun q _ => Function.apply_update (fun _ => x) j p b q,
      Finset.prod_update_of_mem (Finset.mem_univ p)]
    ring
  rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, hG, mul_zero]

/-- **Contraction of the covariant derivative**: if `Γ(x)(x, x) = 0`, then
`(∇Q)(x)(x, x, …, x) = (E - m) [Q(x)(x, …, x)]`. -/
theorem cfun_covDeriv {m : ℕ} {Q : TField m} {x : E3} (hQ : ∀ i, DifferentiableAt ℝ (Q i) x)
    (hray : ∀ k, ∑ a, ∑ b, christoffel g gi k a b x * x a * x b = 0) :
    cfun (covDeriv g gi Q) x = Unrestricted.eulerF (cfun Q) x - m * cfun Q x := by
  have hmono : ∀ j : Fin m → Fin 3, DifferentiableAt ℝ (fun y : E3 => ∏ q, y (j q)) x :=
    fun j => (analyticAt_mono j x).differentiableAt
  have hpd : ∀ a, pd a (cfun Q) x = ∑ j, (pd a (Q j) x * ∏ q, x (j q) +
      Q j x * pd a (fun y : E3 => ∏ q, y (j q)) x) := fun a => by
    rw [show cfun Q = fun y => ∑ j, Q j y * ∏ q, y (j q) from rfl,
      pd_sum (f := fun j y => Q j y * ∏ q, y (j q)) _ (fun j _ => (hQ j).fun_mul (hmono j))]
    exact Finset.sum_congr rfl fun j _ => pd_mul (hQ j) (hmono j) a
  have hE : Unrestricted.eulerF (cfun Q) x =
      ∑ a, ∑ j, pd a (Q j) x * (x a * ∏ q, x (j q)) + m * cfun Q x := by
    have e2 : ∑ a, ∑ j, x a * (Q j x * pd a (fun y : E3 => ∏ q, y (j q)) x) = m * cfun Q x := by
      rw [Finset.sum_comm]
      simp only [cfun, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := eulerF_mono j x
      simp only [Unrestricted.eulerF] at this
      rw [show ∑ a, x a * (Q j x * pd a (fun y : E3 => ∏ q, y (j q)) x) =
          Q j x * ∑ a, x a * pd a (fun y : E3 => ∏ q, y (j q)) x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring, this]
      ring
    simp only [Unrestricted.eulerF, hpd, Finset.mul_sum, mul_add, Finset.sum_add_distrib, e2]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  have hG : ∀ p : Fin m, ∑ j : Fin m → Fin 3, ∑ k,
      (∑ a, christoffel g gi k a (j p) x * x a) * Q (Function.update j p k) x *
        ∏ q, x (j q) = 0 := fun p =>
    slot_sum_eq_zero p (fun k b => ∑ a, christoffel g gi k a b x * x a) (fun j => Q j x) x
      fun k => by
        rw [← hray k, Finset.sum_comm]
        simp only [Finset.sum_mul]
  rw [hE]
  unfold cfun covDeriv
  rw [sum_fun_succ]
  simp only [Fin.cons_zero, Fin.tail_cons, prod_cons, sub_mul, Finset.sum_sub_distrib]
  have e : ∀ a (j : Fin m → Fin 3), (∑ p : Fin m, ∑ k, christoffel g gi k a (j p) x *
      Q (Function.update j p k) x) * (x a * ∏ q, x (j q)) = ∑ p : Fin m, ∑ k,
        christoffel g gi k a (j p) x * x a * Q (Function.update j p k) x * ∏ q, x (j q) :=
    fun a j => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ a, ∑ j : Fin m → Fin 3, (∑ p : Fin m, ∑ k, christoffel g gi k a (j p) x *
      Q (Function.update j p k) x) * (x a * ∏ q, x (j q)) = 0 := by
    simp only [e]
    rw [Finset.sum_comm]
    calc ∑ j : Fin m → Fin 3, ∑ a : Fin 3, ∑ p : Fin m, ∑ k : Fin 3,
          christoffel g gi k a (j p) x * x a * Q (Function.update j p k) x * ∏ q, x (j q)
        = ∑ j : Fin m → Fin 3, ∑ p : Fin m, ∑ k : Fin 3, ∑ a : Fin 3,
          christoffel g gi k a (j p) x * x a * Q (Function.update j p k) x *
            ∏ q, x (j q) := Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p : Fin m, ∑ j : Fin m → Fin 3, ∑ k : Fin 3,
          (∑ a, christoffel g gi k a (j p) x * x a) * Q (Function.update j p k) x *
            ∏ q, x (j q) := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun p _ => hG p
  rw [h2]
  ring

/-- **Contraction of the curvature product**: `(S ⊗ Q)(x)(x, …, x) = S(x)(x, x) Q(x)(x, …, x)`. -/
theorem cfun_ricciMul {m : ℕ} (Q : TField m) (x : E3) :
    cfun (ricciMul g gi Q) x = (∑ a, ∑ b, tfRicci g gi a b x * x a * x b) * cfun Q x := by
  have e : ∀ a b (j : Fin m → Fin 3), tfRicci g gi a b x * Q j x * (x a * (x b * ∏ q, x (j q))) =
      tfRicci g gi a b x * x a * x b * (Q j x * ∏ q, x (j q)) := fun a b j => by ring
  unfold cfun ricciMul
  rw [sum_fun_succ]
  simp only [sum_fun_succ, Fin.cons_zero, Fin.cons_one, Fin.tail_cons, prod_cons, e]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]

theorem cfun_sub_mul {m : ℕ} (A B : TField m) (c : ℝ) (x : E3) :
    cfun (fun i y => A i y - c * B i y) x = cfun A x - c * cfun B x := by
  simp only [cfun, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- The diagonal of the contraction: `cfun Q (t v) = tᵐ Q(t v)(v, …, v)`. -/
theorem cfun_smul {m : ℕ} (Q : TField m) (t : ℝ) (v : E3) :
    cfun Q (t • v) = t ^ m * ∑ i : Fin m → Fin 3, Q i (t • v) * ∏ q, v (i q) := by
  simp only [cfun, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem analyticAt_cfun {m : ℕ} {Q : TField m} {x : E3} (hQ : ∀ i, AnalyticAt ℝ (Q i) x) :
    AnalyticAt ℝ (cfun Q) x := by
  have h : AnalyticAt ℝ (∑ i : Fin m → Fin 3, fun y => Q i y * ∏ q, y (i q)) x :=
    Finset.analyticAt_sum _ fun i _ => (hQ i).mul (analyticAt_mono i x)
  rw [Finset.sum_fn] at h
  exact h

/-- **The leading Taylor tensor of the contraction**: `∂ᵐ cfun Q (0) = m! sym Q(0)`. -/
theorem taylorTensor_cfun {m : ℕ} {Q : TField m} (hQ : ∀ i, AnalyticAt ℝ (Q i) 0) :
    taylorTensor m (cfun Q) = (m.factorial : ℝ) • symz (atZero Q) := by
  have hc := analyticAt_cfun hQ
  refine eq_of_diag (Unrestricted.isSymm_taylorTensor hc m) (isSymm_smul _ (isSymm_symz _))
    fun v => ?_
  rw [tensorML_taylorTensor_ray hc, tensorML_smul, tensorML_symz_diag]
  have hh : AnalyticAt ℝ (fun t : ℝ => ∑ i : Fin m → Fin 3, Q i (t • v) * ∏ q, v (i q)) 0 := by
    have h : AnalyticAt ℝ (∑ i : Fin m → Fin 3, fun t : ℝ => Q i (t • v) * ∏ q, v (i q)) 0 :=
      Finset.analyticAt_sum _ fun i _ => (analyticAt_ray (hQ i) v).mul analyticAt_const
    rw [Finset.sum_fn] at h
    exact h
  rw [show (fun t : ℝ => cfun Q (t • v)) = fun t => t ^ m *
      ∑ i : Fin m → Fin 3, Q i (t • v) * ∏ q, v (i q) from funext fun t => cfun_smul Q t v,
    iteratedDeriv_pow_mul_zero hh.contDiffAt, Nat.descFactorial_self, Nat.sub_self,
    iteratedDeriv_zero, tensorML_apply]
  simp [atZero]

end Contraction

/-! ### Taylor tensors of linear combinations -/

section Linear

theorem taylorTensor_sub_smul {F G : E3 → ℝ} (hF : AnalyticAt ℝ F 0) (hG : AnalyticAt ℝ G 0)
    (c : ℝ) (k : ℕ) :
    taylorTensor k (fun x => F x - c * G x) = taylorTensor k F - c • taylorTensor k G := by
  rw [Unrestricted.taylorTensor_sub (u₁ := F) (u₂ := fun x => c * G x) hF.contDiffAt
    (contDiffAt_const.mul hG.contDiffAt)]
  congr 1
  ext i
  have e : (fun x => c * G x) = fun x => c • G x := rfl
  simp only [taylorTensor, PiLp.smul_apply, smul_eq_mul]
  rw [e, iteratedFDeriv_const_smul_apply' hG.contDiffAt]
  rfl

theorem descFactorial_succ_real (k m : ℕ) :
    ((k : ℝ) - m) * k.descFactorial m = k.descFactorial (m + 1) := by
  rw [Nat.descFactorial_succ]
  by_cases hm : m ≤ k
  · push_cast [Nat.cast_sub hm]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp

end Linear

/-! ### Lemma 9 in the radial gauge -/

section Lemma9

/-- **Hypotheses of the geometric Lemma 9** on a ball `B(0, r)`: a real-analytic Riemannian
metric `g` with inverse `gi`, in the radial gauge `g x = x`, whose Ricci tensor satisfies
`Ric(x)(x, x) = s σ` with `σ` analytic at the origin. -/
structure RadialRicciData (r : ℝ) (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (σ : E3 → ℝ) :
    Prop where
  pos : 0 < r
  analytic_g : ∀ a b, AnalyticOnNhd ℝ (fun y => g y a b) (Metric.ball 0 r)
  analytic_gi : ∀ a b, AnalyticOnNhd ℝ (fun y => gi y a b) (Metric.ball 0 r)
  inv : ∀ x ∈ Metric.ball (0 : E3) r, g x * gi x = 1
  symm : ∀ x ∈ Metric.ball (0 : E3) r, (g x)ᵀ = g x
  gauge : ∀ x ∈ Metric.ball (0 : E3) r, g x *ᵥ x = x
  analytic_σ : AnalyticAt ℝ σ 0
  ricci_radial : ∀ x ∈ Metric.ball (0 : E3) r,
    ∑ a, ∑ b, ricci g gi a b x * x a * x b = sqR x * σ x

namespace RadialRicciData

variable {r : ℝ} {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ} {σ : E3 → ℝ}

theorem zero_mem (h : RadialRicciData r g gi σ) : (0 : E3) ∈ Metric.ball (0 : E3) r :=
  Metric.mem_ball_self h.pos

theorem ball_mem_nhds {x : E3} (hx : x ∈ Metric.ball (0 : E3) r) :
    Metric.ball (0 : E3) r ∈ 𝓝 x :=
  Metric.isOpen_ball.mem_nhds hx

theorem radialGaugeNear (h : RadialRicciData r g gi σ) {x : E3}
    (hx : x ∈ Metric.ball (0 : E3) r) : RadialGaugeNear g gi x where
  smooth a b := (h.analytic_g a b x hx).contDiffAt
  diffInv a b := (h.analytic_gi a b x hx).differentiableAt
  inv := Filter.eventually_of_mem (ball_mem_nhds hx) h.inv
  symm := Filter.eventually_of_mem (ball_mem_nhds hx) h.symm
  gauge := Filter.eventually_of_mem (ball_mem_nhds hx) h.gauge

/-- **The radial lines are geodesics**: `Γᵏ(x)(x, x) = 0`. -/
theorem ray_christoffel (h : RadialRicciData r g gi σ) {x : E3}
    (hx : x ∈ Metric.ball (0 : E3) r) (k : Fin 3) :
    ∑ a, ∑ b, christoffel g gi k a b x * x a * x b = 0 := by
  have h0 := congrFun (h.radialGaugeNear hx).rayConn_mulVec_eventually.self_of_nhds k
  simp only [Matrix.mulVec, dotProduct, rayConn, Matrix.of_apply, Pi.zero_apply] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- `g(x)(x, x) = s` in the radial gauge. -/
theorem metric_radial (h : RadialRicciData r g gi σ) {x : E3}
    (hx : x ∈ Metric.ball (0 : E3) r) : ∑ a, ∑ b, g x a b * x a * x b = sqR x := by
  rw [sqR_eq_sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha := congrFun (h.gauge x hx) a
  simp only [Matrix.mulVec, dotProduct] at ha
  calc ∑ b, g x a b * x a * x b = x a * ∑ b, g x a b * x b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ = x a * x a := by rw [ha]

/-- The trace-free Ricci tensor is radially divisible: `S(x)(x, x) = s (σ - R/3)`. -/
theorem tfRicci_radial (h : RadialRicciData r g gi σ) {x : E3}
    (hx : x ∈ Metric.ball (0 : E3) r) :
    ∑ a, ∑ b, tfRicci g gi a b x * x a * x b = sqR x * (σ x - scalarCurv g gi x / 3) := by
  have e : ∑ a, ∑ b, tfRicci g gi a b x * x a * x b = ∑ a, ∑ b, ricci g gi a b x * x a * x b -
      (1 / 3) * scalarCurv g gi x * ∑ a, ∑ b, g x a b * x a * x b := by
    simp only [tfRicci, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e, h.ricci_radial x hx, h.metric_radial hx]
  ring

theorem analytic_christoffel (h : RadialRicciData r g gi σ) (k i j : Fin 3) :
    AnalyticOnNhd ℝ (christoffel g gi k i j) (Metric.ball 0 r) :=
  analyticOnNhd_christoffel h.analytic_g h.analytic_gi k i j

theorem analytic_scalarCurv (h : RadialRicciData r g gi σ) :
    AnalyticOnNhd ℝ (scalarCurv g gi) (Metric.ball 0 r) := fun x hx => by
  have hR : ∀ l j, AnalyticAt ℝ (fun y => ricci g gi l j y) x := fun l j =>
    analyticOnNhd_ricci h.analytic_g h.analytic_gi l j x hx
  have hgi : ∀ l j, AnalyticAt ℝ (fun y => gi y l j) x := fun l j => h.analytic_gi l j x hx
  show AnalyticAt ℝ (fun y => ∑ l, ∑ j, gi y l j * ricci g gi l j y) x
  fun_prop

theorem analytic_tfRicci (h : RadialRicciData r g gi σ) (a b : Fin 3) :
    AnalyticOnNhd ℝ (tfRicci g gi a b) (Metric.ball 0 r) := fun x hx => by
  have hR := analyticOnNhd_ricci h.analytic_g h.analytic_gi a b x hx
  have hS := h.analytic_scalarCurv x hx
  have hg := h.analytic_g a b x hx
  show AnalyticAt ℝ (fun y => ricci g gi a b y - 1 / 3 * scalarCurv g gi y * g y a b) x
  fun_prop

theorem analytic_covDeriv (h : RadialRicciData r g gi σ) {m : ℕ} {Q : TField m}
    (hQ : ∀ i, AnalyticOnNhd ℝ (Q i) (Metric.ball 0 r)) :
    ∀ i, AnalyticOnNhd ℝ (covDeriv g gi Q i) (Metric.ball 0 r) := fun i x hx => by
  have h1 := analyticOnNhd_pd (hQ (Fin.tail i)) (i 0) x hx
  have h2 : ∀ k a b, AnalyticAt ℝ (christoffel g gi k a b) x := fun k a b =>
    h.analytic_christoffel k a b x hx
  have h3 : ∀ j, AnalyticAt ℝ (Q j) x := fun j => hQ j x hx
  show AnalyticAt ℝ (fun y => pd (i 0) (Q (Fin.tail i)) y - ∑ p : Fin m, ∑ k,
    christoffel g gi k (i 0) (Fin.tail i p) y * Q (Function.update (Fin.tail i) p k) y) x
  fun_prop

theorem analytic_ricciMul (h : RadialRicciData r g gi σ) {m : ℕ} {Q : TField m}
    (hQ : ∀ i, AnalyticOnNhd ℝ (Q i) (Metric.ball 0 r)) :
    ∀ i, AnalyticOnNhd ℝ (ricciMul g gi Q i) (Metric.ball 0 r) := fun i x hx =>
  (h.analytic_tfRicci (i 0) (i 1) x hx).mul (hQ _ x hx)

theorem analytic_ghTensor (h : RadialRicciData r g gi σ) {φ : E3 → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (n : ℕ) :
    ∀ i, AnalyticOnNhd ℝ (ghTensor g gi φ n i) (Metric.ball 0 r) := by
  have key : ∀ n, (∀ i, AnalyticOnNhd ℝ (ghTensor g gi φ n i) (Metric.ball 0 r)) ∧
      ∀ i, AnalyticOnNhd ℝ (ghTensor g gi φ (n + 1) i) (Metric.ball 0 r) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => hφ, h.analytic_covDeriv fun _ => hφ⟩
    | succ n ih =>
      refine ⟨ih.2, fun i x hx => ?_⟩
      have h1 := h.analytic_covDeriv ih.2 i x hx
      have h2 := h.analytic_ricciMul ih.1 i x hx
      exact h1.sub (analyticAt_const.mul h2)
  exact (key n).1

theorem analytic_covDerivIter (h : RadialRicciData r g gi σ) {m : ℕ} {Q : TField m}
    (hQ : ∀ i, AnalyticOnNhd ℝ (Q i) (Metric.ball 0 r)) (j : ℕ) :
    ∀ i, AnalyticOnNhd ℝ (covDerivIter g gi Q j i) (Metric.ball 0 r) := by
  induction j with
  | zero => exact hQ
  | succ j ih => exact h.analytic_covDeriv ih

/-- **The Euler step** `cfun (∇Q) = (E - m) cfun Q` near the origin. -/
theorem cfun_covDeriv_eventually (h : RadialRicciData r g gi σ) {m : ℕ} {Q : TField m}
    (hQ : ∀ i, AnalyticOnNhd ℝ (Q i) (Metric.ball 0 r)) :
    cfun (covDeriv g gi Q) =ᶠ[𝓝 0] fun x =>
      Unrestricted.eulerF (cfun Q) x - (m : ℝ) * cfun Q x := by
  filter_upwards [ball_mem_nhds h.zero_mem] with x hx
  exact cfun_covDeriv (fun i => (hQ i x hx).differentiableAt) (h.ray_christoffel hx)

/-- **The recursion step contracted with `x^{⊗(n+2)}`.** -/
theorem cfun_ghTensor_succ_succ (h : RadialRicciData r g gi σ) {φ : E3 → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (n : ℕ) :
    cfun (ghTensor g gi φ (n + 2)) =ᶠ[𝓝 0] fun x =>
      (Unrestricted.eulerF (cfun (ghTensor g gi φ (n + 1))) x -
        ((n + 1 : ℕ) : ℝ) * cfun (ghTensor g gi φ (n + 1)) x) -
      ghCoef (n + 1) * (sqR x * ((σ x - scalarCurv g gi x / 3) *
        cfun (ghTensor g gi φ n) x)) := by
  filter_upwards [h.cfun_covDeriv_eventually (h.analytic_ghTensor hφ (n + 1)),
    ball_mem_nhds h.zero_mem] with x hE hx
  have e : ghTensor g gi φ (n + 2) = fun i y => covDeriv g gi (ghTensor g gi φ (n + 1)) i y -
      ghCoef (n + 1) * ricciMul g gi (ghTensor g gi φ n) i y := rfl
  rw [e, cfun_sub_mul, hE, cfun_ricciMul, h.tfRicci_radial hx]
  ring

theorem analyticAt_cfun_zero (h : RadialRicciData r g gi σ) {m : ℕ} {Q : TField m}
    (hQ : ∀ i, AnalyticOnNhd ℝ (Q i) (Metric.ball 0 r)) : AnalyticAt ℝ (cfun Q) 0 :=
  analyticAt_cfun fun i => hQ i 0 h.zero_mem

/-- **The inductive Taylor identity**:
`STF ∂ᵏ cfun(P_n)(0) = k(k - 1)⋯(k - n + 1) STF ∂ᵏ φ(0)`. -/
theorem stfProj_taylorTensor_cfun_ghTensor (h : RadialRicciData r g gi σ) {φ : E3 → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (n k : ℕ) :
    stfProj k (taylorTensor k (cfun (ghTensor g gi φ n))) =
      (k.descFactorial n : ℝ) • stfProj k (taylorTensor k φ) := by
  have hφ0 : AnalyticAt ℝ φ 0 := hφ 0 h.zero_mem
  have hρ : AnalyticAt ℝ (fun x => σ x - scalarCurv g gi x / 3) 0 :=
    h.analytic_σ.sub ((h.analytic_scalarCurv 0 h.zero_mem).div analyticAt_const (by norm_num))
  have P0 : ∀ k, stfProj k (taylorTensor k (cfun (ghTensor g gi φ 0))) =
      (k.descFactorial 0 : ℝ) • stfProj k (taylorTensor k φ) := fun k => by
    rw [ghTensor_zero, cfun_const, Nat.descFactorial_zero, Nat.cast_one, one_smul]
  have P1 : ∀ k, stfProj k (taylorTensor k (cfun (ghTensor g gi φ 1))) =
      (k.descFactorial 1 : ℝ) • stfProj k (taylorTensor k φ) := fun k => by
    have hev := h.cfun_covDeriv_eventually (Q := fun _ : Fin 0 → Fin 3 => φ) fun _ => hφ
    rw [ghTensor_one, taylorTensor_congr hev]
    simp only [cfun_const, Nat.cast_zero, zero_mul, sub_zero]
    rw [show (fun x => Unrestricted.eulerF φ x) = Unrestricted.eulerF φ from rfl,
      taylorTensor_eulerF hφ0, map_smul, Nat.descFactorial_one]
  have key : ∀ n, (∀ k, stfProj k (taylorTensor k (cfun (ghTensor g gi φ n))) =
      (k.descFactorial n : ℝ) • stfProj k (taylorTensor k φ)) ∧
      ∀ k, stfProj k (taylorTensor k (cfun (ghTensor g gi φ (n + 1)))) =
        (k.descFactorial (n + 1) : ℝ) • stfProj k (taylorTensor k φ) := by
    intro n
    induction n with
    | zero => exact ⟨P0, P1⟩
    | succ n ih =>
      refine ⟨ih.2, fun k => ?_⟩
      have hA := h.analyticAt_cfun_zero (h.analytic_ghTensor hφ (n + 1))
      have hB := h.analyticAt_cfun_zero (h.analytic_ghTensor hφ n)
      have hEA := Unrestricted.analyticAt_eulerF hA
      rw [taylorTensor_congr (h.cfun_ghTensor_succ_succ hφ n),
        taylorTensor_sub_smul
          (F := fun x => Unrestricted.eulerF (cfun (ghTensor g gi φ (n + 1))) x -
            ((n + 1 : ℕ) : ℝ) * cfun (ghTensor g gi φ (n + 1)) x)
          (G := fun x => sqR x * ((σ x - scalarCurv g gi x / 3) * cfun (ghTensor g gi φ n) x))
          (hEA.sub (analyticAt_const.mul hA)) ((analyticAt_sqR 0).mul (hρ.mul hB)),
        taylorTensor_sub_smul (F := Unrestricted.eulerF (cfun (ghTensor g gi φ (n + 1))))
          (G := cfun (ghTensor g gi φ (n + 1))) hEA hA, map_sub, map_smul, map_sub, map_smul,
        stfProj_taylorTensor_sqR_mul (H := fun x => (σ x - scalarCurv g gi x / 3) *
          cfun (ghTensor g gi φ n) x) (hρ.mul hB), smul_zero, sub_zero,
        taylorTensor_eulerF hA, map_smul, ih.2 k, smul_smul, smul_smul, ← sub_smul,
        ← sub_mul, descFactorial_succ_real]
  exact (key n).1 k

/-- **Lemma 9 (geometric form).** In the radial gauge with `Ric(x)(x, x)` divisible by `s`, the
coordinate Geroch–Hansen moments of any analytic potential are its STF Taylor tensors:
`STF P_n(0) = STF ∂ⁿ φ(0)`. -/
theorem ghMoment_eq_stf_taylor (h : RadialRicciData r g gi σ) {φ : E3 → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (n : ℕ) :
    ghMoment g gi φ n = stfProj n (taylorTensor n φ) := by
  have hc := h.stfProj_taylorTensor_cfun_ghTensor hφ n n
  rw [taylorTensor_cfun fun i => h.analytic_ghTensor hφ n i 0 h.zero_mem, map_smul,
    stfProj_symz, Nat.descFactorial_self] at hc
  exact smul_right_injective _ (by positivity : (n.factorial : ℝ) ≠ 0) hc

/-- **Vanishing STF jets of the trace-free Ricci tensor**: `STF (∇ʲ S)(0) = 0` for every `j`
(the first assertion of `eq:highest`). -/
theorem stf_ricci_jet_zero (h : RadialRicciData r g gi σ) (j : ℕ) :
    stfProj (2 + j) (atZero (covDerivIter g gi (tfRicciField g gi) j)) = 0 := by
  have hS : ∀ i, AnalyticOnNhd ℝ (tfRicciField g gi i) (Metric.ball 0 r) := fun i =>
    h.analytic_tfRicci (i 0) (i 1)
  have hρ : AnalyticAt ℝ (fun x => σ x - scalarCurv g gi x / 3) 0 :=
    h.analytic_σ.sub ((h.analytic_scalarCurv 0 h.zero_mem).div analyticAt_const (by norm_num))
  have key : ∀ j k, stfProj k (taylorTensor k (cfun (covDerivIter g gi (tfRicciField g gi) j)))
      = 0 := by
    intro j
    induction j with
    | zero =>
      intro k
      have hev : cfun (covDerivIter g gi (tfRicciField g gi) 0) =ᶠ[𝓝 0]
          fun x => sqR x * (σ x - scalarCurv g gi x / 3) := by
        filter_upwards [ball_mem_nhds h.zero_mem] with x hx
        rw [← h.tfRicci_radial hx]
        show ∑ i : Fin (1 + 1) → Fin 3, tfRicci g gi (i 0) (i 1) x * ∏ q, x (i q) = _
        rw [sum_fun_succ]
        simp only [sum_fun_succ, Fin.cons_zero, Fin.cons_one, prod_cons, Fin.prod_univ_zero,
          mul_one, Fintype.sum_unique]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [taylorTensor_congr hev]
      exact stfProj_taylorTensor_sqR_mul hρ k
    | succ j ih =>
      intro k
      have hA := h.analyticAt_cfun_zero (h.analytic_covDerivIter hS j)
      rw [show covDerivIter g gi (tfRicciField g gi) (j + 1) =
          covDeriv g gi (covDerivIter g gi (tfRicciField g gi) j) from rfl,
        taylorTensor_congr (h.cfun_covDeriv_eventually (h.analytic_covDerivIter hS j)),
        taylorTensor_sub_smul
          (F := Unrestricted.eulerF (cfun (covDerivIter g gi (tfRicciField g gi) j)))
          (G := cfun (covDerivIter g gi (tfRicciField g gi) j))
          (Unrestricted.analyticAt_eulerF hA) hA, map_sub, map_smul,
        taylorTensor_eulerF hA, map_smul, ih k, smul_zero, smul_zero, sub_zero]
  have hc := key j (2 + j)
  rw [taylorTensor_cfun fun i => h.analytic_covDerivIter hS j i 0 h.zero_mem, map_smul,
    stfProj_symz] at hc
  exact (smul_eq_zero.mp hc).resolve_left (by positivity)

end RadialRicciData

end Lemma9

/-! ### The origin: `g(0) = I`, `∂g(0) = 0` and `∇ = ∂` -/

section Origin

namespace RadialRicciData

variable {r : ℝ} {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ} {σ : E3 → ℝ}

/-- **The radial gauge normalizes the metric at the origin**: `g(0) = I`, so that the STF
projection of `g(0)` is the Euclidean `stfProj`. -/
theorem g_zero_of_gauge (h : RadialRicciData r g gi σ) : g 0 = 1 := by
  have hN := h.radialGaugeNear h.zero_mem
  ext l i
  have e := gauge_pd hN.metricNear.diff hN.gauge i l
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at e
  rw [Matrix.one_apply]
  linarith

/-- **The radial gauge kills the first derivatives at the origin**: `∂g(0) = 0`, i.e. the
hypothesis `g - I = O(r²)` of Lemma 9 is automatic. Differentiating `g_{lj} xʲ = x_l` gives
`∂ᵢ g_{la}(0) = -∂ₐ g_{li}(0)`, which together with the symmetry of `g` forces vanishing. -/
theorem dg_zero_of_gauge (h : RadialRicciData r g gi σ) (a l i : Fin 3) :
    pd a (fun y => g y l i) 0 = 0 := by
  have hN := h.radialGaugeNear h.zero_mem
  have hR : ∀ a l i, pd i (fun y => g y l a) 0 = -pd a (fun y => g y l i) 0 := by
    intro a l i
    have hev : (fun y => ∑ j, dMat g i y l j * y j) =ᶠ[𝓝 0]
        fun y => (if l = i then (1 : ℝ) else 0) - g y l i := by
      filter_upwards [ball_mem_nhds h.zero_mem] with y hy
      have hNy := h.radialGaugeNear hy
      exact gauge_pd hNy.metricNear.diff hNy.gauge i l
    have h1 := pd_congr hev a
    have hdiff : ∀ j, DifferentiableAt ℝ (fun y => dMat g i y l j) 0 := fun j =>
      hN.diff_dMat i l j
    rw [pd_sum (f := fun j y => dMat g i y l j * y j) _
        (fun j _ => (hdiff j).fun_mul (differentiableAt_coord j 0)),
      pd_sub (differentiableAt_const _) (hN.metricNear.diff l i),
      uu_pd_const_fun, zero_sub] at h1
    simp only [pd_mul (hdiff _) (differentiableAt_coord _ _), pd_coord, Pi.zero_apply, mul_zero,
      zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    simpa [dMat] using h1
  have hS : ∀ a l i, pd a (fun y => g y l i) 0 = pd a (fun y => g y i l) 0 := by
    intro a l i
    refine pd_congr ?_ a
    filter_upwards [ball_mem_nhds h.zero_mem] with y hy
    exact symm_apply_of_transpose (h.symm y hy) l i
  linarith [hR a l i, hS i l a, hR l a i, hS l a i, hR a i l, hS a l i]

theorem christoffel_zero (h : RadialRicciData r g gi σ) (k i j : Fin 3) :
    christoffel g gi k i j 0 = 0 := by
  simp [christoffel, chrAt, dMat, h.dg_zero_of_gauge]

/-- **At the origin the covariant derivative is the coordinate derivative.** -/
theorem covDeriv_apply_zero (h : RadialRicciData r g gi σ) {m : ℕ} (Q : TField m)
    (i : Fin (m + 1) → Fin 3) : covDeriv g gi Q i 0 = pd (i 0) (Q (Fin.tail i)) 0 := by
  simp [covDeriv, h.christoffel_zero]

/-- `STF (∇Q)(0) = STF (∂Q)(0)`. -/
theorem stf_covDeriv_eq_stf_partial_at_zero (h : RadialRicciData r g gi σ) {m : ℕ}
    (Q : TField m) :
    stfProj (m + 1) (atZero (covDeriv g gi Q)) =
      stfProj (m + 1) (WithLp.toLp 2 fun i => pd (i 0) (Q (Fin.tail i)) 0) := by
  congr 1
  ext i
  exact h.covDeriv_apply_zero Q i

/-- **Low ranks** with the explicit coefficients `a₁ = ½`, `a₂ = 3`:
`STF (∇∇φ - ½ S φ)(0) = STF ∂²φ(0)` and `STF (∇P₂ - 3 S ⊗ ∇φ)(0) = STF ∂³φ(0)`. -/
theorem ghMoment_low_rank (h : RadialRicciData r g gi σ) {φ : E3 → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) :
    stfProj 0 (atZero (fun _ => φ)) = stfProj 0 (taylorTensor 0 φ) ∧
    stfProj 1 (atZero (covDeriv g gi fun _ => φ)) = stfProj 1 (taylorTensor 1 φ) ∧
    stfProj 2 (atZero fun i x => covDeriv g gi (covDeriv g gi fun _ => φ) i x -
      1 / 2 * (tfRicci g gi (i 0) (i 1) x * φ x)) = stfProj 2 (taylorTensor 2 φ) ∧
    stfProj 3 (atZero fun i x => covDeriv g gi (ghTensor g gi φ 2) i x -
      3 * (tfRicci g gi (i 0) (i 1) x * covDeriv g gi (fun _ => φ) (Fin.tail (Fin.tail i)) x)) =
      stfProj 3 (taylorTensor 3 φ) := by
  refine ⟨h.ghMoment_eq_stf_taylor hφ 0, h.ghMoment_eq_stf_taylor hφ 1, ?_, ?_⟩
  · rw [← ghTensor_two]; exact h.ghMoment_eq_stf_taylor hφ 2
  · rw [← ghTensor_three]; exact h.ghMoment_eq_stf_taylor hφ 3

end RadialRicciData

/-- The Christoffel symbols of a constant metric vanish. -/
theorem christoffel_const (M Mi : Matrix (Fin 3) (Fin 3) ℝ) (k i j : Fin 3) :
    christoffel (fun _ => M) (fun _ => Mi) k i j = fun _ => 0 := by
  funext x
  simp [christoffel, chrAt, dMat, uu_pd_const_fun]

/-- **Non-vacuity (flat space)**: the Euclidean metric satisfies the hypotheses of Lemma 9, so the
flat Geroch–Hansen moments of an analytic potential are its STF Taylor tensors. -/
theorem radialRicciData_flat {r : ℝ} (hr : 0 < r) :
    RadialRicciData r (fun _ => 1) (fun _ => 1) (fun _ => 0) where
  pos := hr
  analytic_g _ _ _ _ := analyticAt_const
  analytic_gi _ _ _ _ := analyticAt_const
  inv _ _ := Matrix.one_mul 1
  symm _ _ := Matrix.transpose_one
  gauge x _ := Matrix.one_mulVec x
  analytic_σ := analyticAt_const
  ricci_radial x _ := by
    simp [ricci, riemann, christoffel_const, uu_pd_const_fun]

end Origin

/-! ### The Einstein–Ernst instance -/

section EinsteinErnst

variable {U : Pot2}

/-- The coefficient matrix `A` of the factorization `W = s A + z x xᵀ`. -/
noncomputable def aMatEv (U : Pot2) (x : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => evalX ((aFix U).1 i j) x

/-- The radial Ricci quotient `σ = 2Π + 2 xᵀHx - tr(g⁻¹A) - z` of the evaluated solution. -/
noncomputable def sigmaEv (U : Pot2) (x : E3) : ℝ :=
  2 * ernstPiF (evalX U.1) (evalX U.2) x +
    2 * (x ⬝ᵥ (ernstHF (evalX U.1) (evalX U.2) x *ᵥ x)) -
    ((gEv U x)⁻¹ * aMatEv U x).trace - evalX (aFix U).2 x

/-- **`Ric(X, X)` is divisible by `s`** for the evaluated solution (the first step of Lemma 9):
`Ric(x)(x, x) = s (2Π + 2 xᵀHx - tr(g⁻¹A) - z)`. -/
theorem ricci_radial_gEv (hU : ‖U‖ ≤ delta0) {x : E3} (hx : x ∈ openCube) :
    ∑ a, ∑ b, ricci (gEv U) (fun y => (gEv U y)⁻¹) a b x * x a * x b = sqR x * sigmaEv U x := by
  have hC := metricC3_gEv hU hx
  have hN := hC.metricNear
  have hb := inBox_of_mem_openCube hx
  have hGi : (gEv U x)⁻¹ * gEv U x = 1 := hN.inv_mul
  have hgi : (gEv U x)⁻¹ *ᵥ x = x := inv_gEv_mulVec_self hU hb
  have hxg : x ᵥ* (gEv U x)⁻¹ = x := by
    have hH : ((gEv U x)⁻¹)ᵀ = (gEv U x)⁻¹ := hN.inv_symm
    calc x ᵥ* (gEv U x)⁻¹ = x ᵥ* ((gEv U x)⁻¹)ᵀ := by rw [hH]
      _ = x := by rw [Matrix.vecMul_transpose, hgi]
  have hxx : x ⬝ᵥ x = sqR x := (sqR_eq_dot x).symm
  have hRic : ∑ a, ∑ b, ricci (gEv U) (fun y => (gEv U y)⁻¹) a b x * x a * x b =
      x ⬝ᵥ ((Matrix.of fun l j => ricci (gEv U) (fun y => (gEv U y)⁻¹) l j x) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hK := hC.KopR_ricci_radial (gEv_gauge_eventually hU hx)
  rw [show ∑ a, x a • dMat (eulerMat (gEv U)) a x = eulerMat (eulerMat (gEv U)) x from rfl]
    at hK
  have htr := trace_KopR (Matrix.of fun l j => ricci (gEv U) (fun y => (gEv U y)⁻¹) l j x)
    rfl hgi hxg hGi
  rw [hK] at htr
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul] at htr
  have hmet := radial_metric_equation_eval hU hx
  have hEW : ((gEv U x)⁻¹ * eulerMat (eulerMat (gEv U)) x).trace =
      ((gEv U x)⁻¹ * eulerMat (gEv U) x).trace +
        ((gEv U x)⁻¹ * metricRHS (evalX U.1) (evalX U.2) (gEv U x) (eulerMat (gEv U) x) x).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, ← hmet, add_sub_cancel]
  have h3 : ((gEv U x)⁻¹ * gEv U x).trace = 3 := by rw [hGi, Matrix.trace_one]; simp
  have hvv : ((gEv U x)⁻¹ * vecMulVec x x).trace = sqR x := by
    rw [trace_mul_vecMulVec, hgi, hxx]
  have hKH : ((gEv U x)⁻¹ * radialKF x (gEv U x) (ernstHF (evalX U.1) (evalX U.2) x)).trace =
      x ⬝ᵥ (ernstHF (evalX U.1) (evalX U.2) x *ᵥ x) := by
    rw [radialKF_eq_KopR]; exact trace_KopR _ hxx hgi hxg hGi
  have hM : ((gEv U x)⁻¹ * metricRHS (evalX U.1) (evalX U.2) (gEv U x)
      (eulerMat (gEv U) x) x).trace =
      -2 * (ernstPiF (evalX U.1) (evalX U.2) x * (sqR x * 3 - sqR x) +
        2 * (sqR x * x ⬝ᵥ (ernstHF (evalX U.1) (evalX U.2) x *ᵥ x))) +
      1 / 2 * ((gEv U x)⁻¹ * (eulerMat (gEv U) x * (gEv U x)⁻¹ * eulerMat (gEv U) x)).trace := by
    simp only [metricRHS, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, h3, hvv, hKH]
  have hW : ((gEv U x)⁻¹ * eulerMat (gEv U) x).trace =
      sqR x * ((gEv U x)⁻¹ * aMatEv U x).trace + evalX (aFix U).2 x * sqR x := by
    rw [eulerMat_gEv hx]; exact trace_inv_mul_wEv hU hb
  rw [hRic, sigmaEv, ← htr]
  linarith [hEW, hM, hW]

theorem analyticAt_sigmaEv (hU : ‖U‖ ≤ delta0) : AnalyticAt ℝ (sigmaEv U) 0 := by
  have h0 : (0 : E3) ∈ openCube := fun i => by norm_num
  have hM : AnalyticAt ℝ (evalX U.1) 0 := analyticAt_evalX U.1 h0
  have hJ : AnalyticAt ℝ (evalX U.2) 0 := analyticAt_evalX U.2 h0
  have hdM : ∀ a, AnalyticAt ℝ (pd a (evalX U.1)) 0 := fun a => analyticAt_evalX_pd U.1 h0 a
  have hdJ : ∀ a, AnalyticAt ℝ (pd a (evalX U.2)) 0 := fun a => analyticAt_evalX_pd U.2 h0 a
  have hdp : ∀ a, AnalyticAt ℝ (pd a (ernstPF (evalX U.1) (evalX U.2))) 0 := fun a =>
    analyticAt_ernstPF_pd h0 a
  have hs : AnalyticAt ℝ sqR 0 := analyticAt_sqR 0
  have hp : AnalyticAt ℝ (ernstPF (evalX U.1) (evalX U.2)) 0 := by
    show AnalyticAt ℝ (fun y => evalX U.1 y ^ 2 + evalX U.2 y ^ 2) 0
    fun_prop
  have hden : AnalyticAt ℝ (fun y => 1 + 4 * sqR y * ernstPF (evalX U.1) (evalX U.2) y) 0 := by
    fun_prop
  have hden0 : (1 + 4 * sqR 0 * ernstPF (evalX U.1) (evalX U.2) 0) ≠ 0 := by simp [sqR]
  have hinv : AnalyticAt ℝ (fun y => (1 + 4 * sqR y * ernstPF (evalX U.1) (evalX U.2) y)⁻¹) 0 :=
    hden.inv hden0
  have h1 : AnalyticAt ℝ (ernstPiF (evalX U.1) (evalX U.2)) 0 := by
    have e : ernstPiF (evalX U.1) (evalX U.2) = fun y =>
        (ernstPF (evalX U.1) (evalX U.2) y + ∑ a, y a * pd a (ernstPF (evalX U.1) (evalX U.2)) y) *
          (1 + 4 * sqR y * ernstPF (evalX U.1) (evalX U.2) y)⁻¹ := by
      funext y; simp only [ernstPiF, div_eq_mul_inv]
    rw [e]
    fun_prop
  have hH : ∀ a b, AnalyticAt ℝ (fun y => ernstHF (evalX U.1) (evalX U.2) y a b) 0 := by
    intro a b
    have e : (fun y => ernstHF (evalX U.1) (evalX U.2) y a b) = fun y =>
        pd a (evalX U.1) y * pd b (evalX U.1) y + pd a (evalX U.2) y * pd b (evalX U.2) y -
          4 * sqR y * (1 + 4 * sqR y * ernstPF (evalX U.1) (evalX U.2) y)⁻¹ *
            (pd a (ernstPF (evalX U.1) (evalX U.2)) y / 2 *
              (pd b (ernstPF (evalX U.1) (evalX U.2)) y / 2)) := by
      funext y
      simp only [ernstHF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul, div_eq_mul_inv]
    rw [e]
    have hda := hdp a
    have hdb := hdp b
    have hMa := hdM a
    have hMb := hdM b
    have hJa := hdJ a
    have hJb := hdJ b
    fun_prop
  have h2 : AnalyticAt ℝ (fun y => y ⬝ᵥ (ernstHF (evalX U.1) (evalX U.2) y *ᵥ y)) 0 := by
    show AnalyticAt ℝ (fun y => ∑ a, y a * ∑ b, ernstHF (evalX U.1) (evalX U.2) y a b * y b) 0
    fun_prop
  have hgi : ∀ a b, AnalyticAt ℝ (fun y => (gEv U y)⁻¹ a b) 0 := fun a b =>
    analyticAt_gEv_inv hU h0 a b
  have hA : ∀ a b, AnalyticAt ℝ (fun y => evalX ((aFix U).1 a b) y) 0 := fun a b =>
    analyticAt_evalX _ h0
  have h3 : AnalyticAt ℝ (fun y => ((gEv U y)⁻¹ * aMatEv U y).trace) 0 := by
    show AnalyticAt ℝ (fun y => ∑ i, ∑ l, (gEv U y)⁻¹ i l * evalX ((aFix U).1 l i) y) 0
    fun_prop
  have h4 : AnalyticAt ℝ (evalX (aFix U).2) 0 := analyticAt_evalX _ h0
  show AnalyticAt ℝ (fun y => 2 * ernstPiF (evalX U.1) (evalX U.2) y +
    2 * (y ⬝ᵥ (ernstHF (evalX U.1) (evalX U.2) y *ᵥ y)) -
    ((gEv U y)⁻¹ * aMatEv U y).trace - evalX (aFix U).2 y) 0
  fun_prop

/-- **The evaluated Einstein–Ernst solution satisfies the hypotheses of Lemma 9.** -/
theorem radialRicciData_gEv (hU : ‖U‖ ≤ delta0) :
    RadialRicciData (1 / 4) (gEv U) (fun y => (gEv U y)⁻¹) (sigmaEv U) where
  pos := by norm_num
  analytic_g a b := by
    rw [← openCube_eq_ball]; exact fun x hx => analyticAt_gEv hx a b
  analytic_gi a b := by
    rw [← openCube_eq_ball]; exact fun x hx => analyticAt_gEv_inv hU hx a b
  inv x hx := by
    rw [← openCube_eq_ball] at hx; exact (metricC3_gEv hU hx).inv.self_of_nhds
  symm x _ := gEv_transpose hU x
  gauge x hx := by
    rw [← openCube_eq_ball] at hx; exact gEv_mulVec_self hU (inBox_of_mem_openCube hx)
  analytic_σ := analyticAt_sigmaEv hU
  ricci_radial x hx := by
    rw [← openCube_eq_ball] at hx; exact ricci_radial_gEv hU hx

/-- **Lemma 9 for the Einstein–Ernst solution**: the coordinate Geroch–Hansen moments of any
potential analytic on the open cube are its STF Taylor tensors. -/
theorem ghTensor_eq_stf_taylor_of_radial_einstein_ernst (hU : ‖U‖ ≤ delta0) {φ : E3 → ℝ}
    (hφ : AnalyticOnNhd ℝ φ openCube) (n : ℕ) :
    ghMoment (gEv U) (fun y => (gEv U y)⁻¹) φ n = stfProj n (taylorTensor n φ) :=
  (radialRicciData_gEv hU).ghMoment_eq_stf_taylor (by rwa [← openCube_eq_ball]) n

/-- **Geometric Proposition 11**: for every STF pair of factorial class there are a dilation
`ρ > 0` and a real-analytic radial-gauge Einstein–Ernst solution whose coordinate Geroch–Hansen
moments, computed by the covariant recursion `(1.5)`, are exactly `ρⁿ⁺¹ (Mₙ, Jₙ)`. -/
theorem ghTensor_gEv_eq_prescribed_moments {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) :
    ∃ ρ > 0, ∃ g uM uJ, IsPrescribedEndF M J ρ g uM uJ ∧
      ∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = ρ ^ (n + 1) • M n ∧
        ghMoment g (fun y => (g y)⁻¹) uJ n = ρ ^ (n + 1) • J n := by
  obtain ⟨ρ, hρ, U, hU, -, -, hjM, hjJ, hlap, hanM, hanJ⟩ :=
    prescribed_moments_einsteinErnst hM hJ hFM hFJ
  refine ⟨ρ, hρ, gEv U, evalX U.1, evalX U.2, ⟨hanM, hanJ,
    fun i j => analyticOnNhd_evalX (gm (aFix U) i j), gEv_zero, fun a i j => ?_,
    fun n => by rw [taylorTensor_evalX]; exact hjM n,
    fun n => by rw [taylorTensor_evalX]; exact hjJ n, fun x hx => ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · have h := congrFun (congrFun (dMat_gEv_zero (U := U) a) i) j
    simpa [dMat] using h
  · have hb := inBox_of_mem_openCube hx
    exact ⟨gEv_transpose hU x, isUnit_gEv hU hb, gEv_mulVec_self hU hb,
      radial_metric_equation_eval hU hx, ernst_equation_eval hU hlap hx⟩
  · rw [ghTensor_eq_stf_taylor_of_radial_einstein_ernst hU hanM, taylorTensor_evalX]
    exact hjM n
  · rw [ghTensor_eq_stf_taylor_of_radial_einstein_ernst hU hanJ, taylorTensor_evalX]
    exact hjJ n

end EinsteinErnst

end CoordinateHansen

end StationaryEnds
