module

public import StationaryEnds.RiemannianAppendix.GeodesicsAndComparison

/-!
# Short-loop survival, parallel transport and rejoining (Appendix A, Steps 2–4)

This file formalizes the quantitative and algebraic cores of Steps 2–4 of Theorem A.1 and of the
injectivity-radius bound in Proposition A.2 of `Stationary-Ends.tex`.

**Parallel transport and holonomy.**
* `transport_deviation_le`: a transport `P' = A(t) P`, `P(0) = 1`, `‖A‖ ≤ a` on `[0, L]`
  deviates by `‖P(t) - 1‖ ≤ e^{a t} - 1` (Grönwall).
* `radialGauge`, `norm_radialGauge_le`: in the radial (Cartan / Fock–Schwinger) gauge on a normal
  ball, the connection form `A_x = ∫₀¹ s F(s x)(x, ·) ds` obeys `‖A_x‖ ≤ K ‖x‖ / 2` when
  `‖F‖ ≤ K`; `radialGauge_const` and `curl_radialGauge_const` show that constant curvature
  (a uniform field) is realized exactly, `dA = F`.
* `holonomy_small_loop`: a loop of length `ℓ` in a normal ball of radius `ρ` with `‖F‖ ≤ K`
  has `‖Hol - 1‖ ≤ e^{K ρ ℓ / 2} - 1`; `holonomy_decay_bound`: under `|Rm| ≤ C₀ r⁻²` on the
  annulus, `‖Hol - 1‖ ≤ C₀ ℓ / R`.

**SO(3) holonomy and Dirichlet's pigeonhole (Step 4).** `rotZ`, `rotZ_pow`,
`sqNorm3_rotZ_sub_one_le` (`|(R_θ - 1) v|² ≤ θ² |v|²`), `exists_rotation_power_near_one` and
`holonomy_pigeonhole`: for a rotation `R = Q R_ϑ Qᵀ` and a loop of length `ℓ ≤ 1`, some iterate
`1 ≤ k ≤ ⌈ℓ^{-1/2}⌉` has `‖R^k - 1‖ ≤ 2π √ℓ` while `k ℓ ≤ 2 √ℓ`.

**Rejoining (Step 4).** `rejoined_loop_length_le`: the loop `H(1, ·)` swept by geodesics whose
Jacobi fields start from `(β', D_τ Γ)` has length at most `e^{(1+K)/2}(L(β) + L(Γ))`;
`rejoined_loop_short` assembles the `O(√ℓ)` bound.

**Short-loop survival algebra (Steps 2–3).** `cup2_isotropic_pair` and
`isotropic_card_le_two`, `isotropic_finrank_le_one`, `finrank_eq_one_of_span` (isotropic subspaces of `H¹(T²; ℤ/2)` have dimension `≤ 1`, so each of the `b` boundary images is a line),
`cocycle_transition` (the bounded circle map is well defined), `euler_char_modEq` (parity of
`χ`), `euler_eq_zero_of_small_curvature` (small cut tori are tori),
`two_pi_le_of_odd_euler` (Gauss–Bonnet contradiction), `short_loop_length_ge`
(the `ℓ ≥ ℓ_*` chain of Step 2) and `refined_kato_frame` (`|∇θ(e)|² ≤ (2/3)|∇θ|²`).

**Lagrangian rejoining (Step 4).** `lagrangian_boundary_relation`: for a Lagrangian boundary
kernel `K_U ⊆ ⊕ᵢ H₁(Tᵢ; 𝕜)` with `hᵢ ↦ h ≠ 0`, the relation `Σᵢ ι(qᵢ) = C h` holds;
`trunk_inclusion_injective` and `not_injective_two_to_one` give the final contradiction.

**Injectivity radius (Proposition A.2(a)).** `injectivity_radius_lower_bound` (counting `M ≥
R₁ / (2ι)` lifts of a short closed geodesic in the area formula) and `chart_block_reading`
(the `τ`-estimate for the cut-off normal-chart embedding into `ℝ^{4N}`).
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix

open Filter Topology Set MeasureTheory

set_option maxSynthPendingDepth 6

/-! ### Parallel transport: Grönwall deviation bound -/

section Transport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Transport deviation.** If `P' = A(t) ∘ P` on `[0, L]` with `P(0) = 1` and `‖A(t)‖ ≤ a`, then
`‖P(t) - 1‖ ≤ e^{a t} - 1`. -/
theorem transport_deviation_le {P A : ℝ → V →L[ℝ] V} {a L : ℝ} (ha : 0 ≤ a)
    (hP : ∀ t ∈ Icc 0 L, HasDerivAt P (A t ∘L P t) t) (hP0 : P 0 = 1)
    (hA : ∀ t ∈ Icc 0 L, ‖A t‖ ≤ a) :
    ∀ t ∈ Icc 0 L, ‖P t - 1‖ ≤ Real.exp (a * t) - 1 := by
  intro t ht
  have hcont : ContinuousOn (fun s => P s - 1) (Icc 0 L) := fun s hs =>
    ((hP s hs).continuousAt.sub continuousAt_const).continuousWithinAt
  have hderiv : ∀ s ∈ Ico 0 L, HasDerivWithinAt (fun s => P s - 1) (A s ∘L P s) (Ici s) s :=
    fun s hs => ((hP s (Ico_subset_Icc_self hs)).sub_const 1).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico 0 L, ‖A s ∘L P s‖ ≤ a * ‖P s - 1‖ + a := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    have e : A s ∘L P s = A s ∘L (P s - 1) + A s := by
      ext w
      simp
    rw [e]
    calc ‖A s ∘L (P s - 1) + A s‖ ≤ ‖A s ∘L (P s - 1)‖ + ‖A s‖ := norm_add_le _ _
      _ ≤ ‖A s‖ * ‖P s - 1‖ + ‖A s‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ a * ‖P s - 1‖ + a := by
          gcongr
          · exact hA s hs'
          · exact hA s hs'
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv
    (by rw [hP0, sub_self, norm_zero]) hbound t ht
  rw [sub_zero] at h
  by_cases ha0 : a = 0
  · subst ha0
    simpa [gronwallBound_K0] using h
  · simpa only [gronwallBound_of_K_ne_0 ha0, zero_mul, zero_add, div_self ha0, one_mul] using h

end Transport

/-! ### The radial gauge and the holonomy of small loops -/

section RadialGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The **radial (Cartan / Fock–Schwinger) gauge** connection form on a normal ball,
`A_x = ∫₀¹ s F(s x)(x, ·) ds`, for a curvature two-form `F`. -/
noncomputable def radialGauge (F : E → E →L[ℝ] E →L[ℝ] G) (x : E) : E →L[ℝ] G :=
  ∫ s in (0 : ℝ)..1, s • F (s • x) x

/-- **Radial-gauge bound.** If `‖F‖ ≤ K` on the ball of radius `ρ`, then `‖A_x‖ ≤ K ‖x‖ / 2`
for `‖x‖ ≤ ρ`. -/
theorem norm_radialGauge_le {F : E → E →L[ℝ] E →L[ℝ] G} {K ρ : ℝ}
    (hF : ∀ y, ‖y‖ ≤ ρ → ‖F y‖ ≤ K) {x : E} (hx : ‖x‖ ≤ ρ) :
    ‖radialGauge F x‖ ≤ K * ‖x‖ / 2 := by
  have hbound : ∀ s ∈ Ioc (0 : ℝ) 1, ‖s • F (s • x) x‖ ≤ s * (K * ‖x‖) := by
    intro s hs
    have hsx : ‖s • x‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      calc s * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖x‖ := one_mul _
        _ ≤ ρ := hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    exact mul_le_mul_of_nonneg_left
      (((F (s • x)).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hF _ hsx) (norm_nonneg _)))
      hs.1.le
  have h := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hbound) ((by fun_prop : Continuous fun s : ℝ => s * (K * ‖x‖)).intervalIntegrable (μ := volume) 0 1)
  calc ‖radialGauge F x‖ ≤ ∫ s in (0 : ℝ)..1, s * (K * ‖x‖) := h
    _ = K * ‖x‖ / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring

/-- **Witness: constant curvature.** For a constant curvature form `F₀` (a uniform field), the
radial gauge is `A_x = F₀(x, ·) / 2`. -/
theorem radialGauge_const [CompleteSpace G] (F₀ : E →L[ℝ] E →L[ℝ] G) (x : E) :
    radialGauge (fun _ => F₀) x = (1 / 2 : ℝ) • F₀ x := by
  rw [radialGauge, intervalIntegral.integral_smul_const, integral_id]
  norm_num

/-- For an antisymmetric constant `F₀`, the radial-gauge form is a genuine potential:
`∂ᵤ (A_x v) - ∂ᵥ (A_x u) = F₀(u, v)`. -/
theorem curl_radialGauge_const [CompleteSpace G] (F₀ : E →L[ℝ] E →L[ℝ] G)
    (hanti : ∀ u v, F₀ u v = -F₀ v u) (x u v : E) :
    fderiv ℝ (fun y => radialGauge (fun _ => F₀) y v) x u -
      fderiv ℝ (fun y => radialGauge (fun _ => F₀) y u) x v = F₀ u v := by
  have hlin : ∀ w : E, (fun y => radialGauge (fun _ => F₀) y w) =
      fun y => ((1 / 2 : ℝ) • F₀.flip w) y := fun w => by
    funext y
    rw [radialGauge_const]
    rfl
  rw [hlin v, hlin u, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  simp only [smul_apply, ContinuousLinearMap.flip_apply]
  rw [hanti v u, smul_neg, sub_neg_eq_add, ← add_smul]
  norm_num

/-- **Holonomy of a small loop.** Let `c` be a curve of speed `≤ 1` on `[0, ℓ]` inside the normal
ball of radius `ρ`, along which parallel transport solves `P' = -(A_{c(t)} c'(t)) ∘ P`, `P(0) = 1`,
in the radial gauge of a curvature form with `‖F‖ ≤ K`. Then `‖P(ℓ) - 1‖ ≤ e^{K ρ ℓ / 2} - 1`. -/
theorem holonomy_small_loop {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E → E →L[ℝ] E →L[ℝ] (W →L[ℝ] W)} {K ρ ℓ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hF : ∀ y, ‖y‖ ≤ ρ → ‖F y‖ ≤ K) {c c' : ℝ → E} (hc : ∀ t ∈ Icc 0 ℓ, ‖c t‖ ≤ ρ)
    (hc' : ∀ t ∈ Icc 0 ℓ, ‖c' t‖ ≤ 1) {P : ℝ → W →L[ℝ] W}
    (hP : ∀ t ∈ Icc 0 ℓ, HasDerivAt P ((-(radialGauge F (c t) (c' t))) ∘L P t) t)
    (hP0 : P 0 = 1) (hℓ : 0 ≤ ℓ) :
    ‖P ℓ - 1‖ ≤ Real.exp (K * ρ / 2 * ℓ) - 1 := by
  refine transport_deviation_le (by positivity) hP hP0 (fun t ht => ?_) ℓ ⟨hℓ, le_rfl⟩
  rw [norm_neg]
  calc ‖radialGauge F (c t) (c' t)‖ ≤ ‖radialGauge F (c t)‖ * ‖c' t‖ :=
        (radialGauge F (c t)).le_opNorm _
    _ ≤ (K * ρ / 2) * 1 := by
        gcongr
        · calc ‖radialGauge F (c t)‖ ≤ K * ‖c t‖ / 2 := norm_radialGauge_le hF (hc t ht)
            _ ≤ K * ρ / 2 := by gcongr; exact hc t ht
        · exact hc' t ht
    _ = K * ρ / 2 := mul_one _

/-- **Curvature-decay scaling of holonomy.** If `K ≤ 4 C₀ / R²` (curvature `≤ C₀ r⁻²` at
`r ≥ R / 2`), `ρ ≤ R / 4` and `C₀ ℓ ≤ 2R`, then `e^{K ρ ℓ / 2} - 1 ≤ C₀ ℓ / R`. -/
theorem holonomy_decay_bound {K ρ ℓ C₀ R : ℝ} (hR : 0 < R) (hK0 : 0 ≤ K) (hρ0 : 0 ≤ ρ)
    (hℓ : 0 ≤ ℓ) (hK : K ≤ 4 * C₀ / R ^ 2) (hρ : ρ ≤ R / 4) (hsmall : C₀ * ℓ ≤ 2 * R) :
    Real.exp (K * ρ / 2 * ℓ) - 1 ≤ C₀ * ℓ / R := by
  have hC0 : 0 ≤ C₀ := by
    have := hK0.trans hK
    rwa [le_div_iff₀ (by positivity), zero_mul, mul_nonneg_iff_of_pos_left (by norm_num)] at this
  have hx : K * ρ / 2 * ℓ ≤ C₀ * ℓ / (2 * R) := by
    have h1 : K * ρ ≤ 4 * C₀ / R ^ 2 * (R / 4) := mul_le_mul hK hρ hρ0 (by positivity)
    have h2 : 4 * C₀ / R ^ 2 * (R / 4) = C₀ / R := by field_simp
    rw [h2] at h1
    calc K * ρ / 2 * ℓ ≤ C₀ / R / 2 * ℓ := by gcongr
      _ = C₀ * ℓ / (2 * R) := by field_simp
  have hx1 : C₀ * ℓ / (2 * R) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hsmall
  have hx0 : 0 ≤ K * ρ / 2 * ℓ := by positivity
  have habs := Real.abs_exp_sub_one_le (x := K * ρ / 2 * ℓ)
    (by rw [abs_of_nonneg hx0]; linarith)
  rw [abs_of_nonneg hx0] at habs
  have := (le_abs_self _).trans habs
  calc Real.exp (K * ρ / 2 * ℓ) - 1 ≤ 2 * (K * ρ / 2 * ℓ) := this
    _ ≤ 2 * (C₀ * ℓ / (2 * R)) := by gcongr
    _ = C₀ * ℓ / R := by field_simp

end RadialGauge

/-! ### SO(3) holonomy: rotations and Dirichlet's pigeonhole principle -/

section Rotations

open Matrix

/-- The rotation by `θ` about the third axis. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

theorem rotZ_mul (a b : ℝ) : rotZ a * rotZ b = rotZ (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring_nf

theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ]

theorem rotZ_pow (θ : ℝ) (k : ℕ) : rotZ θ ^ k = rotZ (k * θ) := by
  induction k with
  | zero => simp [rotZ_zero]
  | succ n ih =>
      rw [pow_succ, ih, rotZ_mul]
      congr 1
      push_cast
      ring

theorem rotZ_add_int_mul_two_pi (θ : ℝ) (n : ℤ) : rotZ (θ + n * (2 * Real.pi)) = rotZ θ := by
  simp only [rotZ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem rotZ_transpose_mul (θ : ℝ) : (rotZ θ)ᵀ * rotZ θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The squared Euclidean length on `ℝ³ = Fin 3 → ℝ`. -/
def sqNorm3 (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

theorem sqNorm3_nonneg (v : Fin 3 → ℝ) : 0 ≤ sqNorm3 v := by
  unfold sqNorm3; positivity

theorem sqNorm3_eq_dotProduct (v : Fin 3 → ℝ) : sqNorm3 v = v ⬝ᵥ v := by
  simp [sqNorm3, dotProduct, Fin.sum_univ_three, sq]

/-- Orthogonal matrices preserve the Euclidean length. -/
theorem sqNorm3_mulVec_of_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1)
    (v : Fin 3 → ℝ) : sqNorm3 (Q *ᵥ v) = sqNorm3 v := by
  rw [sqNorm3_eq_dotProduct, sqNorm3_eq_dotProduct, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- **Deviation of a rotation**: `|(R_θ - 1) v|² = (2 - 2 cos θ)(v₀² + v₁²) ≤ θ² |v|²`. -/
theorem sqNorm3_rotZ_sub_one_le (θ : ℝ) (v : Fin 3 → ℝ) :
    sqNorm3 ((rotZ θ - 1) *ᵥ v) ≤ θ ^ 2 * sqNorm3 v := by
  have e : sqNorm3 ((rotZ θ - 1) *ᵥ v) = (2 - 2 * Real.cos θ) * (v 0 ^ 2 + v 1 ^ 2) := by
    simp [sqNorm3, rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.one_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [e]
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h2 : 2 - 2 * Real.cos θ ≤ θ ^ 2 := by linarith
  have hv : v 0 ^ 2 + v 1 ^ 2 ≤ sqNorm3 v := by unfold sqNorm3; nlinarith [sq_nonneg (v 2)]
  calc (2 - 2 * Real.cos θ) * (v 0 ^ 2 + v 1 ^ 2) ≤ θ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ θ ^ 2 * sqNorm3 v := mul_le_mul_of_nonneg_left hv (sq_nonneg θ)

/-- Powers of a rotation in axis–angle form `R = Q R_ϑ Qᵀ` (Euler's rotation theorem puts every
element of `SO(3)` in this form): `R^k = Q R_{kϑ} Qᵀ`. -/
theorem conj_rotZ_pow {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (ϑ : ℝ) (k : ℕ) :
    (Q * rotZ ϑ * Qᵀ) ^ k = Q * rotZ (k * ϑ) * Qᵀ := by
  induction k with
  | zero => simp [rotZ_zero, mul_eq_one_comm.mp hQ]
  | succ n ih =>
      rw [pow_succ, ih]
      have e : Q * rotZ (n * ϑ) * Qᵀ * (Q * rotZ ϑ * Qᵀ) =
          Q * (rotZ (n * ϑ) * (Qᵀ * Q) * rotZ ϑ) * Qᵀ := by
        simp only [Matrix.mul_assoc]
      rw [e, hQ, Matrix.mul_one, rotZ_mul,
        show (n : ℝ) * ϑ + ϑ = ((n + 1 : ℕ) : ℝ) * ϑ by push_cast; ring]

/-- Deviation of a rotation in axis–angle form: `|(Q R_θ Qᵀ - 1) v|² ≤ θ² |v|²`. -/
theorem sqNorm3_conj_rotZ_sub_one_le {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1)
    (θ : ℝ) (v : Fin 3 → ℝ) : sqNorm3 ((Q * rotZ θ * Qᵀ - 1) *ᵥ v) ≤ θ ^ 2 * sqNorm3 v := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have e : (Q * rotZ θ * Qᵀ - 1) *ᵥ v = Q *ᵥ ((rotZ θ - 1) *ᵥ (Qᵀ *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hQQ]
  have hQt : Qᵀᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hQQ
  rw [e, sqNorm3_mulVec_of_orthogonal hQ]
  calc sqNorm3 ((rotZ θ - 1) *ᵥ (Qᵀ *ᵥ v)) ≤ θ ^ 2 * sqNorm3 (Qᵀ *ᵥ v) :=
        sqNorm3_rotZ_sub_one_le θ _
    _ = θ ^ 2 * sqNorm3 v := by rw [sqNorm3_mulVec_of_orthogonal hQt]

/-- **Dirichlet's pigeonhole principle for rotation angles.** For every angle `ϑ` and `K ≥ 1`,
some `1 ≤ k ≤ K` has `k ϑ` within `2π / (K + 1)` of `2π ℤ`. -/
theorem exists_rotation_power_near_one (ϑ : ℝ) {K : ℕ} (hK : 0 < K) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
      ∃ n : ℤ, |(k : ℝ) * ϑ - n * (2 * Real.pi)| ≤ 2 * Real.pi / (K + 1) := by
  obtain ⟨j, k, hk0, hkK, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (ϑ / (2 * Real.pi)) hK
  refine ⟨k.toNat, by omega, by omega, j, ?_⟩
  have hk : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    have : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg hk0.le
    exact_mod_cast this
  rw [hk]
  have hpi : 0 < 2 * Real.pi := by positivity
  have e : (k : ℝ) * ϑ - j * (2 * Real.pi) = 2 * Real.pi * (k * (ϑ / (2 * Real.pi)) - j) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hpi]
  calc 2 * Real.pi * |(k : ℝ) * (ϑ / (2 * Real.pi)) - j| ≤ 2 * Real.pi * (1 / (K + 1)) :=
        mul_le_mul_of_nonneg_left hjk hpi.le
    _ = 2 * Real.pi / (K + 1) := by ring

/-- **Holonomy pigeonhole (Step 4).** Let the parallel transport around a short loop of length
`ℓ ∈ (0, 1]` be the rotation `R = Q R_ϑ Qᵀ`. Some iterate `1 ≤ k ≤ ⌈ℓ^{-1/2}⌉` has
`|(R^k - 1) v| ≤ 2π √ℓ |v|`, while the iterated loop has length `k ℓ ≤ 2 √ℓ`. -/
theorem holonomy_pigeonhole {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (ϑ : ℝ) {ℓ : ℝ}
    (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ⌈(√ℓ)⁻¹⌉₊ ∧ (k : ℝ) * ℓ ≤ 2 * √ℓ ∧
      ∀ v, sqNorm3 (((Q * rotZ ϑ * Qᵀ) ^ k - 1) *ᵥ v) ≤ (2 * Real.pi * √ℓ) ^ 2 * sqNorm3 v := by
  set K := ⌈(√ℓ)⁻¹⌉₊ with hKdef
  have hs : 0 < √ℓ := Real.sqrt_pos.mpr hℓ0
  have hs1 : √ℓ ≤ 1 := Real.sqrt_le_one.mpr hℓ1
  have hl : ℓ = √ℓ * √ℓ := (Real.mul_self_sqrt hℓ0.le).symm
  have hKge : (√ℓ)⁻¹ ≤ K := Nat.le_ceil _
  have hKlt : (K : ℝ) < (√ℓ)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨k, hk1, hkK, n, hn⟩ := exists_rotation_power_near_one ϑ hK0
  refine ⟨k, hk1, hkK, ?_, ?_⟩
  · have hk : (k : ℝ) < (√ℓ)⁻¹ + 1 := lt_of_le_of_lt (by exact_mod_cast hkK) hKlt
    have h1 : (k : ℝ) * ℓ ≤ ((√ℓ)⁻¹ + 1) * ℓ := mul_le_mul_of_nonneg_right hk.le hℓ0.le
    have h2 : ((√ℓ)⁻¹ + 1) * ℓ = √ℓ + ℓ := by
      rw [add_mul, inv_mul_eq_div, Real.div_sqrt, one_mul]
    have h3 : ℓ ≤ √ℓ := by
      calc ℓ = √ℓ * √ℓ := hl
        _ ≤ √ℓ * 1 := mul_le_mul_of_nonneg_left hs1 hs.le
        _ = √ℓ := mul_one _
    linarith
  · intro v
    rw [conj_rotZ_pow hQ, ← rotZ_add_int_mul_two_pi ((k : ℝ) * ϑ) (-n)]
    refine (sqNorm3_conj_rotZ_sub_one_le hQ _ v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sqNorm3_nonneg v)
    have hK1 : 2 * Real.pi / (K + 1) ≤ 2 * Real.pi * √ℓ := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ √ℓ * K := by
        have := mul_le_mul_of_nonneg_left hKge hs.le
        rwa [mul_inv_cancel₀ hs.ne'] at this
      nlinarith [Real.pi_pos]
    have habs : |(k : ℝ) * ϑ + ((-n : ℤ) : ℝ) * (2 * Real.pi)| ≤ 2 * Real.pi * √ℓ := by
      push_cast
      rw [show (k : ℝ) * ϑ + -(n : ℝ) * (2 * Real.pi) = (k : ℝ) * ϑ - n * (2 * Real.pi) by ring]
      exact hn.trans hK1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2

end Rotations

/-! ### Rejoining: carrying short loops along geodesics -/

section Rejoining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Length of the rejoined loop (Step 4).** For the cylinder `H(t, τ) = exp_{β(τ)}(t Γ(τ))`,
the field `J_τ(t) = ∂_τ H(t, τ)` is a Jacobi field along `t ↦ H(t, τ)` with `J_τ(0) = β'(τ)` and
`J_τ'(0) = D_τ Γ(τ)`, and the tidal operator is bounded by `K`. Then the loop `H(1, ·)` has
length at most `e^{(1+K)/2} (L(β) + ∫ |D_τ Γ|)`. -/
theorem rejoined_loop_length_le {Jf Jf' : ℝ → ℝ → E} {𝓡 : ℝ → ℝ → E →L[ℝ] E} {K : ℝ}
    (hK : 0 ≤ K)
    (hJ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (Jf τ) (Jf' τ t) t)
    (hJ' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (Jf' τ) (-(𝓡 τ t (Jf τ t))) t)
    (h𝓡 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖𝓡 τ t‖ ≤ K)
    (hint1 : IntervalIntegrable (fun τ => ‖Jf τ 1‖) volume 0 1)
    (hint2 : IntervalIntegrable (fun τ => ‖Jf τ 0‖) volume 0 1)
    (hint3 : IntervalIntegrable (fun τ => ‖Jf' τ 0‖) volume 0 1) :
    ∫ τ in (0 : ℝ)..1, ‖Jf τ 1‖ ≤
      Real.exp ((1 + K) / 2) * ((∫ τ in (0 : ℝ)..1, ‖Jf τ 0‖) + ∫ τ in (0 : ℝ)..1, ‖Jf' τ 0‖) := by
  have hpt : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖Jf τ 1‖ ≤ Real.exp ((1 + K) / 2) * (‖Jf τ 0‖ + ‖Jf' τ 0‖) := by
    intro τ hτ
    have h := jacobi_norm_le hK (hJ τ hτ) (hJ' τ hτ) (h𝓡 τ hτ) (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at h
    linarith
  calc ∫ τ in (0 : ℝ)..1, ‖Jf τ 1‖
      ≤ ∫ τ in (0 : ℝ)..1, Real.exp ((1 + K) / 2) * (‖Jf τ 0‖ + ‖Jf' τ 0‖) :=
        intervalIntegral.integral_mono_on zero_le_one hint1 ((hint2.add hint3).const_mul _) hpt
    _ = Real.exp ((1 + K) / 2) * ((∫ τ in (0 : ℝ)..1, ‖Jf τ 0‖) + ∫ τ in (0 : ℝ)..1, ‖Jf' τ 0‖) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint2 hint3]

/-- **The rejoined loop is short.** If the base loop `β = k γ₀` has length `≤ 2 √ℓ` and the chord
`W(u) = (1 - u) R^k v₀ + u v₀` has `|D_u W| = |v₀ - R^k v₀| ≤ 2π √ℓ D` (`|v₀| ≤ D`, the
diameter), the loop through `q` has length at most `e^{(1+K)/2} (2 + 2π D) √ℓ`. -/
theorem rejoined_loop_short {Jf Jf' : ℝ → ℝ → E} {𝓡 : ℝ → ℝ → E →L[ℝ] E} {K ℓ D : ℝ}
    (hK : 0 ≤ K)
    (hJ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (Jf τ) (Jf' τ t) t)
    (hJ' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (Jf' τ) (-(𝓡 τ t (Jf τ t))) t)
    (h𝓡 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖𝓡 τ t‖ ≤ K)
    (hint1 : IntervalIntegrable (fun τ => ‖Jf τ 1‖) volume 0 1)
    (hint2 : IntervalIntegrable (fun τ => ‖Jf τ 0‖) volume 0 1)
    (hint3 : IntervalIntegrable (fun τ => ‖Jf' τ 0‖) volume 0 1)
    (hβ : ∫ τ in (0 : ℝ)..1, ‖Jf τ 0‖ ≤ 2 * √ℓ)
    (hΓ : ∫ τ in (0 : ℝ)..1, ‖Jf' τ 0‖ ≤ 2 * Real.pi * √ℓ * D) :
    ∫ τ in (0 : ℝ)..1, ‖Jf τ 1‖ ≤ Real.exp ((1 + K) / 2) * (2 + 2 * Real.pi * D) * √ℓ := by
  have h := rejoined_loop_length_le hK hJ hJ' h𝓡 hint1 hint2 hint3
  have he := Real.exp_pos ((1 + K) / 2)
  calc ∫ τ in (0 : ℝ)..1, ‖Jf τ 1‖
      ≤ Real.exp ((1 + K) / 2) * (2 * √ℓ + 2 * Real.pi * √ℓ * D) :=
        h.trans (mul_le_mul_of_nonneg_left (add_le_add hβ hΓ) he.le)
    _ = Real.exp ((1 + K) / 2) * (2 + 2 * Real.pi * D) * √ℓ := by ring

end Rejoining

/-! ### Short-loop survival: the algebraic and Gauss–Bonnet cores of Steps 2–3 -/

section ShortLoopSurvival

/-- The mod-`2` intersection (cup-product) form on `H¹(T²; ℤ/2) = (ℤ/2)²`. -/
def cup2 (v w : Fin 2 → ZMod 2) : ZMod 2 := v 0 * w 1 + v 1 * w 0

/-- Two classes with vanishing mod-`2` cup product are dependent. -/
theorem cup2_isotropic_pair (v w : Fin 2 → ZMod 2) (h : cup2 v w = 0) :
    v = 0 ∨ w = 0 ∨ v = w := by
  revert v w
  decide

/-- **Isotropic restriction images have dimension `≤ 1`.** A set of classes in
`H¹(T_m; ℤ/2)` on which the cup product vanishes identically has at most two elements, i.e. is
`{0}` or a line. (In Step 3 this is the restriction image of `H¹(U; ℤ/2)`, isotropic because
`∫_{T_m} df₁ ∧ df₂` is an integer of size `O(|T_m|)`.) -/
theorem isotropic_card_le_two (S : Finset (Fin 2 → ZMod 2))
    (hS : ∀ v ∈ S, ∀ w ∈ S, cup2 v w = 0) : S.card ≤ 2 := by
  have h1 : (S.erase 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun v hv w hw => ?_
    obtain ⟨hv0, hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨hw0, hw⟩ := Finset.mem_erase.mp hw
    rcases cup2_isotropic_pair v w (hS v hv w hw) with h | h | h
    · exact absurd h hv0
    · exact absurd h hw0
    · exact h
  have h2 := Finset.pred_card_le_card_erase (s := S) (a := 0)
  omega

/-- **Isotropic subspaces of `H¹(T²; ℤ/2)` are at most lines**: a subspace on which the mod-`2`
cup product vanishes has dimension `≤ 1`. -/
theorem isotropic_finrank_le_one (W : Submodule (ZMod 2) (Fin 2 → ZMod 2))
    (hW : ∀ v ∈ W, ∀ w ∈ W, cup2 v w = 0) : Module.finrank (ZMod 2) W ≤ 1 := by
  classical
  have hcard : Fintype.card W ≤ 2 := by
    have h := isotropic_card_le_two (Finset.univ.filter (· ∈ W)) (by
      intro v hv w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
      exact hW v hv w hw)
    rwa [← Fintype.card_subtype] at h
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [ZMod.card] at h
  by_contra hd
  push Not at hd
  have : 2 ^ 2 ≤ 2 ^ Module.finrank (ZMod 2) W := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- Subadditivity of dimension over a finite family of subspaces. -/
theorem finrank_biSup_le {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : ι → Submodule K V) (s : Finset ι) :
    Module.finrank K ↥(⨆ i ∈ s, W i) ≤ ∑ i ∈ s, Module.finrank K (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

/-- **Each boundary image is a line (Step 3).** If `b` subspaces of dimension `≤ 1` span a
`b`-dimensional space (the images of `H₁(T_m; ℤ/2) → H₁(U; ℤ/2) ≅ (ℤ/2)^b`), each has
dimension exactly `1`. -/
theorem finrank_eq_one_of_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {b : ℕ} (hV : Module.finrank K V = b) (W : Fin b → Submodule K V)
    (hle : ∀ i, Module.finrank K (W i) ≤ 1) (hspan : ⨆ i, W i = ⊤) :
    ∀ i, Module.finrank K (W i) = 1 := by
  classical
  have hsum : b ≤ ∑ i, Module.finrank K (W i) := by
    have h := finrank_biSup_le W Finset.univ
    have e : (⨆ i ∈ (Finset.univ : Finset (Fin b)), W i) = ⊤ := by
      simpa only [Finset.mem_univ, iSup_true] using hspan
    rw [e, finrank_top, hV] at h
    exact h
  intro i₀
  by_contra hne
  have h0 : Module.finrank K (W i₀) = 0 := by have := hle i₀; omega
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin b))
    (fun i => Module.finrank K (W i)) (Finset.mem_univ i₀)
  have hrest : ∑ i ∈ Finset.univ.erase i₀, Module.finrank K (W i) ≤
      (Finset.univ.erase i₀).card • 1 :=
    Finset.sum_le_card_nsmul (Finset.univ.erase i₀) (fun i => Module.finrank K (W i)) 1
      fun i _ => hle i
  rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hrest
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h => (h ▸ i₀).elim0
  omega

/-- The integral cut-off sum `f = Σⱼ ψⱼ cᵢⱼ` is well defined modulo `1`: on overlaps the
transition is the integer `cᵢₖ`, given the `3`-clique cocycle relation `cᵢⱼ - cₖⱼ = cᵢₖ` on
every center `j` with `ψⱼ ≠ 0`, and `Σⱼ ψⱼ = 1`. -/
theorem cocycle_transition {ι : Type*} (s : Finset ι) (ψ : ι → ℝ) (c : ι → ι → ℤ) {i k : ι}
    (hψ : ∑ j ∈ s, ψ j = 1) (hcl : ∀ j ∈ s, ψ j ≠ 0 → c i j - c k j = c i k) :
    ∑ j ∈ s, ψ j * c i j - ∑ j ∈ s, ψ j * c k j = c i k := by
  rw [← Finset.sum_sub_distrib]
  have : ∀ j ∈ s, ψ j * c i j - ψ j * c k j = ψ j * c i k := by
    intro j hj
    by_cases h0 : ψ j = 0
    · simp [h0]
    · rw [← mul_sub, ← Int.cast_sub, hcl j hj h0]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hψ, one_mul]

/-- **Parity of the Euler characteristic.** For a compact orientable surface with components of
genus `g_c` and `b_c` boundary circles, `χ = Σ (2 - 2 g_c - b_c) ≡ Σ b_c (mod 2)`. -/
theorem euler_char_modEq {ι : Type*} (s : Finset ι) (g b : ι → ℤ) :
    (∑ i ∈ s, (2 - 2 * g i - b i)) ≡ ∑ i ∈ s, b i [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨∑ i ∈ s, (b i + g i - 1), ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An odd total number of boundary circles forces an odd, hence nonzero, Euler
characteristic. -/
theorem euler_char_odd {ι : Type*} (s : Finset ι) (g b : ι → ℤ) (hodd : Odd (∑ i ∈ s, b i)) :
    Odd (∑ i ∈ s, (2 - 2 * g i - b i)) := by
  have h := euler_char_modEq s g b
  rw [Int.odd_iff] at hodd ⊢
  rw [h]
  exact hodd

/-- **Cut tori (Step 1).** A closed orientable surface (`χ` even) whose total curvature
`∫ K = 2π χ` is at most `C A` in absolute value with `C A < 4π` is a torus: `χ = 0`. -/
theorem euler_eq_zero_of_small_curvature {χ : ℤ} (heven : Even χ) {totalK C A : ℝ}
    (hGB : 2 * Real.pi * χ = totalK) (hK : |totalK| ≤ C * A) (hsmall : C * A < 4 * Real.pi) :
    χ = 0 := by
  have hpi := Real.pi_pos
  have h1 : |(χ : ℝ)| < 2 := by
    have : |2 * Real.pi * (χ : ℝ)| < 4 * Real.pi := by rw [hGB]; linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
    nlinarith
  have h2 : |χ| < 2 := by exact_mod_cast h1
  obtain ⟨r, hr⟩ := heven
  rw [abs_lt] at h2
  omega

/-- **Gauss–Bonnet contradiction (Steps 2–3).** A surface with odd Euler characteristic and
`2π |χ| ≤ C (Area + Length(∂))` satisfies `2π ≤ C (Area + Length(∂))`; hence along a sequence
with `Area + Length(∂) → 0` no such level set exists. -/
theorem two_pi_le_of_odd_euler {χ : ℤ} (hodd : Odd χ) {C A L : ℝ}
    (hGB : 2 * Real.pi * |(χ : ℝ)| ≤ C * (A + L)) : 2 * Real.pi ≤ C * (A + L) := by
  have h1 : (1 : ℝ) ≤ |(χ : ℝ)| := by
    have : χ ≠ 0 := by rintro rfl; simp at hodd
    have : 1 ≤ |χ| := Int.one_le_abs this
    exact_mod_cast this
  nlinarith [Real.pi_pos]

/-- **No short circle bounds a disk.** Gauss–Bonnet on a disk `D ⊆ T_m` bounded by a circle of
small geodesic curvature gives `2π ≤ C (|T_m| + Length)`. -/
theorem no_small_disk {C A L : ℝ} (hGB : 2 * Real.pi * 1 ≤ C * (A + L)) (hsmall : C * (A + L) < 2 * Real.pi) :
    False := by
  linarith

/-- **The dual-curve estimate (Step 2, `eq:V2`).** If the restricted harmonic form `η` on `T`
satisfies `min |η| ≥ max |η| / 2`, `max |η| ≥ M_θ / 2`, and a primitive curve `c` dual to `[η]`
gives `∫_T |η|² = |∫_c *η| ≤ length(c) max|η|`, then `M_θ A ≤ 8 length(c)`. -/
theorem dual_curve_bound {A mx Mθ ℓ intEta : ℝ} (hA : 0 ≤ A) (hMθ : 0 < Mθ)
    (hmx : Mθ / 2 ≤ mx) (hlow : A * mx ^ 2 / 4 ≤ intEta) (hup : intEta ≤ ℓ * mx) :
    Mθ * A ≤ 8 * ℓ := by
  have hmx0 : 0 < mx := by linarith
  have h1 : A * mx ^ 2 / 4 ≤ ℓ * mx := hlow.trans hup
  have h2 : A * mx ≤ 4 * ℓ := by
    have : (A * mx / 4) * mx ≤ ℓ * mx := by nlinarith
    have := le_of_mul_le_mul_right this hmx0
    linarith
  have h3 : Mθ * A ≤ 2 * mx * A := mul_le_mul_of_nonneg_right (by linarith) hA
  linarith

/-- **The short-loop length bound (Step 2).** Averaging Gauss–Bonnet over the regular levels of
the circle map gives `2π ≤ C (M_θ ∫_P r⁻² + ∫ |∇θ|² / |θ| + M_θ A)`; with `∫_P r⁻² ≤ C₁ A`
(`eq:V1`), `∫ |∇θ|² / |θ| ≤ C₂ M_θ A` (refined Kato) and `M_θ A ≤ 8 ℓ` (`eq:V2`) this yields
`ℓ ≥ ℓ_* = 2π / (8 C (C₁ + C₂ + 1))`. -/
theorem short_loop_length_ge {C C₁ C₂ Mθ A I₁ I₂ ℓ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hMθ : 0 ≤ Mθ)
    (hGB : 2 * Real.pi ≤ C * (Mθ * I₁ + I₂ + Mθ * A)) (hI₁ : I₁ ≤ C₁ * A)
    (hI₂ : I₂ ≤ C₂ * (Mθ * A)) (hV2 : Mθ * A ≤ 8 * ℓ) :
    2 * Real.pi / (8 * C * (C₁ + C₂ + 1)) ≤ ℓ := by
  have hpi := Real.pi_pos
  have h1 : C * (Mθ * I₁ + I₂ + Mθ * A) ≤ C * ((C₁ + C₂ + 1) * (Mθ * A)) := by
    apply mul_le_mul_of_nonneg_left _ hC
    have : Mθ * I₁ ≤ Mθ * (C₁ * A) := mul_le_mul_of_nonneg_left hI₁ hMθ
    nlinarith
  have h2 : C * ((C₁ + C₂ + 1) * (Mθ * A)) ≤ C * ((C₁ + C₂ + 1) * (8 * ℓ)) := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact mul_le_mul_of_nonneg_left hV2 (by linarith)
  have h3 : 2 * Real.pi ≤ 8 * C * (C₁ + C₂ + 1) * ℓ := by nlinarith
  have hpos : 0 < 8 * C * (C₁ + C₂ + 1) := by
    rcases eq_or_lt_of_le hC with h | h
    · rw [← h] at h3; linarith
    · positivity
  rw [div_le_iff₀ hpos]
  linarith

/-- **Refined Kato inequality** in an adapted frame: for the symmetric trace-free Hessian `a` of
a harmonic one-form in dimension three and the frame vector `e = e₀`,
`|∇θ(e)|² = a₀₀² + a₁₀² + a₂₀² ≤ (2/3) |∇θ|²`. -/
theorem refined_kato_frame (a : Fin 3 → Fin 3 → ℝ) (hsym : ∀ i j, a i j = a j i)
    (htr : a 0 0 + a 1 1 + a 2 2 = 0) :
    a 0 0 ^ 2 + a 1 0 ^ 2 + a 2 0 ^ 2 ≤ 2 / 3 * ∑ i, ∑ j, a i j ^ 2 := by
  simp only [Fin.sum_univ_three]
  rw [hsym 0 1, hsym 0 2, hsym 1 2]
  have h0 : a 0 0 = -(a 1 1 + a 2 2) := by linarith
  rw [h0]
  nlinarith [sq_nonneg (a 1 1 - a 2 2), sq_nonneg (a 2 1), sq_nonneg (a 1 0),
    sq_nonneg (a 2 0)]

end ShortLoopSurvival

/-! ### The Lagrangian boundary relation and the trunk contradiction (Step 4) -/

section Lagrangian

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The boundary intersection pairing on `⊕ᵢ H₁(Tᵢ; 𝕜) = ⊕ᵢ 𝕜²` in bases `(hᵢ, qᵢ)` with
`[hᵢ, qᵢ] = 1`. -/
def bdryForm (v w : ι → 𝕜 × 𝕜) : 𝕜 := ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1)

/-- The class `hᵢ` on the `i`-th boundary torus. -/
def hCls (i : ι) : ι → 𝕜 × 𝕜 := Pi.single i (1, 0)

/-- The class `qᵢ` on the `i`-th boundary torus. -/
def qCls (i : ι) : ι → 𝕜 × 𝕜 := Pi.single i (0, 1)

theorem bdryForm_hCls (i : ι) (w : ι → 𝕜 × 𝕜) : bdryForm (hCls i) w = (w i).2 := by
  rw [bdryForm, Finset.sum_eq_single i]
  · simp [hCls]
  · intro j _ hj
    simp [hCls, Pi.single_eq_of_ne hj]
  · simp

theorem eq_sum_hCls_qCls (w : ι → 𝕜 × 𝕜) :
    w = ∑ i, ((w i).1 • hCls i + (w i).2 • qCls i) := by
  funext j
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, hCls, qCls, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

/-- **The Lagrangian boundary relation (`eq:lagrel`).** Let `π : ⊕ᵢ H₁(Tᵢ; 𝕜) → H₁(U; 𝕜)` be
the boundary inclusion, sending each short class `hᵢ` to the same `h ≠ 0`, with kernel `K_U`
Lagrangian for the boundary pairing (isotropic by Stokes, and coisotropic by boundary duality).
Then `Σᵢ π(qᵢ) = C h` for some `C`, for every number `b ≥ 1` of boundary tori and without any
Seifert classification of `U`. -/
theorem lagrangian_boundary_relation {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (π : (ι → 𝕜 × 𝕜) →ₗ[𝕜] W) {h : W} (hh : h ≠ 0) (hπh : ∀ i, π (hCls i) = h)
    (hiso : ∀ v ∈ LinearMap.ker π, ∀ w ∈ LinearMap.ker π, bdryForm v w = 0)
    (hcoiso : ∀ v, (∀ w ∈ LinearMap.ker π, bdryForm v w = 0) → v ∈ LinearMap.ker π)
    (i₀ : ι) : ∃ C : 𝕜, ∑ i, π (qCls i) = C • h := by
  -- an element of the kernel with nonzero `q`-coefficient
  have hex : ∃ w ∈ LinearMap.ker π, (w i₀).2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hmem : hCls i₀ ∈ LinearMap.ker π := hcoiso _ fun w hw => by
      rw [bdryForm_hCls]; exact hcon w hw
    exact hh (by rw [← hπh i₀]; exact hmem)
  obtain ⟨w, hw, hβ⟩ := hex
  -- all `q`-coefficients of `w` agree, by isotropy against `h_{i₀} - h_j`
  have hall : ∀ j, (w j).2 = (w i₀).2 := by
    intro j
    have hk : hCls i₀ - hCls j ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hπh, hπh, sub_self]
    have h0 := hiso _ hk w hw
    have e : bdryForm (hCls i₀ - hCls j) w = (w i₀).2 - (w j).2 := by
      have hlin : ∀ u u' : ι → 𝕜 × 𝕜, bdryForm (u - u') w = bdryForm u w - bdryForm u' w := by
        intro u u'
        simp only [bdryForm, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlin, bdryForm_hCls, bdryForm_hCls]
    rw [e] at h0
    exact (sub_eq_zero.mp h0).symm
  set β := (w i₀).2
  have hπw : π w = (∑ i, (w i).1) • h + β • ∑ i, π (qCls i) := by
    conv_lhs => rw [eq_sum_hCls_qCls w]
    simp only [map_sum, map_add, map_smul, hπh, hall, Finset.sum_add_distrib, ← Finset.sum_smul,
      ← Finset.smul_sum]
  have h0 : π w = 0 := hw
  refine ⟨-(β⁻¹ * ∑ i, (w i).1), ?_⟩
  rw [h0] at hπw
  have : β • ∑ i, π (qCls i) = -((∑ i, (w i).1) • h) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hπw.symm
  calc ∑ i, π (qCls i) = β⁻¹ • (β • ∑ i, π (qCls i)) := by
        rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
    _ = -(β⁻¹ * ∑ i, (w i).1) • h := by
        rw [this, smul_neg, smul_smul, neg_smul]

/-- **Injectivity along the trunk.** On a trunk region `V_k` bounded by `T_in`, `T_out` with
boundary kernel spanned by `h_in - h_out` and `q_in + q_out - C h_in`, the inclusion of
`H₁(T_in)` is injective (an element of the kernel supported on one torus vanishes). Coordinates
`((x_in, y_in), (x_out, y_out))` refer to the bases `(h, q)`. -/
theorem trunk_inclusion_injective {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (π : (𝕜 × 𝕜) × (𝕜 × 𝕜) →ₗ[𝕜] W) (C : 𝕜)
    (hker : LinearMap.ker π = Submodule.span 𝕜 {((1, 0), (-1, 0)), ((-C, 1), (0, 1))}) :
    Function.Injective fun v : 𝕜 × 𝕜 => π (v, 0) := by
  intro v v' hvv'
  have hmem : (v - v', (0 : 𝕜 × 𝕜)) ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker]
    have : (v - v', (0 : 𝕜 × 𝕜)) = (v, 0) - (v', 0) := by simp
    rw [this, map_sub]
    exact sub_eq_zero.mpr hvv'
  rw [hker, Submodule.mem_span_pair] at hmem
  obtain ⟨a, c, hac⟩ := hmem
  have h1 := congrArg (fun p => p.2.1) hac
  have h2 := congrArg (fun p => p.2.2) hac
  have h3 := congrArg (fun p => p.1) hac
  simp at h1 h2 h3
  rw [h1, h2] at h3
  simp at h3
  exact sub_eq_zero.mp h3.symm

/-- **The final contradiction of Step 4.** There is no injective linear map from
`H₁(T; 𝕜) = 𝕜²` into a one-dimensional space (the first homology of the unbounded exterior). -/
theorem not_injective_two_to_one (f : 𝕜 × 𝕜 →ₗ[𝕜] 𝕜) : ¬ Function.Injective f := by
  intro hf
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

end Lagrangian

/-! ### Injectivity radius and normal-chart embeddings (Proposition A.2(a)) -/

section InjectivityRadius

/-- **Injectivity-radius lower bound.** At a point realizing the minimal injectivity radius `ι`,
the closed geodesic `σ` of length `2ι` yields the preimages `vₘ = 2mι σ'(0)`, `0 ≤ m < M`, of
`x_*` with `|vₘ| < R₁`; the area formula with multiplicity gives `M Vol B(x_*, r₁) ≤ C₃` for
every such `M`. Then `R₁ Vol B(x_*, r₁) ≤ 2 C₃ ι`, so a volume lower bound `Vol ≥ v` (Bishop–
Gromov) bounds `ι ≥ R₁ v / (2 C₃)` away from zero. -/
theorem injectivity_radius_lower_bound {ι R₁ V C₃ : ℝ} (hι : 0 < ι) (hR₁ : 0 < R₁) (hV : 0 ≤ V)
    (hcount : ∀ M : ℕ, 2 * ((M : ℝ) - 1) * ι < R₁ → M * V ≤ C₃) : R₁ * V ≤ 2 * C₃ * ι := by
  set M := ⌈R₁ / (2 * ι)⌉₊
  have hM1 : (M : ℝ) < R₁ / (2 * ι) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM2 : R₁ / (2 * ι) ≤ M := Nat.le_ceil _
  have hlt : 2 * ((M : ℝ) - 1) * ι < R₁ := by
    have : (M : ℝ) - 1 < R₁ / (2 * ι) := by linarith
    have := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < 2 * ι)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have h := hcount M hlt
  have h3 : R₁ / (2 * ι) * V ≤ C₃ := (mul_le_mul_of_nonneg_right hM2 hV).trans h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
  linarith

/-- **The `τ`-estimate for the cut-off normal-chart embedding.** With `χ ≡ 1` on `[0, 2a]`, if
`|e_α(x)| ≤ a` and the `α`-blocks `(χ, χ e_α)` of `F_emb(x)` and `F_emb(y)` differ by less than
`τ ≤ min(1/5, a/5)`, then `χ(|e_α(y)|) > 4/5` and `|e_α(y)| < 3a/2`. -/
theorem chart_block_reading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a τ χy : ℝ} {ex ey : E} (hτ : τ ≤ 1 / 5) (hτa : τ ≤ a / 5)
    (hex : ‖ex‖ ≤ a) (h1 : |χy - 1| < τ) (h2 : ‖χy • ey - ex‖ < τ) :
    4 / 5 < χy ∧ ‖ey‖ < 3 / 2 * a := by
  have hχ : 4 / 5 < χy := by
    have := (abs_lt.mp h1).1
    linarith
  refine ⟨hχ, ?_⟩
  have hn : ‖χy • ey‖ < a + τ := by
    calc ‖χy • ey‖ = ‖(χy • ey - ex) + ex‖ := by rw [sub_add_cancel]
      _ ≤ ‖χy • ey - ex‖ + ‖ex‖ := norm_add_le _ _
      _ < τ + a := by linarith
      _ = a + τ := add_comm _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hn
  have hey := norm_nonneg ey
  nlinarith

end InjectivityRadius

end StationaryEnds.RiemannianAppendix
