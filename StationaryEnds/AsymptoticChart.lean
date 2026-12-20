module

public import StationaryEnds.NutObstruction
public import StationaryEnds.ExteriorRigidity

/-!
# Asymptotic chart linearization (chart uniqueness Step 1) and the ADM energy flux

* `exists_limit_of_deriv_decay`: a map on the exterior of a real inner-product space with
  `‖Df‖ ≤ K ‖y‖⁻ᵖ⁻²` has a limit `L` at infinity with `‖f - L‖ = O(‖y‖⁻ᵖ⁻¹)` (integration along
  rays from infinity, and non-obtuse chords through an orthonormal pair).
* `chart_step_one` (Step 1 of chart uniqueness): a `C²` map `F` of the exterior of `ℝ³` pulling
  back `γ'` to `γ`, with `γ, γ' = I + O(R⁻²)`, `‖F y‖ ≥ c₀ ‖y‖` and `‖D²F‖ = O(R⁻³)`, satisfies
  `DF = O + O(R⁻²)` and `F = O y + c + O(R⁻¹)` with `O†O = 1`; `orthogonal_matrix_of_adjoint`
  represents `O` by a matrix with `Mᵀ M = M Mᵀ = 1`. `chart_uniqueness_chain` composes Step 1 with
  Step 2 (`radial_gronwall_uniqueness`): under the ray ODE inequality, `F = O y + c` exactly
  beyond a radius.
* `adm_flux_limit`: for `k = (1 + 2M₀/‖y‖) δ + h` with `‖∂h‖ ≤ C ‖y‖⁻³`, the ADM flux
  `(16π)⁻¹ ∮_{|y|=R} (∂ⱼ kᵢⱼ - ∂ᵢ kⱼⱼ) nⁱ dA` tends to `M₀` (sphere integration in the polar
  parametrization of `NutObstruction`, with `|flux - M₀| ≤ 9πC/(4R)`).
* Non-vacuity: `adm_flux_schwarzschild` (the isotropic Schwarzschild end, `h = 0`) and
  `chart_step_one_rotation_witness` (the rigid quarter turn `O ∈ SO(3)`, `O ≠ 1`, satisfies every
  hypothesis of Step 1, which then applies).
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Set Real MeasureTheory

set_option maxSynthPendingDepth 6

/-! ### Exterior limits from derivative decay -/

section ExteriorLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- Points of a chord between two points of the sphere of radius `R` making a non-obtuse angle
stay outside the ball of radius `R / 2`. -/
theorem norm_ge_of_mem_segment {a b z : E} {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ = R) (hb : ‖b‖ = R)
    (hab : 0 ≤ ⟪a, b⟫) (hz : z ∈ segment ℝ a b) : R / 2 ≤ ‖z‖ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hsq : R ^ 2 / 4 ≤ ‖s • a + t • b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht, ha, hb]
    have ht' : t = 1 - s := by linarith
    subst ht'
    nlinarith [mul_nonneg (mul_nonneg hs ht) hab, sq_nonneg (2 * s - 1), sq_nonneg R]
  have h2 : (R / 2) ^ 2 ≤ ‖s • a + t • b‖ ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2

/-- **Comparison on spheres**: across a non-obtuse chord of the sphere of radius `R`, a map with
`‖Df(z)‖ ≤ K ‖z‖^{-(p+2)}` outside `R/2` moves by at most `2^{p+3} K R^{-(p+1)}`. -/
theorem norm_sub_le_of_chord {f : E → X} {a b : E} {R K : ℝ} (p : ℕ) (hR : 0 < R)
    (ha : ‖a‖ = R) (hb : ‖b‖ = R) (hab : 0 ≤ ⟪a, b⟫)
    (hf : ∀ z, R / 2 ≤ ‖z‖ → DifferentiableAt ℝ f z)
    (hK : ∀ z, R / 2 ≤ ‖z‖ → ‖fderiv ℝ f z‖ ≤ K / ‖z‖ ^ (p + 2)) :
    ‖f b - f a‖ ≤ 2 ^ (p + 3) * K / R ^ (p + 1) := by
  have hseg : ∀ z ∈ segment ℝ a b, R / 2 ≤ ‖z‖ := fun z hz =>
    norm_ge_of_mem_segment hR.le ha hb hab hz
  have hK0 : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (hK a (by rw [ha]; linarith))
    rw [ha] at h1
    exact (div_nonneg_iff.mp h1).elim (fun h => h.1) fun h =>
      absurd h.2 (not_le.mpr (pow_pos hR _))
  have hbound : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ f z‖ ≤ K / (R / 2) ^ (p + 2) := fun z hz => by
    refine (hK z (hseg z hz)).trans ?_
    gcongr
    exact hseg z hz
  have h := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hf z (hseg z hz)) hbound (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have hba : ‖b - a‖ ≤ 2 * R := by
    calc ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
      _ = 2 * R := by rw [ha, hb]; ring
  calc ‖f b - f a‖ ≤ K / (R / 2) ^ (p + 2) * ‖b - a‖ := h
    _ ≤ K / (R / 2) ^ (p + 2) * (2 * R) := by gcongr
    _ = 2 ^ (p + 3) * K / R ^ (p + 1) := by
        rw [div_pow]
        field_simp
        ring

/-- **Integration along a ray from infinity**: `‖f(S u) - f(R u)‖ ≤ K / ((p+1) R^{p+1})` for
`R₀ ≤ R ≤ S`, if `‖Df(z)‖ ≤ K ‖z‖^{-(p+2)}` outside `R₀`. -/
theorem norm_ray_sub_le {f : E → X} {u : E} (hu : ‖u‖ = 1) {R₀ K : ℝ} (p : ℕ) (hR₀ : 0 < R₀)
    (hf : ∀ z, R₀ ≤ ‖z‖ → DifferentiableAt ℝ f z)
    (hK : ∀ z, R₀ ≤ ‖z‖ → ‖fderiv ℝ f z‖ ≤ K / ‖z‖ ^ (p + 2)) {R S : ℝ} (hR : R₀ ≤ R)
    (hRS : R ≤ S) : ‖f (S • u) - f (R • u)‖ ≤ K / ((p + 1) * R ^ (p + 1)) := by
  have hR0 : 0 < R := hR₀.trans_le hR
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hnorm : ∀ t, 0 < t → ‖t • u‖ = t := fun t ht => by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hK0 : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (hK (R • u) (by rw [hnorm R hR0]; exact hR))
    rw [hnorm R hR0] at h1
    exact (div_nonneg_iff.mp h1).elim (fun h => h.1) fun h =>
      absurd h.2 (not_le.mpr (pow_pos hR0 _))
  have hderiv : ∀ t, R ≤ t → HasDerivAt (fun s : ℝ => f (s • u)) (fderiv ℝ f (t • u) u) t :=
    fun t ht => by
      have hft := (hf (t • u) (by rw [hnorm t (hR0.trans_le ht)]; linarith)).hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ => s • u) u t := by
        simpa using (hasDerivAt_id t).smul_const u
      exact hft.comp_hasDerivAt t hl
  have hbd : ∀ t, R ≤ t → ‖fderiv ℝ f (t • u) u‖ ≤ K / t ^ (p + 2) := fun t ht => by
    have ht0 : 0 < t := hR0.trans_le ht
    calc ‖fderiv ℝ f (t • u) u‖ ≤ ‖fderiv ℝ f (t • u)‖ * ‖u‖ := (fderiv ℝ f (t • u)).le_opNorm u
      _ ≤ K / ‖t • u‖ ^ (p + 2) := by
          rw [hu, mul_one]; exact hK _ (by rw [hnorm t ht0]; linarith)
      _ = K / t ^ (p + 2) := by rw [hnorm t ht0]
  set B : ℝ → ℝ := fun t => K / (p + 1) * ((R ^ (p + 1))⁻¹ - (t ^ (p + 1))⁻¹)
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := R) (b := S)
    (f := fun t => f (t • u) - f (R • u)) (f' := fun t => fderiv ℝ f (t • u) u)
    (B := B) (B' := fun t => K / (p + 1) * (((p : ℝ) + 1) * t ^ p / (t ^ (p + 1)) ^ 2))
    (fun t ht => ((hderiv t ht.1).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht => ((hderiv t ht.1).sub_const (f (R • u))).hasDerivWithinAt) (by simp [B])
    (fun t ht => by
      have ht0 : t ≠ 0 := (hR0.trans_le ht.1).ne'
      exact ((continuousAt_const.sub ((continuous_pow (p + 1)).continuousAt.inv₀
        (pow_ne_zero _ ht0))).const_mul _).continuousWithinAt)
    (fun t ht => by
      have ht0 : t ≠ 0 := (hR0.trans_le ht.1).ne'
      have := ((hasDerivAt_inv_pow_succ p ht0).const_sub (R ^ (p + 1))⁻¹).const_mul (K / (p + 1))
      convert this.hasDerivWithinAt using 1
      ring)
    (fun t ht => by
      have ht0 : 0 < t := hR0.trans_le ht.1
      refine (hbd t ht.1).trans (le_of_eq ?_)
      field_simp
      ring)
    (right_mem_Icc.mpr hRS)
  refine hbound.trans ?_
  have hc : 0 ≤ K / (p + 1) := div_nonneg hK0 hp1.le
  calc B S ≤ K / (p + 1) * (R ^ (p + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr
          (pow_nonneg (hR0.le.trans hRS) _))) hc
    _ = K / ((p + 1) * R ^ (p + 1)) := by field_simp

/-- **Exterior limits from derivative decay.** In a real inner product space containing an
orthonormal pair, a map into a Banach space with `‖Df(z)‖ ≤ K ‖z‖^{-(p+2)}` outside `R₀` has a
limit `L` at infinity with `‖f(y) - L‖ ≤ (2^{p+4} + 1) K ‖y‖^{-(p+1)}` outside `2 R₀`: integrate
along one ray from infinity, then compare any point with that ray through at most two non-obtuse
chords of its sphere (the second via `±u'`). -/
theorem exists_limit_of_deriv_decay [CompleteSpace X] {u u' : E} (hu : ‖u‖ = 1)
    (hu' : ‖u'‖ = 1) (huu : ⟪u, u'⟫ = 0) {f : E → X} {R₀ K : ℝ} (p : ℕ) (hR₀ : 0 < R₀)
    (hf : ∀ z, R₀ ≤ ‖z‖ → DifferentiableAt ℝ f z)
    (hK : ∀ z, R₀ ≤ ‖z‖ → ‖fderiv ℝ f z‖ ≤ K / ‖z‖ ^ (p + 2)) :
    ∃ L : X, ∀ y, 2 * R₀ ≤ ‖y‖ → ‖f y - L‖ ≤ (2 ^ (p + 4) * K + K) / ‖y‖ ^ (p + 1) := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hnorm : ∀ (v : E), ‖v‖ = 1 → ∀ t, 0 < t → ‖t • v‖ = t := fun v hv t ht => by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hK0 : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (hK (R₀ • u) (by rw [hnorm u hu R₀ hR₀]))
    rw [hnorm u hu R₀ hR₀] at h1
    exact (div_nonneg_iff.mp h1).elim (fun h => h.1) fun h =>
      absurd h.2 (not_le.mpr (pow_pos hR₀ _))
  set g : ℝ → X := fun t => f (t • u) with hg
  have hray : ∀ R S, R₀ ≤ R → R ≤ S → ‖g S - g R‖ ≤ K / ((p + 1) * R ^ (p + 1)) :=
    fun R S hR hRS => norm_ray_sub_le hu p hR₀ hf hK hR hRS
  -- the ray values form a Cauchy family
  have hcauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have ht : Tendsto (fun N : ℝ => K / ((p + 1) * N ^ (p + 1))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero p)).const_mul_atTop hp1
      exact tendsto_const_nhds.div_atTop this
    obtain ⟨N, hN⟩ := (eventually_atTop.mp ((ht.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop R₀)))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hray N n (hN N le_rfl).2 hn).trans_lt (hN N le_rfl).1
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hgL : ∀ R, R₀ ≤ R → ‖g R - L‖ ≤ K / ((p + 1) * R ^ (p + 1)) := fun R hR => by
    have hlim : Tendsto (fun S => ‖g S - g R‖) atTop (𝓝 ‖L - g R‖) :=
      (hL.sub_const (g R)).norm
    have := le_of_tendsto hlim (eventually_atTop.mpr ⟨R, fun S hS => hray R S hR hS⟩)
    rwa [norm_sub_rev] at this
  refine ⟨L, fun y hy => ?_⟩
  set R := ‖y‖ with hRdef
  have hR0 : 0 < R := by linarith
  have hRR₀ : R₀ ≤ R := by linarith
  have hchordK : ∀ z, R / 2 ≤ ‖z‖ → ‖fderiv ℝ f z‖ ≤ K / ‖z‖ ^ (p + 2) := fun z hz =>
    hK z (by linarith)
  have hchordf : ∀ z, R / 2 ≤ ‖z‖ → DifferentiableAt ℝ f z := fun z hz => hf z (by linarith)
  have hRu : ‖R • u‖ = R := hnorm u hu R hR0
  -- comparison of `y` with the ray point `R u`
  have hcomp : ‖f (R • u) - f y‖ ≤ 2 ^ (p + 4) * K / R ^ (p + 1) := by
    have hc1 : ∀ a b : E, ‖a‖ = R → ‖b‖ = R → 0 ≤ ⟪a, b⟫ →
        ‖f b - f a‖ ≤ 2 ^ (p + 3) * K / R ^ (p + 1) := fun a b ha hb hab =>
      norm_sub_le_of_chord p hR0 ha hb hab hchordf hchordK
    have h2 : 2 ^ (p + 3) * K / R ^ (p + 1) ≤ 2 ^ (p + 4) * K / R ^ (p + 1) := by
      gcongr
      · norm_num
      · omega
    by_cases hyu : 0 ≤ ⟪y, R • u⟫
    · exact (hc1 y (R • u) rfl hRu hyu).trans h2
    · set σ : ℝ := if 0 ≤ ⟪y, u'⟫ then 1 else -1 with hσ
      have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> norm_num
      have hm : ‖(σ * R) • u'‖ = R := by
        rw [norm_smul, hu', mul_one, Real.norm_eq_abs, abs_mul, hσ1, one_mul, abs_of_pos hR0]
      have hym : 0 ≤ ⟪y, (σ * R) • u'⟫ := by
        rw [real_inner_smul_right, hσ]
        split_ifs with h
        · rw [one_mul]; exact mul_nonneg hR0.le h
        · push Not at h; nlinarith
      have hmu : 0 ≤ ⟪(σ * R) • u', R • u⟫ := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, huu]; simp
      have e1 := hc1 y _ rfl hm hym
      have e2 := hc1 _ (R • u) hm hRu hmu
      calc ‖f (R • u) - f y‖ = ‖(f (R • u) - f ((σ * R) • u')) + (f ((σ * R) • u') - f y)‖ := by
            congr 1; abel
        _ ≤ ‖f (R • u) - f ((σ * R) • u')‖ + ‖f ((σ * R) • u') - f y‖ := norm_add_le _ _
        _ ≤ 2 ^ (p + 3) * K / R ^ (p + 1) + 2 ^ (p + 3) * K / R ^ (p + 1) := add_le_add e2 e1
        _ = 2 ^ (p + 4) * K / R ^ (p + 1) := by ring
  have hray' := hgL R hRR₀
  calc ‖f y - L‖ = ‖(f (R • u) - L) - (f (R • u) - f y)‖ := by congr 1; abel
    _ ≤ ‖f (R • u) - L‖ + ‖f (R • u) - f y‖ := norm_sub_le _ _
    _ ≤ K / ((p + 1) * R ^ (p + 1)) + 2 ^ (p + 4) * K / R ^ (p + 1) := add_le_add hray' hcomp
    _ ≤ K / R ^ (p + 1) + 2 ^ (p + 4) * K / R ^ (p + 1) := by
        gcongr
        exact le_mul_of_one_le_left (pow_nonneg hR0.le _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    _ = (2 ^ (p + 4) * K + K) / R ^ (p + 1) := by ring

end ExteriorLimit

/-! ### Chart uniqueness, Step 1: `DF → O ∈ O(3)` and `F = O y + c + O(R⁻¹)` -/

section ChartLinearization

/-- The first two unit vectors of `ℝ³`. -/
theorem norm_single_e3 (i : Fin 3) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp

theorem inner_single_e3_01 :
    inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 3) 1) = 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- An isometric linear map `O†O = 1` of `ℝ³` is an orthogonal matrix. -/
theorem orthogonal_matrix_of_adjoint {O : E3 →L[ℝ] E3} (hO : O.adjoint ∘L O = 1) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.transpose * M = 1 ∧ M * M.transpose = 1 ∧
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M = O := by
  set M := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).symm O with hM
  have hMO : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M = O := by simp [hM]
  have h1 : star M * M = 1 := by
    have e1 := map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) (star M) M
    have e2 := map_star (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) M
    have e3 := map_one (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))
    have h : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (star M * M) =
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) 1 := by
      rw [e1, e2, e3, hMO, ContinuousLinearMap.star_eq_adjoint]
      exact hO
    exact (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).injective h
  have h2 : M.transpose * M = 1 := by
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  exact ⟨M, h2, mul_eq_one_comm.mp h2, hMO⟩

/-- **Chart uniqueness, Step 1** (`Two-harmonic-functions.tex`, lines 350–354). Let `F` be a `C²`
map of the exterior `{‖y‖ ≥ R₀}` of `ℝ³` pulling back `γ'` to `γ`,
`(DF)ᵀ γ'(F) DF = γ`, with `γ, γ' = I + O(R⁻²)`, `‖F(y)‖ ≥ c₀ ‖y‖` and `‖D²F‖ ≤ C ‖y‖⁻³` (the
transformation law of the connections). Integrating `DF` along a ray from infinity and comparing
on spheres gives a limit `O` with `DF = O + O(R⁻²)`; the pullback identity in the limit gives
`O†O = 1`; integrating `F - O y` in the same way gives `F = O y + c + O(R⁻¹)`. -/
theorem chart_step_one {F : E3 → E3} {γ γ' : E3 → (E3 →L[ℝ] E3)} {R₀ C c₀ : ℝ}
    (hR₀ : 0 < R₀) (hc₀ : 0 < c₀) (hF : ∀ y, R₀ ≤ ‖y‖ → DifferentiableAt ℝ F y)
    (hDF : ∀ y, R₀ ≤ ‖y‖ → DifferentiableAt ℝ (fderiv ℝ F) y)
    (hD2 : ∀ y, R₀ ≤ ‖y‖ → ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ C / ‖y‖ ^ 3)
    (hγ : ∀ y, R₀ ≤ ‖y‖ → ‖γ y - 1‖ ≤ C / ‖y‖ ^ 2)
    (hγ' : ∀ z, R₀ ≤ ‖z‖ → ‖γ' z - 1‖ ≤ C / ‖z‖ ^ 2)
    (hgrow : ∀ y, R₀ ≤ ‖y‖ → c₀ * ‖y‖ ≤ ‖F y‖)
    (hpull : ∀ y, R₀ ≤ ‖y‖ → (fderiv ℝ F y).adjoint ∘L (γ' (F y) ∘L fderiv ℝ F y) = γ y) :
    ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ ∃ c : E3, ∃ K : ℝ,
      ∀ y, 4 * R₀ ≤ ‖y‖ → ‖fderiv ℝ F y - O‖ ≤ K / ‖y‖ ^ 2 ∧ ‖F y - (O y + c)‖ ≤ K / ‖y‖ := by
  have : CompleteSpace (E3 →L[ℝ] E3) := ContinuousLinearMap.instCompleteSpace
  set u : E3 := EuclideanSpace.single 0 1
  set u' : E3 := EuclideanSpace.single 1 1
  have hu : ‖u‖ = 1 := norm_single_e3 0
  have hu' : ‖u'‖ = 1 := norm_single_e3 1
  have huu : inner ℝ u u' = 0 := inner_single_e3_01
  -- the limit of `DF`
  obtain ⟨O, hO⟩ := exists_limit_of_deriv_decay hu hu' huu (f := fderiv ℝ F) (K := C) 1 hR₀ hDF
    hD2
  set K₁ := 2 ^ (1 + 4) * C + C with hK₁
  -- the limit of `F - O y`
  have hG : ∀ z, 2 * R₀ ≤ ‖z‖ → HasFDerivAt (fun y => F y - O y) (fderiv ℝ F z - O) z :=
    fun z hz => (hF z (by linarith)).hasFDerivAt.sub O.hasFDerivAt
  obtain ⟨c, hc⟩ := exists_limit_of_deriv_decay hu hu' huu (f := fun y => F y - O y) (K := K₁) 0
    (by linarith) (fun z hz => (hG z hz).differentiableAt) (fun z hz => by
      rw [(hG z hz).fderiv]; simpa using hO z hz)
  set K₂ := 2 ^ (0 + 4) * K₁ + K₁ with hK₂
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hD2 (R₀ • u) (by rw [norm_smul, hu]; simp [abs_of_pos hR₀]))
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hR₀] at h1
    exact (div_nonneg_iff.mp h1).elim (fun h => h.1) fun h =>
      absurd h.2 (not_le.mpr (pow_pos hR₀ _))
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  -- orthogonality of `O` from the pullback identity at infinity
  have hnormR : ∀ R : ℝ, 0 < R → ‖R • u‖ = R := fun R hR => by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hDFlim : Tendsto (fun R : ℝ => fderiv ℝ F (R • u)) atTop (𝓝 O) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul K₁ |>.congr'
        (EventuallyEq.of_eq rfl) |> fun h => by simpa using h)
    filter_upwards [eventually_ge_atTop (2 * R₀)] with R hR
    have hR0 : 0 < R := by linarith
    have := (hO (R • u) (by rw [hnormR R hR0]; exact hR))
    rw [hnormR R hR0] at this
    simpa [div_eq_mul_inv] using this
  have hγlim : Tendsto (fun R : ℝ => γ (R • u)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul C)
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR0 : 0 < R := by linarith
    have := hγ (R • u) (by rw [hnormR R hR0]; exact hR)
    rw [hnormR R hR0] at this
    simpa [div_eq_mul_inv] using this
  have hγ'lim : Tendsto (fun R : ℝ => γ' (F (R • u))) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using ((tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul
        (C / c₀ ^ 2)))
    filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop (R₀ / c₀)] with R hR hR'
    have hR0 : 0 < R := by linarith
    have hFR := hgrow (R • u) (by rw [hnormR R hR0]; exact hR)
    rw [hnormR R hR0] at hFR
    have hcR : R₀ ≤ c₀ * R := by rwa [div_le_iff₀ hc₀, mul_comm] at hR'
    have h1 := hγ' (F (R • u)) (hcR.trans hFR)
    have hpos : 0 < c₀ * R := by positivity
    calc ‖γ' (F (R • u)) - 1‖ ≤ C / ‖F (R • u)‖ ^ 2 := h1
      _ ≤ C / (c₀ * R) ^ 2 := by gcongr
      _ = C / c₀ ^ 2 * (R ^ 2)⁻¹ := by field_simp
  have hΦ : Continuous fun p : (E3 →L[ℝ] E3) × (E3 →L[ℝ] E3) =>
      p.1.adjoint ∘L (p.2 ∘L p.1) :=
    (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_comp
      (continuous_snd.clm_comp continuous_fst)
  have hlim1 : Tendsto (fun R : ℝ => (fderiv ℝ F (R • u)).adjoint ∘L
      (γ' (F (R • u)) ∘L fderiv ℝ F (R • u))) atTop (𝓝 (O.adjoint ∘L ((1 : E3 →L[ℝ] E3) ∘L O))) :=
    (hΦ.tendsto (O, 1)).comp (hDFlim.prodMk_nhds hγ'lim)
  have hlim2 : Tendsto (fun R : ℝ => (fderiv ℝ F (R • u)).adjoint ∘L
      (γ' (F (R • u)) ∘L fderiv ℝ F (R • u))) atTop (𝓝 1) := by
    refine hγlim.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR
    exact (hpull (R • u) (by rw [hnormR R (by linarith)]; exact hR)).symm
  have horth : O.adjoint ∘L O = 1 := by
    have h := tendsto_nhds_unique hlim1 hlim2
    rwa [show ((1 : E3 →L[ℝ] E3) ∘L O) = O from ContinuousLinearMap.id_comp O] at h
  refine ⟨O, horth, c, max K₁ K₂, fun y hy => ⟨?_, ?_⟩⟩
  · have hy0 : 0 < ‖y‖ := by linarith
    exact (hO y (by linarith)).trans (by gcongr; exact le_max_left _ _)
  · have hy0 : 0 < ‖y‖ := by linarith
    have h := hc y (by linarith)
    have e : F y - (O y + c) = (F y - O y) - c := by abel
    rw [e]
    rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one] at h
    refine h.trans ?_
    gcongr
    exact le_max_right _ _

/-- **Steps 1 and 2 of chart uniqueness, chained.** Under the hypotheses of Step 1, `F` is
asymptotic to a Euclidean motion `y ↦ O y + c` with `O†O = 1`, and along every ray `R ↦ R n` the
difference `a(R) = F(R n) - (O(R n) + c)` automatically satisfies the decay hypotheses
`a = O(R⁻¹)`, `a' = O(R⁻²)` of the radial Gronwall theorem (Step 2). Hence, as soon as the
geodesic comparison `‖a''‖ ≤ C₂ (R⁻⁴ ‖a‖ + R⁻³ ‖a'‖)` holds on a tail with `C₂ < T²`, `F` is
exactly the Euclidean motion on that tail of the ray. -/
theorem chart_uniqueness_chain {F : E3 → E3} {γ γ' : E3 → (E3 →L[ℝ] E3)} {R₀ C c₀ : ℝ}
    (hR₀ : 0 < R₀) (hc₀ : 0 < c₀) (hF : ∀ y, R₀ ≤ ‖y‖ → DifferentiableAt ℝ F y)
    (hDF : ∀ y, R₀ ≤ ‖y‖ → DifferentiableAt ℝ (fderiv ℝ F) y)
    (hD2 : ∀ y, R₀ ≤ ‖y‖ → ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ C / ‖y‖ ^ 3)
    (hγ : ∀ y, R₀ ≤ ‖y‖ → ‖γ y - 1‖ ≤ C / ‖y‖ ^ 2)
    (hγ' : ∀ z, R₀ ≤ ‖z‖ → ‖γ' z - 1‖ ≤ C / ‖z‖ ^ 2)
    (hgrow : ∀ y, R₀ ≤ ‖y‖ → c₀ * ‖y‖ ≤ ‖F y‖)
    (hpull : ∀ y, R₀ ≤ ‖y‖ → (fderiv ℝ F y).adjoint ∘L (γ' (F y) ∘L fderiv ℝ F y) = γ y) :
    ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧
      (∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.transpose * M = 1 ∧
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M = O) ∧ ∃ c : E3, ∃ K : ℝ,
      (∀ y, 4 * R₀ ≤ ‖y‖ → ‖fderiv ℝ F y - O‖ ≤ K / ‖y‖ ^ 2 ∧ ‖F y - (O y + c)‖ ≤ K / ‖y‖) ∧
      ∀ n : E3, ‖n‖ = 1 → ∀ C₂ T : ℝ, 0 ≤ C₂ → 4 * R₀ ≤ T → C₂ < T ^ 2 →
        (∀ R, 4 * R₀ ≤ R → ‖fderiv ℝ (fderiv ℝ F) (R • n) n n‖ ≤
          C₂ * (‖F (R • n) - (O (R • n) + c)‖ / R ^ 4 + ‖fderiv ℝ F (R • n) n - O n‖ / R ^ 3)) →
        ∀ R, T ≤ R → F (R • n) = O (R • n) + c := by
  obtain ⟨O, hO, c, K, hK⟩ := chart_step_one hR₀ hc₀ hF hDF hD2 hγ hγ' hgrow hpull
  obtain ⟨M, hM, -, hMO⟩ := orthogonal_matrix_of_adjoint hO
  refine ⟨O, hO, ⟨M, hM, hMO⟩, c, K, hK, fun n hn C₂ T hC₂ hT hTC hode R hR => ?_⟩
  have hnormR : ∀ R : ℝ, 0 < R → ‖R • n‖ = R := fun R hR => by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hT₀ : 0 < 4 * R₀ := by linarith
  have hline : ∀ R : ℝ, HasDerivAt (fun s : ℝ => s • n) n R := fun R => by
    simpa using (hasDerivAt_id R).smul_const n
  have ha : ∀ R, 4 * R₀ ≤ R → HasDerivAt (fun s : ℝ => F (s • n) - (O (s • n) + c))
      (fderiv ℝ F (R • n) n - O n) R := fun R hR => by
    have hR0 : 0 < R := by linarith
    have h1 := (hF (R • n) (by rw [hnormR R hR0]; linarith)).hasFDerivAt.comp_hasDerivAt R
      (hline R)
    have h2 := (O.hasFDerivAt.comp_hasDerivAt R (hline R)).add_const c
    exact h1.sub h2
  have ha' : ∀ R, 4 * R₀ ≤ R → HasDerivAt (fun s : ℝ => fderiv ℝ F (s • n) n - O n)
      (fderiv ℝ (fderiv ℝ F) (R • n) n n) R := fun R hR => by
    have hR0 : 0 < R := by linarith
    have h1 := (hDF (R • n) (by rw [hnormR R hR0]; linarith)).hasFDerivAt.comp_hasDerivAt R
      (hline R)
    have h2 := (h1.clm_apply (hasDerivAt_const R n)).sub_const (O n)
    simpa using h2
  have hM1 : ∀ R, 4 * R₀ ≤ R → ‖F (R • n) - (O (R • n) + c)‖ ≤ K / R := fun R hR => by
    have hR0 : 0 < R := by linarith
    have := (hK (R • n) (by rw [hnormR R hR0]; exact hR)).2
    rwa [hnormR R hR0] at this
  have hM2 : ∀ R, 4 * R₀ ≤ R → ‖fderiv ℝ F (R • n) n - O n‖ ≤ K / R ^ 2 := fun R hR => by
    have hR0 : 0 < R := by linarith
    have h1 := (hK (R • n) (by rw [hnormR R hR0]; exact hR)).1
    rw [hnormR R hR0] at h1
    calc ‖fderiv ℝ F (R • n) n - O n‖ = ‖(fderiv ℝ F (R • n) - O) n‖ := rfl
      _ ≤ ‖fderiv ℝ F (R • n) - O‖ * ‖n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K / R ^ 2 := by rw [hn, mul_one]; exact h1
  have h0 := radial_gronwall_uniqueness hT₀ hC₂ ha ha' hM1 hM2 hode hT hTC R hR
  exact sub_eq_zero.mp h0

end ChartLinearization

/-! ### The ADM energy flux -/

section ADMFlux

/-- The Cartesian coordinate derivative `∂ⱼ f(y) = Df(y) eⱼ` on `ℝ³`. -/
noncomputable def epd (j : Fin 3) (f : E3 → ℝ) (y : E3) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single j 1)

/-- The ADM integrand `Σᵢⱼ (∂ⱼ k_{ij} - ∂ᵢ k_{jj}) yᵢ / ‖y‖`. -/
noncomputable def admIntegrand (k : Fin 3 → Fin 3 → E3 → ℝ) (y : E3) : ℝ :=
  ∑ i, ∑ j, (epd j (k i j) y - epd i (k j j) y) * (y i / ‖y‖)

/-- **The ADM energy flux** `(16π)⁻¹ ∫_{|y|=R} Σᵢⱼ (∂ⱼ k_{ij} - ∂ᵢ k_{jj}) nⁱ dA` through the
sphere of radius `R`, in the polar parametrization with `dA = R² sin θ dθ dφ`. -/
noncomputable def admFlux (k : Fin 3 → Fin 3 → E3 → ℝ) (R : ℝ) : ℝ :=
  1 / (16 * π) * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
    admIntegrand k (sph R θ φ) * (R ^ 2 * sin θ)

/-- The remainder part `Σᵢⱼ (∂ⱼ h_{ij} - ∂ᵢ h_{jj}) yᵢ / ‖y‖` of the integrand. -/
noncomputable def admRem (h : Fin 3 → Fin 3 → E3 → ℝ) (y : E3) : ℝ :=
  ∑ i, ∑ j, (epd j (h i j) y - epd i (h j j) y) * (y i / ‖y‖)

theorem norm_sq_e3 (y : E3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem abs_epd_le (f : E3 → ℝ) (y : E3) (j : Fin 3) : |epd j f y| ≤ ‖fderiv ℝ f y‖ := by
  have h := (fderiv ℝ f y).le_opNorm (EuclideanSpace.single j 1)
  rw [norm_single_e3, mul_one, Real.norm_eq_abs] at h
  exact h

theorem hasFDerivAt_c_div_norm {y : E3} (hy : y ≠ 0) (c : ℝ) :
    HasFDerivAt (fun z : E3 => c / ‖z‖)
      (c • ((-(‖y‖ ^ 2)⁻¹) • ((1 / (2 * ‖y‖)) • (2 • innerSL ℝ y)))) y := by
  have hn : (‖y‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt hn
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  have h2 := ((hasDerivAt_inv (norm_ne_zero_iff.mpr hy)).comp_hasFDerivAt y h1).const_mul c
  simpa [div_eq_mul_inv] using h2

/-- `∂ⱼ (c / ‖y‖) = -c yⱼ / ‖y‖³`. -/
theorem epd_c_div_norm {y : E3} (hy : y ≠ 0) (c : ℝ) (j : Fin 3) :
    epd j (fun z => c / ‖z‖) y = -c * y j / ‖y‖ ^ 3 := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [epd, (hasFDerivAt_c_div_norm hy c).fderiv]
  simp only [_root_.smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, one_mul, conj_trivial]
  field_simp

/-- **The ADM integrand of `(1 + 2M₀/‖y‖) δ + h`** is `4 M₀ / ‖y‖² + Σᵢⱼ (∂ⱼ h_{ij} - ∂ᵢ h_{jj}) nⁱ`. -/
theorem admIntegrand_eq {k h : Fin 3 → Fin 3 → E3 → ℝ} {R₀ M₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hk : ∀ i j, ∀ y : E3, R₀ < ‖y‖ → k i j y = (1 + 2 * M₀ / ‖y‖) * (if i = j then 1 else 0) + h i j y)
    (hh : ∀ i j, ContDiffOn ℝ 1 (h i j) (exterior R₀)) {y : E3} (hy : R₀ < ‖y‖) :
    admIntegrand k y = 4 * M₀ / ‖y‖ ^ 2 + admRem h y := by
  have hn : 0 < ‖y‖ := lt_of_le_of_lt hR₀ hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp hn
  have hmem : y ∈ exterior R₀ := hy
  have hhd : ∀ i j, HasFDerivAt (h i j) (fderiv ℝ (h i j) y) y := fun i j =>
    (((hh i j).differentiableOn one_ne_zero) y hmem).differentiableAt
      ((isOpen_exterior R₀).mem_nhds hmem) |>.hasFDerivAt
  have hkd : ∀ i j l, epd l (k i j) y = (if i = j then 1 else 0) * (-(2 * M₀) * y l / ‖y‖ ^ 3) +
      epd l (h i j) y := fun i j l => by
    have hev : k i j =ᶠ[𝓝 y] fun z => (1 + 2 * M₀ / ‖z‖) * (if i = j then 1 else 0) + h i j z :=
      Filter.eventually_of_mem ((isOpen_exterior R₀).mem_nhds hmem) fun z hz => hk i j z hz
    have hd := (((hasFDerivAt_c_div_norm hy0 (2 * M₀)).const_add 1).mul_const
      (if i = j then (1 : ℝ) else 0)).fun_add (hhd i j)
    rw [← epd_c_div_norm hy0 (2 * M₀) l]
    unfold epd
    rw [hev.fderiv_eq, hd.fderiv, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      (hasFDerivAt_c_div_norm hy0 (2 * M₀)).fderiv]
  have hsq := norm_sq_e3 y
  simp only [admIntegrand, admRem, hkd, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, zero_add]
  field_simp
  linear_combination (-(4 * M₀)) * hsq

/-- `|Σᵢⱼ (∂ⱼ h_{ij} - ∂ᵢ h_{jj}) nⁱ| ≤ 18 C ‖y‖⁻³` when `‖Dh‖ ≤ C ‖y‖⁻³`. -/
theorem abs_admRem_le {h : Fin 3 → Fin 3 → E3 → ℝ} {C : ℝ} {y : E3} (hy : 0 < ‖y‖)
    (hdecay : ∀ i j, ‖fderiv ℝ (h i j) y‖ ≤ C / ‖y‖ ^ 3) : |admRem h y| ≤ 18 * C / ‖y‖ ^ 3 := by
  have hterm : ∀ i j, |(epd j (h i j) y - epd i (h j j) y) * (y i / ‖y‖)| ≤ 2 * C / ‖y‖ ^ 3 :=
    fun i j => by
      have hyi : |y i / ‖y‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hy, div_le_one hy]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hC : 0 ≤ C / ‖y‖ ^ 3 := (norm_nonneg _).trans (hdecay 0 0)
      have h1 : |epd j (h i j) y - epd i (h j j) y| ≤ |epd j (h i j) y| + |epd i (h j j) y| := by
        simpa [Real.norm_eq_abs] using norm_sub_le (epd j (h i j) y) (epd i (h j j) y)
      have hmain : |epd j (h i j) y - epd i (h j j) y| ≤ C / ‖y‖ ^ 3 + C / ‖y‖ ^ 3 :=
        h1.trans (add_le_add ((abs_epd_le _ _ _).trans (hdecay i j))
          ((abs_epd_le _ _ _).trans (hdecay j j)))
      rw [abs_mul]
      calc |epd j (h i j) y - epd i (h j j) y| * |y i / ‖y‖|
          ≤ (C / ‖y‖ ^ 3 + C / ‖y‖ ^ 3) * 1 :=
            mul_le_mul hmain hyi (abs_nonneg _) (by linarith)
        _ = 2 * C / ‖y‖ ^ 3 := by ring
  unfold admRem
  calc |∑ i, ∑ j, (epd j (h i j) y - epd i (h j j) y) * (y i / ‖y‖)|
      ≤ ∑ i, |∑ j, (epd j (h i j) y - epd i (h j j) y) * (y i / ‖y‖)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(epd j (h i j) y - epd i (h j j) y) * (y i / ‖y‖)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, 2 * C / ‖y‖ ^ 3 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 18 * C / ‖y‖ ^ 3 := by simp; ring

theorem continuous_admRem_sph {h : Fin 3 → Fin 3 → E3 → ℝ} {R₀ R : ℝ} (hR : 0 < R) (hRR : R₀ < R)
    (hh : ∀ i j, ContDiffOn ℝ 1 (h i j) (exterior R₀)) :
    Continuous fun p : ℝ × ℝ => admRem h (sph R p.1 p.2) := by
  have hfd : ∀ i j, Continuous fun p : ℝ × ℝ => fderiv ℝ (h i j) (sph R p.1 p.2) := fun i j =>
    ((hh i j).continuousOn_fderiv_of_isOpen (isOpen_exterior R₀) le_rfl).comp_continuous
      continuous_sph fun p => sph_mem_exterior hR hRR p.1 p.2
  have hcoord : ∀ i : Fin 3, Continuous fun p : ℝ × ℝ => sph R p.1 p.2 i / ‖sph R p.1 p.2‖ :=
    fun i => by
      simp only [norm_sph hR]
      exact ((EuclideanSpace.proj i).continuous.comp continuous_sph).div_const R
  unfold admRem epd
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((hfd i j).clm_apply continuous_const).sub ((hfd j j).clm_apply continuous_const)).mul
      (hcoord i)

/-- **The ADM energy flux is `M₀`** (`Stationary-Ends.tex`, lines 482–493). If the spatial metric
is `k_{ij} = (1 + 2M₀/‖y‖) δ_{ij} + h_{ij}` on the exterior `{‖y‖ > R₀}` with `h` of class `C¹`
and `‖∂h‖ ≤ C ‖y‖⁻³`, then the flux
`(16π)⁻¹ ∫_{|y|=R} Σᵢⱼ (∂ⱼ k_{ij} - ∂ᵢ k_{jj}) nⁱ dA = M₀ + O(R⁻¹)` tends to `M₀`: the integrand
is `4M₀/R² + O(R⁻³)` and the sphere has area `4πR²`. -/
theorem adm_flux_limit {k h : Fin 3 → Fin 3 → E3 → ℝ} {R₀ M₀ C : ℝ} (hR₀ : 0 ≤ R₀)
    (hk : ∀ i j, ∀ y : E3, R₀ < ‖y‖ →
      k i j y = (1 + 2 * M₀ / ‖y‖) * (if i = j then 1 else 0) + h i j y)
    (hh : ∀ i j, ContDiffOn ℝ 1 (h i j) (exterior R₀))
    (hdecay : ∀ i j, ∀ y : E3, R₀ < ‖y‖ → ‖fderiv ℝ (h i j) y‖ ≤ C / ‖y‖ ^ 3) :
    Tendsto (admFlux k) atTop (𝓝 M₀) := by
  have hbound : ∀ R, R₀ < R → 0 < R → |admFlux k R - M₀| ≤ 9 * π * C / 4 / R := by
    intro R hRR hR
    set G : ℝ → ℝ → ℝ := fun θ φ => admRem h (sph R θ φ) * (R ^ 2 * sin θ) with hGdef
    have hGc : Continuous (Function.uncurry G) :=
      (continuous_admRem_sph hR hRR hh).mul (continuous_const.mul (continuous_sin.comp continuous_fst))
    have hpt : ∀ θ φ, admIntegrand k (sph R θ φ) * (R ^ 2 * sin θ) = 4 * M₀ * sin θ + G θ φ :=
      fun θ φ => by
        rw [admIntegrand_eq hR₀ hk hh (by rw [norm_sph hR]; exact hRR), norm_sph hR, hGdef]
        field_simp
    have hGb : ∀ θ φ, |G θ φ| ≤ 18 * C / R := fun θ φ => by
      have h1 := abs_admRem_le (h := h) (C := C) (y := sph R θ φ) (by rw [norm_sph hR]; exact hR)
        (fun i j => hdecay i j _ (by rw [norm_sph hR]; exact hRR))
      rw [norm_sph hR] at h1
      have hC : 0 ≤ C := by
        have := (norm_nonneg _).trans (hdecay 0 0 (sph R 0 0) (by rw [norm_sph hR]; exact hRR))
        rw [norm_sph hR] at this
        exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h =>
          absurd h.2 (not_le.mpr (pow_pos hR _))
      rw [hGdef]
      simp only
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hR 2)]
      calc |admRem h (sph R θ φ)| * (R ^ 2 * |sin θ|) ≤ 18 * C / R ^ 3 * (R ^ 2 * 1) := by
            gcongr
            exact abs_sin_le_one θ
        _ = 18 * C / R := by field_simp
    have hinner : ∀ θ, ∫ φ in (0 : ℝ)..(2 * π), admIntegrand k (sph R θ φ) * (R ^ 2 * sin θ) =
        2 * π * (4 * M₀) * sin θ + ∫ φ in (0 : ℝ)..(2 * π), G θ φ := fun θ => by
      simp only [hpt]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hGc.uncurry_left θ).intervalIntegrable _ _), intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring
    have hθc : Continuous fun θ => ∫ φ in (0 : ℝ)..(2 * π), G θ φ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc _ _
    have hsplit : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        admIntegrand k (sph R θ φ) * (R ^ 2 * sin θ) =
        16 * π * M₀ + ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), G θ φ := by
      have hA : IntervalIntegrable (fun θ => 2 * π * (4 * M₀) * sin θ) volume 0 π :=
        (by fun_prop : Continuous fun θ => 2 * π * (4 * M₀) * sin θ).intervalIntegrable _ _
      simp only [hinner]
      rw [intervalIntegral.integral_add hA (hθc.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_sin]
      simp only [cos_zero, cos_pi]
      ring
    have hI : |∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), G θ φ| ≤ 18 * C / R * (2 * π) * π := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
        (C := 18 * C / R * |2 * π - 0|) (f := fun θ => ∫ φ in (0 : ℝ)..(2 * π), G θ φ)
        fun θ _ => intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => hGb θ φ
      rw [Real.norm_eq_abs, sub_zero, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
        abs_of_pos pi_pos] at h
      exact h
    have hflux : admFlux k R - M₀ =
        1 / (16 * π) * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), G θ φ := by
      rw [admFlux, hsplit]
      field_simp
      ring
    rw [hflux, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (16 * π))]
    calc 1 / (16 * π) * |∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), G θ φ|
        ≤ 1 / (16 * π) * (18 * C / R * (2 * π) * π) := by gcongr
      _ = 9 * π * C / 4 / R := by field_simp; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 9 * π * C / 4)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (max R₀ 0)] with R hR
  rw [Real.norm_eq_abs]
  exact hbound R (lt_of_le_of_lt (le_max_left _ _) hR) (lt_of_le_of_lt (le_max_right _ _) hR)

/-- **Non-vacuity: the Schwarzschild end.** The isotropic spatial metric `(1 + 2m/‖y‖) δ` (with
`h = 0`) has ADM energy exactly `m`. -/
theorem adm_flux_schwarzschild (m : ℝ) :
    Tendsto (admFlux fun i j (y : E3) => (1 + 2 * m / ‖y‖) * (if i = j then 1 else 0)) atTop
      (𝓝 m) :=
  adm_flux_limit (h := fun _ _ _ => 0) (C := 0) le_rfl (fun i j y _ => by simp)
    (fun _ _ => contDiffOn_const) (fun i j y _ => by simp)

end ADMFlux

/-! ### Non-vacuity of chart Step 1 with a non-identity rotation -/

section RotationWitness

/-- The quarter turn about `e₂`, a non-identity element of `SO(3)`. -/
def quarterTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

theorem quarterTurn_orthogonal : quarterTurn.transpose * quarterTurn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_three]

theorem quarterTurn_det : quarterTurn.det = 1 := by
  simp [quarterTurn, Matrix.det_fin_three]

theorem quarterTurn_ne_one : quarterTurn ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [quarterTurn] at this

/-- **Non-vacuity of chart Step 1 with a non-identity rotation.** The rigid motion `F = O` for the
quarter turn `O ∈ SO(3)` satisfies every hypothesis of `chart_step_one` with `R₀ = c₀ = 1`,
`C = 0` and `γ = γ' = 1`; the theorem then produces its asymptotic rotation and translation. -/
theorem chart_step_one_rotation_witness :
    ∃ O : E3 →L[ℝ] E3, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) quarterTurn = O ∧ O ≠ 1 ∧
      O.adjoint ∘L O = 1 ∧
      (∀ y : E3, 1 ≤ ‖y‖ → DifferentiableAt ℝ O y) ∧
      (∀ y : E3, 1 ≤ ‖y‖ → DifferentiableAt ℝ (fderiv ℝ O) y) ∧
      (∀ y : E3, 1 ≤ ‖y‖ → ‖fderiv ℝ (fderiv ℝ O) y‖ ≤ 0 / ‖y‖ ^ 3) ∧
      (∀ y : E3, 1 ≤ ‖y‖ → ‖(1 : E3 →L[ℝ] E3) - 1‖ ≤ 0 / ‖y‖ ^ 2) ∧
      (∀ y : E3, 1 ≤ ‖y‖ → 1 * ‖y‖ ≤ ‖O y‖) ∧
      (∀ y : E3, 1 ≤ ‖y‖ → (fderiv ℝ O y).adjoint ∘L ((1 : E3 →L[ℝ] E3) ∘L fderiv ℝ O y) = 1) ∧
      ∃ O' : E3 →L[ℝ] E3, O'.adjoint ∘L O' = 1 ∧ ∃ c : E3, ∃ K : ℝ,
        ∀ y, 4 * 1 ≤ ‖y‖ → ‖fderiv ℝ O y - O'‖ ≤ K / ‖y‖ ^ 2 ∧ ‖O y - (O' y + c)‖ ≤ K / ‖y‖ := by
  set O := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) quarterTurn with hOdef
  have hO : O.adjoint ∘L O = 1 := by
    have e1 := map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) (star quarterTurn)
      quarterTurn
    have e2 := map_star (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) quarterTurn
    have e3 := map_one (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))
    have hs : star quarterTurn * quarterTurn = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact quarterTurn_orthogonal
    rw [← ContinuousLinearMap.star_eq_adjoint, ← e2]
    change Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (star quarterTurn) * O = 1
    rw [← e1, hs, e3]
  have hne : O ≠ 1 := by
    intro h
    have e : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) quarterTurn =
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) 1 := by
      rw [map_one, ← hOdef, h]
    exact quarterTurn_ne_one ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).injective e)
  have hiso : ∀ y, ‖O y‖ = ‖y‖ := fun y => by
    have h : inner ℝ (O y) (O y) = inner ℝ y y := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hO]
      rfl
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hD : fderiv ℝ O = fun _ => O := funext fun y => O.fderiv
  have hD2 : ∀ y, fderiv ℝ (fderiv ℝ O) y = 0 := fun y => by rw [hD, fderiv_const_apply]
  have hF : ∀ y : E3, 1 ≤ ‖y‖ → DifferentiableAt ℝ O y := fun y _ => O.differentiableAt
  have hDF : ∀ y : E3, 1 ≤ ‖y‖ → DifferentiableAt ℝ (fderiv ℝ O) y := fun y _ => by
    rw [hD]; exact differentiableAt_const _
  have hD2b : ∀ y : E3, 1 ≤ ‖y‖ → ‖fderiv ℝ (fderiv ℝ O) y‖ ≤ 0 / ‖y‖ ^ 3 := fun y _ => by
    rw [hD2, zero_div]
    exact (ContinuousLinearMap.opNorm_zero (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E3)
      (F := E3 →L[ℝ] E3)).le
  have hγ : ∀ y : E3, 1 ≤ ‖y‖ → ‖(1 : E3 →L[ℝ] E3) - 1‖ ≤ 0 / ‖y‖ ^ 2 := fun y _ => by
    rw [sub_self, zero_div]
    exact (ContinuousLinearMap.opNorm_zero (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E3) (F := E3)).le
  have hgrow : ∀ y : E3, 1 ≤ ‖y‖ → 1 * ‖y‖ ≤ ‖O y‖ := fun y _ => by rw [hiso, one_mul]
  have hpull : ∀ y : E3, 1 ≤ ‖y‖ →
      (fderiv ℝ O y).adjoint ∘L ((1 : E3 →L[ℝ] E3) ∘L fderiv ℝ O y) = 1 := fun y _ => by
    rw [O.fderiv, show ((1 : E3 →L[ℝ] E3) ∘L O) = O from ContinuousLinearMap.id_comp O]
    exact hO
  refine ⟨O, rfl, hne, hO, hF, hDF, hD2b, hγ, hgrow, hpull, ?_⟩
  exact chart_step_one (γ := fun _ => 1) (γ' := fun _ => 1) one_pos one_pos hF hDF hD2b hγ hγ
    hgrow hpull

end RotationWitness

end StationaryEnds
