module

public import StationaryEnds.RiemannianAppendix.ShortLoopAndTransport
public import StationaryEnds.AsymptoticChart

/-!
# Annular coverage, cubic volume growth and the global asymptotic chart

This file proves estimates used in Theorem 16, Proposition 17 and the gluing step of Section 9.2 of `Stationary-Ends.tex`.

* **Curvature derivative decay (Section 9.2)** (`trace_sq_le_three_frobenius`,
  `bochner_energy_lower`, `laplacian_sq_le_six`, `bochner_max_bound`, `energy_decay_bound`,
  `kato_energy`, `cutoff_cross_term_le`): the algebra of the cutoff maximum-principle argument
  giving `e ≤ 216 / d²` and the higher Bochner bounds.
* **Cubic volume growth** (`cubic_bounds_of_positive_ratio`): for polar comparison data whose volume ratio
  tends to `v_∞ > 0`, `c R³ ≤ Vol B(o, R) ≤ C R³` and `A(t) ≤ C' t²` for large `R, t`; applied to
  the Euclidean and Schwarzschild ends (`euclidean_cubic_volume_growth`,
  `schwarzschild_cubic_volume_growth`).
* **Dyadic bands** (`exists_dyadic_band`, `outer_sphere_in_next`, `inner_sphere_in_prev`,
  `band_index_range`, `heavy_ball_exists`): the scale arithmetic of Proposition 17(b).
* **Cone rigidity** (`hessian_cone_rigidity`, `cone_defect_integral_eq_zero`,
  `genus_zero_of_positive_curvature`): the algebra forcing the limit band to be a flat metric
  cone over the unit round sphere.
* **Gluing (Section 9.2)**: `translation_small_of_antipodal` (the translation part of a nearly
  isometric transition vanishes), the cutoff `gluingCutoff` (smooth, `0` below `7/4`, `1` above
  `9/4`), and the interface `DyadicAnnularAtlas` recording the output of Proposition 17(b):
  open embeddings `z_j` with `|z_j| = r / S_j + O(ε_j)` covering `{1 ≤ r / S_j ≤ 2.5}`, consecutive
  scaled charts agreeing to `O(δ_j S_j)` on `{1.5 ≤ r / S_j ≤ 2.5}`. From it we build the band
  formulas `y = (1 - η(|z_j|)) S_j z_j + η(|z_j|) S_{j+1} z_{j+1}`, prove they agree on open
  neighbourhoods of every seam (`bandFormula_seam`), are smooth wherever the charts are
  (`contDiffOn_bandFormula`), and that the glued chart satisfies `|y| / r → 1`
  (`DyadicAnnularAtlas.glued_norm_ratio`). Witnesses: the Euclidean exterior
  (`euclideanAtlas`) and the Schwarzschild exterior in areal coordinates (`schwarzschildAtlas`,
  where the radial `γ`-distance is `R - |m|`).
* **Lapse normalization and straightening**: `lapse_confinement`, `radialLap_rpow` (`Δ r^p = p (p+1) r^{p-2}` for radial
  profiles in `ℝ³`), the barriers `radialLap_rpow_neg_lt_zero` (`β ∈ (0, 1)`) and
  `radialLap_barrier`, and the coframe tail integral `tail_integral_le`.
* **Link to `AsymptoticChart`** (`ExteriorChartDecay`, `ExteriorChartDecay.transition_rigid`):
  two exterior charts with `γ = I + O(R⁻²)` related by a transition obeying the hypotheses of
  `chart_step_one` differ by a Euclidean motion up to `O(R⁻¹)`; witnessed by the Euclidean chart
  and the quarter turn (`euclidean_rotation_transition_rigid`).

* **Single sheet** (`injective_of_isCoveringMap_simplyConnected`): a covering map from a
  path-connected space onto a simply connected space is injective (path lifting and homotopy
  lifting in Mathlib).

What is *not* formalized here: the manifold-level construction of the charts `z_j` themselves
(normal-chart graph compactness, Sard, Mayer–Vietoris), the invariance-of-domain coverage of
`{r ≥ R_*}` by `⋃ A_j`, properness of the glued map, and simple connectivity of
`{|y| ≥ D_*} ⊆ ℝ³` (Mathlib has no `π₁(S²) = 1`); these enter only through the fields of
`DyadicAnnularAtlas` and the hypotheses of the single-sheet lemma.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix

open Filter Topology Set MeasureTheory

set_option maxSynthPendingDepth 6

/-! ### Curvature derivative decay (Section 9.2) -/

section CurvatureDecay

/-- **`|Ric|² ≥ Scal² / 3`** for a symmetric `3 × 3` matrix: `(tr a)² ≤ 3 Σᵢⱼ aᵢⱼ²`. -/
theorem trace_sq_le_three_frobenius (a : Fin 3 → Fin 3 → ℝ) :
    (∑ i, a i i) ^ 2 ≤ 3 * ∑ i, ∑ j, a i j ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 0 - a 1 1), sq_nonneg (a 1 1 - a 2 2), sq_nonneg (a 0 0 - a 2 2),
    sq_nonneg (a 0 1), sq_nonneg (a 0 2), sq_nonneg (a 1 0), sq_nonneg (a 1 2), sq_nonneg (a 2 0),
    sq_nonneg (a 2 1)]

/-- The harmonic-map Bochner inequality `Δ e ≥ 2 |Ric|² ≥ (2/3) e²` with `e = Scal`. -/
theorem bochner_energy_lower {e lapE ricSq : ℝ} (hBoch : 2 * ricSq ≤ lapE)
    (hRic : e ^ 2 ≤ 3 * ricSq) : 2 / 3 * e ^ 2 ≤ lapE := by
  linarith

/-- **Laplacian comparison for `s²`**: `Δ s² = 2 s Δ s + 2 |ds|² ≤ 6` from `s Δ s ≤ 2` and
`|ds| = 1`. -/
theorem laplacian_sq_le_six {s lapS : ℝ} (hcomp : s * lapS ≤ 2) :
    2 * s * lapS + 2 * 1 ^ 2 ≤ 6 := by
  nlinarith

/-- **The maximum-principle step.** At a positive maximum of `H² e`, `H = a² - s² ∈ (0, a²]`,
the Bochner inequality, `Δ s² ≤ 6` and `|dH| ≤ 2a` give `(2/3) e H² ≤ 12 H + 24 a²`, hence
`H² e ≤ 54 a²`. -/
theorem bochner_max_bound {e H a : ℝ} (hHa : H ≤ a ^ 2)
    (hmax : 2 / 3 * e * H ^ 2 ≤ 12 * H + 24 * a ^ 2) : H ^ 2 * e ≤ 54 * a ^ 2 := by
  nlinarith

/-- **Energy decay `e ≤ 216 / d²`.** At the center `y` of `B(y, a)`, `a = d(y)/2`, one has
`H = a²`, so `a⁴ e(y) ≤ max (H² e) ≤ 54 a²`, i.e. `e(y) ≤ 54 / a² = 216 / d(y)²`. -/
theorem energy_decay_bound {e d : ℝ} (hd : 0 < d)
    (hmax : (d / 2) ^ 2 * (d / 2) ^ 2 * e ≤ 54 * (d / 2) ^ 2) : e ≤ 216 / d ^ 2 := by
  have ha : 0 < (d / 2) ^ 2 := by positivity
  have h1 : (d / 2) ^ 2 * e ≤ 54 := by
    have := le_of_mul_le_mul_left (by linarith [mul_comm ((d / 2) ^ 2) ((d / 2) ^ 2 * e)] :
      (d / 2) ^ 2 * ((d / 2) ^ 2 * e) ≤ (d / 2) ^ 2 * 54) ha
    exact this
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **Kato's inequality for the higher energies**: `|d |T|²| = 2 |⟨T, ∇T⟩| ≤ 2 √(E_j E_{j+1})`
with `E_j = |T|²` and `E_{j+1} = |∇T|²`. -/
theorem kato_energy {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T DT : F) :
    |2 * inner ℝ T DT| ≤ 2 * √(‖T‖ ^ 2 * ‖DT‖ ^ 2) := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm T DT) zero_le_two

/-- **Absorbing the cutoff cross term** in `Δ (χ² E_j + A E_{j-1})`:
`4 χ |dχ| · 2 √(E_j E_{j+1}) ≤ χ² E_{j+1} + 16 |dχ|² E_j`. -/
theorem cutoff_cross_term_le {χ dχ Ej Ej1 : ℝ} (hEj : 0 ≤ Ej)
    (hEj1 : 0 ≤ Ej1) : 4 * χ * dχ * (2 * √(Ej * Ej1)) ≤ χ ^ 2 * Ej1 + 16 * dχ ^ 2 * Ej := by
  rw [Real.sqrt_mul hEj]
  have h1 := Real.sq_sqrt hEj
  have h2 := Real.sq_sqrt hEj1
  nlinarith [sq_nonneg (χ * √Ej1 - 4 * dχ * √Ej), Real.sqrt_nonneg Ej, Real.sqrt_nonneg Ej1]

end CurvatureDecay

/-! ### Cubic volume growth -/

section CubicGrowth

variable {Θ : Type*} [MeasurableSpace Θ]

/-- **Cubic volume growth (Theorem 16, conclusion).** If the volume ratio `Vol B(o, R) / R³` of
polar comparison data tends to `v > 0`, then for large `R`,
`c R³ ≤ Vol B(o, R) ≤ C R³` with `c, C > 0`, and the sphere areas grow at most quadratically. -/
theorem cubic_bounds_of_positive_ratio (P : PolarComparisonData Θ) {v : ℝ} (hv : 0 < v)
    (hlim : Tendsto (fun R => P.vol R / R ^ 3) atTop (𝓝 v)) :
    ∃ c C R₁ : ℝ, 0 < c ∧ 0 < C ∧
      (∀ R, R₁ ≤ R → c * R ^ 3 ≤ P.vol R ∧ P.vol R ≤ C * R ^ 3) ∧
      ∃ C' : ℝ, ∀ t, R₁ ≤ t → P.area t ≤ C' * t ^ 2 := by
  obtain ⟨v', -, hv', hle⟩ := P.exists_volRatio_limit
  have heq : v' = v := tendsto_nhds_unique (P.tendsto_volume_ratio hv') hlim
  subst heq
  set a := |P.r₀| + 1 with ha
  have ha0 : 0 < a := by positivity
  have habs : 0 ≤ |P.r₀| := abs_nonneg _
  have hra : P.r₀ < a := by have := le_abs_self P.r₀; linarith
  set ρ₁ := P.volRatio a
  have hρ₁ : 0 ≤ ρ₁ := P.volRatio_nonneg hra
  have hV0 := P.vol_r₀_nonneg
  refine ⟨v' / 8, P.vol P.r₀ + 8 * ρ₁ + 1, 2 * a, by positivity, by positivity, ?_, ?_⟩
  · intro R hR
    have hR0 : 0 < R := by linarith
    have hRr : P.r₀ < R := by linarith
    have hRa : a ≤ R := by linarith
    constructor
    · have h := P.vol_ge hle hRr
      have h1 : R / 2 ≤ R - P.r₀ := by have := le_abs_self P.r₀; linarith
      have h2 : (R / 2) ^ 3 ≤ (R - P.r₀) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      have h3 : v' * (R / 2) ^ 3 ≤ v' * (R - P.r₀) ^ 3 := mul_le_mul_of_nonneg_left h2 hv.le
      nlinarith
    · have h := P.vol_le hra hRa
      have h1 : R - P.r₀ ≤ 2 * R := by have := neg_abs_le P.r₀; linarith
      have h2 : (R - P.r₀) ^ 3 ≤ (2 * R) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
      have h3 : ρ₁ * (R - P.r₀) ^ 3 ≤ ρ₁ * (2 * R) ^ 3 := mul_le_mul_of_nonneg_left h2 hρ₁
      have hR1 : 1 ≤ R := by linarith
      have h4 : P.vol P.r₀ ≤ P.vol P.r₀ * R ^ 3 := le_mul_of_one_le_right hV0 (one_le_pow₀ hR1)
      nlinarith [pow_pos hR0 3]
  · refine ⟨P.area a / (a - P.r₀) ^ 2 * 4, fun t ht => ?_⟩
    have hta : a ≤ t := by linarith
    have h := P.area_le hra hta
    have hq : 0 ≤ P.area a / (a - P.r₀) ^ 2 :=
      div_nonneg (P.area_nonneg hra) (sq_nonneg _)
    have h1 : t - P.r₀ ≤ 2 * t := by have := neg_abs_le P.r₀; linarith
    have h2 : (t - P.r₀) ^ 2 ≤ (2 * t) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    calc P.area t ≤ P.area a / (a - P.r₀) ^ 2 * (t - P.r₀) ^ 2 := h
      _ ≤ P.area a / (a - P.r₀) ^ 2 * (2 * t) ^ 2 := mul_le_mul_of_nonneg_left h2 hq
      _ = P.area a / (a - P.r₀) ^ 2 * 4 * t ^ 2 := by ring

/-- **Witness**: the Euclidean end has positive cubic volume growth. -/
theorem euclidean_cubic_volume_growth :
    ∃ c C R₁ : ℝ, 0 < c ∧ 0 < C ∧
      (∀ R, R₁ ≤ R → c * R ^ 3 ≤ euclideanPolar.vol R ∧ euclideanPolar.vol R ≤ C * R ^ 3) ∧
      ∃ C' : ℝ, ∀ t, R₁ ≤ t → euclideanPolar.area t ≤ C' * t ^ 2 :=
  cubic_bounds_of_positive_ratio euclideanPolar (by positivity) euclideanPolar_volume_ratio

/-- **Witness**: the (curved) Schwarzschild end has positive cubic volume growth. -/
theorem schwarzschild_cubic_volume_growth (m : ℝ) :
    ∃ c C R₁ : ℝ, 0 < c ∧ 0 < C ∧
      (∀ R, R₁ ≤ R → c * R ^ 3 ≤ (schwarzschildPolar m).vol R ∧
        (schwarzschildPolar m).vol R ≤ C * R ^ 3) ∧
      ∃ C' : ℝ, ∀ t, R₁ ≤ t → (schwarzschildPolar m).area t ≤ C' * t ^ 2 :=
  cubic_bounds_of_positive_ratio (schwarzschildPolar m) (by positivity) (schwarzschildPolar_volume_ratio m)

end CubicGrowth

/-! ### Dyadic bands (Proposition 17(b)) -/

section DyadicBands

/-- Every radius `r ≥ S₀` lies in a dyadic band `[S_j, 2 S_j)`, `S_j = 2^j S₀`. -/
theorem exists_dyadic_band {S₀ r : ℝ} (hS₀ : 0 < S₀) (hr : S₀ ≤ r) :
    ∃ j : ℕ, 2 ^ j * S₀ ≤ r ∧ r < 2 * (2 ^ j * S₀) := by
  have h1 : 1 ≤ r / S₀ := by rw [le_div_iff₀ hS₀]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_, ?_⟩
  · rw [le_div_iff₀ hS₀] at hn1; exact hn1
  · rw [div_lt_iff₀ hS₀, pow_succ] at hn2; linarith

/-- The overlap band `{1.5 ≤ r / S_j ≤ 2.5}` is the band `{0.75 ≤ r / S_{j+1} ≤ 1.25}`. -/
theorem overlap_band_iff {S r : ℝ} (hS : 0 < S) :
    (3 / 2 ≤ r / S ∧ r / S ≤ 5 / 2) ↔ (3 / 4 ≤ r / (2 * S) ∧ r / (2 * S) ≤ 5 / 4) := by
  have e : r / (2 * S) = r / S / 2 := by field_simp
  rw [e]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The outer sphere lies in the next annulus.** Joining `{|z_j| = 4}` to `p_{j+1}` keeps
`r / S_j ∈ [1.8, 4.2]`, hence `r / S_{j+1} ∈ [0.9, 2.1]`, strictly inside `(1/4 + ε, 4 - ε)` for
`ε ≤ 1/10`. -/
theorem outer_sphere_in_next {S r ε : ℝ} (hS : 0 < S) (hε : ε ≤ 1 / 10) (h1 : 9 / 5 ≤ r / S)
    (h2 : r / S ≤ 21 / 5) : 1 / 4 + ε < r / (2 * S) ∧ r / (2 * S) < 4 - ε := by
  have e : r / (2 * S) = r / S / 2 := by field_simp
  rw [e]
  constructor <;> linarith

/-- **The inner sphere lies in the previous annulus.** Joining `{|z_{j+1}| = 1/4}` to `p_{j+1}`
keeps `r / S_{j+1} ∈ [0.24, 1.1]`, hence `r / S_j ∈ [0.48, 2.2]`, inside `(1/4 + ε, 4 - ε)` for
`ε ≤ 1/10`. -/
theorem inner_sphere_in_prev {S r ε : ℝ} (hS : 0 < S) (hε : ε ≤ 1 / 10)
    (h1 : 6 / 25 ≤ r / (2 * S)) (h2 : r / (2 * S) ≤ 11 / 10) :
    1 / 4 + ε < r / S ∧ r / S < 4 - ε := by
  have e : r / (2 * S) = r / S / 2 := by field_simp
  rw [e] at h1 h2
  constructor <;> linarith

/-- **Band index range.** If `1 ≤ r / S_j ≤ 2.5` and `x` lies in the annulus
`A_k = {1/4 < |z_k| < 4}`, where `|z_k| = r / S_k + O(ε)` with `ε ≤ 1/16`, then
`j - 2 ≤ k ≤ j + 3`. -/
theorem band_index_range {S₀ r ε : ℝ} (hS₀ : 0 < S₀) {j k : ℕ} (hε : ε ≤ 1 / 16)
    (h1 : 1 ≤ r / (2 ^ j * S₀)) (h2 : r / (2 ^ j * S₀) ≤ 5 / 2)
    (h3 : 1 / 4 - ε < r / (2 ^ k * S₀)) (h4 : r / (2 ^ k * S₀) < 4 + ε) :
    j ≤ k + 2 ∧ k ≤ j + 3 := by
  have hSj : 0 < 2 ^ j * S₀ := by positivity
  have hSk : 0 < 2 ^ k * S₀ := by positivity
  rw [le_div_iff₀ hSj] at h1
  rw [div_le_iff₀ hSj] at h2
  rw [lt_div_iff₀ hSk] at h3
  rw [div_lt_iff₀ hSk] at h4
  constructor
  · by_contra hjk
    push Not at hjk
    have hp : (2 : ℝ) ^ (k + 3) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hp
    have : 8 * (2 ^ k * S₀) ≤ 2 ^ j * S₀ := by nlinarith
    nlinarith
  · by_contra hjk
    push Not at hjk
    have hp : (2 : ℝ) ^ (j + 4) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hp
    have : 16 * (2 ^ j * S₀) ≤ 2 ^ k * S₀ := by nlinarith
    nlinarith

/-- **A heavy ball.** If a region of measure `≥ V` is covered by `N` sets, one of them has
measure `≥ V / N` (the step `Vol B(p, S/20) ≥ c₀ v_∞ S³` of Proposition 17(b)). -/
theorem heavy_ball_exists {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {s : Finset ι}
    (hs : s.Nonempty) {B : ι → Set X} {T : Set X} (hcov : T ⊆ ⋃ i ∈ s, B i) :
    ∃ i ∈ s, μ T ≤ s.card * μ (B i) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => μ (B i)) hs
  refine ⟨i, hi, ?_⟩
  calc μ T ≤ μ (⋃ i ∈ s, B i) := measure_mono hcov
    _ ≤ ∑ i ∈ s, μ (B i) := measure_biUnion_finset_le s B
    _ ≤ ∑ _j ∈ s, μ (B i) := Finset.sum_le_sum fun j hj => hmax j hj
    _ = s.card * μ (B i) := by rw [Finset.sum_const, nsmul_eq_mul]

end DyadicBands

/-! ### Cone rigidity of the limit band (Proposition 17(a)) -/

section ConeRigidity

/-- **Bochner right-hand side.** With `Δ s = 2 / s` and `|∇ s| = 1`, the Bochner formula reads
`|∇² s|² + Ric(∇ s, ∇ s) = -⟨∇ s, ∇ (2 / s)⟩ = 2 / s²`: the radial derivative of `2 / s` is
`-2 / s²`. -/
theorem bochner_radial_rhs {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => 2 / t) (-(2 / s ^ 2)) s ∧ -(1 * -(2 / s ^ 2)) = 2 / s ^ 2 := by
  refine ⟨?_, by ring⟩
  have h := (hasDerivAt_inv hs.ne').const_mul 2
  convert h using 1
  · funext t; rw [div_eq_mul_inv]
  · field_simp

/-- **Cone rigidity.** In an orthonormal frame `(∇ s, e₁, e₂)` with `∇² s(∇ s, ·) = 0`, write the
transverse Hessian as `[[h₁₁, h₁₂], [h₁₂, h₂₂]]`. If `tr = 2 / s`,
`|∇² s|² + Ric(∇ s, ∇ s) = 2 / s²` and `Ric(∇ s, ∇ s) ≥ 0`, then `∇² s = (1/s)(g - ds²)` and
`Ric(∇ s, ∇ s) = 0`: the band is a metric cone `ds² + s² h_∞`. -/
theorem hessian_cone_rigidity {s h₁₁ h₁₂ h₂₂ ρ : ℝ} (hs : 0 < s) (htr : h₁₁ + h₂₂ = 2 / s)
    (hboch : h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2 + ρ = 2 / s ^ 2) (hρ : 0 ≤ ρ) :
    h₁₁ = 1 / s ∧ h₂₂ = 1 / s ∧ h₁₂ = 0 ∧ ρ = 0 := by
  have key : (h₁₁ - h₂₂) ^ 2 + 4 * h₁₂ ^ 2 + 2 * ρ = 0 := by
    have e : (h₁₁ - h₂₂) ^ 2 + 4 * h₁₂ ^ 2 + 2 * ρ =
        2 * (h₁₁ ^ 2 + 2 * h₁₂ ^ 2 + h₂₂ ^ 2 + ρ) - (h₁₁ + h₂₂) ^ 2 := by ring
    rw [e, hboch, htr]
    field_simp
    ring
  have h1 : (h₁₁ - h₂₂) ^ 2 = 0 := by nlinarith [sq_nonneg (h₁₁ - h₂₂), sq_nonneg h₁₂]
  have h2 : h₁₂ ^ 2 = 0 := by nlinarith [sq_nonneg (h₁₁ - h₂₂), sq_nonneg h₁₂]
  have h3 : ρ = 0 := by nlinarith [sq_nonneg (h₁₁ - h₂₂), sq_nonneg h₁₂]
  have h4 : h₁₁ = h₂₂ := by nlinarith [pow_eq_zero_iff (n := 2) (a := h₁₁ - h₂₂) two_ne_zero]
  refine ⟨?_, ?_, pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h2, h3⟩
  · rw [← h4] at htr; field_simp at htr ⊢; linarith
  · rw [h4] at htr; field_simp at htr ⊢; linarith

/-- **The cone defect vanishes.** For the radial volume distribution `3 v t² dt` of a cone and a
test function `φ` vanishing at the band ends `0 < a < b`,
`∫ₐᵇ (2 φ(t) / t + φ'(t)) 3 v t² dt = 3 v [t² φ]ₐᵇ = 0`; hence the nonnegative Laplacian-comparison
defect measure `2 (s - ε)⁻¹ dV - Δ s` has vanishing mass in the limit. -/
theorem cone_defect_integral_eq_zero {φ φ' : ℝ → ℝ} {a b v : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (Icc a b))
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ t in a..b, (2 * φ t / t + φ' t) * (3 * v * t ^ 2) = 0 := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun t => 3 * v * (t ^ 2 * φ t))
      ((2 * φ t / t + φ' t) * (3 * v * t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    have h := (((hasDerivAt_pow 2 t).mul (hφ t ht)).const_mul (3 * v))
    convert h using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t => (2 * φ t / t + φ' t) * (3 * v * t ^ 2)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
    refine ContinuousOn.mul (ContinuousOn.add (ContinuousOn.div (continuousOn_const.mul hφc)
      continuousOn_id fun t ht => (lt_of_lt_of_le ha ht.1).ne') hφ') (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp [hφa, hφb]

/-- **The link is the round sphere.** A closed oriented surface `L` of constant Gauss curvature
`1` and genus `g` has `Area(L) = 2π χ(L) = 2π (2 - 2g) > 0` by Gauss–Bonnet, so `g = 0` and
`Area(L) = 4π`. -/
theorem genus_zero_of_positive_curvature {g : ℕ} {A : ℝ} (hA : 0 < A)
    (hGB : A = 2 * Real.pi * (2 - 2 * (g : ℝ))) : g = 0 ∧ A = 4 * Real.pi := by
  have hpi := Real.pi_pos
  have hg : (g : ℝ) < 1 := by
    by_contra h
    push Not at h
    have : 2 - 2 * (g : ℝ) ≤ 0 := by linarith
    nlinarith
  have hg0 : g = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hg)
  refine ⟨hg0, ?_⟩
  rw [hGB, hg0]
  push_cast
  ring

end ConeRigidity

/-! ### Gluing into a single asymptotic chart (Section 9.2) -/

section Gluing

/-- **The translation part of a nearly isometric transition vanishes.** If `O` is a linear
isometry and `|O z ± c| ≤ |z| + ε` at the antipodal points `± z` (from `r/S_j = |T_j(z)| + o(1)
= |z| + o(1)`), then `|c|² ≤ 2 ε |z| + ε²`. -/
theorem translation_small_of_antipodal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {O : E →L[ℝ] E} (hO : ∀ z, ‖O z‖ = ‖z‖) {c z : E} {ε : ℝ}
    (hp : ‖O z + c‖ ≤ ‖z‖ + ε) (hm : ‖-(O z) + c‖ ≤ ‖z‖ + ε) :
    ‖c‖ ^ 2 ≤ 2 * ε * ‖z‖ + ε ^ 2 := by
  have hpar : ‖O z + c‖ ^ 2 + ‖-(O z) + c‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_left, hO]
    ring
  have h1 : ‖O z + c‖ ^ 2 ≤ (‖z‖ + ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have h2 : ‖-(O z) + c‖ ^ 2 ≤ (‖z‖ + ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
  nlinarith

/-- The gluing cutoff `η`: smooth, `0` on `(-∞, 7/4]`, `1` on `[9/4, ∞)`. -/
noncomputable def gluingCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 * (t - 7 / 4))

theorem gluingCutoff_eq_zero {t : ℝ} (ht : t ≤ 7 / 4) : gluingCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem gluingCutoff_eq_one {t : ℝ} (ht : 9 / 4 ≤ t) : gluingCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem gluingCutoff_nonneg (t : ℝ) : 0 ≤ gluingCutoff t := Real.smoothTransition.nonneg _

theorem gluingCutoff_le_one (t : ℝ) : gluingCutoff t ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_gluingCutoff {n : ℕ∞} : ContDiff ℝ n gluingCutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- **The output of Proposition 17(b)**, as the input of the gluing of Section 9.2. On the
manifold `X` with radial function `r` (the distance from the basepoint), at scales
`S_j = 2^j S₀`, the charts `z_j : X → ℝ³` (coordinate maps `F_j⁻¹`, extended arbitrarily off
their domains `W_j`) satisfy `|z_j| = r / S_j + O(ε_j)` on `W_j`, the domains cover the bands
`{1 ≤ r / S_j ≤ 2.5}`, the overlap band `{1.5 ≤ r / S_j ≤ 2.5}` lies in `W_j ∩ W_{j+1}`, and,
after orienting and recursively aligning the orthogonal parts of the transitions, the scaled
charts `S_j z_j` and `S_{j+1} z_{j+1}` differ by `O(δ_j S_j)` there, with `ε_j, δ_j → 0`. -/
structure DyadicAnnularAtlas (X : Type*) [TopologicalSpace X] where
  /-- the radial distance from the basepoint -/
  r : X → ℝ
  /-- the base scale -/
  S₀ : ℝ
  /-- the coordinate maps `z_j = F_j⁻¹` -/
  z : ℕ → X → EuclideanSpace ℝ (Fin 3)
  /-- the chart domains -/
  W : ℕ → Set X
  /-- radial accuracy of the charts -/
  ε : ℕ → ℝ
  /-- accuracy of the aligned transitions -/
  δ : ℕ → ℝ
  /-- Each coordinate map is a homeomorphism onto an open subset of `ℝ³`. -/
  embedded : ∀ j, IsOpenEmbedding ((W j).domRestrict (z j))
  open_domain : ∀ j, IsOpen (W j)
  continuous_r : Continuous r
  S₀_pos : 0 < S₀
  ε_nonneg : ∀ j, 0 ≤ ε j
  δ_nonneg : ∀ j, 0 ≤ δ j
  ε_tendsto : Tendsto ε atTop (𝓝 0)
  δ_tendsto : Tendsto δ atTop (𝓝 0)
  radial : ∀ j, ∀ x ∈ W j, |‖z j x‖ - r x / (2 ^ j * S₀)| ≤ ε j
  cover : ∀ j x, 1 ≤ r x / (2 ^ j * S₀) → r x / (2 ^ j * S₀) ≤ 5 / 2 → x ∈ W j
  overlap : ∀ j x, 3 / 2 ≤ r x / (2 ^ j * S₀) → r x / (2 ^ j * S₀) ≤ 5 / 2 → x ∈ W (j + 1)
  transition : ∀ j x, 3 / 2 ≤ r x / (2 ^ j * S₀) → r x / (2 ^ j * S₀) ≤ 5 / 2 →
    ‖(2 ^ j * S₀) • z j x - (2 ^ (j + 1) * S₀) • z (j + 1) x‖ ≤ δ j * (2 ^ j * S₀)

namespace DyadicAnnularAtlas

variable {X : Type*} [TopologicalSpace X] (A : DyadicAnnularAtlas X)

/-- In particular no chart can identify antipodal points on its domain. -/
theorem injOn (j : ℕ) : InjOn (A.z j) (A.W j) :=
  fun x hx y hy hxy =>
    congrArg Subtype.val ((A.embedded j).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

theorem continuousAt (j : ℕ) {x : X} (hx : x ∈ A.W j) : ContinuousAt (A.z j) x :=
  (continuousOn_iff_continuous_domRestrict.mpr (A.embedded j).continuous).continuousAt
    ((A.open_domain j).mem_nhds hx)


/-- The scale `S_j = 2^j S₀`. -/
def S (j : ℕ) : ℝ := 2 ^ j * A.S₀

theorem S_pos (j : ℕ) : 0 < A.S j := by unfold S; have := A.S₀_pos; positivity

theorem S_succ (j : ℕ) : A.S (j + 1) = 2 * A.S j := by unfold S; ring

theorem S_eq (j : ℕ) : A.S j = 2 ^ j * A.S₀ := rfl

/-- The band formula `y_j = (1 - η(|z_j|)) S_j z_j + η(|z_j|) S_{j+1} z_{j+1}`. -/
noncomputable def bandFormula (j : ℕ) (x : X) : EuclideanSpace ℝ (Fin 3) :=
  (1 - gluingCutoff ‖A.z j x‖) • (A.S j • A.z j x) +
    gluingCutoff ‖A.z j x‖ • (A.S (j + 1) • A.z (j + 1) x)

/-- Near the inner seam (`r / S_j ≤ 13/8`, with `ε_j ≤ 1/8`) the band formula is `S_j z_j`. -/
theorem bandFormula_eq_of_low {j : ℕ} {x : X} (hε : A.ε j ≤ 1 / 8)
    (h1 : 1 ≤ A.r x / A.S j) (h2 : A.r x / A.S j ≤ 13 / 8) :
    A.bandFormula j x = A.S j • A.z j x := by
  rw [S_eq] at h1 h2
  have hW := A.cover j x h1 (by linarith)
  have hrad := A.radial j x hW
  have hz : ‖A.z j x‖ ≤ 7 / 4 := by
    have := (abs_le.mp hrad).2
    linarith
  simp [bandFormula, gluingCutoff_eq_zero hz]

/-- Near the outer seam (`r / S_j ≥ 19/8`, with `ε_j ≤ 1/8`) the band formula is
`S_{j+1} z_{j+1}`. -/
theorem bandFormula_eq_of_high {j : ℕ} {x : X} (hε : A.ε j ≤ 1 / 8)
    (h1 : 19 / 8 ≤ A.r x / A.S j) (h2 : A.r x / A.S j ≤ 5 / 2) :
    A.bandFormula j x = A.S (j + 1) • A.z (j + 1) x := by
  rw [S_eq] at h1 h2
  have hW := A.cover j x (by linarith) h2
  have hrad := A.radial j x hW
  have hz : 9 / 4 ≤ ‖A.z j x‖ := by
    have := (abs_le.mp hrad).1
    linarith
  simp [bandFormula, gluingCutoff_eq_one hz]

/-- **Seam agreement.** On the band `19/8 ≤ r / S_j ≤ 5/2` around the seam `r = 5/2 S_j =
5/4 S_{j+1}`, the band formulas of `j` and `j + 1` coincide (`η(|z_j|) ≡ 1` and
`η(|z_{j+1}|) ≡ 0` there), so the glued chart is locally a single smooth formula and `r` is
never differentiated. -/
theorem bandFormula_seam {j : ℕ} {x : X} (hε : A.ε j ≤ 1 / 8) (hε' : A.ε (j + 1) ≤ 1 / 8)
    (h1 : 19 / 8 ≤ A.r x / A.S j) (h2 : A.r x / A.S j ≤ 5 / 2) :
    A.bandFormula j x = A.bandFormula (j + 1) x := by
  rw [A.bandFormula_eq_of_high hε h1 h2]
  have e : A.r x / A.S (j + 1) = A.r x / A.S j / 2 := by
    rw [A.S_succ, div_div, mul_comm]
  rw [A.bandFormula_eq_of_low hε' (by rw [e]; linarith) (by rw [e]; linarith)]

/-- **Radial accuracy of the band formula.** On `5/4 ≤ r / S_j ≤ 5/2` (with `ε_j ≤ 1/8`),
`|‖y_j‖ - r| ≤ (ε_j + δ_j) S_j`. -/
theorem bandFormula_norm_sub_le {j : ℕ} {x : X} (hε : A.ε j ≤ 1 / 8)
    (h1 : 5 / 4 ≤ A.r x / A.S j) (h2 : A.r x / A.S j ≤ 5 / 2) :
    |‖A.bandFormula j x‖ - A.r x| ≤ (A.ε j + A.δ j) * A.S j := by
  have hS := A.S_pos j
  have h1' := h1
  have h2' := h2
  rw [S_eq] at h1' h2'
  have hW := A.cover j x (by linarith) h2'
  have hrad := A.radial j x hW
  -- the `S_j z_j` term is radially accurate
  have hj : |‖A.S j • A.z j x‖ - A.r x| ≤ A.ε j * A.S j := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS]
    have e : A.S j * ‖A.z j x‖ - A.r x = A.S j * (‖A.z j x‖ - A.r x / (2 ^ j * A.S₀)) := by
      have hS' : (2 ^ j * A.S₀ : ℝ) ≠ 0 := ne_of_gt hS
      rw [mul_sub, S_eq, mul_div_cancel₀ _ hS']
    rw [e, abs_mul, abs_of_pos hS, mul_comm]
    exact mul_le_mul_of_nonneg_right hrad hS.le
  -- the deviation from `S_j z_j`
  have hdev : ‖A.bandFormula j x - A.S j • A.z j x‖ ≤ A.δ j * A.S j := by
    by_cases hη : gluingCutoff ‖A.z j x‖ = 0
    · simp [bandFormula, hη, A.δ_nonneg j, hS.le, mul_nonneg]
    · have hz : 7 / 4 < ‖A.z j x‖ := by
        by_contra hc
        exact hη (gluingCutoff_eq_zero (not_lt.mp hc))
      have hr : 3 / 2 ≤ A.r x / (2 ^ j * A.S₀) := by
        have := (abs_le.mp hrad).2
        linarith
      have htr := A.transition j x hr h2'
      have e : A.bandFormula j x - A.S j • A.z j x =
          gluingCutoff ‖A.z j x‖ • (A.S (j + 1) • A.z (j + 1) x - A.S j • A.z j x) := by
        simp only [bandFormula, smul_sub, sub_smul, one_smul]
        abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (gluingCutoff_nonneg _), norm_sub_rev]
      have hη1 := gluingCutoff_le_one ‖A.z j x‖
      calc gluingCutoff ‖A.z j x‖ * ‖A.S j • A.z j x - A.S (j + 1) • A.z (j + 1) x‖
          ≤ 1 * (A.δ j * A.S j) := by
            exact mul_le_mul hη1 htr (norm_nonneg _) zero_le_one
        _ = A.δ j * A.S j := one_mul _
  have htri : |‖A.bandFormula j x‖ - ‖A.S j • A.z j x‖| ≤ A.δ j * A.S j :=
    (abs_norm_sub_norm_le _ _).trans hdev
  calc |‖A.bandFormula j x‖ - A.r x|
      = |(‖A.bandFormula j x‖ - ‖A.S j • A.z j x‖) + (‖A.S j • A.z j x‖ - A.r x)| := by ring_nf
    _ ≤ |‖A.bandFormula j x‖ - ‖A.S j • A.z j x‖| + |‖A.S j • A.z j x‖ - A.r x| :=
        abs_add_le _ _
    _ ≤ A.δ j * A.S j + A.ε j * A.S j := add_le_add htri hj
    _ = (A.ε j + A.δ j) * A.S j := by ring

theorem exists_scale_above (A : DyadicAnnularAtlas X) (x : X) :
    ∃ j : ℕ, A.r x < 5 / 2 * A.S j := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A.r x / (5 / 2 * A.S₀)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  have h := A.S₀_pos
  rw [div_lt_iff₀ (by positivity)] at hn
  unfold S
  linarith

open scoped Classical in
/-- The band index `j(x)`: the least `j` with `r(x) < (5/2) S_j`. -/
noncomputable def bandIndex (x : X) : ℕ := Nat.find (A.exists_scale_above x)

theorem lt_bandIndex (x : X) : A.r x < 5 / 2 * A.S (A.bandIndex x) := by
  classical
  exact Nat.find_spec (A.exists_scale_above x)

theorem le_of_bandIndex (x : X) (hx : 5 / 4 * A.S₀ ≤ A.r x) :
    5 / 4 * A.S (A.bandIndex x) ≤ A.r x := by
  classical
  by_cases h0 : A.bandIndex x = 0
  · rw [h0]; unfold S; simpa using hx
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin : ¬ A.r x < 5 / 2 * A.S k := by
      have := Nat.find_min (A.exists_scale_above x) (m := k)
      apply this
      show k < A.bandIndex x
      rw [hk]; exact Nat.lt_succ_self k
    push Not at hmin
    rw [hk, A.S_succ]
    linarith

/-- The index grows with the radius: `r(x) ≥ (5/2) S_J` forces `j(x) > J`. -/
theorem bandIndex_gt (x : X) {J : ℕ} (hx : 5 / 2 * A.S J ≤ A.r x) : J < A.bandIndex x := by
  by_contra h
  push Not at h
  have h1 := A.lt_bandIndex x
  have hmono : A.S (A.bandIndex x) ≤ A.S J := by
    unfold S
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) A.S₀_pos.le
  linarith

/-- **The glued chart** `y(x) = y_{j(x)}(x)` on `{r ≥ (5/4) S₀}`. -/
noncomputable def glued (x : X) : EuclideanSpace ℝ (Fin 3) := A.bandFormula (A.bandIndex x) x

/-- **`|y| / r → 1` (Section 9.2).** For every `η > 0` there is a radius beyond which
`|‖y(x)‖ - r(x)| ≤ η r(x)`. -/
theorem glued_norm_ratio {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ x, R ≤ A.r x → |‖A.glued x‖ - A.r x| ≤ η * A.r x := by
  have hlim : Tendsto (fun j => A.ε j + A.δ j) atTop (𝓝 0) := by
    simpa using A.ε_tendsto.add A.δ_tendsto
  have hev : ∀ᶠ j in atTop, A.ε j + A.δ j ≤ min (1 / 8) η := by
    have hpos : (0 : ℝ) < min (1 / 8) η := lt_min (by norm_num) hη
    exact (hlim.eventually (gt_mem_nhds hpos)).mono fun j hj => hj.le
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  refine ⟨5 / 2 * A.S J + 5 / 4 * A.S₀, fun x hx => ?_⟩
  have hS₀ := A.S₀_pos
  have hSJ := A.S_pos J
  have hx1 : 5 / 4 * A.S₀ ≤ A.r x := by linarith
  have hx2 : 5 / 2 * A.S J ≤ A.r x := by linarith
  set j := A.bandIndex x with hjdef
  have hjJ : J ≤ j := (A.bandIndex_gt x hx2).le
  have hsmall := hJ j hjJ
  have hε : A.ε j ≤ 1 / 8 := by
    have := A.δ_nonneg j; have := min_le_left (1 / 8 : ℝ) η; linarith
  have hS := A.S_pos j
  have hlo := A.le_of_bandIndex x hx1
  have hhi := A.lt_bandIndex x
  have h1 : 5 / 4 ≤ A.r x / A.S j := by rw [le_div_iff₀ hS]; linarith
  have h2 : A.r x / A.S j ≤ 5 / 2 := by rw [div_le_iff₀ hS]; linarith
  have hb := A.bandFormula_norm_sub_le hε h1 h2
  have hr0 : 0 < A.r x := by linarith
  calc |‖A.glued x‖ - A.r x| ≤ (A.ε j + A.δ j) * A.S j := hb
    _ ≤ η * A.S j := mul_le_mul_of_nonneg_right (hsmall.trans (min_le_right _ _)) hS.le
    _ ≤ η * A.r x := by
        apply mul_le_mul_of_nonneg_left _ hη.le
        linarith

end DyadicAnnularAtlas

/-- **Smoothness of the band formulas.** Where the two charts are `Cⁿ` and `z_j ≠ 0`, the band
formula is `Cⁿ`: the cutoff is applied to `|z_j|`, never to `r`. -/
theorem contDiffOn_bandFormula {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ∞} {U : Set Y} {z₁ z₂ : Y → EuclideanSpace ℝ (Fin 3)} {S₁ S₂ : ℝ}
    (h₁ : ContDiffOn ℝ n z₁ U) (h₂ : ContDiffOn ℝ n z₂ U) (hne : ∀ x ∈ U, z₁ x ≠ 0) :
    ContDiffOn ℝ n (fun x => (1 - gluingCutoff ‖z₁ x‖) • (S₁ • z₁ x) +
      gluingCutoff ‖z₁ x‖ • (S₂ • z₂ x)) U := by
  have hn : ContDiffOn ℝ n (fun x => ‖z₁ x‖) U := h₁.norm ℝ hne
  have hη : ContDiffOn ℝ n (fun x => gluingCutoff ‖z₁ x‖) U :=
    (contDiff_gluingCutoff (n := n)).comp_contDiffOn hn
  have hA : ContDiffOn ℝ n (fun x => (1 - gluingCutoff ‖z₁ x‖) • (S₁ • z₁ x)) U :=
    (contDiffOn_const.sub hη).smul (h₁.const_smul S₁)
  have hB : ContDiffOn ℝ n (fun x => gluingCutoff ‖z₁ x‖ • (S₂ • z₂ x)) U :=
    hη.smul (h₂.const_smul S₂)
  exact hA.add hB

/-! #### Witnesses: the Euclidean and Schwarzschild exteriors -/

theorem pow_smul_inv_smul (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (2 ^ j * 1 : ℝ) • ((2 ^ j * 1 : ℝ)⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (by positivity : (2 ^ j * 1 : ℝ) ≠ 0), one_smul]

theorem norm_pow_inv_smul (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(2 ^ j * 1 : ℝ)⁻¹ • x‖ = ‖x‖ / (2 ^ j * 1) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ j * 1 : ℝ)⁻¹),
    div_eq_inv_mul]

/-- **Witness: the Euclidean exterior.** `r = |x|`, `z_j = x / S_j`, exact radial accuracy and
exact transitions. -/
noncomputable def euclideanAtlas : DyadicAnnularAtlas (EuclideanSpace ℝ (Fin 3)) where
  r x := ‖x‖
  S₀ := 1
  z j x := (2 ^ j * 1 : ℝ)⁻¹ • x
  W _ := univ
  ε _ := 0
  δ _ := 0
  embedded j := (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3))
    (2 ^ j * 1 : ℝ)⁻¹ (by positivity)).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  open_domain _ := isOpen_univ
  continuous_r := by fun_prop
  S₀_pos := one_pos
  ε_nonneg _ := le_rfl
  δ_nonneg _ := le_rfl
  ε_tendsto := tendsto_const_nhds
  δ_tendsto := tendsto_const_nhds
  radial j x _ := by rw [norm_pow_inv_smul, sub_self, abs_zero]
  cover _ _ _ _ := mem_univ _
  overlap _ _ _ _ := mem_univ _
  transition j x _ _ := by rw [pow_smul_inv_smul, pow_smul_inv_smul, sub_self, norm_zero, zero_mul]

/-- **Witness: the Schwarzschild exterior.** In areal coordinates `x` (`|x| = R`) of the
Schwarzschild orbit metric `dR² + (R² - m²) dn²`, the radial `γ`-distance from `{R = |m|}` is
`r = R - |m|`. The charts `z_j = x / S_j` (`S₀ = 1`) have radial accuracy `ε_j = |m| / S_j → 0`
and exact transitions. -/
noncomputable def schwarzschildAtlas (m : ℝ) : DyadicAnnularAtlas (EuclideanSpace ℝ (Fin 3)) where
  r x := ‖x‖ - |m|
  S₀ := 1
  z j x := (2 ^ j * 1 : ℝ)⁻¹ • x
  W _ := univ
  ε j := |m| / (2 ^ j * 1)
  δ _ := 0
  embedded j := (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin 3))
    (2 ^ j * 1 : ℝ)⁻¹ (by positivity)).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  open_domain _ := isOpen_univ
  continuous_r := by fun_prop
  S₀_pos := one_pos
  ε_nonneg _ := by positivity
  δ_nonneg _ := le_rfl
  ε_tendsto := by
    simp only [mul_one]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  δ_tendsto := tendsto_const_nhds
  radial j x _ := by
    rw [norm_pow_inv_smul]
    have h : ‖x‖ / (2 ^ j * 1) - (‖x‖ - |m|) / (2 ^ j * 1) = |m| / (2 ^ j * 1) := by ring
    rw [h, abs_of_nonneg (by positivity)]
  cover _ _ _ _ := mem_univ _
  overlap _ _ _ _ := mem_univ _
  transition j x _ _ := by rw [pow_smul_inv_smul, pow_smul_inv_smul, sub_self, norm_zero, zero_mul]

/-- The Euclidean witness glues to the identity chart, with `|y| = r` exactly. -/
theorem euclideanAtlas_glued (x : EuclideanSpace ℝ (Fin 3)) : euclideanAtlas.glued x = x := by
  have hz : ∀ j, euclideanAtlas.S j • euclideanAtlas.z j x = x := fun j => pow_smul_inv_smul j x
  simp only [DyadicAnnularAtlas.glued, DyadicAnnularAtlas.bandFormula, hz]
  rw [← add_smul, sub_add_cancel, one_smul]

/-- The Schwarzschild witness satisfies the conclusion of the gluing step. -/
theorem schwarzschildAtlas_glued_norm_ratio (m : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ x, R ≤ (schwarzschildAtlas m).r x →
      |‖(schwarzschildAtlas m).glued x‖ - (schwarzschildAtlas m).r x| ≤
        η * (schwarzschildAtlas m).r x :=
  (schwarzschildAtlas m).glued_norm_ratio hη

/-- **The glued chart is single-sheeted.** A covering map from a path-connected space onto a
simply connected space is injective: lifting a loop `p ∘ Γ` (with `Γ` a path between two points
of a fibre) and the constant loop, which are homotopic rel endpoints, gives lifts with the same
endpoint. Applied to the restriction of the proper local diffeomorphism `y` to a connected
component of the preimage of the simply connected exterior `{|y| ≥ D_*}`. -/
theorem injective_of_isCoveringMap_simplyConnected {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] {p : E → Y} (cov : IsCoveringMap p) [PathConnectedSpace E]
    [SimplyConnectedSpace Y] : Function.Injective p := by
  intro e e' hee'
  let Γ : Path e e' := PathConnectedSpace.somePath e e'
  let γ : Path (p e) (p e) :=
    { toFun := fun t => p (Γ t)
      continuous_toFun := cov.continuous.comp Γ.continuous
      source' := by simp
      target' := by simp [hee'] }
  have hγ0 : γ.toContinuousMap 0 = p e := γ.source
  have hlift : cov.liftPath γ.toContinuousMap e hγ0 = Γ.toContinuousMap :=
    ((cov.eq_liftPath_iff' hγ0).mpr ⟨rfl, Γ.source⟩).symm
  have hhom : γ.toContinuousMap.HomotopicRel (Path.refl (p e)).toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic γ (Path.refl (p e))
  have h := cov.liftPath_apply_one_eq_of_homotopicRel hhom e hγ0 rfl
  have hconst : cov.liftPath (Path.refl (p e)).toContinuousMap e rfl = .const _ e :=
    cov.liftPath_const rfl
  rw [hlift, hconst] at h
  simpa using h.symm

end Gluing

/-! ### Lapse normalization and coframe straightening (Section 9.2) -/

section Straightening

/-- The Laplacian `f'' + (2 / r) f'` of a radial profile `f(r)` on `ℝ³`. -/
noncomputable def radialLap (f : ℝ → ℝ) (r : ℝ) : ℝ := deriv (deriv f) r + 2 / r * deriv f r

/-- `Δ r^p = p (p + 1) r^{p-2}` for `r > 0`. -/
theorem radialLap_rpow (p : ℝ) {r : ℝ} (hr : 0 < r) :
    radialLap (fun r => r ^ p) r = p * (p + 1) * r ^ (p - 2) := by
  have h1 : deriv (fun r : ℝ => r ^ p) = fun r => p * r ^ (p - 1) :=
    funext fun x => Real.deriv_rpow_const x p
  have h2 : deriv (fun r : ℝ => p * r ^ (p - 1)) r = p * ((p - 1) * r ^ (p - 1 - 1)) := by
    rw [deriv_const_mul _ (Real.differentiableAt_rpow_const_of_ne _ hr.ne'),
      Real.deriv_rpow_const]
  rw [radialLap, h1, h2]
  beta_reduce
  have e1 : p - 1 - 1 = p - 2 := by ring
  have e2 : r ^ (p - 1) = r ^ (p - 2) * r := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hr.ne']
  rw [e1, e2]
  field_simp
  ring

/-- **Superharmonic barrier.** For `β ∈ (0, 1)`, `Δ D^{-β} = β (β - 1) D^{-β-2} < 0`. -/
theorem radialLap_rpow_neg_lt_zero {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < r) :
    radialLap (fun r => r ^ (-β)) r < 0 := by
  rw [radialLap_rpow _ hr]
  have hp : 0 < r ^ (-β - 2) := Real.rpow_pos_of_pos hr _
  have : -β * (-β + 1) < 0 := by nlinarith
  nlinarith

/-- **The barrier `D⁻¹ - D⁻²`.** `Δ D⁻¹ = 0` and `Δ D⁻² = 2 D⁻⁴`, so
`Δ (D⁻¹ - D⁻²) = -2 D⁻⁴ < 0`. -/
theorem radialLap_barrier {r : ℝ} (hr : 0 < r) :
    radialLap (fun r => r ^ (-1 : ℝ)) r = 0 ∧ radialLap (fun r => r ^ (-2 : ℝ)) r = 2 * r ^ (-4 : ℝ) ∧
      radialLap (fun r => r ^ (-1 : ℝ)) r - radialLap (fun r => r ^ (-2 : ℝ)) r < 0 := by
  have h1 : radialLap (fun r => r ^ (-1 : ℝ)) r = 0 := by
    rw [radialLap_rpow _ hr]; ring
  have h2 : radialLap (fun r => r ^ (-2 : ℝ)) r = 2 * r ^ (-4 : ℝ) := by
    rw [radialLap_rpow _ hr, show (-2 : ℝ) - 2 = -4 by norm_num]; ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have : 0 < r ^ (-4 : ℝ) := Real.rpow_pos_of_pos hr _
  linarith

/-- **Confinement of the asymptotic lapse.** Evaluating the maximum-principle comparison
`d_H(Φ(y), p_T) ≤ o_T + (C + d_H(Φ(y_*), p_T)) (D₀ / D)^β` at `y = y_*`, where
`(D₀ / D(y_*))^β = q = 2^{-β} < 1`, confines `p_T` to a fixed ball:
`d_H(Φ(y_*), p_T) ≤ (o_T + C q) / (1 - q)`. -/
theorem lapse_confinement {d o C q : ℝ} (hq1 : q < 1) (h : d ≤ o + (C + d) * q) :
    d ≤ (o + C * q) / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Coframe tail integral.** If `|f(u)| ≤ C u^{-5/2}` on `(D, ∞)` then
`|∫_D^∞ f| ≤ (2/3) C D^{-3/2}` (used for `η_A = -∫_D^∞ (dϑ)_{uA} du = O(D^{-3/2})` and for the
convergence of the transported frame, `∂_D B = O(D^{-5/2})`). -/
theorem tail_integral_le {f : ℝ → ℝ} {C D : ℝ} (hD : 0 < D)
    (hf : ∀ u ∈ Ioi D, |f u| ≤ C * u ^ (-(5 / 2 : ℝ))) :
    |∫ u in Ioi D, f u| ≤ 2 / 3 * C * D ^ (-(3 / 2 : ℝ)) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (-(5 / 2 : ℝ))) (Ioi D) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hD
  have h := norm_integral_le_of_norm_le (hint.const_mul C)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => by
      rw [Real.norm_eq_abs]; exact hf u hu))
  rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hD] at h
  calc |∫ u in Ioi D, f u| ≤ C * (-D ^ (-(5 / 2 : ℝ) + 1) / (-(5 / 2 : ℝ) + 1)) := h
    _ = 2 / 3 * C * D ^ (-(3 / 2 : ℝ)) := by norm_num; ring

end Straightening

/-! ### Link to the chart-uniqueness theorem of `AsymptoticChart` -/

section ChartLink

/-- **An exterior chart with `γ = I + O(R⁻²)`**, the decay hypothesis of `chart_step_one`. -/
structure ExteriorChartDecay where
  /-- the metric coefficients in the chart -/
  γ : E3 → (E3 →L[ℝ] E3)
  /-- the inner radius -/
  R₀ : ℝ
  /-- the decay constant -/
  C : ℝ
  R₀_pos : 0 < R₀
  C_nonneg : 0 ≤ C
  decay : ∀ y, R₀ ≤ ‖y‖ → ‖γ y - 1‖ ≤ C / ‖y‖ ^ 2

/-- **Two asymptotic charts differ by a Euclidean motion.** If the transition `F` between
exterior charts `A` (source) and `B` (target) with `γ = I + O(R⁻²)` is `C²`, pulls back `γ_B`
to `γ_A`, grows linearly and has `‖D²F‖ ≤ C₂ ‖y‖⁻³` (the transformation law of the
Christoffel symbols), then `F = O y + c + O(‖y‖⁻¹)` with `O ∈ O(3)` (`chart_step_one`). -/
theorem ExteriorChartDecay.transition_rigid (A B : ExteriorChartDecay) {F : E3 → E3}
    {c₀ C₂ : ℝ} (hc₀ : 0 < c₀)
    (hF : ∀ y, max A.R₀ B.R₀ ≤ ‖y‖ → DifferentiableAt ℝ F y)
    (hDF : ∀ y, max A.R₀ B.R₀ ≤ ‖y‖ → DifferentiableAt ℝ (fderiv ℝ F) y)
    (hD2 : ∀ y, max A.R₀ B.R₀ ≤ ‖y‖ → ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ C₂ / ‖y‖ ^ 3)
    (hgrow : ∀ y, max A.R₀ B.R₀ ≤ ‖y‖ → c₀ * ‖y‖ ≤ ‖F y‖)
    (hpull : ∀ y, max A.R₀ B.R₀ ≤ ‖y‖ →
      (fderiv ℝ F y).adjoint ∘L (B.γ (F y) ∘L fderiv ℝ F y) = A.γ y) :
    ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ ∃ c : E3, ∃ K : ℝ,
      ∀ y, 4 * max A.R₀ B.R₀ ≤ ‖y‖ →
        ‖fderiv ℝ F y - O‖ ≤ K / ‖y‖ ^ 2 ∧ ‖F y - (O y + c)‖ ≤ K / ‖y‖ := by
  set R₀ := max A.R₀ B.R₀
  set C := max (max A.C B.C) C₂
  have hR₀ : 0 < R₀ := lt_of_lt_of_le A.R₀_pos (le_max_left _ _)
  have hmono : ∀ {a b : ℝ} (n : ℕ) (y : E3), 0 < ‖y‖ → a ≤ b → a / ‖y‖ ^ n ≤ b / ‖y‖ ^ n :=
    fun n y hy hab => div_le_div_of_nonneg_right hab (pow_pos hy n).le
  refine chart_step_one (C := C) hR₀ hc₀ hF hDF (fun y hy => ?_) (fun y hy => ?_)
    (fun z hz => ?_) hgrow hpull
  · have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hR₀ hy
    exact (hD2 y hy).trans (hmono 3 y hy0 (le_max_right _ _))
  · have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hR₀ hy
    exact (A.decay y ((le_max_left _ _).trans hy)).trans
      (hmono 2 y hy0 ((le_max_left _ _).trans (le_max_left _ _)))
  · have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hR₀ hz
    exact (B.decay z ((le_max_right _ _).trans hz)).trans
      (hmono 2 z hz0 ((le_max_right _ _).trans (le_max_left _ _)))

/-- **Witness: the Euclidean exterior chart** `γ = I` on `{|y| ≥ 1}`. -/
noncomputable def euclideanChartDecay : ExteriorChartDecay where
  γ _ := 1
  R₀ := 1
  C := 0
  R₀_pos := one_pos
  C_nonneg := le_rfl
  decay _ _ := by
    rw [sub_self, zero_div]
    exact (ContinuousLinearMap.opNorm_zero (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E3) (F := E3)).le

/-- **Non-vacuity of `transition_rigid` with a non-identity rotation.** The quarter turn is a
transition of the Euclidean exterior chart to itself satisfying every hypothesis. -/
theorem euclidean_rotation_transition_rigid :
    ∃ O : E3 →L[ℝ] E3, O ≠ 1 ∧ O.adjoint ∘L O = 1 ∧ ∃ O' : E3 →L[ℝ] E3, O'.adjoint ∘L O' = 1 ∧
      ∃ c : E3, ∃ K : ℝ, ∀ y, 4 * max euclideanChartDecay.R₀ euclideanChartDecay.R₀ ≤ ‖y‖ →
        ‖fderiv ℝ O y - O'‖ ≤ K / ‖y‖ ^ 2 ∧ ‖O y - (O' y + c)‖ ≤ K / ‖y‖ := by
  obtain ⟨O, -, hne, hO, hF, hDF, hD2, -, hgrow, hpull, -⟩ := chart_step_one_rotation_witness
  have hmax : max euclideanChartDecay.R₀ euclideanChartDecay.R₀ = 1 := max_self _
  refine ⟨O, hne, hO, ?_⟩
  exact euclideanChartDecay.transition_rigid euclideanChartDecay (F := O) one_pos
    (fun y hy => hF y (by rwa [hmax] at hy)) (fun y hy => hDF y (by rwa [hmax] at hy))
    (fun y hy => hD2 y (by rwa [hmax] at hy)) (fun y hy => hgrow y (by rwa [hmax] at hy))
    (fun y hy => hpull y (by rwa [hmax] at hy))

end ChartLink

end StationaryEnds.RiemannianAppendix
