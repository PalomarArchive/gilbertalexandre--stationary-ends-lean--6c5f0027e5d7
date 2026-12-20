module

public import Mathlib

/-!
# Riemannian comparison calculus for Section 9.2 and Appendix A

This file formalizes the comparison geometry used in Step 1 of Theorem A.1 (cubic volume growth)
and in Proposition A.2 of `Stationary-Ends.tex`, reduced to the one-dimensional calculus along
radial geodesics plus the polar-coordinate description of volume.

* **Traced Riccati inequality** (`trace_sq_le_two_trace_sq`, `mean_curvature_riccati`): the
  diagonal entries of the matrix Riccati equation `S' + S² + 𝓡 = 0` for the `2 × 2` shape
  operator of distance spheres, together with `tr 𝓡 = Ric(∂ₜ, ∂ₜ) ≥ 0`, give
  `H' ≤ -H² / 2` for the mean curvature `H = tr S`.
* **Concavity of the square-root area density** (`concaveOn_sqrt_density`): if `J' = H J` and
  `H' + H² / 2 ≤ 0`, then `u = √J` is concave, because `u'' = u (H' + H² / 2) / 2`.
* **Ratio monotonicity** (`antitoneOn_div_sub_of_concaveOn`, `antitoneOn_indicator_div_sub`):
  a nonnegative concave `u` on a downward-closed interval `(r₀, T)` has `u(t) / (t - r₀)`
  nonincreasing, and this survives truncation by `0` past the cut time.
* **Laplacian comparison** (`laplacian_comparison`): `H(t) ≤ 2 / (t - r₀)`, the inequality
  `Δ s ≤ 2 / (s - ε)` of Proposition A.2.
* **Bishop–Gromov** (`volume_ratio_antitone`): if `A(t) / (t - r₀)²` is nonincreasing then so is
  `(∫_{r₀}^R A) / (R - r₀)³`; `doubling_le_eight` is the local doubling `Vol B(x, 2ρ) ≤
  8 Vol B(x, ρ)`.
* **Polar comparison data** (`PolarComparisonData`): an interface recording the polar
  description of `Vol B(o, R)` outside `r₀`, the minimizing domain of each radial geodesic, and
  the matrix Riccati equation with `Ric ≥ 0`. From it we prove monotonicity of the volume ratio,
  existence of `v_∞ = lim R⁻³ Vol B(o, R)` (`PolarComparisonData.tendsto_volume_ratio`), and the
  cubic upper bound. Witnesses: the Euclidean space (`euclideanPolar`) and the curved
  Schwarzschild orbit metric `dR² + (R² - m²) dn²` on `R > |m|` (`schwarzschildPolar`), both with
  `v_∞ = 4π / 3`.
* **Packing** (`card_mul_le_measure`, `covering_count_le`): the disjoint-ball count bound
  `8 N_p / λ³` of Step 1.
* **Hopf–Rinow consequences** in proper metric spaces (`isCompact_closedAnnulus`,
  `isCompact_distSphere`, `tendsto_dist_of_tendsto_cocompact`). For a Riemannian manifold,
  properness of the distance is the conclusion of the Hopf–Rinow theorem, which Mathlib does not
  yet contain; it is used here as the standing hypothesis `ProperSpace`.
* **Jacobi fields** (`jacobi_energy_le`): along `t ∈ [0, T]`, `J'' = -𝓡(t) J` with `‖𝓡‖ ≤ K`
  gives `‖J‖² + ‖J'‖² ≤ (‖J(0)‖² + ‖J'(0)‖²) e^{(1+K)t}` without any conjugate-point restriction.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix

open Filter Topology Set MeasureTheory

/-! ### The traced Riccati inequality -/

section Riccati

/-- Trace inequality for a symmetric `2 × 2` shape operator `S = [[a, b], [b, c]]`:
`(tr S)² ≤ 2 tr(S²)`. -/
theorem trace_sq_le_two_trace_sq (a b c : ℝ) :
    (a + c) ^ 2 ≤ 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - c), sq_nonneg b]

/-- **Traced Riccati inequality.** The diagonal entries `a, c` of the shape operator
`S = [[a, b], [b, c]]` of the distance spheres along a radial geodesic obey the matrix Riccati
equation `S' + S² + 𝓡 = 0`, `𝓡 = R(·, ∂ₜ)∂ₜ`. If `tr 𝓡 = Ric(∂ₜ, ∂ₜ) ≥ 0`, the mean curvature
`H = a + c` satisfies `H' = -tr S² - Ric ≤ -H² / 2`. -/
theorem mean_curvature_riccati {a b c ρ₁₁ ρ₂₂ : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (-(a t ^ 2 + b t ^ 2) - ρ₁₁ t) t)
    (hc : HasDerivAt c (-(b t ^ 2 + c t ^ 2) - ρ₂₂ t) t) (hRic : 0 ≤ ρ₁₁ t + ρ₂₂ t) :
    HasDerivAt (fun s => a s + c s) (-(a t ^ 2 + 2 * b t ^ 2 + c t ^ 2) - (ρ₁₁ t + ρ₂₂ t)) t ∧
      -(a t ^ 2 + 2 * b t ^ 2 + c t ^ 2) - (ρ₁₁ t + ρ₂₂ t) + (a t + c t) ^ 2 / 2 ≤ 0 := by
  refine ⟨?_, ?_⟩
  · convert ha.add hc using 1
    ring
  · nlinarith [trace_sq_le_two_trace_sq (a t) (b t) (c t)]

/-- The derivative of the square-root density `u = √J` when `J' = H J`: `u' = H u / 2`. -/
theorem hasDerivAt_sqrt_density {J H : ℝ → ℝ} {t : ℝ} (hJ : 0 < J t)
    (hJ' : HasDerivAt J (H t * J t) t) :
    HasDerivAt (fun s => √(J s)) (H t * √(J t) / 2) t := by
  have h := hJ'.sqrt hJ.ne'
  convert h using 1
  have hs : 0 < √(J t) := Real.sqrt_pos.mpr hJ
  field_simp
  rw [Real.sq_sqrt hJ.le]

/-- The second derivative of `u = √J`: `(H u / 2)' = u (H' + H² / 2) / 2`. -/
theorem hasDerivAt_sqrt_density_deriv {J H H' : ℝ → ℝ} {t : ℝ} (hJ : 0 < J t)
    (hJ' : HasDerivAt J (H t * J t) t) (hH : HasDerivAt H (H' t) t) :
    HasDerivAt (fun s => H s * √(J s) / 2) (√(J t) * (H' t + H t ^ 2 / 2) / 2) t := by
  have h := (hH.mul (hasDerivAt_sqrt_density hJ hJ')).div_const 2
  convert h using 1
  ring

/-- **Concavity of the square-root area density.** On an open interval where `J > 0`,
`J' = H J` and `H' + H² / 2 ≤ 0`, the function `√J` is concave. -/
theorem concaveOn_sqrt_density {D : Set ℝ} (hD : Convex ℝ D) (hDo : IsOpen D)
    {J H H' : ℝ → ℝ} (hJ : ∀ t ∈ D, 0 < J t) (hJ' : ∀ t ∈ D, HasDerivAt J (H t * J t) t)
    (hH : ∀ t ∈ D, HasDerivAt H (H' t) t) (hRic : ∀ t ∈ D, H' t + H t ^ 2 / 2 ≤ 0) :
    ConcaveOn ℝ D (fun s => √(J s)) := by
  have hu : ∀ t ∈ D, HasDerivAt (fun s => √(J s)) (H t * √(J t) / 2) t := fun t ht =>
    hasDerivAt_sqrt_density (hJ t ht) (hJ' t ht)
  have hu' : ∀ t ∈ D, HasDerivAt (fun s => H s * √(J s) / 2)
      (√(J t) * (H' t + H t ^ 2 / 2) / 2) t := fun t ht =>
    hasDerivAt_sqrt_density_deriv (hJ t ht) (hJ' t ht) (hH t ht)
  have hint : interior D = D := hDo.interior_eq
  have hanti : AntitoneOn (fun s => H s * √(J s) / 2) D := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos hD
      (f' := fun t => √(J t) * (H' t + H t ^ 2 / 2) / 2)
      (fun t ht => (hu' t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [hint]
      exact fun t ht => (hu' t ht).hasDerivWithinAt
    · rw [hint]
      intro t ht
      have h1 := hRic t ht
      have h2 := Real.sqrt_nonneg (J t)
      have h3 : √(J t) * (H' t + H t ^ 2 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2 h1
      linarith
  refine AntitoneOn.concaveOn_of_deriv hD
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [hint]
    exact fun t ht => (hu t ht).differentiableAt.differentiableWithinAt
  · rw [hint]
    intro x hx y hy hxy
    rw [(hu x hx).deriv, (hu y hy).deriv]
    exact hanti hx hy hxy

end Riccati

/-! ### Ratio monotonicity and Laplacian comparison -/

section RatioMonotonicity

/-- An affine function of `x` that is nonnegative on `(a, b)` is nonnegative at `a`. -/
theorem nonneg_of_affine_nonneg_Ioo {a b p q : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, 0 ≤ p + q * (x - a)) : 0 ≤ p := by
  have hc : Continuous fun x : ℝ => p + q * (x - a) := by fun_prop
  have ht : Tendsto (fun x : ℝ => p + q * (x - a)) (𝓝[>] a) (𝓝 (p + q * (a - a))) :=
    (hc.tendsto a).mono_left nhdsWithin_le_nhds
  rw [sub_self, mul_zero, add_zero] at ht
  exact ge_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) fun x hx => h x hx)

/-- A downward-closed subset of `(r₀, ∞)` is order-connected, hence convex. -/
theorem convex_of_down {D : Set ℝ} {r₀ : ℝ} (hD : D ⊆ Ioi r₀)
    (hdown : ∀ t ∈ D, ∀ s, r₀ < s → s ≤ t → s ∈ D) : Convex ℝ D := by
  refine convex_iff_ordConnected.mpr ⟨fun x hx y hy z hz => ?_⟩
  exact hdown y hy z (lt_of_lt_of_le (hD hx) hz.1) hz.2

/-- **Ratio monotonicity.** A nonnegative function, concave on a downward-closed subset `D` of
`(r₀, ∞)`, has `u(t) / (t - r₀)` nonincreasing on `D`. (For `s < t` and every `x ∈ (r₀, s)`
concavity gives `u(s)(t - x) ≥ (s - x) u(t)`; let `x ↓ r₀`.) -/
theorem antitoneOn_div_sub_of_concaveOn {u : ℝ → ℝ} {D : Set ℝ} {r₀ : ℝ} (hD : D ⊆ Ioi r₀)
    (hdown : ∀ t ∈ D, ∀ s, r₀ < s → s ≤ t → s ∈ D) (hconc : ConcaveOn ℝ D u)
    (hnn : ∀ t ∈ D, 0 ≤ u t) : AntitoneOn (fun t => u t / (t - r₀)) D := by
  intro s hs t ht hst
  have hs0 : r₀ < s := hD hs
  have ht0 : r₀ < t := hD ht
  rcases eq_or_lt_of_le hst with rfl | hst'
  · exact le_rfl
  have key : ∀ x ∈ Ioo r₀ s, 0 ≤ (u s * (t - r₀) - (s - r₀) * u t) + (u t - u s) * (x - r₀) := by
    intro x hx
    have hxD : x ∈ D := hdown s hs x hx.1 hx.2.le
    have hxt : 0 < t - x := by linarith [hx.2]
    have hw₁ : (0 : ℝ) ≤ (t - s) / (t - x) := div_nonneg (by linarith) hxt.le
    have hw₂ : (0 : ℝ) ≤ (s - x) / (t - x) := div_nonneg (by linarith [hx.2]) hxt.le
    have hw : (t - s) / (t - x) + (s - x) / (t - x) = 1 := by field_simp; ring
    have h1 := hconc.2 hxD ht hw₁ hw₂ hw
    have hpt : (t - s) / (t - x) * x + (s - x) / (t - x) * t = s := by
      field_simp
      ring
    simp only [smul_eq_mul] at h1
    rw [hpt] at h1
    have hux := hnn x hxD
    have h2 : (t - s) / (t - x) * u x * (t - x) + (s - x) / (t - x) * u t * (t - x) ≤
        u s * (t - x) := by
      have := mul_le_mul_of_nonneg_right h1 hxt.le
      linarith
    have h3 : (t - s) / (t - x) * u x * (t - x) = (t - s) * u x := by field_simp
    have h4 : (s - x) / (t - x) * u t * (t - x) = (s - x) * u t := by field_simp
    rw [h3, h4] at h2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - s) hux]
  have hp := nonneg_of_affine_nonneg_Ioo hs0 key
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- **Truncation past the cut time.** A nonnegative function that is nonincreasing on a
downward-closed `D ⊆ (r₀, ∞)` stays nonincreasing on all of `(r₀, ∞)` after extension by `0`
outside `D`. (Applied to `u(t) / (t - r₀)` and `J(t) / (t - r₀)²` past the cut time.) -/
theorem antitoneOn_indicator {g : ℝ → ℝ} {D : Set ℝ} {r₀ : ℝ}
    (hdown : ∀ t ∈ D, ∀ s, r₀ < s → s ≤ t → s ∈ D) (hg : AntitoneOn g D)
    (hnn : ∀ t ∈ D, 0 ≤ g t) : AntitoneOn (D.indicator g) (Ioi r₀) := by
  intro s hs t ht hst
  by_cases htD : t ∈ D
  · have hsD : s ∈ D := hdown t htD s hs hst
    simp only [indicator_of_mem htD, indicator_of_mem hsD]
    exact hg hsD htD hst
  · rw [indicator_of_notMem htD]
    by_cases hsD : s ∈ D
    · rw [indicator_of_mem hsD]
      exact hnn s hsD
    · rw [indicator_of_notMem hsD]

/-- **Derivative–slope comparison.** A nonnegative concave `u` on a downward-closed
`D ⊆ (r₀, ∞)` satisfies `u'(t) (t - r₀) ≤ u(t)`. -/
theorem deriv_mul_le_of_concaveOn {u : ℝ → ℝ} {D : Set ℝ} {r₀ t u' : ℝ} (hD : D ⊆ Ioi r₀)
    (hdown : ∀ t ∈ D, ∀ s, r₀ < s → s ≤ t → s ∈ D) (hconc : ConcaveOn ℝ D u)
    (hnn : ∀ s ∈ D, 0 ≤ u s) (ht : t ∈ D) (hu' : HasDerivAt u u' t) :
    u' * (t - r₀) ≤ u t := by
  have ht0 : r₀ < t := hD ht
  have key : ∀ x ∈ Ioo r₀ t, 0 ≤ (u t - u' * (t - r₀)) + u' * (x - r₀) := by
    intro x hx
    have hxD : x ∈ D := hdown t ht x hx.1 hx.2.le
    have hsl := hconc.le_slope_of_hasDerivAt hxD ht hx.2 hu'
    rw [slope_def_field] at hsl
    have hxt : 0 < t - x := by linarith [hx.2]
    rw [le_div_iff₀ hxt] at hsl
    have := hnn x hxD
    nlinarith
  have := nonneg_of_affine_nonneg_Ioo ht0 key
  linarith

/-- **Laplacian comparison** `Δ s ≤ 2 / (s - r₀)`. Under the hypotheses of
`concaveOn_sqrt_density` on a downward-closed open `D ⊆ (r₀, ∞)`, the mean curvature of the
distance spheres satisfies `H(t) ≤ 2 / (t - r₀)`. -/
theorem laplacian_comparison {D : Set ℝ} {r₀ : ℝ} (hD : D ⊆ Ioi r₀) (hDo : IsOpen D)
    (hdown : ∀ t ∈ D, ∀ s, r₀ < s → s ≤ t → s ∈ D) {J H H' : ℝ → ℝ}
    (hJ : ∀ t ∈ D, 0 < J t) (hJ' : ∀ t ∈ D, HasDerivAt J (H t * J t) t)
    (hH : ∀ t ∈ D, HasDerivAt H (H' t) t) (hRic : ∀ t ∈ D, H' t + H t ^ 2 / 2 ≤ 0) {t : ℝ}
    (ht : t ∈ D) : H t ≤ 2 / (t - r₀) := by
  have hconc := concaveOn_sqrt_density (convex_of_down hD hdown) hDo hJ hJ' hH hRic
  have h := deriv_mul_le_of_concaveOn hD hdown hconc (fun s _ => Real.sqrt_nonneg _) ht
    (hasDerivAt_sqrt_density (hJ t ht) (hJ' t ht))
  have hs : 0 < √(J t) := Real.sqrt_pos.mpr (hJ t ht)
  have ht0 : 0 < t - r₀ := sub_pos.mpr (hD ht)
  rw [le_div_iff₀ ht0]
  have h2 : √(J t) * (H t * (t - r₀)) ≤ √(J t) * 2 := by nlinarith
  exact le_of_mul_le_mul_left h2 hs

end RatioMonotonicity

/-! ### Bishop–Gromov relative volume monotonicity -/

section BishopGromov

/-- The rescaling identity `(∫_{r₀}^R A) / (R - r₀)³ = ∫₀¹ A(r₀ + (R - r₀) s) / (R - r₀)² ds`. -/
theorem volume_ratio_eq_integral (A : ℝ → ℝ) {r₀ R : ℝ} (hR : r₀ < R) :
    (∫ t in r₀..R, A t) / (R - r₀) ^ 3 =
      ∫ s in (0 : ℝ)..1, A (r₀ + (R - r₀) * s) / (R - r₀) ^ 2 := by
  have hc : R - r₀ ≠ 0 := (sub_pos.mpr hR).ne'
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_add_mul _ hc]
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul]
  field_simp

/-- Interval integrability of the rescaled density `s ↦ A(r₀ + c s)` on `[0, 1]`. -/
theorem intervalIntegrable_rescaled {A : ℝ → ℝ} {r₀ R : ℝ} (hR : r₀ < R)
    (hA : IntervalIntegrable A volume r₀ R) :
    IntervalIntegrable (fun s => A (r₀ + (R - r₀) * s)) volume 0 1 := by
  have hc : R - r₀ ≠ 0 := (sub_pos.mpr hR).ne'
  have h1 := hA.comp_add_left r₀
  have h2 := h1.comp_mul_left (c := R - r₀)
  simp only [sub_self, zero_div, div_self hc] at h2
  exact h2

/-- **Bishop–Gromov relative volume monotonicity.** If the area function `A(t) ≥ 0` of the
distance spheres has `A(t) / (t - r₀)²` nonincreasing on `(r₀, ∞)`, then the volume ratio
`(∫_{r₀}^R A) / (R - r₀)³` is nonincreasing on `(r₀, ∞)`. -/
theorem volume_ratio_antitone {A : ℝ → ℝ} {r₀ : ℝ}
    (hanti : AntitoneOn (fun t => A t / (t - r₀) ^ 2) (Ioi r₀))
    (hint : ∀ R, r₀ < R → IntervalIntegrable A volume r₀ R) :
    AntitoneOn (fun R => (∫ t in r₀..R, A t) / (R - r₀) ^ 3) (Ioi r₀) := by
  intro R₁ hR₁ R₂ hR₂ h12
  have hR₁' : r₀ < R₁ := hR₁
  have hR₂' : r₀ < R₂ := hR₂
  simp only
  rw [volume_ratio_eq_integral A hR₁', volume_ratio_eq_integral A hR₂']
  have hc₁ : 0 < R₁ - r₀ := sub_pos.mpr hR₁'
  have hc₂ : 0 < R₂ - r₀ := sub_pos.mpr hR₂'
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ?_ ?_ ?_
  · exact (intervalIntegrable_rescaled hR₂' (hint R₂ hR₂')).div_const _
  · exact (intervalIntegrable_rescaled hR₁' (hint R₁ hR₁')).div_const _
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hp₁ : r₀ + (R₁ - r₀) * s ∈ Ioi r₀ := by
      show r₀ < r₀ + (R₁ - r₀) * s; nlinarith
    have hp₂ : r₀ + (R₂ - r₀) * s ∈ Ioi r₀ := by
      show r₀ < r₀ + (R₂ - r₀) * s; nlinarith
    have hle : r₀ + (R₁ - r₀) * s ≤ r₀ + (R₂ - r₀) * s := by nlinarith
    have h := hanti hp₁ hp₂ hle
    simp only [add_sub_cancel_left] at h
    have e₁ : A (r₀ + (R₁ - r₀) * s) / (R₁ - r₀) ^ 2 =
        s ^ 2 * (A (r₀ + (R₁ - r₀) * s) / ((R₁ - r₀) * s) ^ 2) := by
      field_simp
    have e₂ : A (r₀ + (R₂ - r₀) * s) / (R₂ - r₀) ^ 2 =
        s ^ 2 * (A (r₀ + (R₂ - r₀) * s) / ((R₂ - r₀) * s) ^ 2) := by
      field_simp
    rw [e₁, e₂]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg s)

/-- **Local doubling.** With `r₀ = 0` (balls centered at the point itself), monotonicity of the
volume ratio gives `Vol B(x, 2ρ) ≤ 8 Vol B(x, ρ)`. -/
theorem doubling_le_eight {A : ℝ → ℝ} (hanti : AntitoneOn (fun t => A t / (t - 0) ^ 2) (Ioi 0))
    (hint : ∀ R, 0 < R → IntervalIntegrable A volume 0 R) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in (0 : ℝ)..2 * ρ, A t ≤ 8 * ∫ t in (0 : ℝ)..ρ, A t := by
  have h := volume_ratio_antitone hanti hint (show ρ ∈ Ioi (0 : ℝ) from hρ)
    (show 2 * ρ ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith) (by linarith)
  simp only [sub_zero] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have e : (2 * ρ) ^ 3 = 8 * ρ ^ 3 := by ring
  rw [e] at h
  nlinarith [pow_pos hρ 3]

/-- An antitone function on `(r₀, ∞)` bounded below by `0` converges at infinity to a limit
below each of its values. -/
theorem exists_tendsto_of_antitoneOn {f : ℝ → ℝ} {r₀ : ℝ} (hf : AntitoneOn f (Ioi r₀))
    (h0 : ∀ R, r₀ < R → 0 ≤ f R) :
    ∃ v, 0 ≤ v ∧ Tendsto f atTop (𝓝 v) ∧ ∀ R, r₀ < R → v ≤ f R := by
  set g : ℝ → ℝ := fun R => f (max R (r₀ + 1))
  have hmem : ∀ R, max R (r₀ + 1) ∈ Ioi r₀ := fun R => by
    simp only [mem_Ioi]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hg : Antitone g := fun R S hRS => hf (hmem R) (hmem S) (max_le_max hRS le_rfl)
  have hbdd : BddBelow (range g) := ⟨0, by rintro _ ⟨R, rfl⟩; exact h0 _ (hmem R)⟩
  have ht := tendsto_atTop_ciInf hg hbdd
  have hfg : g =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop (r₀ + 1)] with R hR
    simp only [g, max_eq_left hR]
  refine ⟨⨅ R, g R, le_ciInf fun R => h0 _ (hmem R), ht.congr' hfg, fun R hR => ?_⟩
  by_cases hR1 : r₀ + 1 ≤ R
  · have : g R = f R := by simp only [g, max_eq_left hR1]
    rw [← this]
    exact ciInf_le hbdd R
  · calc ⨅ R, g R ≤ g (r₀ + 1) := ciInf_le hbdd _
      _ = f (r₀ + 1) := by simp only [g, max_self]
      _ ≤ f R := hf hR (show r₀ + 1 ∈ Ioi r₀ by simp) (not_le.mp hR1).le

end BishopGromov

/-! ### Polar comparison data -/

section PolarData

/-- **Polar comparison data** of a complete Riemannian three-manifold about a point `o`,
outside a radius `r₀` beyond which `Ric ≥ 0` along minimizing radial geodesics.

The fields are the local identities of polar normal coordinates: the volume of `B(o, R)` is
`Vol B(o, r₀)` plus the integral of the polar area density `J(t, θ)` over the minimizing region,
where `dom θ ⊆ (r₀, ∞)` is the (downward-closed, open) set of times before the cut time of the
radial geodesic in direction `θ` and `J = 0` past it; on `dom θ` the density is positive with
`∂ₜ J = H J`, `H = a + c` the mean curvature of the distance spheres, whose shape operator
`[[a, b], [b, c]]` satisfies the diagonal entries of the matrix Riccati equation with tidal
entries `ρ₁₁, ρ₂₂`, and `ρ₁₁ + ρ₂₂ = Ric(∂ₜ, ∂ₜ) ≥ 0`. These are strictly weaker than the
conclusions drawn from them (monotone volume ratio, existence of `v_∞`, cubic upper bound,
Laplacian comparison). -/
structure PolarComparisonData (Θ : Type*) [MeasurableSpace Θ] where
  /-- the angular measure on the unit tangent sphere at `o` -/
  ν : Measure Θ
  /-- the radius beyond which `Ric ≥ 0` -/
  r₀ : ℝ
  /-- `vol R = Vol B(o, R)` -/
  vol : ℝ → ℝ
  /-- the polar area density -/
  J : ℝ → Θ → ℝ
  /-- the minimizing time domain of each radial geodesic -/
  dom : Θ → Set ℝ
  /-- diagonal entry of the shape operator -/
  a : ℝ → Θ → ℝ
  /-- off-diagonal entry of the shape operator -/
  b : ℝ → Θ → ℝ
  /-- diagonal entry of the shape operator -/
  c : ℝ → Θ → ℝ
  /-- tidal entry `⟨R(e₁, ∂ₜ)∂ₜ, e₁⟩` -/
  ρ₁₁ : ℝ → Θ → ℝ
  /-- tidal entry `⟨R(e₂, ∂ₜ)∂ₜ, e₂⟩` -/
  ρ₂₂ : ℝ → Θ → ℝ
  dom_open : ∀ θ, IsOpen (dom θ)
  dom_sub : ∀ θ, dom θ ⊆ Ioi r₀
  dom_down : ∀ θ, ∀ t ∈ dom θ, ∀ s, r₀ < s → s ≤ t → s ∈ dom θ
  J_pos : ∀ θ, ∀ t ∈ dom θ, 0 < J t θ
  J_zero : ∀ θ t, r₀ < t → t ∉ dom θ → J t θ = 0
  hasDerivAt_J : ∀ θ, ∀ t ∈ dom θ, HasDerivAt (J · θ) ((a t θ + c t θ) * J t θ) t
  riccati_a : ∀ θ, ∀ t ∈ dom θ, HasDerivAt (a · θ) (-(a t θ ^ 2 + b t θ ^ 2) - ρ₁₁ t θ) t
  riccati_c : ∀ θ, ∀ t ∈ dom θ, HasDerivAt (c · θ) (-(b t θ ^ 2 + c t θ ^ 2) - ρ₂₂ t θ) t
  ricci_nonneg : ∀ θ, ∀ t ∈ dom θ, 0 ≤ ρ₁₁ t θ + ρ₂₂ t θ
  J_integrable : ∀ t, r₀ < t → Integrable (J t) ν
  area_intervalIntegrable : ∀ R, r₀ < R → IntervalIntegrable (fun t => ∫ θ, J t θ ∂ν) volume r₀ R
  vol_polar : ∀ R, r₀ ≤ R → vol R = vol r₀ + ∫ t in r₀..R, ∫ θ, J t θ ∂ν
  vol_r₀_nonneg : 0 ≤ vol r₀

namespace PolarComparisonData

variable {Θ : Type*} [MeasurableSpace Θ] (P : PolarComparisonData Θ)

/-- The area of the distance sphere of radius `t`. -/
noncomputable def area (t : ℝ) : ℝ := ∫ θ, P.J t θ ∂P.ν

theorem J_nonneg (θ : Θ) {t : ℝ} (ht : P.r₀ < t) : 0 ≤ P.J t θ := by
  by_cases h : t ∈ P.dom θ
  · exact (P.J_pos θ t h).le
  · rw [P.J_zero θ t ht h]

/-- The density coincides with its truncation to the minimizing domain. -/
theorem J_eq_indicator (θ : Θ) {t : ℝ} (ht : P.r₀ < t) :
    P.J t θ = (P.dom θ).indicator (fun s => √(P.J s θ) ^ 2) t := by
  by_cases h : t ∈ P.dom θ
  · rw [indicator_of_mem h, Real.sq_sqrt (P.J_pos θ t h).le]
  · rw [indicator_of_notMem h, P.J_zero θ t ht h]

/-- The mean curvature `H = a + c` of the distance spheres along the radial geodesic in
direction `θ`. -/
noncomputable def meanCurv (θ : Θ) (t : ℝ) : ℝ := P.a t θ + P.c t θ

/-- The derivative of the mean curvature given by the traced Riccati equation. -/
noncomputable def meanCurvDeriv (θ : Θ) (t : ℝ) : ℝ :=
  -(P.a t θ ^ 2 + 2 * P.b t θ ^ 2 + P.c t θ ^ 2) - (P.ρ₁₁ t θ + P.ρ₂₂ t θ)

theorem hasDerivAt_meanCurv (θ : Θ) {t : ℝ} (ht : t ∈ P.dom θ) :
    HasDerivAt (P.meanCurv θ) (P.meanCurvDeriv θ t) t :=
  (mean_curvature_riccati (a := fun s => P.a s θ) (b := fun s => P.b s θ)
    (c := fun s => P.c s θ) (ρ₁₁ := fun s => P.ρ₁₁ s θ) (ρ₂₂ := fun s => P.ρ₂₂ s θ)
    (P.riccati_a θ t ht) (P.riccati_c θ t ht) (P.ricci_nonneg θ t ht)).1

theorem meanCurv_riccati (θ : Θ) {t : ℝ} (ht : t ∈ P.dom θ) :
    P.meanCurvDeriv θ t + P.meanCurv θ t ^ 2 / 2 ≤ 0 :=
  (mean_curvature_riccati (a := fun s => P.a s θ) (b := fun s => P.b s θ)
    (c := fun s => P.c s θ) (ρ₁₁ := fun s => P.ρ₁₁ s θ) (ρ₂₂ := fun s => P.ρ₂₂ s θ)
    (P.riccati_a θ t ht) (P.riccati_c θ t ht) (P.ricci_nonneg θ t ht)).2

theorem hasDerivAt_J' (θ : Θ) {t : ℝ} (ht : t ∈ P.dom θ) :
    HasDerivAt (fun s => P.J s θ) (P.meanCurv θ t * P.J t θ) t :=
  P.hasDerivAt_J θ t ht

/-- Along each radial geodesic, `√J` is concave on the minimizing domain. -/
theorem concaveOn_sqrt (θ : Θ) : ConcaveOn ℝ (P.dom θ) (fun s => √(P.J s θ)) :=
  concaveOn_sqrt_density (convex_of_down (P.dom_sub θ) (P.dom_down θ)) (P.dom_open θ)
    (fun t ht => P.J_pos θ t ht) (fun _ ht => P.hasDerivAt_J' θ ht)
    (fun _ ht => P.hasDerivAt_meanCurv θ ht) (fun _ ht => P.meanCurv_riccati θ ht)

/-- **Laplacian comparison along each radial geodesic**: `H ≤ 2 / (t - r₀)`. -/
theorem mean_curvature_le (θ : Θ) {t : ℝ} (ht : t ∈ P.dom θ) :
    P.meanCurv θ t ≤ 2 / (t - P.r₀) :=
  laplacian_comparison (P.dom_sub θ) (P.dom_open θ) (P.dom_down θ)
    (fun t ht => P.J_pos θ t ht) (fun _ ht => P.hasDerivAt_J' θ ht)
    (fun _ ht => P.hasDerivAt_meanCurv θ ht) (fun _ ht => P.meanCurv_riccati θ ht) ht

/-- The ratio `J(t, θ) / (t - r₀)²` is nonincreasing on `(r₀, ∞)` for every direction: square
the nonincreasing ratio `√J / (t - r₀)` on the minimizing domain and truncate by `0` past the
cut time. -/
theorem density_ratio_antitone (θ : Θ) :
    AntitoneOn (fun t => P.J t θ / (t - P.r₀) ^ 2) (Ioi P.r₀) := by
  have hu := antitoneOn_div_sub_of_concaveOn (P.dom_sub θ) (P.dom_down θ) (P.concaveOn_sqrt θ)
    (fun t _ => Real.sqrt_nonneg _)
  have hnn : ∀ t ∈ P.dom θ, 0 ≤ √(P.J t θ) / (t - P.r₀) := fun t ht =>
    div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr (P.dom_sub θ ht)).le
  have hsq : AntitoneOn (fun t => (√(P.J t θ) / (t - P.r₀)) ^ 2) (P.dom θ) :=
    fun s hs t ht hst => pow_le_pow_left₀ (hnn t ht) (hu hs ht hst) 2
  have hind := antitoneOn_indicator (P.dom_down θ) hsq fun t ht => sq_nonneg _
  have heq : ∀ t ∈ Ioi P.r₀, P.J t θ / (t - P.r₀) ^ 2 =
      (P.dom θ).indicator (fun t => (√(P.J t θ) / (t - P.r₀)) ^ 2) t := by
    intro t ht
    by_cases h : t ∈ P.dom θ
    · rw [indicator_of_mem h, div_pow, Real.sq_sqrt (P.J_pos θ t h).le]
    · rw [indicator_of_notMem h, P.J_zero θ t ht h, zero_div]
  intro s hs t ht hst
  simp only
  rw [heq s hs, heq t ht]
  exact hind hs ht hst

theorem area_nonneg {t : ℝ} (ht : P.r₀ < t) : 0 ≤ P.area t :=
  integral_nonneg fun θ => P.J_nonneg θ ht

/-- The area ratio `A(t) / (t - r₀)²` of the distance spheres is nonincreasing. -/
theorem area_ratio_antitone : AntitoneOn (fun t => P.area t / (t - P.r₀) ^ 2) (Ioi P.r₀) := by
  intro s hs t ht hst
  simp only [area]
  rw [← integral_div, ← integral_div]
  exact integral_mono ((P.J_integrable t ht).div_const _) ((P.J_integrable s hs).div_const _)
    fun θ => P.density_ratio_antitone θ hs ht hst

/-- The excess volume ratio `(Vol B(o, R) - Vol B(o, r₀)) / (R - r₀)³`. -/
noncomputable def volRatio (R : ℝ) : ℝ := (P.vol R - P.vol P.r₀) / (R - P.r₀) ^ 3

theorem volRatio_eq {R : ℝ} (hR : P.r₀ ≤ R) :
    P.volRatio R = (∫ t in P.r₀..R, P.area t) / (R - P.r₀) ^ 3 := by
  rw [volRatio, P.vol_polar R hR, add_sub_cancel_left]
  rfl

/-- **Bishop–Gromov for the end**: the excess volume ratio is nonincreasing on `(r₀, ∞)`. -/
theorem volRatio_antitone : AntitoneOn P.volRatio (Ioi P.r₀) := by
  intro s hs t ht hst
  rw [P.volRatio_eq (le_of_lt hs), P.volRatio_eq (le_of_lt ht)]
  exact volume_ratio_antitone P.area_ratio_antitone P.area_intervalIntegrable hs ht hst

theorem volRatio_nonneg {R : ℝ} (hR : P.r₀ < R) : 0 ≤ P.volRatio R := by
  rw [P.volRatio_eq hR.le, intervalIntegral.integral_of_le hR.le]
  exact div_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht => P.area_nonneg ht.1)
    (pow_nonneg (sub_pos.mpr hR).le 3)

/-- **Existence of the asymptotic volume ratio.** The excess ratio converges to some `v ≥ 0`
lying below each of its values. -/
theorem exists_volRatio_limit :
    ∃ v, 0 ≤ v ∧ Tendsto P.volRatio atTop (𝓝 v) ∧ ∀ R, P.r₀ < R → v ≤ P.volRatio R :=
  exists_tendsto_of_antitoneOn P.volRatio_antitone fun _ hR => P.volRatio_nonneg hR

/-- The excess ratio and the plain ratio `Vol B(o, R) / R³` have the same limit `v_∞`. -/
theorem tendsto_volume_ratio {v : ℝ} (hv : Tendsto P.volRatio atTop (𝓝 v)) :
    Tendsto (fun R => P.vol R / R ^ 3) atTop (𝓝 v) := by
  have h1 : Tendsto (fun R : ℝ => P.vol P.r₀ / R ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h2 : Tendsto (fun R : ℝ => (1 - P.r₀ / R) ^ 3) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => P.r₀ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this |>.pow 3
  have h3 := h1.add (hv.mul h2)
  rw [zero_add, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (max P.r₀ 0)] with R hR
  have hR0 : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
  have hRr : P.r₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hc : R - P.r₀ ≠ 0 := (sub_pos.mpr hRr).ne'
  simp only [volRatio]
  field_simp
  ring

/-- **Cubic upper bound.** For `r₀ < R₁ ≤ R`, `Vol B(o, R) ≤ Vol B(o, r₀) + ρ(R₁) (R - r₀)³`
with `ρ(R₁)` the excess ratio at `R₁`. -/
theorem vol_le {R₁ R : ℝ} (hR₁ : P.r₀ < R₁) (hR : R₁ ≤ R) :
    P.vol R ≤ P.vol P.r₀ + P.volRatio R₁ * (R - P.r₀) ^ 3 := by
  have h := P.volRatio_antitone (show R₁ ∈ Ioi P.r₀ from hR₁)
    (show R ∈ Ioi P.r₀ from lt_of_lt_of_le hR₁ hR) hR
  have hc : 0 < (R - P.r₀) ^ 3 := pow_pos (sub_pos.mpr (lt_of_lt_of_le hR₁ hR)) 3
  have e : P.volRatio R = (P.vol R - P.vol P.r₀) / (R - P.r₀) ^ 3 := rfl
  rw [e, div_le_iff₀ hc] at h
  linarith

/-- **Cubic lower bound** from the limit: `Vol B(o, R) ≥ Vol B(o, r₀) + v (R - r₀)³`. -/
theorem vol_ge {v R : ℝ} (hv : ∀ R, P.r₀ < R → v ≤ P.volRatio R) (hR : P.r₀ < R) :
    P.vol P.r₀ + v * (R - P.r₀) ^ 3 ≤ P.vol R := by
  have h := hv R hR
  have hc : 0 < (R - P.r₀) ^ 3 := pow_pos (sub_pos.mpr hR) 3
  have e : P.volRatio R = (P.vol R - P.vol P.r₀) / (R - P.r₀) ^ 3 := rfl
  rw [e, le_div_iff₀ hc] at h
  linarith

/-- **Relative volume comparison.** For `r₀ < R' ≤ R`,
`Vol B(o, R) - Vol B(o, r₀) ≤ ((R - r₀) / (R' - r₀))³ (Vol B(o, R') - Vol B(o, r₀))`. -/
theorem vol_relative_le {R' R : ℝ} (hR' : P.r₀ < R') (hR : R' ≤ R) :
    P.vol R - P.vol P.r₀ ≤ ((R - P.r₀) / (R' - P.r₀)) ^ 3 * (P.vol R' - P.vol P.r₀) := by
  have h := P.volRatio_antitone (show R' ∈ Ioi P.r₀ from hR')
    (show R ∈ Ioi P.r₀ from lt_of_lt_of_le hR' hR) hR
  have hc : 0 < R' - P.r₀ := sub_pos.mpr hR'
  have hc' : 0 < R - P.r₀ := sub_pos.mpr (lt_of_lt_of_le hR' hR)
  have e : P.volRatio R = (P.vol R - P.vol P.r₀) / (R - P.r₀) ^ 3 := rfl
  have e' : P.volRatio R' = (P.vol R' - P.vol P.r₀) / (R' - P.r₀) ^ 3 := rfl
  rw [e, e', div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Quadratic area bound** past any `t₁ > r₀`: `A(t) ≤ (A(t₁) / (t₁ - r₀)²) (t - r₀)²`. -/
theorem area_le {t₁ t : ℝ} (ht₁ : P.r₀ < t₁) (ht : t₁ ≤ t) :
    P.area t ≤ P.area t₁ / (t₁ - P.r₀) ^ 2 * (t - P.r₀) ^ 2 := by
  have h := P.area_ratio_antitone (show t₁ ∈ Ioi P.r₀ from ht₁)
    (show t ∈ Ioi P.r₀ from lt_of_lt_of_le ht₁ ht) ht
  have hc : 0 < (t - P.r₀) ^ 2 := pow_pos (sub_pos.mpr (lt_of_lt_of_le ht₁ ht)) 2
  simp only at h
  rwa [div_le_iff₀ hc] at h

end PolarComparisonData

/-! ### Witnesses: the Euclidean and Schwarzschild ends -/

/-- **Witness: Euclidean space.** Polar data of `ℝ³` about the origin (one angular atom carrying
the full sphere area `4π`): `J = 4π t²`, principal curvatures `1/t`, no tidal force. -/
noncomputable def euclideanPolar : PolarComparisonData Unit where
  ν := Measure.dirac ()
  r₀ := 0
  vol R := 4 * Real.pi * R ^ 3 / 3
  J t _ := 4 * Real.pi * t ^ 2
  dom _ := Ioi 0
  a t _ := t⁻¹
  b _ _ := 0
  c t _ := t⁻¹
  ρ₁₁ _ _ := 0
  ρ₂₂ _ _ := 0
  dom_open _ := isOpen_Ioi
  dom_sub _ := subset_rfl
  dom_down _ _ _ _ hs _ := hs
  J_pos _ t ht := by have : 0 < t := ht; positivity
  J_zero _ _ ht hnot := absurd ht hnot
  hasDerivAt_J _ t ht := by
    have ht0 : t ≠ 0 := (ne_of_lt ht).symm
    convert ((hasDerivAt_pow 2 t).const_mul (4 * Real.pi)) using 1
    field_simp
    ring
  riccati_a _ t ht := by
    convert hasDerivAt_inv (ne_of_lt ht).symm using 1
    ring
  riccati_c _ t ht := by
    convert hasDerivAt_inv (ne_of_lt ht).symm using 1
    ring
  ricci_nonneg _ _ _ := by norm_num
  J_integrable _ _ := integrable_const _
  area_intervalIntegrable _ _ := by
    simp only [integral_dirac]
    exact (by fun_prop : Continuous fun t : ℝ => 4 * Real.pi * t ^ 2).intervalIntegrable _ _
  vol_polar R _ := by
    simp only [integral_dirac, intervalIntegral.integral_const_mul, integral_pow]
    ring
  vol_r₀_nonneg := by norm_num

/-- The Euclidean volume ratio is identically `4π / 3`, so `v_∞ = 4π / 3 > 0`. -/
theorem euclideanPolar_volume_ratio :
    Tendsto (fun R => euclideanPolar.vol R / R ^ 3) atTop (𝓝 (4 * Real.pi / 3)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  show 4 * Real.pi / 3 = 4 * Real.pi * R ^ 3 / 3 / R ^ 3
  field_simp

/-- The volume of the Schwarzschild orbit-metric end between `R = |m|` and `R`. -/
noncomputable def schwarzschildVol (m R : ℝ) : ℝ := ∫ t in |m|..R, 4 * Real.pi * (t ^ 2 - m ^ 2)

/-- **Witness: the Schwarzschild end.** The Schwarzschild orbit metric
`γ = dR² + (R² - m²) dn²` (`eq:schwarz`) on `R > |m|`, whose radial lines are unit-speed
geodesics: `J = 4π (R² - m²)`, principal curvatures `R / (R² - m²)` and tidal entries
`m² / (R² - m²)² ≥ 0` (positive for `m ≠ 0`, so the end is curved). -/
noncomputable def schwarzschildPolar (m : ℝ) : PolarComparisonData Unit where
  ν := Measure.dirac ()
  r₀ := |m|
  vol := schwarzschildVol m
  J t _ := 4 * Real.pi * (t ^ 2 - m ^ 2)
  dom _ := Ioi |m|
  a t _ := t / (t ^ 2 - m ^ 2)
  b _ _ := 0
  c t _ := t / (t ^ 2 - m ^ 2)
  ρ₁₁ t _ := m ^ 2 / (t ^ 2 - m ^ 2) ^ 2
  ρ₂₂ t _ := m ^ 2 / (t ^ 2 - m ^ 2) ^ 2
  dom_open _ := isOpen_Ioi
  dom_sub _ := subset_rfl
  dom_down _ _ _ _ hs _ := hs
  J_pos _ t ht := by
    have h : m ^ 2 < t ^ 2 := by
      have ht' : |m| < t := ht
      have := sq_lt_sq' (by linarith [abs_nonneg m, neg_abs_le m]) ht'
      rwa [sq_abs] at this
    have := Real.pi_pos
    nlinarith
  J_zero _ _ ht hnot := absurd ht hnot
  hasDerivAt_J _ t ht := by
    have h : m ^ 2 < t ^ 2 := by
      have ht' : |m| < t := ht
      have := sq_lt_sq' (by linarith [abs_nonneg m, neg_abs_le m]) ht'
      rwa [sq_abs] at this
    have hne : t ^ 2 - m ^ 2 ≠ 0 := by linarith
    convert (((hasDerivAt_pow 2 t).sub_const (m ^ 2)).const_mul (4 * Real.pi)) using 1
    field_simp
    ring
  riccati_a _ t ht := by
    have h : m ^ 2 < t ^ 2 := by
      have ht' : |m| < t := ht
      have := sq_lt_sq' (by linarith [abs_nonneg m, neg_abs_le m]) ht'
      rwa [sq_abs] at this
    have hne : t ^ 2 - m ^ 2 ≠ 0 := by linarith
    convert (hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).sub_const (m ^ 2)) hne using 1
    field_simp
    ring
  riccati_c _ t ht := by
    have h : m ^ 2 < t ^ 2 := by
      have ht' : |m| < t := ht
      have := sq_lt_sq' (by linarith [abs_nonneg m, neg_abs_le m]) ht'
      rwa [sq_abs] at this
    have hne : t ^ 2 - m ^ 2 ≠ 0 := by linarith
    convert (hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).sub_const (m ^ 2)) hne using 1
    field_simp
    ring
  ricci_nonneg _ _ _ := by positivity
  J_integrable _ _ := integrable_const _
  area_intervalIntegrable _ _ := by
    simp only [integral_dirac]
    exact (by fun_prop : Continuous fun t : ℝ => 4 * Real.pi * (t ^ 2 - m ^ 2)).intervalIntegrable
      _ _
  vol_polar R _ := by
    simp only [integral_dirac, schwarzschildVol, intervalIntegral.integral_same, zero_add]
  vol_r₀_nonneg := by simp [schwarzschildVol]

/-- The Schwarzschild end is genuinely curved: its radial tidal entries are positive. -/
theorem schwarzschildPolar_curved {m : ℝ} (hm : m ≠ 0) {t : ℝ} (ht : |m| < t) :
    0 < (schwarzschildPolar m).ρ₁₁ t () := by
  have h : m ^ 2 < t ^ 2 := by
    have := sq_lt_sq' (by linarith [abs_nonneg m, neg_abs_le m]) ht
    rwa [sq_abs] at this
  show 0 < m ^ 2 / (t ^ 2 - m ^ 2) ^ 2
  have : 0 < t ^ 2 - m ^ 2 := by linarith
  positivity

/-- Closed form of the Schwarzschild end volume. -/
theorem schwarzschildVol_eq (m R : ℝ) :
    schwarzschildVol m R = 4 * Real.pi * ((R ^ 3 - |m| ^ 3) / 3 - m ^ 2 * (R - |m|)) := by
  simp only [schwarzschildVol, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
    intervalIntegrable_const]
  simp only [integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The Schwarzschild end also has asymptotic volume ratio `v_∞ = 4π / 3 > 0`. -/
theorem schwarzschildPolar_volume_ratio (m : ℝ) :
    Tendsto (fun R => (schwarzschildPolar m).vol R / R ^ 3) atTop (𝓝 (4 * Real.pi / 3)) := by
  have hk : ∀ k : ℕ, 0 < k → Tendsto (fun R : ℝ => 1 / R ^ k) atTop (𝓝 0) := fun k hk =>
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk.ne')
  have h := ((tendsto_const_nhds (x := 4 * Real.pi / 3)).sub
    ((hk 3 (by norm_num)).const_mul (4 * Real.pi * |m| ^ 3 / 3))).sub
    (((hk 2 (by norm_num)).const_mul (4 * Real.pi * m ^ 2)).sub
      ((hk 3 (by norm_num)).const_mul (4 * Real.pi * m ^ 2 * |m|)))
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  show _ = schwarzschildVol m R / R ^ 3
  rw [schwarzschildVol_eq]
  field_simp

end PolarData

/-! ### Packing: bounded covering numbers of rescaled annuli -/

section Packing

open scoped ENNReal

/-- **Packing.** Finitely many pairwise disjoint measurable subsets of `T`, each of measure at
least `c`, number at most `μ T / c`. -/
theorem card_mul_le_measure {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {s : Finset ι}
    {E : ι → Set X} {T : Set X} {c : ℝ≥0∞} (hmeas : ∀ i ∈ s, MeasurableSet (E i))
    (hdisj : (s : Set ι).PairwiseDisjoint E) (hsub : ∀ i ∈ s, E i ⊆ T)
    (hc : ∀ i ∈ s, c ≤ μ (E i)) : (s.card : ℝ≥0∞) * c ≤ μ T := by
  calc (s.card : ℝ≥0∞) * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, μ (E i) := Finset.sum_le_sum hc
    _ = μ (⋃ i ∈ s, E i) := (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ μ T := measure_mono (iUnion₂_subset hsub)

/-- **Covering-number bound of Step 1.** Contract the (patch-group parts of) disjoint
`εR`-balls toward a point of the least-volume ball `B_*` along minimizing segments: each retains
at least `κ μ(B_*)` of volume (`κ = λ³ / N_p` by polar Jacobian comparison), the retained pieces
stay disjoint and lie in a ball of volume at most `8 μ(B_*)` (local doubling). Then the number of
balls is at most `8 / κ = 8 N_p / λ³`. -/
theorem covering_count_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {s : Finset ι}
    {E : ι → Set X} {T : Set X} {m : ℝ≥0∞} (hm0 : m ≠ 0) (hmtop : m ≠ ⊤) {κ : ℝ} (hκ : 0 < κ)
    (hmeas : ∀ i ∈ s, MeasurableSet (E i)) (hdisj : (s : Set ι).PairwiseDisjoint E)
    (hsub : ∀ i ∈ s, E i ⊆ T) (hc : ∀ i ∈ s, ENNReal.ofReal κ * m ≤ μ (E i))
    (hT : μ T ≤ 8 * m) : (s.card : ℝ) ≤ 8 / κ := by
  have h := (card_mul_le_measure hmeas hdisj hsub hc).trans hT
  rw [← mul_assoc] at h
  have h' : (s.card : ℝ≥0∞) * ENNReal.ofReal κ ≤ 8 := (ENNReal.mul_le_mul_iff_left hm0 hmtop).mp h
  have e : (s.card : ℝ≥0∞) * ENNReal.ofReal κ = ENNReal.ofReal (s.card * κ) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [e, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h'
  rw [le_div_iff₀ hκ]
  exact h'

end Packing

/-! ### Hopf–Rinow consequences in proper metric spaces -/

section ProperSpaces

variable {X : Type*} [MetricSpace X]

/-- The closed metric annulus `{a ≤ d(o, ·) ≤ b}`. -/
def closedAnnulus (o : X) (a b : ℝ) : Set X := {x | a ≤ dist x o ∧ dist x o ≤ b}

/-- In a proper metric space (for a Riemannian manifold: complete, by Hopf–Rinow) closed metric
annuli are compact. -/
theorem isCompact_closedAnnulus [ProperSpace X] (o : X) (a b : ℝ) :
    IsCompact (closedAnnulus o a b) := by
  refine (isCompact_closedBall o b).of_isClosed_subset ?_ fun x hx => Metric.mem_closedBall.mpr hx.2
  exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)

/-- Distance spheres in a proper metric space are compact. -/
theorem isCompact_distSphere [ProperSpace X] (o : X) (r : ℝ) :
    IsCompact {x | dist x o = r} := by
  refine (isCompact_closedAnnulus o r r).of_isClosed_subset
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const) fun x hx => ?_
  exact ⟨hx.symm.le, hx.le⟩

/-- The distance from a basepoint is `1`-Lipschitz. -/
theorem lipschitz_dist_base (o : X) : LipschitzWith 1 fun x => dist x o :=
  LipschitzWith.dist_left o

/-- Every path or sequence escaping all compact subsets of a proper metric space has distance
from the basepoint tending to infinity (the step "`d → ∞` along escaping curves" of Section 9.1),
and conversely. -/
theorem tendsto_dist_iff_cocompact [ProperSpace X] {α : Type*} {l : Filter α} {c : α → X}
    (o : X) : Tendsto (fun t => dist (c t) o) l atTop ↔ Tendsto c l (cocompact X) := by
  constructor
  · intro h
    rw [tendsto_def]
    intro s hs
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall o
    have hev : ∀ᶠ t in l, R < dist (c t) o := h.eventually (eventually_gt_atTop R)
    refine mem_of_superset hev fun t ht => hKs fun hcK => ?_
    exact absurd (Metric.mem_closedBall.mp (hR hcK)) (not_le.mpr (show R < dist (c t) o from ht))
  · exact fun h => (tendsto_dist_right_cocompact_atTop o).comp h

end ProperSpaces

/-! ### Jacobi fields: the Grönwall energy bound -/

section Jacobi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise energy inequality for the Jacobi equation `J'' = -𝓡 J` with `‖𝓡‖ ≤ K`:
`2⟪J, J'⟫ + 2⟪J', -𝓡 J⟫ ≤ (1 + K)(‖J‖² + ‖J'‖²)`. -/
theorem jacobi_energy_deriv_le {j j' : E} {𝓡 : E →L[ℝ] E} {K : ℝ} (hK : 0 ≤ K)
    (h𝓡 : ‖𝓡‖ ≤ K) :
    2 * inner ℝ j j' + 2 * inner ℝ j' (-(𝓡 j)) ≤ (1 + K) * (‖j‖ ^ 2 + ‖j'‖ ^ 2) := by
  have h1 : inner ℝ j j' ≤ ‖j‖ * ‖j'‖ := real_inner_le_norm j j'
  have h2 : inner ℝ j' (-(𝓡 j)) ≤ ‖j'‖ * ‖-(𝓡 j)‖ := real_inner_le_norm _ _
  have h3 : ‖-(𝓡 j)‖ ≤ K * ‖j‖ := by
    rw [norm_neg]
    exact (𝓡.le_opNorm j).trans (mul_le_mul_of_nonneg_right h𝓡 (norm_nonneg _))
  have h4 : ‖j'‖ * ‖-(𝓡 j)‖ ≤ ‖j'‖ * (K * ‖j‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  nlinarith [sq_nonneg (‖j‖ - ‖j'‖), norm_nonneg j, norm_nonneg j',
    mul_nonneg hK (sq_nonneg (‖j‖ - ‖j'‖))]

/-- **Grönwall bound for Jacobi fields.** If `J'' = -𝓡(t) J` on `[0, T]` with `‖𝓡(t)‖ ≤ K`, then
`‖J(t)‖² + ‖J'(t)‖² ≤ (‖J(0)‖² + ‖J'(0)‖²) e^{(1+K) t}`. No conjugate-point restriction is
needed; this is the bound used to carry short loops along geodesics in Step 4 of Theorem A.1. -/
theorem jacobi_energy_le {J J' : ℝ → E} {𝓡 : ℝ → E →L[ℝ] E} {K T : ℝ} (hK : 0 ≤ K)
    (hJ : ∀ t ∈ Icc 0 T, HasDerivAt J (J' t) t)
    (hJ' : ∀ t ∈ Icc 0 T, HasDerivAt J' (-(𝓡 t (J t))) t)
    (h𝓡 : ∀ t ∈ Icc 0 T, ‖𝓡 t‖ ≤ K) :
    ∀ t ∈ Icc 0 T,
      ‖J t‖ ^ 2 + ‖J' t‖ ^ 2 ≤ (‖J 0‖ ^ 2 + ‖J' 0‖ ^ 2) * Real.exp ((1 + K) * t) := by
  set g : ℝ → ℝ := fun t => (‖J t‖ ^ 2 + ‖J' t‖ ^ 2) * Real.exp (-((1 + K) * t)) with hgdef
  set g' : ℝ → ℝ := fun t =>
    (2 * inner ℝ (J t) (J' t) + 2 * inner ℝ (J' t) (-(𝓡 t (J t)))) *
      Real.exp (-((1 + K) * t)) +
    (‖J t‖ ^ 2 + ‖J' t‖ ^ 2) * (Real.exp (-((1 + K) * t)) * -((1 + K) * 1)) with hg'def
  have hg : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t := fun t ht =>
    ((hJ t ht).norm_sq.add (hJ' t ht).norm_sq).mul
      ((((hasDerivAt_id' t).const_mul (1 + K)).neg).exp)
  have hg'0 : ∀ t ∈ Icc 0 T, g' t ≤ 0 := by
    intro t ht
    have h := jacobi_energy_deriv_le (j := J t) (j' := J' t) hK (h𝓡 t ht)
    have he := Real.exp_pos (-((1 + K) * t))
    simp only [hg'def]
    nlinarith
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (f' := g')
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hg t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => hg'0 t (Ioo_subset_Icc_self ht)
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle := hanti h0 ht ht.1
  simp only [hgdef, mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
  have he : Real.exp (-((1 + K) * t)) * Real.exp ((1 + K) * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos := Real.exp_pos ((1 + K) * t)
  calc ‖J t‖ ^ 2 + ‖J' t‖ ^ 2
      = (‖J t‖ ^ 2 + ‖J' t‖ ^ 2) * Real.exp (-((1 + K) * t)) * Real.exp ((1 + K) * t) := by
        rw [mul_assoc, he, mul_one]
    _ ≤ (‖J 0‖ ^ 2 + ‖J' 0‖ ^ 2) * Real.exp ((1 + K) * t) :=
        mul_le_mul_of_nonneg_right hle hpos.le

/-- The Jacobi bound in unsquared form: `‖J(t)‖ ≤ (‖J(0)‖ + ‖J'(0)‖) e^{(1+K) t / 2}`. -/
theorem jacobi_norm_le {J J' : ℝ → E} {𝓡 : ℝ → E →L[ℝ] E} {K T : ℝ} (hK : 0 ≤ K)
    (hJ : ∀ t ∈ Icc 0 T, HasDerivAt J (J' t) t)
    (hJ' : ∀ t ∈ Icc 0 T, HasDerivAt J' (-(𝓡 t (J t))) t)
    (h𝓡 : ∀ t ∈ Icc 0 T, ‖𝓡 t‖ ≤ K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖J t‖ ≤ (‖J 0‖ + ‖J' 0‖) * Real.exp ((1 + K) * t / 2) := by
  have h := jacobi_energy_le hK hJ hJ' h𝓡 t ht
  have he : Real.exp ((1 + K) * t) = Real.exp ((1 + K) * t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he] at h
  have hpos := Real.exp_pos ((1 + K) * t / 2)
  have hsq : ‖J t‖ ^ 2 ≤ ((‖J 0‖ + ‖J' 0‖) * Real.exp ((1 + K) * t / 2)) ^ 2 := by
    have : ‖J 0‖ ^ 2 + ‖J' 0‖ ^ 2 ≤ (‖J 0‖ + ‖J' 0‖) ^ 2 := by
      nlinarith [norm_nonneg (J 0), norm_nonneg (J' 0)]
    nlinarith [sq_nonneg ‖J' t‖, sq_nonneg (Real.exp ((1 + K) * t / 2))]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Jacobi

end StationaryEnds.RiemannianAppendix
