module

public import StationaryEnds.EllipticRegularity.Leibniz

/-!
# The scaled localized Sobolev bound

Rescaling the unit-ball case of `local_sobolev_sq_le` by `y ↦ h • y` gives, for every `h > 0`,
`|w(x)|² ≤ C (h⁻³ ∫_{B(x,h)} w² + h⁻¹ ∫_{B(x,h)} |∇w|² + h ∫_{B(x,h)} |∇²w|²)`
(`scaled_sobolev_sq_le`). In terms of the `L²` bounds `LB` of three consecutive orders on a larger
ball this reads `|∂_l f| ≤ K (X₀ / h² + X₁ / h + X₂)` for `h ≤ 1` (`SB_of_LB`).
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric
open scoped ContDiff Pointwise

theorem dd_comp_smul {w : R3 → ℝ} (hw : Differentiable ℝ w) (c : ℝ) (i : Fin 3) :
    dd i (fun y => w (c • y)) = fun y => c * dd i w (c • y) := by
  funext y
  have h1 : HasFDerivAt (fun y : R3 => c • y) (c • ContinuousLinearMap.id ℝ R3) y :=
    (c • ContinuousLinearMap.id ℝ R3).hasFDerivAt
  have h2 := ((hw (c • y)).hasFDerivAt.comp y h1).fderiv
  simp only [dd]
  rw [show (fun y => w (c • y)) = w ∘ (fun y => c • y) from rfl, h2]
  simp [smul_eq_mul]

theorem gradSq_comp_smul {w : R3 → ℝ} (hw : ContDiff ℝ ∞ w) (c : ℝ) (y : R3) :
    gradSq (fun y => w (c • y)) y = c ^ 2 * gradSq w (c • y) := by
  simp only [gradSq, dd_comp_smul (differentiable_of_smooth hw), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem hessSq_comp_smul {w : R3 → ℝ} (hw : ContDiff ℝ ∞ w) (c : ℝ) (y : R3) :
    hessSq (fun y => w (c • y)) y = c ^ 4 * hessSq w (c • y) := by
  have e : ∀ i j : Fin 3, dd i (dd j (fun y => w (c • y))) =
      fun y => c * (c * dd i (dd j w) (c • y)) := fun i j => by
    rw [dd_comp_smul (differentiable_of_smooth hw)]
    have hd : Differentiable ℝ (fun y => dd j w (c • y)) :=
      differentiable_of_smooth ((contDiff_dd hw j).comp (contDiff_const_smul c))
    rw [dd_const_mul c hd, dd_comp_smul (differentiable_of_smooth (contDiff_dd hw j))]
  simp only [hessSq, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem smul_ball_inv {h : ℝ} (hh : 0 < h) (x : R3) : h • ball (h⁻¹ • x) 1 = ball x h := by
  rw [smul_ball hh.ne', smul_inv_smul₀ hh.ne', Real.norm_of_nonneg hh.le, mul_one]

theorem setIntegral_ball_comp_smul (F : R3 → ℝ) (x : R3) {h : ℝ} (hh : 0 < h) :
    ∫ y in ball (h⁻¹ • x) 1, F (h • y) = (h ^ 3)⁻¹ * ∫ z in ball x h, F z := by
  rw [Measure.setIntegral_comp_smul_of_pos volume F _ hh, smul_ball_inv hh x,
    finrank_euclideanSpace_fin, smul_eq_mul]

/-- **Scaled localized Sobolev bound.** -/
theorem scaled_sobolev_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ (w : R3 → ℝ) (x : R3) (h : ℝ),
    ContDiff ℝ ∞ w → 0 < h →
    |w x| ^ 2 ≤ C * ((h ^ 3)⁻¹ * (∫ y in ball x h, w y ^ 2) +
      h⁻¹ * (∫ y in ball x h, gradSq w y) + h * ∫ y in ball x h, hessSq w y) := by
  obtain ⟨C, hC, hsob⟩ := local_sobolev_sq_le
  refine ⟨C, hC, fun w x h hw hh => ?_⟩
  set v : R3 → ℝ := fun y => w (h • y) with hv
  have hvs : ContDiff ℝ ∞ v := hw.comp (contDiff_const_smul h)
  have hs := hsob v (h⁻¹ • x) 1 hvs one_pos le_rfl
  have hvx : v (h⁻¹ • x) = w x := by simp [hv, smul_inv_smul₀ hh.ne']
  rw [hvx, one_pow, div_one] at hs
  have e1 : ∫ y in ball (h⁻¹ • x) 1, v y ^ 2 = (h ^ 3)⁻¹ * ∫ y in ball x h, w y ^ 2 :=
    setIntegral_ball_comp_smul (fun z => w z ^ 2) x hh
  have e2 : ∫ y in ball (h⁻¹ • x) 1, gradSq v y = h⁻¹ * ∫ y in ball x h, gradSq w y := by
    simp only [hv, gradSq_comp_smul hw]
    rw [integral_const_mul, setIntegral_ball_comp_smul (gradSq w) x hh]
    field_simp
  have e3 : ∫ y in ball (h⁻¹ • x) 1, hessSq v y = h * ∫ y in ball x h, hessSq w y := by
    simp only [hv, hessSq_comp_smul hw]
    rw [integral_const_mul, setIntegral_ball_comp_smul (hessSq w) x hh]
    field_simp
  rw [e1, e2, e3] at hs
  exact hs

theorem integral_gradSq_ddl_le {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : R3} {m : ℕ} {R X : ℝ}
    (hX : LB x₀ f (m + 1) R X) (l : List (Fin 3)) (hl : l.length = m) :
    ∫ y in ball x₀ R, gradSq (ddl l f) y ≤ 3 * X ^ 2 := by
  rw [integral_gradSq_ball (contDiff_ddl hf l)]
  have h : ∀ i : Fin 3, ∫ y in ball x₀ R, dd i (ddl l f) y ^ 2 ≤ X ^ 2 := fun i => by
    have h1 := hX (i :: l) (by simp [hl])
    rw [← sq_nb]
    exact pow_le_pow_left₀ (nb_nonneg _ _ _) h1 2
  calc ∑ i : Fin 3, ∫ y in ball x₀ R, dd i (ddl l f) y ^ 2 ≤ ∑ _i : Fin 3, X ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = 3 * X ^ 2 := by simp

theorem integral_hessSq_ddl_le {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : R3} {m : ℕ} {R X : ℝ}
    (hX : LB x₀ f (m + 2) R X) (l : List (Fin 3)) (hl : l.length = m) :
    ∫ y in ball x₀ R, hessSq (ddl l f) y ≤ 9 * X ^ 2 := by
  rw [integral_hessSq_ball (contDiff_ddl hf l)]
  have h : ∀ i j : Fin 3, ∫ y in ball x₀ R, dd i (dd j (ddl l f)) y ^ 2 ≤ X ^ 2 := fun i j => by
    have h1 := hX (i :: j :: l) (by simp [hl])
    rw [← sq_nb]
    exact pow_le_pow_left₀ (nb_nonneg _ _ _) h1 2
  calc ∑ i : Fin 3, ∑ j : Fin 3, ∫ y in ball x₀ R, dd i (dd j (ddl l f)) y ^ 2 ≤
        ∑ _i : Fin 3, ∑ _j : Fin 3, X ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 9 * X ^ 2 := by simp; ring

/-- **Sup bounds from `L²` bounds of three consecutive orders** on a ball larger by `h ≤ 1`. -/
theorem SB_of_LB : ∃ K : ℝ, 0 < K ∧ ∀ (f : R3 → ℝ) (x₀ : R3) (m : ℕ) (ρ h X0 X1 X2 : ℝ),
    ContDiff ℝ ∞ f → 0 < h → h ≤ 1 → 0 ≤ X0 → 0 ≤ X1 → 0 ≤ X2 →
    LB x₀ f m (ρ + h) X0 → LB x₀ f (m + 1) (ρ + h) X1 → LB x₀ f (m + 2) (ρ + h) X2 →
    SB x₀ f m ρ (K * (X0 / h ^ 2 + X1 / h + X2)) := by
  obtain ⟨C, hC, hsob⟩ := scaled_sobolev_sq_le
  refine ⟨3 * √C, by positivity, fun f x₀ m ρ h X0 X1 X2 hf hh hh1 h0 h1 h2 hL0 hL1 hL2 =>
    fun l hl x hx => ?_⟩
  set w := ddl l f with hw
  have hws : ContDiff ℝ ∞ w := contDiff_ddl hf l
  have hsub : ball x h ⊆ ball x₀ (ρ + h) := fun y hy => by
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y x x₀]
  have i0 : ∫ y in ball x h, w y ^ 2 ≤ X0 ^ 2 := by
    refine (setIntegral_ball_mono (f := fun y => w y ^ 2) (hws.continuous.pow 2) (fun _ => sq_nonneg _) hsub).trans ?_
    rw [← sq_nb]
    exact pow_le_pow_left₀ (nb_nonneg _ _ _) (hL0 l hl) 2
  have i1 : ∫ y in ball x h, gradSq w y ≤ 3 * X1 ^ 2 :=
    (setIntegral_ball_mono (continuous_gradSq hws) (gradSq_nonneg w) hsub).trans
      (integral_gradSq_ddl_le hf hL1 l hl)
  have i2 : ∫ y in ball x h, hessSq w y ≤ 9 * X2 ^ 2 :=
    (setIntegral_ball_mono (continuous_hessSq hws) (hessSq_nonneg w) hsub).trans
      (integral_hessSq_ddl_le hf hL2 l hl)
  have hI0 : 0 ≤ ∫ y in ball x h, w y ^ 2 := integral_sq_nonneg x h w
  have hI1 : 0 ≤ ∫ y in ball x h, gradSq w y :=
    setIntegral_nonneg measurableSet_ball fun y _ => gradSq_nonneg w y
  have hI2 : 0 ≤ ∫ y in ball x h, hessSq w y :=
    setIntegral_nonneg measurableSet_ball fun y _ => hessSq_nonneg w y
  have hs := hsob w x h hws hh
  have hh3 : (h ^ 3)⁻¹ ≤ (h ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hh.le hh1 (by norm_num))
  have hh1' : h⁻¹ ≤ (h ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith)
  have hsq : |w x| ^ 2 ≤ (3 * √C * (X0 / h ^ 2 + X1 / h + X2)) ^ 2 := by
    refine hs.trans ?_
    have hsC := Real.sq_sqrt hC.le
    have hb : (h ^ 3)⁻¹ * (∫ y in ball x h, w y ^ 2) + h⁻¹ * (∫ y in ball x h, gradSq w y) +
        h * ∫ y in ball x h, hessSq w y ≤
        (h ^ 4)⁻¹ * X0 ^ 2 + (h ^ 2)⁻¹ * (3 * X1 ^ 2) + 1 * (9 * X2 ^ 2) := by
      gcongr
    have e : (3 * √C * (X0 / h ^ 2 + X1 / h + X2)) ^ 2 =
        C * (9 * (X0 / h ^ 2 + X1 / h + X2) ^ 2) := by
      rw [mul_pow, mul_pow, hsC]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (hb.trans ?_) hC.le
    have ha : 0 ≤ X0 / h ^ 2 := by positivity
    have hb' : 0 ≤ X1 / h := by positivity
    have e2 : (h ^ 4)⁻¹ * X0 ^ 2 = (X0 / h ^ 2) ^ 2 := by field_simp
    have e3 : (h ^ 2)⁻¹ * (3 * X1 ^ 2) = 3 * (X1 / h) ^ 2 := by field_simp
    rw [e2, e3]
    nlinarith [mul_nonneg ha hb', mul_nonneg ha h2, mul_nonneg hb' h2]
  have := Real.abs_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), abs_abs] at this

end StationaryEnds.Elliptic
