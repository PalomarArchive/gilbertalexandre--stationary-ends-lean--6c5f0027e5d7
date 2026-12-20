module

public import StationaryEnds.VacuumEnd.TwistAsymptotics
public import StationaryEnds.Theorem1Complete

/-!
# The four-dimensional vacuum end of the prescribed-moment solution

This module removes the remaining hypotheses of `exterior_ricci4D_eq_zero` (positive definiteness
of the exterior metric and a `C³` shift one-form with `dα = F`) and proves:

* `exists_gEv_posDef`, `exterior_gamma_posDef`: near the center the compact metric is symmetric
  positive definite, so `γ = Σ g(y/|y|²) Σ` is positive definite and `V > 0` on `|y| > R_ext`;
* `twistFormE3_closed`, `contDiffOn_twistFormE3`: the twist two-form is closed and smooth;
* `twistForm_decay_J0_zero`, `exists_C3_shift_twist`: for `J₀ = 0`, `‖F‖ = O(‖y‖⁻³)` and a global
  `C³` shift one-form with `dα = F`, `α_y(y) = 0`, `‖α‖ = O(‖y‖⁻²)`;
* `twistForm_monopole_of_J0_ne_zero`: for `J₀ ≠ 0`, `F` is `-2ρJ₀` times the Dirac monopole form
  up to `O(‖y‖⁻³)`;
* **`prescribed_moments_4d_vacuum`**: for every factorial-class STF pair with `J₀ = 0`, an explicit
  stationary Lorentzian metric on `{|y| > R_ext}` that is Ricci flat, asymptotically flat, with
  ADM mass `ρ M₀` and prescribed rescaled moments `ρⁿ⁺¹ (Mₙ, Jₙ)`;
* **`prescribed_moments_nut_obstruction`**: for `J₀ ≠ 0`, no `C¹` shift with `dα = F` exists on
  any exterior region;
* non-vacuity: `kerr_4d_vacuum_witness` (`M₀ = 1`, `a = 1/2`) and
  `zero_mass_dipole_4d_vacuum_witness` (`M₀ = J₀ = 0`, `M₁ = e₀`, `J₁ = e₁`).
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Set MeasureTheory XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-! ### Positive definiteness of the exterior metric -/

section PosDef

variable {U : Pot2}

/-- **Coercivity of the compact metric near the center**: on a ball `|x| < r₀`, `r₀ < 1/4`, the
evaluated metric `gEv` is symmetric and positive definite. -/
theorem exists_gEv_posDef (hU : ‖U‖ ≤ delta0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 4 ∧ ∀ x, eucR x < r₀ →
      (gEv U x)ᵀ = gEv U x ∧ (gEv U x).PosDef := by
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  refine ⟨r₀ / 2, by linarith, by linarith, fun x hx => ⟨gEv_transpose hU x, ?_⟩⟩
  exact posDef_of_near_one (gEv_transpose hU x) (hnear x (by linarith))

/-- **The exterior metric is positive definite and `V > 0`** on `|y| > R_ext`, `R_ext ≥ 4`. -/
theorem exterior_gamma_posDef (hU : ‖U‖ ≤ delta0) :
    ∃ Rext : ℝ, 4 ≤ Rext ∧ ∀ y : Fin 3 → ℝ, Rext < eucR y →
      (kelvinMetric (gEv U) y)ᵀ = kelvinMetric (gEv U) y ∧ (kelvinMetric (gEv U) y).PosDef ∧
        0 < ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) y := by
  obtain ⟨r₀, hr0, -, hnear⟩ := exists_radius U
  refine ⟨max 4 r₀⁻¹, le_max_left _ _, fun y hy => ?_⟩
  have hpos := kelvinMetric_posDef_of hU hr0 hnear ((le_max_right _ _).trans_lt hy)
  refine ⟨kelvinMetric_transpose (gEv_transpose hU _), hpos, ernstV_pos _ _⟩

end PosDef

/-! ### The twist form: closedness, smoothness, decay and monopole -/

section TwistForm

variable {U : Pot2}

/-- **The twist two-form is closed** on `‖y‖ > R_ext`. -/
theorem twistFormE3_closed (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) :
    ∃ Rext : ℝ, 4 ≤ Rext ∧ ContDiffOn ℝ 4 (twistFormE3 U) (exterior Rext) ∧
      ∀ y ∈ exterior Rext, ∀ u v w : E3,
        fderiv ℝ (twistFormE3 U) y u v w + fderiv ℝ (twistFormE3 U) y v w u +
          fderiv ℝ (twistFormE3 U) y w u v = 0 := by
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  have hD := compactData_U hU hr0 hr1 hnear
  refine ⟨max 4 r₀⁻¹, le_max_left _ _, fun y hy => ?_, fun y hy u v w => ?_⟩
  · exact ((contDiffAt_twistFormE3 hD ((le_max_right _ _).trans_lt hy)).of_le
      (by simp)).contDiffWithinAt
  · have h1 : r₀⁻¹ < eucR (WithLp.ofLp y) := by
      rw [← norm_eq_eucR_ofLp]; exact (le_max_right _ _).trans_lt hy
    have h4 : 4 < eucR (WithLp.ofLp y) := by
      rw [← norm_eq_eucR_ofLp]; exact (le_max_left _ _).trans_lt hy
    have hM : ∀ i j, DifferentiableAt ℝ (fun x => twistMat U x i j) (WithLp.ofLp y) :=
      fun i j => (contDiffAt_twistMat hD h1 i j).differentiableAt (by simp)
    have hcurl := exterior_twistForm_closed hU hlap h4 (kelvinMetric_posDef_of hU hr0 hnear h1)
    have hcurl' : pd 0 (fun x => twistMat U x 1 2) (WithLp.ofLp y) +
        pd 1 (fun x => twistMat U x 2 0) (WithLp.ofLp y) +
        pd 2 (fun x => twistMat U x 0 1) (WithLp.ofLp y) = 0 := by
      simpa [twistCurl, twistMat] using hcurl
    have h := matBil_cyclic hM (twistMat_anti U) hcurl' u v w
    rwa [WithLp.toLp_ofLp] at h

/-- **Decay of the twist form for `J₀ = 0`**: `‖F(y)‖ ≤ K ‖y‖⁻³` on `‖y‖ > R_ext`. -/
theorem twistForm_decay_J0_zero (hU : ‖U‖ ≤ delta0) (hJ0 : evalX U.2 0 = 0) :
    ∃ Rext K : ℝ, 4 ≤ Rext ∧ 0 ≤ K ∧ ∀ y : E3, Rext < ‖y‖ → ‖twistFormE3 U y‖ ≤ K / ‖y‖ ^ 3 := by
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  obtain ⟨K, hK, hdec⟩ := twistForm_decay_of_J0_zero (compactData_U hU hr0 hr1 hnear) hJ0
  exact ⟨max 4 (2 / r₀), K, le_max_left _ _, hK, fun y hy =>
    hdec y ((le_max_right _ _).trans_lt hy)⟩

/-- **The `C³` shift primitive of the physical twist form** (`J₀ = 0`): on `‖y‖ > R_ext` the
exterior metric is positive definite and there is a `C³` one-form `α` with `dα = F`,
`α_y(y) = 0` and `‖α_y‖ ≤ K ‖y‖⁻²`. -/
theorem exists_C3_shift_twist (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hJ0 : evalX U.2 0 = 0) :
    ∃ Rext K : ℝ, 4 ≤ Rext ∧ 0 ≤ K ∧
      (∀ y : Fin 3 → ℝ, Rext < eucR y → (kelvinMetric (gEv U) y).PosDef) ∧
      ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 3 α (exterior Rext) ∧ ∀ y ∈ exterior Rext,
        (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = twistFormE3 U y u v) ∧ α y y = 0 ∧
        ‖α y‖ ≤ K / ‖y‖ ^ 2 := by
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  obtain ⟨K, hK, hdec⟩ := twistForm_decay_of_J0_zero (compactData_U hU hr0 hr1 hnear) hJ0
  have hinv : r₀⁻¹ < 2 / r₀ := by rw [div_eq_mul_inv]; linarith [inv_pos.2 hr0]
  set R := max 4 (2 / r₀)
  have hF := scaledClosedForm_twist hU hlap hJ0 hr0 hr1 hnear (le_max_left 4 (2 / r₀))
    (le_max_right 4 (2 / r₀)) hK hdec
  obtain ⟨α, hα, hαp⟩ := exists_C3_shift_primitive hF
  exact ⟨R, K, le_max_left _ _, hK, fun y hy =>
    kelvinMetric_posDef_of hU hr0 hnear (hinv.trans ((le_max_right _ _).trans_lt hy)), α, hα, hαp⟩

/-- **The monopole asymptotics of the twist form**: if `J 0 = J₀ • 1` and the rank-`0` current
jet is `ρ J₀`, then `|F(y)(u, v) - (-2ρJ₀) ⟨y, u × v⟩ ‖y‖⁻³| ≤ K ‖y‖⁻³ ‖u‖ ‖v‖` on
`‖y‖ > R_ext`. -/
theorem twistForm_monopole_of_J0_ne_zero (hU : ‖U‖ ≤ delta0) {ρ J₀ : ℝ}
    (hj : evalX U.2 0 • unitTensor0 = ρ • (J₀ • unitTensor0)) :
    ∃ Rext K : ℝ, 4 ≤ Rext ∧ 0 ≤ K ∧ ∀ y : E3, Rext < ‖y‖ → ∀ u v : E3,
      |twistFormE3 U y u v - (-2 * ρ * J₀) / ‖y‖ ^ 3 * triple y u v| ≤
        K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖) := by
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  obtain ⟨K, hK, hmono⟩ := twistForm_monopole (compactData_U hU hr0 hr1 hnear)
  have hc : evalX U.2 0 = ρ * J₀ := by
    rw [smul_smul] at hj
    have h : (evalX U.2 0 - ρ * J₀) • unitTensor0 = 0 := by rw [sub_smul, hj, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right unitTensor0_ne_zero)
  refine ⟨max 4 (2 / r₀), K, le_max_left _ _, hK, fun y hy u v => ?_⟩
  have h := hmono y ((le_max_right _ _).trans_lt hy) u v
  rwa [hc, show -2 * (ρ * J₀) = -2 * ρ * J₀ by ring] at h

end TwistForm

/-! ### Shift components and the twist equation in coordinates -/

section Components

/-- The coordinate map `ℝ³ → E3`. -/
noncomputable def toLpL : (Fin 3 → ℝ) →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap

theorem toLpL_apply (z : Fin 3 → ℝ) : toLpL z = WithLp.toLp 2 z := rfl

theorem toLp_mem_exterior {R : ℝ} {z : Fin 3 → ℝ} (hz : R < eucR z) :
    (WithLp.toLp 2 z : E3) ∈ exterior R := by
  show R < ‖(WithLp.toLp 2 z : E3)‖
  rw [norm_toLp_eq_eucR]; exact hz

theorem contDiffAt_shiftComp {α : E3 → E3 →L[ℝ] ℝ} {R : ℝ} (hα : ContDiffOn ℝ 3 α (exterior R))
    {z : Fin 3 → ℝ} (hz : R < eucR z) (i : Fin 3) :
    ContDiffAt ℝ 3 (fun w => shiftComp α w i) z := by
  have h1 : ContDiffAt ℝ 3 α (WithLp.toLp 2 z) :=
    hα.contDiffAt ((isOpen_exterior R).mem_nhds (toLp_mem_exterior hz))
  exact (h1.comp z toLpL.contDiff.contDiffAt).clm_apply contDiffAt_const

theorem pd_shiftComp {α : E3 → E3 →L[ℝ] ℝ} {z : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (WithLp.toLp 2 z)) (i j : Fin 3) :
    pd i (fun w => shiftComp α w j) z =
      fderiv ℝ α (WithLp.toLp 2 z) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h1 : HasFDerivAt (fun w : Fin 3 → ℝ => α (WithLp.toLp 2 w))
      ((fderiv ℝ α (WithLp.toLp 2 z)).comp toLpL) z :=
    hα.hasFDerivAt.comp z toLpL.hasFDerivAt
  have h2 := h1.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) z)
  rw [show (fun w => shiftComp α w j) =
    fun w => α (WithLp.toLp 2 w) (EuclideanSpace.single j 1) from rfl, pd_of_hasFDerivAt h2]
  simp [toLpL_apply, PiLp.toLp_single]

theorem matBil_single (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    matBil A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = A i j := by
  simp [matBil_apply, PiLp.single_apply, Finset.sum_ite_eq']

/-- **The twist equation in coordinates**: `∂ᵢαⱼ - ∂ⱼαᵢ = F_{ij}` for the components
`αᵢ = α(eᵢ)` of a primitive of the twist two-form. -/
theorem shiftComp_twist {U : Pot2} {α : E3 → E3 →L[ℝ] ℝ} {z : Fin 3 → ℝ}
    (hα : DifferentiableAt ℝ α (WithLp.toLp 2 z))
    (hd : ∀ u v, fderiv ℝ α (WithLp.toLp 2 z) u v - fderiv ℝ α (WithLp.toLp 2 z) v u =
      twistFormE3 U (WithLp.toLp 2 z) u v) (i j : Fin 3) :
    pd i (fun w => shiftComp α w j) z - pd j (fun w => shiftComp α w i) z =
      twistComp (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹)
        (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)))
        (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) z i j := by
  rw [pd_shiftComp hα, pd_shiftComp hα, hd, twistFormE3, WithLp.ofLp_toLp, matBil_single]
  rfl

theorem norm_shiftComp_le {α : E3 → E3 →L[ℝ] ℝ} (z : Fin 3 → ℝ) (i : Fin 3) :
    |shiftComp α z i| ≤ ‖α (WithLp.toLp 2 z)‖ := by
  have h := (α (WithLp.toLp 2 z)).le_opNorm (EuclideanSpace.single i 1)
  rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

end Components

/-! ### Asymptotic flatness -/

section AsymptoticFlatness

theorem abs_one_apply_le (i a : Fin 3) : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i a| ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem abs_reflMat_le (y : Fin 3 → ℝ) (i a : Fin 3) : |reflMat y i a| ≤ 3 := by
  have hb : |y i * y a| ≤ radS y := by
    rw [abs_mul, ← eucR_sq]
    have h1 := abs_le_eucR y i
    have h2 := abs_le_eucR y a
    nlinarith [abs_nonneg (y i), abs_nonneg (y a)]
  simp only [reflMat, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have h1 := abs_one_apply_le i a
  have h2 : |2 * (radS y)⁻¹ * (y i * y a)| ≤ 2 := by
    rcases eq_or_ne (radS y) 0 with h | h
    · simp [h]
    · have hr : 0 < radS y := lt_of_le_of_ne (radS_nonneg y) (Ne.symm h)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_inv, abs_of_pos hr]
      calc 2 * (radS y)⁻¹ * |y i * y a| ≤ 2 * (radS y)⁻¹ * radS y := by gcongr
        _ = 2 := by field_simp
  calc |(1 : Matrix (Fin 3) (Fin 3) ℝ) i a - 2 * (radS y)⁻¹ * (y i * y a)| ≤
      |(1 : Matrix (Fin 3) (Fin 3) ℝ) i a| + |2 * (radS y)⁻¹ * (y i * y a)| := abs_sub _ _
    _ ≤ 3 := by linarith

theorem kelvinMetric_sub_one {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}
    (hy : radS y ≠ 0) : kelvinMetric g y - 1 = reflMat y * (g (kelvin y) - 1) * reflMat y := by
  rw [kelvinMetric, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, reflMat_mul_self hy]

theorem abs_conj_reflMat_le (y : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    |(reflMat y * A * reflMat y) i j| ≤ ∑ b, (∑ a, 3 * |A a b|) * 3 := by
  simp only [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  refine mul_le_mul ?_ (abs_reflMat_le y b j) (abs_nonneg _)
    (Finset.sum_nonneg fun a _ => by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_reflMat_le y i a) (abs_nonneg _)

/-- **`γ → I` at infinity** whenever `g(y/|y|²) → I`. -/
theorem tendsto_kelvinMetric {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : Tendsto (fun y => g (kelvin y)) (comap eucR atTop) (𝓝 1)) :
    Tendsto (kelvinMetric g) (comap eucR atTop) (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [← tendsto_sub_nhds_zero_iff]
  have hA : ∀ a b, Tendsto (fun y => |g (kelvin y) a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b|)
      (comap eucR atTop) (𝓝 0) := fun a b => by
    have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hg a) b
    have h2 := (h1.sub_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) a b)).abs
    simpa using h2
  have hB : Tendsto (fun y => ∑ b, (∑ a, 3 * |g (kelvin y) a b -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) a b|) * 3) (comap eucR atTop) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun b _ =>
      (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun a _ => (hA a b).const_mul 3).mul_const 3
    simpa using this
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_eucR_gt 0] with y hy
  have hy0 := radS_ne_zero_of_eucR_pos hy
  rw [Real.norm_eq_abs]
  have e : kelvinMetric g y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j =
      (reflMat y * (g (kelvin y) - 1) * reflMat y) i j := by
    rw [← kelvinMetric_sub_one hy0]; rfl
  rw [e]
  simpa [Matrix.sub_apply] using abs_conj_reflMat_le y (g (kelvin y) - 1) i j

theorem tendsto_gEv_kelvin {U : Pot2} :
    Tendsto (fun y => gEv U (kelvin y)) (comap eucR atTop) (𝓝 1) := by
  have hc : ContinuousAt (gEv U) 0 :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      continuousAt_evalX_zero (gm (aFix U) i j)
  have h := hc.tendsto.comp tendsto_kelvin
  rwa [gEv_zero] at h

theorem tendsto_shiftComp {α : E3 → E3 →L[ℝ] ℝ} {Rext K : ℝ}
    (hdec : ∀ y : Fin 3 → ℝ, Rext < eucR y → ∀ i, |shiftComp α y i| ≤ K / eucR y ^ 2)
    (i : Fin 3) : Tendsto (fun y => shiftComp α y i) (comap eucR atTop) (𝓝 0) := by
  have hK : Tendsto (fun y => K * (eucR y)⁻¹ ^ 2) (comap eucR atTop) (𝓝 0) := by
    simpa using (tendsto_inv_eucR.pow 2).const_mul K
  refine squeeze_zero_norm' ?_ hK
  filter_upwards [eventually_eucR_gt Rext] with y hy
  rw [Real.norm_eq_abs, inv_pow, ← div_eq_mul_inv]
  exact hdec y hy i

end AsymptoticFlatness

/-! ### The four-dimensional vacuum theorem -/

section Vacuum

/-- **The explicit exterior stationary metric** `g₄ = -V (dt + α)² + V⁻¹ γ` of the prescribed-moment
solution `U` with shift one-form `α`, as a field on `ℝ × ℝ³` (`p = (t, y)`). -/
noncomputable def vacuumMetric4 (U : Pot2) (α : E3 → E3 →L[ℝ] ℝ) :
    (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  stat4 (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) (shiftComp α) (kelvinMetric (gEv U))

theorem tendsto_ernstVf {U : Pot2} :
    Tendsto (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) (comap eucR atTop) (𝓝 1) := by
  have h := (continuous_ernstV.tendsto (0, 0)).comp
    ((tendsto_kelvinPot (continuousAt_evalX_zero U.1)).prodMk_nhds
      (tendsto_kelvinPot (continuousAt_evalX_zero U.2)))
  rw [ernstV_zero] at h
  refine h.congr fun y => ?_
  simp only [Function.comp_apply, ernstVf, kelvinErnstY, ernstY, kelvinPot, sqrt_sqR_kelvin]
  simp

/-- **Asymptotic flatness**: `g₄(t, y) → η₄ = diag(-1, 1, 1, 1)` as `|y| → ∞`. -/
theorem tendsto_vacuumMetric4 {U : Pot2} {α : E3 → E3 →L[ℝ] ℝ} {Rext K : ℝ}
    (hdec : ∀ y : Fin 3 → ℝ, Rext < eucR y → ∀ i, |shiftComp α y i| ≤ K / eucR y ^ 2) :
    Tendsto (vacuumMetric4 U α) (comap (fun p => eucR (spat p)) atTop) (𝓝 eta4) := by
  have hV := tendsto_ernstVf (U := U)
  have hγ := tendsto_kelvinMetric (tendsto_gEv_kelvin (U := U))
  have hα := tendsto_shiftComp hdec
  have hF : Tendsto (fun y => stationaryMetric4D (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) y)
      (shiftComp α y) (kelvinMetric (gEv U) y)) (comap eucR atTop) (𝓝 eta4) := by
    refine tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun ν => ?_
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · simp only [stationaryMetric4D_zero_zero, eta4, blk4_zero_zero]; exact hV.neg
    · simp only [stationaryMetric4D_zero_succ, eta4, blk4_zero_succ, Pi.zero_apply]
      simpa using hV.neg.mul (hα j)
    · simp only [stationaryMetric4D_succ_zero, eta4, blk4_succ_zero, Pi.zero_apply]
      simpa using hV.neg.mul (hα i)
    · simp only [stationaryMetric4D_succ_succ, eta4, blk4_succ_succ]
      have h := ((hV.inv₀ one_ne_zero).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hγ i) j)).sub
        ((hV.mul (hα i)).mul (hα j))
      simpa using h
  have hs : Tendsto spat (comap (fun p => eucR (spat p)) atTop) (comap eucR atTop) :=
    tendsto_comap_iff.2 tendsto_comap
  exact hF.comp hs

/-- **Prescribed moments give a four-dimensional vacuum end.** For every STF pair `(M, J)` of
factorial class with `J₀ = 0` (any mass `M₀`, including `M₀ = 0`) there are a dilation `ρ > 0`,
the prescribed-moment potential pair `U` (rescaled Geroch–Hansen moments `ρⁿ⁺¹ (Mₙ, Jₙ)`), a radius
`R_ext > 0` and a `C³` shift one-form `α` such that the explicit metric
`g₄ = -V (dt + α)² + V⁻¹ γ` on `{(t, y) : |y| > R_ext}`:

* is **Ricci flat**: `Ric(g₄)_{μν} = 0` for all `μ, ν`, with the literal matrix inverse;
* is symmetric and Lorentzian (`det g₄ < 0`, `g₀₀ = -V < 0`, positive definite `γ`);
* is stationary: `g₄(t, y)` does not depend on `t`;
* is asymptotically flat: `g₄ → η₄`, `V → 1`, `|α| ≤ K |y|⁻²`, and `|y| Z_M → c` with
  `c = ρ M₀` (the ADM mass), where `dα = F` with `α_y(y) = 0`. -/
theorem prescribed_moments_4d_vacuum {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
      ∃ Rext K : ℝ, 0 < Rext ∧ 0 ≤ K ∧ ∃ α : E3 → E3 →L[ℝ] ℝ,
        ContDiffOn ℝ 3 α (exterior Rext) ∧
        (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) μ ν p = 0) ∧
          (vacuumMetric4 U α p)ᵀ = vacuumMetric4 U α p ∧
          IsLorentzian (vacuumMetric4 U α p) ∧ (vacuumMetric4 U α p).det < 0 ∧
          vacuumMetric4 U α p 0 0 < 0 ∧ (kelvinMetric (gEv U) (spat p)).PosDef ∧
          ∀ q : Fin 4 → ℝ, spat q = spat p → vacuumMetric4 U α q = vacuumMetric4 U α p) ∧
        (∀ y ∈ exterior Rext,
          (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = twistFormE3 U y u v) ∧
          α y y = 0 ∧ ‖α y‖ ≤ K / ‖y‖ ^ 2) ∧
        (∀ y : Fin 3 → ℝ, Rext < eucR y → ∀ i, |shiftComp α y i| ≤ K / eucR y ^ 2) ∧
        Tendsto (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) (comap eucR atTop) (𝓝 1) ∧
        Tendsto (vacuumMetric4 U α) (comap (fun p => eucR (spat p)) atTop) (𝓝 eta4) ∧
        ∃ c : ℝ, c • unitTensor0 = ρ • M 0 ∧
          Tendsto (fun y => eucR y * kelvinPot (evalX U.1) y) (comap eucR atTop) (𝓝 c) := by
  obtain ⟨ρ, hρ, U, hU, -, -, hjM, hjJ, hlap, -, -⟩ :=
    prescribed_moments_einsteinErnst hM hJ hFM hFJ
  have hJz : evalX U.2 0 = 0 := by
    have h := evalX_zero_of_rank_zero_jet (hjJ 0)
    rw [hJ0, smul_zero] at h
    exact (smul_eq_zero.mp h).resolve_right unitTensor0_ne_zero
  obtain ⟨Rext, K, hR4, hK, hpos, α, hα, hαp⟩ := exists_C3_shift_twist hU hlap hJz
  set V := ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) with hVdef
  set γ := kelvinMetric (gEv U) with hγdef
  set γi := kelvinInv fun x => (gEv U x)⁻¹ with hγidef
  have hpt : ∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
      (∀ μ ν, ricci (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) μ ν p = 0) ∧
      (vacuumMetric4 U α p)ᵀ = vacuumMetric4 U α p ∧
      IsLorentzian (vacuumMetric4 U α p) ∧ (vacuumMetric4 U α p).det < 0 ∧
      vacuumMetric4 U α p 0 0 < 0 ∧ (kelvinMetric (gEv U) (spat p)).PosDef ∧
      ∀ q : Fin 4 → ℝ, spat q = spat p → vacuumMetric4 U α q = vacuumMetric4 U α p := by
    intro p hp
    have hy4 : 4 < eucR (spat p) := hR4.trans_lt hp
    have hγp := hpos _ hp
    have hγs : (γ (spat p))ᵀ = γ (spat p) := kelvinMetric_transpose (gEv_transpose hU _)
    have hopen : IsOpen {z : Fin 3 → ℝ | Rext < eucR z} :=
      isOpen_lt continuous_const continuous_eucR
    have hnear : ∀ᶠ z in 𝓝 (spat p), Rext < eucR z := hopen.mem_nhds hp
    -- the twist equation near `y`
    have htw : ∀ᶠ z in 𝓝 (spat p), ∀ i j, pd i (fun w => shiftComp α w j) z -
        pd j (fun w => shiftComp α w i) z = twistComp γ γi V
          (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) z i j := by
      filter_upwards [hnear] with z hz
      have hz' := toLp_mem_exterior hz
      have hαd : DifferentiableAt ℝ α (WithLp.toLp 2 z) :=
        (hα.contDiffAt ((isOpen_exterior Rext).mem_nhds hz')).differentiableAt (by simp)
      exact fun i j => shiftComp_twist hαd (hαp _ hz').1 i j
    have hαc : ∀ i, ContDiffAt ℝ 3 (fun z => shiftComp α z i) (spat p) := fun i =>
      contDiffAt_shiftComp hα hp i
    have hric := exterior_ricci4D_eq_zero hU hlap hy4 hγp hαc htw
    -- the literal inverse agrees with `stat4Inv` near `p`
    have hinv : stat4Inv V (shiftComp α) γi =ᶠ[𝓝 p] fun q => (vacuumMetric4 U α q)⁻¹ := by
      have hC := metricC3_kelvin_gEv hU hy4
      filter_upwards [eventually_spat hC.inv] with q hq
      have hmul := stationaryMetric4D_mul_inv (V := V (spat q)) (α := shiftComp α (spat q))
        (ernstV_pos _ _).ne' hq
      exact (Matrix.inv_eq_right_inv hmul).symm
    obtain ⟨hL, hdet, -⟩ := stationaryMetric4D_lorentzian (α := shiftComp α (spat p))
      (ernstV_pos (kelvinErnstY (evalX U.1) (evalX U.2) (spat p) 0)
        (kelvinErnstY (evalX U.1) (evalX U.2) (spat p) 1)) hγp
    refine ⟨fun μ ν => ?_, stationaryMetric4D_transpose hγs, hL, hdet, ?_, hγp,
      fun q hq => by simp only [vacuumMetric4, stat4, hq]⟩
    · rw [← ricci_congr EventuallyEq.rfl hinv]; exact hric μ ν
    · show -V (spat p) < 0
      exact neg_lt_zero.2 (ernstV_pos _ _)
  have hdec : ∀ y : Fin 3 → ℝ, Rext < eucR y → ∀ i, |shiftComp α y i| ≤ K / eucR y ^ 2 :=
    fun y hy i => by
      have h := (hαp _ (toLp_mem_exterior hy)).2.2
      rw [norm_toLp_eq_eucR] at h
      exact (norm_shiftComp_le y i).trans h
  exact ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, K, by linarith, hK, α, hα, hpt, hαp, hdec,
    tendsto_ernstVf, tendsto_vacuumMetric4 hdec, evalX U.1 0,
    by simpa using evalX_zero_of_rank_zero_jet (hjM 0),
    tendsto_eucR_mul_kelvinPot (continuousAt_evalX_zero U.1)⟩

/-- **The NUT obstruction for prescribed moments.** For every STF pair of factorial class with
`J₀ ≠ 0`, the twist form of the prescribed-moment solution is `-2ρJ₀` times the Dirac monopole form
up to `O(|y|⁻³)`, and on no exterior region `{‖y‖ > R₀}`, `R₀ ≥ R_ext`, is there a `C¹` shift
one-form with `dα = F`. -/
theorem prescribed_moments_nut_obstruction {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) {J₀ : ℝ}
    (hJ0 : J 0 = J₀ • unitTensor0) (hJ0' : J₀ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
      ∃ Rext K : ℝ, 0 < Rext ∧ 0 ≤ K ∧
        (∀ y : E3, Rext < ‖y‖ → ∀ u v : E3,
          |twistFormE3 U y u v - (-2 * ρ * J₀) / ‖y‖ ^ 3 * triple y u v| ≤
            K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) ∧
        ∀ R₀ : ℝ, Rext ≤ R₀ → ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α (exterior R₀) ∧
          ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = twistFormE3 U y u v := by
  obtain ⟨ρ, hρ, U, hU, -, -, hjM, hjJ, -, -, -⟩ :=
    prescribed_moments_einsteinErnst hM hJ hFM hFJ
  have hj : evalX U.2 0 • unitTensor0 = ρ • (J₀ • unitTensor0) := by
    have h := evalX_zero_of_rank_zero_jet (hjJ 0)
    rw [hJ0] at h
    simpa using h
  obtain ⟨Rext, K, hR4, hK, hmono⟩ := twistForm_monopole_of_J0_ne_zero hU hj
  refine ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, K, by linarith, hK, hmono, fun R₀ hR₀ => ?_⟩
  have hc : -2 * ρ * J₀ ≠ 0 := by
    have := hρ.ne'
    positivity
  exact nut_flux_obstruction hc hK fun y hy u v => hmono y (hR₀.trans_lt hy) u v

end Vacuum

/-! ### Non-vacuity -/

section Witnesses

theorem pot_fst_ne_zero_of_jet {ρ : ℝ} (hρ : 0 < ρ) {U : Pot2} {n : ℕ} {T : Tensor n}
    (hT : T ≠ 0) (h : stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • T) : U.1 ≠ 0 := by
  intro h0
  rw [h0, show jetAtZero n (0 : XSpace 2) = 0 from map_zero (jetL 2 n), map_zero] at h
  exact hT ((smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hρ.ne'))

theorem pot_snd_ne_zero_of_jet {ρ : ℝ} (hρ : 0 < ρ) {U : Pot2} {n : ℕ} {T : Tensor n}
    (hT : T ≠ 0) (h : stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • T) : U.2 ≠ 0 := by
  intro h0
  rw [h0, show jetAtZero n (0 : XSpace 2) = 0 from map_zero (jetL 2 n), map_zero] at h
  exact hT ((smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hρ.ne'))

/-- **Non-vacuity: Kerr** (`M₀ = 1`, `a = 1/2`). The four-dimensional vacuum theorem applies to the
moments `Mₙ^{Kerr}(1/2)`, `Jₙ^{Kerr}(1/2)`, with nonzero potentials `u_M`, `u_J`
(`u_M(0) = ρ ≠ 0`, nonzero spin dipole). -/
theorem kerr_4d_vacuum_witness :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧ U.1 ≠ 0 ∧ U.2 ≠ 0 ∧ evalX U.1 0 = ρ ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • kerrMm 1 (1 / 2) n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • kerrJm 1 (1 / 2) n) ∧
      ∃ Rext : ℝ, 0 < Rext ∧ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 3 α (exterior Rext) ∧
        ∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (vacuumMetric4 U α p) ∧ (vacuumMetric4 U α p).det < 0 := by
  have ha : (1 / 2 : ℝ) ≠ 0 := by norm_num
  obtain ⟨hM0, hJ0, -, hJ1⟩ := kerr_centered (1 / 2) ha
  have hM : ∀ n, kerrMm 1 (1 / 2) n ∈ stf n := fun n => (stf n).smul_mem _ (kerr_mem_stf _ n).1
  have hJ : ∀ n, kerrJm 1 (1 / 2) n ∈ stf n := fun n => (stf n).smul_mem _ (kerr_mem_stf _ n).2
  have hFM : FactorialClass (kerrMm 1 (1 / 2)) := factorialClass_smul 1 (factorialClass_kerr _).1
  have hFJ : FactorialClass (kerrJm 1 (1 / 2)) := factorialClass_smul 1 (factorialClass_kerr _).2
  have hJm0 : kerrJm 1 (1 / 2) 0 = 0 := by rw [kerrJm, hJ0, smul_zero]
  have hMm0 : kerrMm 1 (1 / 2) 0 = unitTensor0 := by rw [kerrMm, hM0, one_smul]
  have hJm1 : kerrJm 1 (1 / 2) 1 ≠ 0 := by rw [kerrJm, one_smul]; exact hJ1
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, K, hR, -, α, hα, hpt, -⟩ :=
    prescribed_moments_4d_vacuum hM hJ hFM hFJ hJm0
  have hU1 : evalX U.1 0 = ρ := by
    have h := evalX_zero_of_rank_zero_jet (hjM 0)
    rw [hMm0, pow_one] at h
    have h' : (evalX U.1 0 - ρ) • unitTensor0 = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right unitTensor0_ne_zero)
  refine ⟨ρ, hρ, U, hU, pot_fst_ne_zero_of_jet hρ (hMm0 ▸ unitTensor0_ne_zero) (hjM 0),
    pot_snd_ne_zero_of_jet hρ hJm1 (hjJ 1), hU1, hjM, hjJ, Rext, hR, α, hα, fun p hp => ?_⟩
  obtain ⟨h1, -, h3, h4, -⟩ := hpt p hp
  exact ⟨h1, h3, h4⟩

/-- **Non-vacuity at zero mass: orthogonal dipoles** (`M₀ = J₀ = 0`, `M₁ = e₀`, `J₁ = e₁`). The
four-dimensional vacuum theorem applies with nonzero potentials `u_M`, `u_J`. -/
theorem zero_mass_dipole_4d_vacuum_witness :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧ U.1 ≠ 0 ∧ U.2 ≠ 0 ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • dipoleM n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • dipoleJ n) ∧
      ∃ Rext : ℝ, 0 < Rext ∧ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 3 α (exterior Rext) ∧
        ∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (vacuumMetric4 U α p) ∧ (vacuumMetric4 U α p).det < 0 := by
  obtain ⟨hM, hJ, hFM, hFJ, -, hJ0, hM1, hJ1, -⟩ := zero_mass_orthogonal_dipole_witness
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, K, hR, -, α, hα, hpt, -⟩ :=
    prescribed_moments_4d_vacuum hM hJ hFM hFJ hJ0
  refine ⟨ρ, hρ, U, hU, pot_fst_ne_zero_of_jet hρ hM1 (hjM 1),
    pot_snd_ne_zero_of_jet hρ hJ1 (hjJ 1), hjM, hjJ, Rext, hR, α, hα, fun p hp => ?_⟩
  obtain ⟨h1, -, h3, h4, -⟩ := hpt p hp
  exact ⟨h1, h3, h4⟩

end Witnesses

end StationaryEnds
