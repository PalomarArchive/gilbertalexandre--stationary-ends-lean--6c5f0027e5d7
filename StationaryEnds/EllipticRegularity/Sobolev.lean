module

public import StationaryEnds.EllipticRegularity.Caccioppoli

/-!
# The Sobolev embedding `H²(ℝ³) ↪ L^∞(ℝ³)`

For a smooth compactly supported `v` on `ℝ³`, Fourier inversion, Cauchy–Schwarz against the
weight `w(ξ) = 1 + 4π²|ξ|²` and Plancherel give
`|v(x)|² ≤ (∫ w⁻²) ‖v - Δv‖²_{L²} ≤ C (‖v‖²_{L²} + ‖Δv‖²_{L²})`,
since `∫_{ℝ³} (1 + |ξ|²)⁻² dξ < ∞` (`sobolev_sq_le`).
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric SchwartzMap FourierTransform
open scoped ContDiff LineDeriv

/-! ### Complexification -/

theorem IsTest.ofReal_compact {v : R3 → ℝ} (hv : IsTest v) :
    HasCompactSupport (fun x => (v x : ℂ)) :=
  hv.compact.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

theorem IsTest.ofReal_smooth {v : R3 → ℝ} (hv : IsTest v) :
    ContDiff ℝ ∞ (fun x => (v x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hv.smooth

/-- The complexified Schwartz function `x ↦ (v x : ℂ)`. -/
noncomputable def IsTest.cplx {v : R3 → ℝ} (hv : IsTest v) : 𝓢(R3, ℂ) :=
  hv.ofReal_compact.toSchwartzMap hv.ofReal_smooth

theorem IsTest.cplx_apply {v : R3 → ℝ} (hv : IsTest v) (x : R3) : hv.cplx x = (v x : ℂ) := rfl

theorem fderiv_ofReal_apply {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (m : R3) :
    fderiv ℝ (fun y => (f y : ℂ)) x m = (fderiv ℝ f x m : ℂ) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt (x := f x)).comp x hf.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x m = _
  rw [h]
  rfl

/-- The complex coordinate line derivative on Schwartz space. -/
noncomputable def sDc (i : Fin 3) (G : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) := ∂_{ev i} G

theorem sDc_apply (i : Fin 3) (G : 𝓢(R3, ℂ)) (x : R3) : sDc i G x = fderiv ℝ G x (ev i) :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv (ev i) G x

theorem sDc_sDc_cplx {v : R3 → ℝ} (hv : IsTest v) (i : Fin 3) (x : R3) :
    sDc i (sDc i hv.cplx) x = (dd i (dd i v) x : ℂ) := by
  have hd : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ f := fun hf =>
    hf.differentiable (by simp)
  have h1 : ⇑(sDc i hv.cplx) = fun y => (dd i v y : ℂ) := by
    funext y
    rw [sDc_apply]
    exact fderiv_ofReal_apply (hd hv.smooth y) (ev i)
  rw [sDc_apply, h1]
  exact fderiv_ofReal_apply (hd (contDiff_dd hv.smooth i) x) (ev i)

/-- `H = v - Δv`, complexified. -/
noncomputable def IsTest.helm {v : R3 → ℝ} (hv : IsTest v) : 𝓢(R3, ℂ) :=
  hv.cplx - ∑ i, sDc i (sDc i hv.cplx)

theorem IsTest.helm_apply {v : R3 → ℝ} (hv : IsTest v) (x : R3) :
    hv.helm x = ((v x - lapl v x : ℝ) : ℂ) := by
  simp only [IsTest.helm, sub_apply, sum_apply, sDc_sDc_cplx,
    IsTest.cplx_apply, lapl]
  push_cast
  ring

/-! ### The Fourier weight -/

/-- The Fourier weight `w(ξ) = 1 + 4π² |ξ|²` of `1 - Δ`. -/
noncomputable def wF (ξ : R3) : ℝ := 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2

theorem wF_pos (ξ : R3) : 0 < wF ξ := by unfold wF; positivity

theorem continuous_wF_inv : Continuous fun ξ : R3 => (wF ξ)⁻¹ :=
  (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).inv₀
    fun ξ => (wF_pos ξ).ne'

theorem fourier_sDc_apply (G : 𝓢(R3, ℂ)) (i : Fin 3) (ξ : R3) :
    𝓕 (sDc i G) ξ = (2 * Real.pi * Complex.I) * ((ξ i : ℝ) : ℂ) * 𝓕 G ξ := by
  have hg : (fun ξ : R3 => inner ℝ ξ (ev i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (ev i)).hasTemperateGrowth
  rw [sDc, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg]
  simp [ev, EuclideanSpace.inner_single_right, smul_eq_mul, mul_assoc]

theorem sum_sq_coord (ξ : R3) : ∑ i, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

theorem fourier_helm_apply {v : R3 → ℝ} (hv : IsTest v) (ξ : R3) :
    𝓕 hv.helm ξ = ((wF ξ : ℝ) : ℂ) * 𝓕 hv.cplx ξ := by
  have h : 𝓕 hv.helm = 𝓕 hv.cplx - ∑ i, 𝓕 (sDc i (sDc i hv.cplx)) := by
    rw [IsTest.helm, FourierTransform.fourier_sub, FourierTransform.fourier_sum]
  rw [h, sub_apply, sum_apply]
  simp only [fourier_sDc_apply]
  have hsq : ∑ i, (2 * Real.pi * Complex.I) * ((ξ i : ℝ) : ℂ) *
      ((2 * Real.pi * Complex.I) * ((ξ i : ℝ) : ℂ) * 𝓕 hv.cplx ξ) =
      -(4 * (Real.pi : ℂ) ^ 2 * ((∑ i, (ξ i) ^ 2 : ℝ) : ℂ)) * 𝓕 hv.cplx ξ := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((ξ i : ℝ) : ℂ) ^ 2 * 𝓕 hv.cplx ξ) * hI
  rw [hsq, sum_sq_coord, wF]
  push_cast
  ring

theorem norm_fourier_cplx_eq {v : R3 → ℝ} (hv : IsTest v) (ξ : R3) :
    ‖𝓕 hv.cplx ξ‖ = (wF ξ)⁻¹ * ‖𝓕 hv.helm ξ‖ := by
  rw [fourier_helm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wF_pos ξ).le,
    ← mul_assoc, inv_mul_cancel₀ (wF_pos ξ).ne', one_mul]

/-! ### Integrability of the weight -/

theorem integrable_wF_inv_sq : Integrable (fun ξ : R3 => (wF ξ)⁻¹ ^ 2) := by
  have hfin : ((Module.finrank ℝ R3 : ℕ) : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hI := integrable_rpow_neg_one_add_norm_sq (E := R3) (μ := volume) hfin
  refine hI.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (continuous_wF_inv.pow 2).aestronglyMeasurable
  · have h1 : 1 + ‖ξ‖ ^ 2 ≤ wF ξ := by
      unfold wF
      have : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg ‖ξ‖]
    have h0 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (sq_nonneg _), show (-4 : ℝ) / 2 = -2 by norm_num,
      Real.rpow_neg h0.le, Real.rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.mpr (wF_pos ξ)).le (inv_anti₀ h0 h1) 2

/-- The Sobolev constant `∫ w⁻²`. -/
noncomputable def sobolevConst : ℝ := ∫ ξ : R3, (wF ξ)⁻¹ ^ 2

theorem sobolevConst_nonneg : 0 ≤ sobolevConst :=
  integral_nonneg fun _ => sq_nonneg _

/-! ### The embedding -/

theorem abs_le_integral_norm_fourier {v : R3 → ℝ} (hv : IsTest v) (x : R3) :
    |v x| ≤ ∫ ξ, ‖𝓕 hv.cplx ξ‖ := by
  have h1 : |v x| = ‖(𝓕⁻ (𝓕 hv.cplx)) x‖ := by
    rw [FourierPair.fourierInv_fourier_eq, IsTest.cplx_apply, Complex.norm_real,
      Real.norm_eq_abs]
  have h2 : (𝓕⁻ (𝓕 hv.cplx)) x = (𝓕 (𝓕 hv.cplx)) (-x) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    rfl
  rw [h1, h2, ← SchwartzMap.norm_toLp_one]
  exact SchwartzMap.norm_fourier_apply_le_toLp_one (𝓕 hv.cplx) (-x)

theorem integral_norm_sq_helm {v : R3 → ℝ} (hv : IsTest v) :
    ∫ ξ, ‖𝓕 hv.helm ξ‖ ^ 2 = ∫ x, (v x - lapl v x) ^ 2 := by
  rw [SchwartzMap.integral_norm_sq_fourier]
  congr 1
  funext x
  rw [IsTest.helm_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Sobolev embedding `H²(ℝ³) ↪ L^∞`** in the form `|v(x)|² ≤ C (‖v‖² + ‖Δv‖²)`. -/
theorem sobolev_sq_le {v : R3 → ℝ} (hv : IsTest v) (x : R3) :
    |v x| ^ 2 ≤ 2 * sobolevConst * ((∫ y, v y ^ 2) + ∫ y, lapl v y ^ 2) := by
  have hf : MemLp (fun ξ : R3 => (wF ξ)⁻¹) (ENNReal.ofReal 2) := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact (memLp_two_iff_integrable_sq continuous_wF_inv.aestronglyMeasurable).mpr
      integrable_wF_inv_sq
  have hg : MemLp (fun ξ : R3 => ‖𝓕 hv.helm ξ‖) (ENNReal.ofReal 2) := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact ((𝓕 hv.helm).memLp 2).norm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun ξ => (inv_pos.mpr (wF_pos ξ)).le)
    (Eventually.of_forall fun ξ => norm_nonneg _) hf hg
  simp only [Real.rpow_two] at hH
  have he : ∫ ξ, (wF ξ)⁻¹ * ‖𝓕 hv.helm ξ‖ = ∫ ξ, ‖𝓕 hv.cplx ξ‖ := by
    congr 1; funext ξ; rw [norm_fourier_cplx_eq]
  rw [he] at hH
  have hA : 0 ≤ ∫ ξ, (wF ξ)⁻¹ ^ 2 := integral_nonneg fun ξ => sq_nonneg _
  have hB : 0 ≤ ∫ ξ, ‖𝓕 hv.helm ξ‖ ^ 2 := integral_nonneg fun ξ => sq_nonneg _
  have h1 := abs_le_integral_norm_fourier hv x
  have h2 : |v x| ^ 2 ≤ (∫ ξ, (wF ξ)⁻¹ ^ 2) * ∫ ξ, ‖𝓕 hv.helm ξ‖ ^ 2 := by
    have h3 : |v x| ≤ (∫ ξ, (wF ξ)⁻¹ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ ξ, ‖𝓕 hv.helm ξ‖ ^ 2) ^ (1 / 2 : ℝ) := h1.trans hH
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h3
    calc |v x| ^ 2 ≤ (√(∫ ξ, (wF ξ)⁻¹ ^ 2) * √(∫ ξ, ‖𝓕 hv.helm ξ‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  rw [integral_norm_sq_helm] at h2
  have hv2 : Integrable (fun y => v y ^ 2) := by
    simpa [sq] using hv.integrable_of_continuous_mul hv.continuous
  have hl2 := hv.integrable_lapl_sq
  have h4 : ∫ y, (v y - lapl v y) ^ 2 ≤ ∫ y, (2 * v y ^ 2 + 2 * lapl v y ^ 2) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
      ((hv2.const_mul 2).add (hl2.const_mul 2)) (Eventually.of_forall fun y => ?_)
    nlinarith [sq_nonneg (v y + lapl v y)]
  have e := integral_add (hv2.const_mul 2) (hl2.const_mul 2)
  rw [e, integral_const_mul, integral_const_mul] at h4
  unfold sobolevConst
  nlinarith [mul_le_mul_of_nonneg_left h4 hA]

end StationaryEnds.Elliptic
