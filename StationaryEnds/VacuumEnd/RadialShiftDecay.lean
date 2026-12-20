module

public import StationaryEnds.VacuumEnd.SmoothFalloff

/-!
# Smooth decay of the stationary shift in radial gauge

The exterior equations determine the one-form. Differentiate `α(y)y = 0` in
a transverse direction, use `dα = F`, then integrate the derivative of
`s⁻¹ α(y/s)` from zero to one. The missing endpoint is fixed by the decay of
the one-form. The compactified twist then supplies all derivative bounds.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Set MeasureTheory
open scoped ContDiff

set_option maxSynthPendingDepth 6

section Radial

variable {α : E3 → E3 →L[ℝ] ℝ} {F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R K : ℝ}

/-- Reconstruction of the full radial derivative from the exterior derivative. -/
theorem radial_equation (hα : ContDiffOn ℝ 1 α (exterior R))
    (hself : ∀ y ∈ exterior R, α y y = 0)
    (hF : ∀ y ∈ exterior R, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v)
    {x : E3} (hx : x ∈ exterior R) (v : E3) :
    fderiv ℝ α x x v + α x v = F x x v := by
  have hO := (isOpen_exterior R).mem_nhds hx
  have hd := ((hα.contDiffAt hO).differentiableAt one_ne_zero).hasFDerivAt
  have hz : HasFDerivAt (fun y => α y y) (0 : E3 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (eventually_of_mem hO hself)
  have h := congrArg (fun L : E3 →L[ℝ] ℝ => L v) ((hd.clm_apply (hasFDerivAt_id x)).unique hz)
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, id_eq, _root_.zero_apply] at h
  linarith [hF x hx x v]

/-- Radial transport in the reciprocal parameter. -/
theorem radial_deriv (hα : ContDiffOn ℝ 1 α (exterior R))
    (hself : ∀ y ∈ exterior R, α y y = 0)
    (hF : ∀ y ∈ exterior R, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v)
    {y : E3} (hy : y ∈ exterior R) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => t⁻¹ • α (t⁻¹ • y)) ((-(s ^ 3)⁻¹) • F (s⁻¹ • y) y) s := by
  have hz := ScaledClosedForm.inv_smul_mem hy hs
  have hs0 := hs.1.ne'
  have hd := ((hα.contDiffAt ((isOpen_exterior R).mem_nhds hz)).differentiableAt
    one_ne_zero).hasFDerivAt
  have h0 : HasDerivAt (fun t : ℝ => t⁻¹ • y) ((-(s ^ 2)⁻¹) • y) s := by
    simpa using (hasDerivAt_inv hs0).smul_const y
  have h1 := (hasDerivAt_inv hs0).smul (hd.comp_hasDerivAt s h0)
  refine h1.congr_deriv ?_
  ext v
  have h := radial_equation hα hself hF hz v
  simp only [Function.comp_apply, map_smul, _root_.smul_apply, _root_.add_apply,
    smul_eq_mul] at h ⊢
  linear_combination (-(s ^ 2)⁻¹) * h

/-- The reciprocal radial integral has no free endpoint term at infinity. -/
theorem radial_primitive (hR : 0 < R) (hα : ContDiffOn ℝ 1 α (exterior R))
    (hself : ∀ y ∈ exterior R, α y y = 0)
    (hF : ∀ y ∈ exterior R, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v)
    (hb : ∀ y ∈ exterior R, ‖α y‖ ≤ K / ‖y‖ ^ 2)
    {y : E3} (hy : y ∈ exterior R) {G : ℝ → E3 →L[ℝ] ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hrep : ∀ s ∈ Ioo (0 : ℝ) 1, G s = (-(s ^ 3)⁻¹) • F (s⁻¹ • y) y) :
    α y = ∫ s in Ioc (0 : ℝ) 1, G s := by
  let g := fun s : ℝ => s⁻¹ • α (s⁻¹ • y)
  have hg : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g (G s) s := fun s hs => by
    rw [hrep s hs]
    exact radial_deriv hα hself hF hy ⟨hs.1, hs.2.le⟩
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hy0 := hR.trans (show R < ‖y‖ from hy)
    have ht : Tendsto (fun s : ℝ => s * (K / ‖y‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => s * (K / ‖y‖ ^ 2)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
    have h := hb _ (ScaledClosedForm.inv_smul_mem hy ⟨hs.1, hs.2.le⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs.1] at h
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs.1]
    calc
      _ ≤ s⁻¹ * (K / (s⁻¹ * ‖y‖) ^ 2) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hs.1).le
      _ = _ := by have : 0 < s := hs.1; field_simp
  have h1 : Tendsto g (𝓝[<] 1) (𝓝 (α y)) := by
    have ht := (radial_deriv hα hself hF hy ⟨one_pos, le_rfl⟩).continuousAt.tendsto
    simpa only [inv_one, one_smul, g] using ht.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hg
    (hG.intervalIntegrable_of_Icc zero_le_one) hlim h1
  rwa [intervalIntegral.integral_of_le zero_le_one, sub_zero, eq_comm] at hftc

end Radial


section Physical

open XSpace

variable {U : Pot2} {r₀ ρ R K : ℝ} {α : E3 → E3 →L[ℝ] ℝ}

private noncomputable def shiftIntegrand (ρ : ℝ) (U : Pot2) (q : ℝ × (Fin 3 → ℝ))
    (s : ℝ) : E3 →L[ℝ] ℝ :=
  (ρ ^ 2)⁻¹ • matBil (twMatSc U (w2Sc (evalX U.1) (evalX U.2))
    (s * q.1 / ρ, q.2)) (toLpL q.2)

private theorem rescale_mem (hρ : 0 < ρ) {q : ℝ × (Fin 3 → ℝ)} {r : ℝ}
    (hr : r ≤ ρ * r₀) (hq : q ∈ scDom r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s * q.1 / ρ, q.2) ∈ scDom r₀ := by
  show |s * q.1 / ρ| < r₀ * eucR q.2
  rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ, abs_mul, abs_of_nonneg hs.1]
  calc
    _ ≤ |q.1| := mul_le_of_le_one_left (abs_nonneg _) hs.2
    _ < r * eucR q.2 := hq
    _ ≤ ρ * r₀ * eucR q.2 := mul_le_mul_of_nonneg_right hr (eucR_nonneg _)
    _ = _ := by ring

private theorem smooth_shiftIntegrand (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hρ : 0 < ρ) {r : ℝ} (hr₀ : r ≤ ρ * r₀) :
    ContDiffOn ℝ ∞ (Function.uncurry (shiftIntegrand ρ U)) (scDom r ×ˢ Icc 0 1) := by
  intro p hP
  have hq := rescale_mem hρ hr₀ hP.1 hP.2
  have hd := contDiffAt_twMatSc hD hq (contDiffAt_w2Sc hD hq)
  have hc : ContDiffAt ℝ ∞
      (fun p : (ℝ × (Fin 3 → ℝ)) × ℝ => (p.2 * p.1.1 / ρ, p.1.2)) p := by fun_prop
  exact (((hd.comp p hc).clm_apply (toLpL.contDiff.contDiffAt.comp p
    (contDiffAt_snd.comp p contDiffAt_fst))).const_smul ((ρ ^ 2)⁻¹)).contDiffWithinAt

private theorem shiftIntegrand_eq (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hJ : evalX U.2 0 = 0) (hρ : 0 < ρ)
    {r : ℝ} (hr₀ : r ≤ ρ * r₀) {μ : ℝ} (hμ : 0 < μ) {z : Fin 3 → ℝ}
    (hz : (μ, z) ∈ scDom r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    μ ^ 2 • shiftIntegrand ρ U (μ, z) s =
      (-(s ^ 3)⁻¹) • undilTwistPaper ρ U (s⁻¹ • μ⁻¹ • toLpL z) (μ⁻¹ • toLpL z) := by
  have hs0 : 0 < s := hs.1
  have hq := rescale_mem hρ hr₀ hz (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1.le, hs.2.le⟩)
  have hsc := twistMat_scale_w2 hD hJ hq (div_pos (mul_pos hs0 hμ) hρ)
  have heq : ρ • s⁻¹ • μ⁻¹ • toLpL z = (s * μ / ρ)⁻¹ • toLpL z := by
    simp only [smul_smul]
    congr 1
    field_simp
  rw [undilTwistPaper_eq U hρ, twistFormPaper_eq_neg, heq, twistFormE3, WithLp.ofLp_smul,
    toLpL_apply, WithLp.ofLp_toLp]
  simp only at hsc
  rw [hsc, matBil_smul]
  ext v
  simp only [shiftIntegrand, toLpL_apply, _root_.smul_apply, _root_.neg_apply,
    map_smul, smul_eq_mul]
  field_simp

private theorem slice_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : X → ℝ → Y} {S : Set X}
    (hG : ContinuousOn (Function.uncurry G) (S ×ˢ Icc 0 1)) {x : X} (hx : x ∈ S) :
    ContinuousOn (G x) (Icc 0 1) := by
  have hc : Continuous (fun s : ℝ => (x, s)) := continuous_const.prodMk continuous_id
  exact hG.comp hc.continuousOn fun _ hs => ⟨hx, hs⟩

/-- The gauge condition and `dα = -V⁻² ⋆_γ dω` upgrade the shift on the *same*
end to smooth `O(|y|⁻²)` decay, including all Cartesian derivatives. -/
theorem scaled_radial_shift (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hJ : evalX U.2 0 = 0) (hρ : 0 < ρ) (hR : 0 < R)
    (hα : ContDiffOn ℝ 1 α (exterior R))
    (hp : ∀ y ∈ exterior R,
      (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v) ∧
      α y y = 0 ∧ ‖α y‖ ≤ K / ‖y‖ ^ 2) : Scaled 2 α := by
  let r := min (ρ * r₀) R⁻¹
  have hr : 0 < r := lt_min (mul_pos hρ hD.pos) (inv_pos.mpr hR)
  have hr₀ : r ≤ ρ * r₀ := min_le_left _ _
  have hsmooth := smooth_shiftIntegrand hD hρ hr₀
  have hInt := ContDiffOn.parametric_integral (μ := volume) (n := ⊤) (𝕜 := ℝ)
    (f := shiftIntegrand ρ U) (u := scDom r) (s₀ := Ioc (0 : ℝ) 1) (isOpen_scDom r)
    isCompact_Icc Ioc_subset_Icc_self hsmooth (by simp)
  refine ⟨r, _, hr, hInt, fun μ hμ z hz => ?_⟩
  have hy : μ⁻¹ • toLpL z ∈ exterior R := by
    show R < ‖μ⁻¹ • toLpL z‖
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hμ, toLpL_apply,
      norm_toLp_eq_eucR, lt_inv_mul_iff₀ hμ]
    have h : |μ| < r * eucR z := hz
    rw [abs_of_pos hμ] at h
    have h' := h.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (eucR_nonneg z))
    rwa [lt_inv_mul_iff₀ hR, mul_comm] at h'
  have hc := slice_continuous hsmooth.continuousOn hz
  rw [← MeasureTheory.integral_smul]
  refine radial_primitive (F := undilTwistPaper ρ U)
    (G := fun s => μ ^ 2 • shiftIntegrand ρ U (μ, z) s) hR hα
    (fun y hy => (hp y hy).2.1) (fun y hy => (hp y hy).1)
    (fun y hy => (hp y hy).2.2) hy (hc.const_smul (μ ^ 2)) ?_
  intro s hs
  exact shiftIntegrand_eq hD hJ hρ hr₀ hμ hz hs

end Physical

end StationaryEnds.ADM
