module

public import StationaryEnds.UndilatedAndADM

/-!
# Smooth decay on a stationary end

Freeze the inverse radius μ at a point of the end. The local representation
`f(w) = μ^p H(μ, μ w)` lets us differentiate in Cartesian coordinates without
differentiating a moving scale. Each derivative gains one inverse power of
radius, for every order, with constants uniform on the compact set of directions.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Set
open scoped ContDiff

set_option maxSynthPendingDepth 6

namespace ADM

/-- Limits towards spatial infinity, uniformly in direction. -/
noncomputable def infinity : Filter E3 := comap (fun y : E3 => ‖y‖) atTop

theorem eventually_gt (R : ℝ) : ∀ᶠ y in infinity, R < ‖y‖ :=
  tendsto_comap.eventually (eventually_gt_atTop R)

theorem eventually_iff {P : E3 → Prop} :
    (∀ᶠ y in infinity, P y) ↔ ∃ R : ℝ, 0 < R ∧ ∀ y, R < ‖y‖ → P y := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp h)
    refine ⟨max 1 R, lt_of_lt_of_le one_pos (le_max_left _ _), fun y hy => ?_⟩
    exact hR _ ((le_max_right _ _).trans hy.le) y rfl
  · rintro ⟨R, _, h⟩
    exact (eventually_gt R).mono h

/-- `f = O(|y|^{-p})`, uniform on the exterior of some ball. -/
def Decays {F : Type*} [NormedAddCommGroup F] (p : ℕ) (f : E3 → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in infinity, ‖f y‖ ≤ C / ‖y‖ ^ p

/-- A smooth extension of the rescaled field through inverse radius zero. -/
def Scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℕ) (f : E3 → F) : Prop :=
  ∃ (r : ℝ) (H : ℝ × (Fin 3 → ℝ) → F), 0 < r ∧ ContDiffOn ℝ ∞ H (scDom r) ∧
    ∀ μ : ℝ, 0 < μ → ∀ z, (μ, z) ∈ scDom r → f (μ⁻¹ • toLpL z) = μ ^ p • H (μ, z)

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ} {f : E3 → F}

private noncomputable def scaleMap (μ : ℝ) (w : E3) : ℝ × (Fin 3 → ℝ) := (μ, μ • ofLpL w)

private theorem local_rep {r : ℝ} {H : ℝ × (Fin 3 → ℝ) → F}
    (hf : ∀ μ : ℝ, 0 < μ → ∀ z, (μ, z) ∈ scDom r → f (μ⁻¹ • toLpL z) = μ ^ p • H (μ, z))
    {μ : ℝ} (hμ : 0 < μ) {y : E3} (hy : scaleMap μ y ∈ scDom r) :
    f =ᶠ[𝓝 y] fun w => μ ^ p • H (scaleMap μ w) := by
  have hc : Continuous (scaleMap μ) := continuous_const.prodMk (ofLpL.continuous.const_smul μ)
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((isOpen_scDom r).mem_nhds hy)] with w hw
  have h := hf μ hμ (μ • ofLpL w) hw
  simpa only [map_smul, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, toLpL_apply, ofLpL_apply,
    WithLp.toLp_ofLp, scaleMap] using h

theorem Scaled.smooth (hf : Scaled p f) : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ f y := by
  obtain ⟨r, H, hr, hH, hrep⟩ := hf
  filter_upwards [eventually_gt (2 / r)] with y hy
  rw [norm_eq_eucR_ofLp] at hy
  obtain ⟨hq, hμ, _⟩ := polar_mem hr hy
  let μ := (eucR (WithLp.ofLp y))⁻¹
  have hqs : scaleMap μ y ∈ scDom r := paramSet_subset hr hq
  have hc : ContDiffAt ℝ ∞ (scaleMap μ) y :=
    contDiffAt_const.prodMk (ofLpL.contDiff.contDiffAt.const_smul μ)
  exact (((hH.contDiffAt ((isOpen_scDom r).mem_nhds hqs)).comp y hc).const_smul
    (μ ^ p)).congr_of_eventuallyEq (local_rep hrep hμ hqs)

theorem Scaled.decays (hf : Scaled p f) : Decays p f := by
  obtain ⟨r, H, hr, hH, hrep⟩ := hf
  obtain ⟨C, hC⟩ := (isCompact_paramSet r).exists_bound_of_continuousOn
    (hH.continuousOn.mono (paramSet_subset hr))
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [eventually_gt (2 / r)] with y hy
  rw [norm_eq_eucR_ofLp] at hy ⊢
  obtain ⟨hq, hμ, _⟩ := polar_mem hr hy
  let μ := (eucR (WithLp.ofLp y))⁻¹
  have hqs : scaleMap μ y ∈ scDom r := paramSet_subset hr hq
  rw [(local_rep hrep hμ hqs).self_of_nhds, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hμ p)]
  calc
    _ ≤ μ ^ p * max C 0 := mul_le_mul_of_nonneg_left
      ((hC _ hq).trans (le_max_left _ _)) (pow_pos hμ p).le
    _ = _ := by rw [show μ = (eucR (WithLp.ofLp y))⁻¹ by rfl, inv_pow]; ring

/-- The full Fréchet derivative gains one order. -/
theorem Scaled.derivative (hf : Scaled p f) : Scaled (p + 1) (fderiv ℝ f) := by
  obtain ⟨r, H, hr, hH, hrep⟩ := hf
  let L := (0 : E3 →L[ℝ] ℝ).prod ofLpL
  refine ⟨r, fun q => (fderiv ℝ H q).comp L, hr, fun q hq => ?_, fun μ hμ z hz => ?_⟩
  · have hd := (hH.contDiffAt ((isOpen_scDom r).mem_nhds hq)).fderiv_right top_add_one_le
    exact (hd.clm_comp contDiffAt_const).contDiffWithinAt
  · let y := μ⁻¹ • toLpL z
    have hs : scaleMap μ y = (μ, z) := by
      simp [scaleMap, y, ofLpL_apply, toLpL_apply, smul_smul, mul_inv_cancel₀ hμ.ne']
    have hqs : scaleMap μ y ∈ scDom r := hs.symm ▸ hz
    have ha : HasFDerivAt (scaleMap μ) ((0 : E3 →L[ℝ] ℝ).prod (μ • ofLpL)) y :=
      (hasFDerivAt_const μ y).prodMk (ofLpL.hasFDerivAt.const_smul μ)
    have hd := (hH.contDiffAt ((isOpen_scDom r).mem_nhds hqs)).differentiableAt (by simp)
    have h : HasFDerivAt (fun w => μ ^ p • H (scaleMap μ w))
        (μ ^ p • (fderiv ℝ H (scaleMap μ y)).comp ((0 : E3 →L[ℝ] ℝ).prod (μ • ofLpL))) y :=
      (hd.hasFDerivAt.comp y ha).const_smul (μ ^ p)
    change fderiv ℝ f y = _
    rw [(local_rep hrep hμ hqs).fderiv_eq, h.fderiv, hs]
    ext v
    simp only [L, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, _root_.zero_apply, pow_succ, mul_smul]
    have e : ((0 : ℝ), μ • ofLpL v) = μ • ((0 : ℝ), ofLpL v) := by
      ext <;> simp
    rw [e, map_smul]

/-- Every derivative has the expected uniform rate on the same asymptotic end. -/
theorem Scaled.all_orders (hf : Scaled p f) (n : ℕ) :
    Decays (p + n) (iteratedFDeriv ℝ n f) := by
  induction n generalizing F p with
  | zero =>
    simpa only [Decays, Nat.add_zero, norm_iteratedFDeriv_zero] using hf.decays
  | succ n ih =>
    have h := ih hf.derivative
    simpa only [Decays, norm_iteratedFDeriv_fderiv, Nat.add_assoc, Nat.add_comm 1] using h

end Smooth


section Algebra

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p m : ℕ}

private theorem scDom_mono {r s : ℝ} (h : r ≤ s) : scDom r ⊆ scDom s := fun _ hq =>
  lt_of_lt_of_le hq (mul_le_mul_of_nonneg_right h (eucR_nonneg _))

theorem Scaled.weaken {f : E3 → F} (hf : Scaled p f) (hm : m ≤ p) : Scaled m f := by
  obtain ⟨r, H, hr, hH, he⟩ := hf
  refine ⟨r, fun q => q.1 ^ (p - m) • H q, hr, (contDiffOn_fst.pow _).smul hH,
    fun μ hμ z hz => ?_⟩
  rw [he μ hμ z hz, smul_smul, ← pow_add, Nat.add_sub_of_le hm]

theorem Scaled.const (v : F) : Scaled 0 (fun _ => v) :=
  ⟨1, fun _ => v, one_pos, contDiffOn_const, fun _ _ _ _ => by simp⟩

theorem Scaled.neg {f : E3 → F} (hf : Scaled p f) : Scaled p (fun y => -f y) := by
  obtain ⟨r, H, hr, hH, he⟩ := hf
  exact ⟨r, fun q => -H q, hr, hH.neg, fun μ hμ z hz => by simp only [he μ hμ z hz, smul_neg]⟩

theorem Scaled.add {f g : E3 → F} (hf : Scaled p f) (hg : Scaled p g) :
    Scaled p (fun y => f y + g y) := by
  obtain ⟨r, H, hr, hH, he⟩ := hf
  obtain ⟨s, G, hs, hG, he'⟩ := hg
  have h₁ := scDom_mono (min_le_left r s)
  have h₂ := scDom_mono (min_le_right r s)
  exact ⟨min r s, fun q => H q + G q, lt_min hr hs, (hH.mono h₁).add (hG.mono h₂),
    fun μ hμ z hz => by simp only [he μ hμ z (h₁ hz), he' μ hμ z (h₂ hz), smul_add]⟩

theorem Scaled.sub {f g : E3 → F} (hf : Scaled p f) (hg : Scaled p g) :
    Scaled p (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Scaled.mul {f g : E3 → ℝ} (hf : Scaled p f) (hg : Scaled m g) :
    Scaled (p + m) (fun y => f y * g y) := by
  obtain ⟨r, H, hr, hH, he⟩ := hf
  obtain ⟨s, G, hs, hG, he'⟩ := hg
  have h₁ := scDom_mono (min_le_left r s)
  have h₂ := scDom_mono (min_le_right r s)
  refine ⟨min r s, fun q => H q * G q, lt_min hr hs, (hH.mono h₁).mul (hG.mono h₂),
    fun μ hμ z hz => ?_⟩
  simp only [he μ hμ z (h₁ hz), he' μ hμ z (h₂ hz), pow_add]
  simp only [smul_eq_mul]; ring

theorem Scaled.map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E3 → F} (hf : Scaled p f) (L : F →L[ℝ] G) : Scaled p (fun y => L (f y)) := by
  obtain ⟨r, H, hr, hH, he⟩ := hf
  exact ⟨r, fun q => L (H q), hr, L.contDiff.comp_contDiffOn hH,
    fun μ hμ z hz => by simp only [he μ hμ z hz, map_smul]⟩

theorem Scaled.partial {f : E3 → ℝ} (hf : Scaled p f) (i : Fin 3) :
    Scaled (p + 1) (epd i f) :=
  hf.derivative.map (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))

end Algebra

section Estimates

variable {F : Type*} [NormedAddCommGroup F] {p m : ℕ} {f g : E3 → F}

theorem Decays.weaken (hf : Decays p f) (hm : m ≤ p) : Decays m f := by
  obtain ⟨C, hC, he⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, eventually_gt 1] with y hy hy₁
  exact hy.trans (div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_right₀ hy₁.le hm))

theorem Decays.tendsToZero (hf : Decays p f) (hp : 0 < p) : Tendsto f infinity (𝓝 0) := by
  obtain ⟨C, _, he⟩ := hf
  have hr : Tendsto (fun y : E3 => ‖y‖) infinity atTop := tendsto_comap
  exact squeeze_zero_norm' he (tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop hp.ne').comp hr))

theorem Decays.of_tendsto {b : F} (h : Tendsto f infinity (𝓝 b)) : Decays 0 f := by
  refine ⟨‖b‖ + 1, by positivity, ?_⟩
  filter_upwards [h.norm.eventually (gt_mem_nhds (show ‖b‖ < ‖b‖ + 1 by linarith))] with y hy
  simpa only [pow_zero, div_one] using hy.le

theorem Decays.add (hf : Decays p f) (hg : Decays p g) :
    Decays p (fun y => f y + g y) := by
  obtain ⟨C, hC, he⟩ := hf
  obtain ⟨D, hD, he'⟩ := hg
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [he, he'] with y hy hy'
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add hy hy')

theorem Decays.sub (hf : Decays p f) (hg : Decays p g) :
    Decays p (fun y => f y - g y) := by
  obtain ⟨C, hC, he⟩ := hf
  obtain ⟨D, hD, he'⟩ := hg
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [he, he'] with y hy hy'
  rw [add_div]
  exact (norm_sub_le _ _).trans (add_le_add hy hy')

theorem Decays.mul {f g : E3 → ℝ} (hf : Decays p f) (hg : Decays m g) :
    Decays (p + m) (fun y => f y * g y) := by
  obtain ⟨C, hC, he⟩ := hf
  obtain ⟨D, hD, he'⟩ := hg
  refine ⟨C * D, by positivity, ?_⟩
  filter_upwards [he, he'] with y hy hy'
  simp only [norm_mul, pow_add, ← div_mul_div_comm]
  exact mul_le_mul hy hy' (norm_nonneg _) ((norm_nonneg _).trans hy)

theorem Decays.sum {ι : Type*} [Fintype ι] {f : ι → E3 → F}
    (h : ∀ i, Decays p (f i)) : Decays p (fun y => ∑ i, f i y) := by
  unfold Decays at h
  choose C hC he using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  filter_upwards [eventually_all.mpr he] with y hy
  rw [Finset.sum_div]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hy i)

end Estimates

/-- Pull back a smooth Cartesian scaled profile through the undilation. -/
theorem scaled_undilate {f : (Fin 3 → ℝ) → ℝ} {H : ℝ × (Fin 3 → ℝ) → ℝ}
    {p : ℕ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hH : ContDiffOn ℝ ∞ H (scDom r))
    (hf : ∀ μ : ℝ, 0 < μ → ∀ z, (μ, z) ∈ scDom r → f (μ⁻¹ • z) = μ ^ p * H (μ, z)) :
    Scaled p (fun y => f (ρ • WithLp.ofLp y)) := by
  have hm : MapsTo (fun q : ℝ × (Fin 3 → ℝ) => (q.1 / ρ, q.2)) (scDom (ρ * r)) (scDom r) := by
    intro q hq
    show |q.1 / ρ| < r * eucR q.2
    have h : |q.1| < ρ * r * eucR q.2 := hq
    rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ]
    linarith
  refine ⟨ρ * r, fun q => (ρ ^ p)⁻¹ * H (q.1 / ρ, q.2), mul_pos hρ hr,
    contDiffOn_const.mul (hH.comp (by fun_prop) hm), fun μ hμ z hz => ?_⟩
  have h := hf (μ / ρ) (div_pos hμ hρ) z (hm hz)
  simp only [toLpL_apply, WithLp.ofLp_smul, smul_eq_mul]
  rw [smul_smul, show ρ * μ⁻¹ = (μ / ρ)⁻¹ by field_simp, h, div_pow]
  field_simp

/-- The radial Coulomb term, with arbitrary signed coefficient. -/
theorem scaled_coulomb (c : ℝ) : Scaled 1 (fun y => c / ‖y‖) := by
  refine ⟨1, fun q => c * √(sqR (kelvin q.2)), one_pos, fun _ hq => ?_,
    fun μ hμ z hz => ?_⟩
  · exact (contDiffAt_const.mul (contDiffAt_rkel (scDom_ne_zero one_pos hq))).contDiffWithinAt
  · simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hμ, toLpL_apply,
      norm_toLp_eq_eucR, sqrt_sqR_kelvin, smul_eq_mul, pow_one]
    rw [div_eq_mul_inv, mul_inv, inv_inv]; ring

section Constructed

open XSpace

variable {U : Pot2} {r₀ ρ m : ℝ}

/-- Quadratic remainder in the stationary norm `V = 1 - 2m/R + O(R⁻²)`. -/
theorem scaled_norm_remainder (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr : r₀ ≤ 1 / 4) (hρ : 0 < ρ)
    (hm : evalX U.1 0 = ρ * m) :
    Scaled 2 (fun y => undilV ρ U (WithLp.ofLp y) - (1 - 2 * m / ‖y‖)) := by
  have h := scaled_undilate
    (f := fun x => ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) x -
      (1 - 2 * evalX U.1 0 / eucR x)) (p := 2)
    hD.pos hρ (contDiffOn_vRemSc_smooth hD hr) (fun _ hμ _ hz => rep_v hD hμ hz)
  simpa only [undilV_eq U hρ, hm, norm_eq_eucR_ofLp, two_mass_div_eucR_smul hρ] using h

/-- Quadratic remainder in the orbit metric. -/
theorem scaled_orbit_remainder (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr : r₀ ≤ 1 / 4) (hρ : 0 < ρ) (i j : Fin 3) :
    Scaled 2 (fun y => undilGamma ρ U (WithLp.ofLp y) i j -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  have h := scaled_undilate (p := 2) (f := fun x => kelvinMetric (gEv U) x i j -
    (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) hD.pos hρ (contDiffOn_gamRemSc_smooth hD hr i j)
    (fun _ hμ _ hz => rep_gamma hD hr hμ hz i j)
  simpa only [undilGamma_eq U hρ] using h

/-- Quadratic remainder in the observer rest-space metric. -/
theorem scaled_rest_remainder (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr : r₀ ≤ 1 / 4) (hρ : 0 < ρ)
    (hm : evalX U.1 0 = ρ * m) (i j : Fin 3) :
    Scaled 2 (fun y => restMetric ρ U i j y -
      (1 + 2 * m / ‖y‖) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  have h := scaled_undilate (p := 2)
    (f := fun x => (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) x)⁻¹ *
      kelvinMetric (gEv U) x i j - (1 + 2 * evalX U.1 0 / eucR x) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    hD.pos hρ (contDiffOn_hSc_smooth hD hr i j) (fun _ hμ _ hz => rep_rest hD hr hμ hz i j)
  simpa only [restMetric, undilV_eq U hρ, undilGamma_eq U hρ, hm, norm_eq_eucR_ofLp,
    two_mass_div_eucR_smul hρ] using h

end Constructed

end ADM

end StationaryEnds
