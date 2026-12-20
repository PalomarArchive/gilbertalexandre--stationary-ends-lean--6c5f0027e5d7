module

public import Mathlib

/-!
# The global shift primitive of Section 6 (eq. (6.2))

For `J₀ = 0` the closed two-form `F = -V⁻² *_γ dω` on the exterior `{‖y‖ > R₀}` has Cartesian size
`O(‖y‖⁻³)`, and `Stationary-Ends.tex` (eq. (6.2)) integrates it radially from infinity to a
global one-form `α` with `dα = F`, `α_R = 0` and `α = O(‖y‖⁻²)`.

This module proves the Cartesian form of that construction in any real normed space, with no
spherical chart: the **exterior radial homotopy**
`α_y(v) = -∫_{(1, ∞)} t F_{ty}(y, v) dt` (`radialPrimitive`). The sign matters: the integral
without the minus sign has exterior derivative `-F`, because
`(dα)_{y}(u, v) = -∫_1^∞ d/dt [t² F_{ty}(u, v)] dt = F_y(u, v) - lim_{t→∞} t² F_{ty}(u, v)`.

* `hasFDerivAt_radialPrimitive`: differentiation under the integral sign, dominated by
  `2K ρ⁻³ t⁻²` near each exterior point.
* `radialPrimitive_d`: **`dα = F`** on the exterior, from the closedness of `F` (Cartan's formula
  along the dilations `s_t(y) = t y`) and the fundamental theorem of calculus on `(1, ∞)`.
* `radialPrimitive_self`: `α_y(y) = 0` (the radial component `α_R` vanishes).
* `norm_radialPrimitive_le`: `‖α_y‖ ≤ K ‖y‖⁻²`.
* `exists_shift_primitive`: the packaged global primitive.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Set MeasureTheory

set_option maxSynthPendingDepth 6

section ShiftPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exterior region `{y | R₀ < ‖y‖}`. -/
def exterior (R₀ : ℝ) : Set E := {y | R₀ < ‖y‖}

omit [NormedSpace ℝ E] in
theorem isOpen_exterior (R₀ : ℝ) : IsOpen (exterior (E := E) R₀) :=
  isOpen_lt continuous_const continuous_norm

theorem smul_mem_exterior {R₀ : ℝ} {y : E} (hy : y ∈ exterior R₀) {t : ℝ} (ht : 1 ≤ t) :
    t • y ∈ exterior R₀ := by
  show R₀ < ‖t • y‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hy' : R₀ < ‖y‖ := hy
  nlinarith [norm_nonneg y]

/-- A closed two-form on the exterior region with Cartesian decay `‖F‖ ≤ K ‖y‖⁻³`,
`‖DF‖ ≤ K ‖y‖⁻⁴`; closedness is `∂_u F(v, w) + ∂_v F(w, u) + ∂_w F(u, v) = 0`. -/
structure DecayingClosedForm (F : E → E →L[ℝ] E →L[ℝ] ℝ) (R₀ K : ℝ) : Prop where
  pos : 0 < R₀
  knn : 0 ≤ K
  smooth : ContDiffOn ℝ 1 F (exterior R₀)
  anti : ∀ y u v, F y u v = -F y v u
  closed : ∀ y ∈ exterior R₀, ∀ u v w,
    fderiv ℝ F y u v w + fderiv ℝ F y v w u + fderiv ℝ F y w u v = 0
  decay : ∀ y ∈ exterior R₀, ‖F y‖ ≤ K / ‖y‖ ^ 3
  decay' : ∀ y ∈ exterior R₀, ‖fderiv ℝ F y‖ ≤ K / ‖y‖ ^ 4

variable {F : E → E →L[ℝ] E →L[ℝ] ℝ} {R₀ K : ℝ}

/-- Evaluation `A ↦ A a b` of a bilinear form, as a continuous linear map. -/
noncomputable def evalBil (a b : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)

@[simp] theorem evalBil_apply (a b : E) (A : E →L[ℝ] E →L[ℝ] ℝ) : evalBil a b A = A a b := rfl

namespace DecayingClosedForm

theorem pos_norm {y : E} (hy : y ∈ exterior R₀) (hF : DecayingClosedForm F R₀ K) : 0 < ‖y‖ :=
  hF.pos.trans hy

theorem hasFDerivAt (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    HasFDerivAt F (fderiv ℝ F y) y :=
  ((hF.smooth.differentiableOn one_ne_zero) y hy).differentiableAt
    ((isOpen_exterior R₀).mem_nhds hy) |>.hasFDerivAt

theorem continuousOn_fderiv (hF : DecayingClosedForm F R₀ K) :
    ContinuousOn (fderiv ℝ F) (exterior R₀) :=
  hF.smooth.continuousOn_fderiv_of_isOpen (isOpen_exterior R₀) le_rfl

theorem self_eq_zero (hF : DecayingClosedForm F R₀ K) (y u : E) : F y u u = 0 := by
  have := hF.anti y u u; linarith

/-- The derivative of an antisymmetric field is antisymmetric in the form slots. -/
theorem anti' (hF : DecayingClosedForm F R₀ K) {z : E} (hz : z ∈ exterior R₀) (w a b : E) :
    fderiv ℝ F z w a b = -fderiv ℝ F z w b a := by
  have h1 : HasFDerivAt (fun x => F x a b) ((evalBil a b).comp (fderiv ℝ F z)) z :=
    (evalBil a b).hasFDerivAt.comp z (hF.hasFDerivAt hz)
  have h2 : HasFDerivAt (fun x => F x a b) (-((evalBil b a).comp (fderiv ℝ F z))) z := by
    have := ((evalBil b a).hasFDerivAt.comp z (hF.hasFDerivAt hz)).neg
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [hF.anti x a b]
  have := congrArg (fun L : E →L[ℝ] ℝ => L w) (h1.unique h2)
  simpa using this

end DecayingClosedForm

/-- The integrand `t ↦ t F_{ty}(y, ·)` of the radial primitive. -/
noncomputable def primInt (F : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) (t : ℝ) : E →L[ℝ] ℝ :=
  t • F (t • y) y

/-- The derivative of the integrand in `y`. -/
noncomputable def primIntD (F : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) (t : ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  t • (F (t • y) + t • (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).comp (fderiv ℝ F (t • y)))

theorem primIntD_apply (y : E) (t : ℝ) (u v : E) :
    primIntD F y t u v = t * (F (t • y) u v + t * fderiv ℝ F (t • y) u y v) := by
  simp [primIntD]; ring

/-- **The exterior radial homotopy primitive** `α_y(v) = -∫_{(1,∞)} t F_{ty}(y, v) dt`. -/
noncomputable def radialPrimitive (F : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : E →L[ℝ] ℝ :=
  -∫ t in Ioi (1 : ℝ), primInt F y t

theorem hasFDerivAt_primInt (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀)
    {t : ℝ} (ht : 1 ≤ t) : HasFDerivAt (fun x => primInt F x t) (primIntD F y t) y := by
  have hz := hF.hasFDerivAt (smul_mem_exterior hy ht)
  have h1 : HasFDerivAt (fun x => F (t • x))
      ((fderiv ℝ F (t • y)).comp (t • ContinuousLinearMap.id ℝ E)) y :=
    hz.comp y ((hasFDerivAt_id y).const_smul t)
  refine ((h1.clm_apply (hasFDerivAt_id y)).const_smul t).congr_fderiv ?_
  ext u v
  simp [primIntD]

theorem rpow_neg_two {t : ℝ} (ht : 0 < t) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
  rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem integrableOn_rpow_neg_two : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos

theorem integral_rpow_neg_two : ∫ t in Ioi (1 : ℝ), t ^ (-2 : ℝ) = 1 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num

theorem norm_primInt_le (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀)
    {t : ℝ} (ht : 1 ≤ t) : ‖primInt F y t‖ ≤ K / ‖y‖ ^ 2 * t ^ (-2 : ℝ) := by
  have hy0 := hF.pos_norm hy
  have ht0 : 0 < t := by linarith
  have hd := hF.decay _ (smul_mem_exterior hy ht)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hd
  rw [primInt, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, rpow_neg_two ht0]
  calc t * ‖F (t • y) y‖ ≤ t * (‖F (t • y)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((F (t • y)).le_opNorm y) ht0.le
    _ ≤ t * (K / (t * ‖y‖) ^ 3 * ‖y‖) := by gcongr
    _ = K / ‖y‖ ^ 2 * (t ^ 2)⁻¹ := by field_simp

theorem norm_primIntD_le (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀)
    {t : ℝ} (ht : 1 ≤ t) : ‖primIntD F y t‖ ≤ 2 * K / ‖y‖ ^ 3 * t ^ (-2 : ℝ) := by
  have hy0 := hF.pos_norm hy
  have ht0 : 0 < t := by linarith
  have hd := hF.decay _ (smul_mem_exterior hy ht)
  have hd' := hF.decay' _ (smul_mem_exterior hy ht)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hd hd'
  have hid : ‖t • ContinuousLinearMap.id ℝ E‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    exact mul_le_of_le_one_right ht0.le (ContinuousLinearMap.norm_id_le)
  have h1 : ‖(F (t • y)).comp (ContinuousLinearMap.id ℝ E)‖ ≤ K / (t * ‖y‖) ^ 3 :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)).trans hd
  have h2 : ‖t • (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).comp (fderiv ℝ F (t • y))‖ ≤
      K / (t * ‖y‖) ^ 4 * t * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have hc : ‖(ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).comp (fderiv ℝ F (t • y))‖ ≤
        ‖fderiv ℝ F (t • y)‖ * ‖y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.apply_apply]
      calc ‖fderiv ℝ F (t • y) u y‖ ≤ ‖fderiv ℝ F (t • y) u‖ * ‖y‖ := (fderiv ℝ F (t • y) u).le_opNorm y
        _ ≤ ‖fderiv ℝ F (t • y)‖ * ‖u‖ * ‖y‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ F (t • y)).le_opNorm u) (norm_nonneg _)
        _ = ‖fderiv ℝ F (t • y)‖ * ‖y‖ * ‖u‖ := by ring
    calc t * ‖(ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).comp (fderiv ℝ F (t • y))‖
        ≤ t * (‖fderiv ℝ F (t • y)‖ * ‖y‖) := mul_le_mul_of_nonneg_left hc ht0.le
      _ ≤ t * (K / (t * ‖y‖) ^ 4 * ‖y‖) := by gcongr
      _ = K / (t * ‖y‖) ^ 4 * t * ‖y‖ := by ring
  have h1' : ‖F (t • y)‖ ≤ K / (t * ‖y‖) ^ 3 := hd
  rw [primIntD, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, rpow_neg_two ht0]
  calc t * ‖F (t • y) +
        t • (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).comp (fderiv ℝ F (t • y))‖
      ≤ t * (K / (t * ‖y‖) ^ 3 + K / (t * ‖y‖) ^ 4 * t * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1' h2)) ht0.le
    _ = 2 * K / ‖y‖ ^ 3 * (t ^ 2)⁻¹ := by field_simp; ring

theorem continuousOn_primInt (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    ContinuousOn (primInt F y) (Ioi 1) := by
  have hc : ContinuousOn (fun t : ℝ => F (t • y)) (Ioi 1) :=
    hF.smooth.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
      fun t ht => smul_mem_exterior hy (le_of_lt ht)
  exact continuousOn_id.smul (hc.clm_apply continuousOn_const)

theorem continuousOn_primIntD (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    ContinuousOn (primIntD F y) (Ioi 1) := by
  have hmaps : MapsTo (fun t : ℝ => t • y) (Ioi 1) (exterior R₀) :=
    fun t ht => smul_mem_exterior hy (le_of_lt ht)
  have hc : ContinuousOn (fun t : ℝ => F (t • y)) (Ioi 1) :=
    hF.smooth.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmaps
  have hd : ContinuousOn (fun t : ℝ => fderiv ℝ F (t • y)) (Ioi 1) :=
    hF.continuousOn_fderiv.comp (continuous_id.smul continuous_const).continuousOn hmaps
  exact continuousOn_id.smul (hc.add (continuousOn_id.smul (continuousOn_const.clm_comp hd)))

theorem integrable_primInt (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    Integrable (primInt F y) (volume.restrict (Ioi 1)) := by
  refine Integrable.mono' (integrableOn_rpow_neg_two.const_mul (K / ‖y‖ ^ 2))
    ((continuousOn_primInt hF hy).aestronglyMeasurable measurableSet_Ioi) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => norm_primInt_le hF hy (le_of_lt ht)

theorem integrable_primIntD (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    Integrable (primIntD F y) (volume.restrict (Ioi 1)) := by
  refine Integrable.mono' (integrableOn_rpow_neg_two.const_mul (2 * K / ‖y‖ ^ 3))
    ((continuousOn_primIntD hF hy).aestronglyMeasurable measurableSet_Ioi) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    norm_primIntD_le hF hy (le_of_lt ht)

/-- **Differentiation under the integral sign** for the radial primitive. -/
theorem hasFDerivAt_radialPrimitive (hF : DecayingClosedForm F R₀ K) {y : E}
    (hy : y ∈ exterior R₀) :
    HasFDerivAt (radialPrimitive F) (-∫ t in Ioi (1 : ℝ), primIntD F y t) y := by
  have hy' : R₀ < ‖y‖ := hy
  set ε := (‖y‖ - R₀) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set ρ := (‖y‖ + R₀) / 2
  have hρ : 0 < ρ := by have := hF.pos; positivity
  have hball : ∀ x ∈ Metric.ball y ε, x ∈ exterior R₀ ∧ ρ ≤ ‖x‖ := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    constructor
    · show R₀ < ‖x‖; linarith
    · show (‖y‖ + R₀) / 2 ≤ ‖x‖; linarith
  refine HasFDerivAt.neg (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun t => 2 * K / ρ ^ 3 * t ^ (-2 : ℝ)) (Metric.ball_mem_nhds y hε) ?_
    (integrable_primInt hF hy) ((continuousOn_primIntD hF hy).aestronglyMeasurable
      measurableSet_Ioi) ?_ (integrableOn_rpow_neg_two.const_mul _) ?_)
  · filter_upwards [Metric.ball_mem_nhds y hε] with x hx
    exact (continuousOn_primInt hF (hball x hx).1).aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x hx => ?_
    obtain ⟨hxe, hxρ⟩ := hball x hx
    refine (norm_primIntD_le hF hxe (le_of_lt ht)).trans ?_
    have ht0 : 0 < t := lt_trans one_pos ht
    have hK2 : 0 ≤ 2 * K := by have := hF.knn; linarith
    gcongr
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x hx =>
      hasFDerivAt_primInt hF (hball x hx).1 (le_of_lt ht)

/-- The radial component of the primitive vanishes: `α_y(y) = 0`. -/
theorem radialPrimitive_self (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    radialPrimitive F y y = 0 := by
  rw [radialPrimitive, neg_apply,
    ContinuousLinearMap.integral_apply (integrable_primInt hF hy)]
  simp [primInt, hF.self_eq_zero]

/-- **Decay of the primitive**: `‖α_y‖ ≤ K ‖y‖⁻²`. -/
theorem norm_radialPrimitive_le (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀) :
    ‖radialPrimitive F y‖ ≤ K / ‖y‖ ^ 2 := by
  rw [radialPrimitive, norm_neg]
  have := norm_integral_le_of_norm_le (integrableOn_rpow_neg_two.const_mul (K / ‖y‖ ^ 2))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => norm_primInt_le hF hy (le_of_lt ht))
  rwa [integral_const_mul, integral_rpow_neg_two, mul_one] at this

/-- **`dα = F`**: the exterior derivative of the radial primitive is the closed form `F`. -/
theorem radialPrimitive_d (hF : DecayingClosedForm F R₀ K) {y : E} (hy : y ∈ exterior R₀)
    (u v : E) :
    fderiv ℝ (radialPrimitive F) y u v - fderiv ℝ (radialPrimitive F) y v u = F y u v := by
  have hy0 := hF.pos_norm hy
  rw [(hasFDerivAt_radialPrimitive hF hy).fderiv]
  have hint := integrable_primIntD hF hy
  have hiu := hint.apply_continuousLinearMap u
  have hiv := hint.apply_continuousLinearMap v
  simp only [neg_apply]
  rw [ContinuousLinearMap.integral_apply hint, ContinuousLinearMap.integral_apply hint,
    ContinuousLinearMap.integral_apply hiu, ContinuousLinearMap.integral_apply hiv]
  -- the integrand is the derivative of `g t = t² F_{ty}(u, v)`
  set g : ℝ → ℝ := fun t => t ^ 2 * F (t • y) u v
  set g' : ℝ → ℝ := fun t => 2 * t * F (t • y) u v + t ^ 2 * fderiv ℝ F (t • y) y u v
  have hpt : ∀ t ∈ Ioi (1 : ℝ), primIntD F y t u v - primIntD F y t v u = g' t := fun t ht => by
    have hz := smul_mem_exterior hy (le_of_lt ht)
    rw [primIntD_apply, primIntD_apply]
    have hc := hF.closed _ hz y u v
    have ha1 := hF.anti' hz u y v
    have ha2 := hF.anti (t • y) v u
    simp only [g']
    linear_combination t ^ 2 * (ha1 - hc) - t * ha2
  have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt g (g' t) t := fun t ht => by
    have hz := smul_mem_exterior hy ht
    have h0 : HasDerivAt (fun s : ℝ => s • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    have h1 : HasDerivAt (fun s : ℝ => F (s • y)) (fderiv ℝ F (t • y) y) t :=
      (hF.hasFDerivAt hz).comp_hasDerivAt t h0
    have h2 : HasDerivAt (fun s : ℝ => F (s • y) u v) (fderiv ℝ F (t • y) y u v) t := by
      exact (evalBil u v).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (hasDerivAt_pow 2 t).mul h2
    convert h3 using 1
    simp only [g']; push_cast; ring
  have hsubI : IntegrableOn (fun t => primIntD F y t u v - primIntD F y t v u) (Ioi 1) :=
    (hiu.apply_continuousLinearMap v).sub (hiv.apply_continuousLinearMap u)
  have hg'int : IntegrableOn g' (Ioi 1) := hsubI.congr_fun hpt measurableSet_Ioi
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => K * ‖u‖ * ‖v‖ / ‖y‖ ^ 3 * t⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (K * ‖u‖ * ‖v‖ / ‖y‖ ^ 3)
    refine squeeze_zero_norm' ?_ h0
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      have hd := hF.decay _ (smul_mem_exterior hy ht)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hd
      have hb : |F (t • y) u v| ≤ ‖F (t • y)‖ * ‖u‖ * ‖v‖ := by
        have := ((F (t • y)) u).le_opNorm v
        have h' := (F (t • y)).le_opNorm u
        rw [← Real.norm_eq_abs]
        calc ‖F (t • y) u v‖ ≤ ‖F (t • y) u‖ * ‖v‖ := this
          _ ≤ ‖F (t • y)‖ * ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right h' (norm_nonneg _)
      simp only [g, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0]
      calc t ^ 2 * |F (t • y) u v| ≤ t ^ 2 * (K / (t * ‖y‖) ^ 3 * ‖u‖ * ‖v‖) := by
            gcongr; exact hb.trans (by gcongr)
        _ = K * ‖u‖ * ‖v‖ / ‖y‖ ^ 3 * t⁻¹ := by field_simp
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'int hlim
  have hsub : ∫ t in Ioi (1 : ℝ), primIntD F y t u v - primIntD F y t v u =
      ∫ t in Ioi (1 : ℝ), g' t := setIntegral_congr_fun measurableSet_Ioi hpt
  rw [integral_sub (hiu.apply_continuousLinearMap v) (hiv.apply_continuousLinearMap u)] at hsub
  rw [hftc] at hsub
  simp only [g, one_pow, one_smul, one_mul] at hsub
  linarith

/-- **The global shift primitive** (`J₀ = 0`, eq. (6.2) of `Stationary-Ends.tex`): every closed
two-form with `|F| = O(R⁻³)`, `|DF| = O(R⁻⁴)` on the exterior has a differentiable primitive
`dα = F` there with vanishing radial component and `‖α‖ = O(R⁻²)`. -/
theorem exists_shift_primitive (hF : DecayingClosedForm F R₀ K) :
    ∃ α : E → E →L[ℝ] ℝ, ∀ y ∈ exterior R₀, DifferentiableAt ℝ α y ∧
      (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) ∧ α y y = 0 ∧
      ‖α y‖ ≤ K / ‖y‖ ^ 2 :=
  ⟨radialPrimitive F, fun _ hy => ⟨(hasFDerivAt_radialPrimitive hF hy).differentiableAt,
    radialPrimitive_d hF hy, radialPrimitive_self hF hy, norm_radialPrimitive_le hF hy⟩⟩

end ShiftPrimitive

end StationaryEnds
