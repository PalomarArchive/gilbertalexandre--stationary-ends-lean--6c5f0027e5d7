module

public import StationaryEnds.NutObstruction

/-!
# The compactified radial shift primitive

`ShiftPrimitive.radialPrimitive` integrates a closed two-form from infinity,
`α_y = -∫_{(1,∞)} t F_{ty}(y, ·) dt`. With `s = 1/t` this is
`α_y = -∫_{(0,1]} G(y, s)(y, ·) ds`, where `G(y, s) = s⁻³ F(y/s)`. For the physical twist form the
rescaled field `G` extends smoothly to `s = 0` (Kelvin inversion turns `s → 0` into the regular
center of the compact chart), so the parameter interval becomes the compact `[0, 1]` and Mathlib's
compact parametric integral gives the regularity of `α` directly.

* `ScaledClosedForm`: a closed antisymmetric two-form `F` on `{‖y‖ > R}` with `‖F‖ ≤ K ‖y‖⁻³`,
  together with a `C³` field `G` on `{‖y‖ > R} × [0, 1]` with `G(y, s) = s⁻³ F(y/s)` for `s > 0`;
* `contDiffOn_compactPrimitive`: the primitive `α = compactPrimitive G` is `C³`;
* `compactPrimitive_d`: **`dα = F`**, by differentiation under the integral sign, closedness, and
  the fundamental theorem of calculus for `s ↦ s G(y, s)(u, v)` on `[0, 1]`;
* `compactPrimitive_self`, `norm_compactPrimitive_le`: `α_y(y) = 0`, `‖α_y‖ ≤ K ‖y‖⁻²`;
* `exists_C3_shift_primitive`: the packaged `C³` shift primitive.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Set MeasureTheory

set_option maxSynthPendingDepth 6

section CompactPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The compactified radial primitive** `α_y = -∫_{(0,1]} G(y, s)(y, ·) ds`. -/
noncomputable def compactPrimitive (G : E × ℝ → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : E →L[ℝ] ℝ :=
  -∫ s in Ioc (0 : ℝ) 1, G (y, s) y

/-- A closed antisymmetric two-form `F` on the exterior `{‖y‖ > R}` with `‖F‖ ≤ K ‖y‖⁻³`, and a
`C³` rescaled field `G(y, s) = s⁻³ F(y/s)` on the exterior times `[0, 1]`. -/
structure ScaledClosedForm (F : E → E →L[ℝ] E →L[ℝ] ℝ) (G : E × ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (R K : ℝ) : Prop where
  pos : 0 < R
  knn : 0 ≤ K
  smoothF : ContDiffOn ℝ 1 F (exterior R)
  anti : ∀ y u v, F y u v = -F y v u
  closed : ∀ y ∈ exterior R, ∀ u v w,
    fderiv ℝ F y u v w + fderiv ℝ F y v w u + fderiv ℝ F y w u v = 0
  decay : ∀ y ∈ exterior R, ‖F y‖ ≤ K / ‖y‖ ^ 3
  smoothG : ContDiffOn ℝ 3 G (exterior R ×ˢ Icc 0 1)
  scale : ∀ y ∈ exterior R, ∀ s ∈ Ioc (0 : ℝ) 1, G (y, s) = (s ^ 3)⁻¹ • F (s⁻¹ • y)

namespace ScaledClosedForm

variable {F : E → E →L[ℝ] E →L[ℝ] ℝ} {G : E × ℝ → E →L[ℝ] E →L[ℝ] ℝ} {R K : ℝ}

theorem inv_smul_mem {y : E} (hy : y ∈ exterior R) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    s⁻¹ • y ∈ exterior R :=
  smul_mem_exterior hy (one_le_inv₀ hs.1 |>.mpr hs.2)

theorem hasFDerivAt_F (hF : ScaledClosedForm F G R K) {z : E} (hz : z ∈ exterior R) :
    HasFDerivAt F (fderiv ℝ F z) z :=
  ((hF.smoothF.differentiableOn one_ne_zero) z hz).differentiableAt
    ((isOpen_exterior R).mem_nhds hz) |>.hasFDerivAt

/-- The derivative of an antisymmetric field is antisymmetric in the form slots. -/
theorem anti' (hF : ScaledClosedForm F G R K) {z : E} (hz : z ∈ exterior R) (w a b : E) :
    fderiv ℝ F z w a b = -fderiv ℝ F z w b a := by
  have h1 : HasFDerivAt (fun x => F x a b) ((evalBil a b).comp (fderiv ℝ F z)) z :=
    (evalBil a b).hasFDerivAt.comp z (hF.hasFDerivAt_F hz)
  have h2 : HasFDerivAt (fun x => F x a b) (-((evalBil b a).comp (fderiv ℝ F z))) z := by
    have := ((evalBil b a).hasFDerivAt.comp z (hF.hasFDerivAt_F hz)).neg
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [hF.anti x a b]
  have := congrArg (fun L : E →L[ℝ] ℝ => L w) (h1.unique h2)
  simpa using this

theorem self_eq_zero (hF : ScaledClosedForm F G R K) (y u : E) : F y u u = 0 := by
  have := hF.anti y u u; linarith

theorem contDiffOn_integrand (hF : ScaledClosedForm F G R K) :
    ContDiffOn ℝ 3 (Function.uncurry fun (y : E) (s : ℝ) => G (y, s) y)
      (exterior R ×ˢ Icc 0 1) :=
  hF.smoothG.clm_apply contDiffOn_fst

theorem continuousOn_slice (hF : ScaledClosedForm F G R K) {y : E} (hy : y ∈ exterior R) :
    ContinuousOn (fun s : ℝ => G (y, s)) (Icc 0 1) :=
  hF.smoothG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hs => ⟨hy, hs⟩

/-- The partial derivative `D(s) = ∂_y [G(y, s) y]`. -/
noncomputable def partialD (G : E × ℝ → E →L[ℝ] E →L[ℝ] ℝ) (y : E) (s : ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun y' => G (y', s) y') y

theorem continuousOn_partialD (hF : ScaledClosedForm F G R K) {y : E} (hy : y ∈ exterior R) :
    ContinuousOn (partialD G y) (Icc 0 1) := by
  have h := (ContDiffOn.fderiv_left (n := 0) (isOpen_exterior R)
    (hF.contDiffOn_integrand.of_le (by norm_num))).continuousOn
  exact h.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs => ⟨hy, hs⟩

theorem integrableOn_Ioc {X : Type*} [NormedAddCommGroup X] {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 1)) : IntegrableOn f (Ioc 0 1) :=
  (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- **The compactified primitive is `C³`** (compact parametric integral). -/
theorem contDiffOn_compactPrimitive (hF : ScaledClosedForm F G R K) :
    ContDiffOn ℝ 3 (compactPrimitive G) (exterior R) := by
  have h := ContDiffOn.parametric_integral (μ := volume) (n := 3) (isOpen_exterior R) isCompact_Icc
    Ioc_subset_Icc_self hF.contDiffOn_integrand (by simp)
  exact h.neg

/-- **Differentiation under the integral sign** for the compactified primitive. -/
theorem hasFDerivAt_compactPrimitive (hF : ScaledClosedForm F G R K) {y : E}
    (hy : y ∈ exterior R) :
    HasFDerivAt (compactPrimitive G) (-∫ s in Ioc (0 : ℝ) 1, partialD G y s) y := by
  have h := hasFDerivAt_integral_of_contDiffOn (μ := volume) ((isOpen_exterior R).mem_nhds hy)
    isCompact_Icc (by simp) Ioc_subset_Icc_self (hF.contDiffOn_integrand.of_le (by norm_num))
  exact h.neg

/-- The partial derivative in terms of `F` for `s ∈ (0, 1]`:
`D(s)(w, v) = s⁻³ (F_z(w, v) + s⁻¹ DF_z(w)(y, v))`, `z = y/s`. -/
theorem partialD_apply (hF : ScaledClosedForm F G R K) {y : E} (hy : y ∈ exterior R) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (w v : E) :
    partialD G y s w v = (s ^ 3)⁻¹ * (F (s⁻¹ • y) w v + s⁻¹ * fderiv ℝ F (s⁻¹ • y) w y v) := by
  have hz := inv_smul_mem hy hs
  have hev : (fun y' => G (y', s) y') =ᶠ[𝓝 y] fun y' => (s ^ 3)⁻¹ • F (s⁻¹ • y') y' := by
    filter_upwards [(isOpen_exterior R).mem_nhds hy] with y' hy'
    rw [hF.scale y' hy' s hs]; rfl
  have h1 : HasFDerivAt (fun y' => F (s⁻¹ • y'))
      ((fderiv ℝ F (s⁻¹ • y)).comp (s⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
    (hF.hasFDerivAt_F hz).comp y ((hasFDerivAt_id y).const_smul s⁻¹)
  have h2 : HasFDerivAt (fun y' => (s ^ 3)⁻¹ • F (s⁻¹ • y') y')
      ((s ^ 3)⁻¹ • ((F (s⁻¹ • y)).comp (ContinuousLinearMap.id ℝ E) +
        ((fderiv ℝ F (s⁻¹ • y)).comp (s⁻¹ • ContinuousLinearMap.id ℝ E)).flip y)) y :=
    (h1.clm_apply (hasFDerivAt_id y)).const_smul (s ^ 3)⁻¹
  rw [partialD, hev.fderiv_eq, h2.fderiv]
  simp only [_root_.smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, map_smul]

/-- **`dα = F`** for the compactified primitive. -/
theorem compactPrimitive_d (hF : ScaledClosedForm F G R K) {y : E} (hy : y ∈ exterior R)
    (u v : E) :
    fderiv ℝ (compactPrimitive G) y u v - fderiv ℝ (compactPrimitive G) y v u = F y u v := by
  have hD := hF.continuousOn_partialD hy
  have hint := integrableOn_Ioc hD
  have hiu : IntegrableOn (fun s => partialD G y s u) (Ioc 0 1) :=
    integrableOn_Ioc ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).continuous.comp_continuousOn hD)
  have hiv : IntegrableOn (fun s => partialD G y s v) (Ioc 0 1) :=
    integrableOn_Ioc ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.comp_continuousOn hD)
  rw [(hF.hasFDerivAt_compactPrimitive hy).fderiv]
  simp only [neg_apply]
  rw [ContinuousLinearMap.integral_apply hint, ContinuousLinearMap.integral_apply hint,
    ContinuousLinearMap.integral_apply hiu, ContinuousLinearMap.integral_apply hiv]
  -- the integrand is the derivative of `g s = s G(y, s)(u, v)`
  set g : ℝ → ℝ := fun s => s * G (y, s) u v with hg
  set g' : ℝ → ℝ := fun s => partialD G y s v u - partialD G y s u v with hg'
  have hgc : ContinuousOn g (Icc 0 1) := by
    have hc := hF.continuousOn_slice hy
    have h2 : ContinuousOn (fun s => G (y, s) u v) (Icc 0 1) :=
      (evalBil u v).continuous.comp_continuousOn hc
    exact continuousOn_id.mul h2
  have hg'c : ContinuousOn g' (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => partialD G y s v u) (Icc 0 1) :=
      (evalBil v u).continuous.comp_continuousOn hD
    have h2 : ContinuousOn (fun s => partialD G y s u v) (Icc 0 1) :=
      (evalBil u v).continuous.comp_continuousOn hD
    exact h1.sub h2
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs => by
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hs0 : s ≠ 0 := hs.1.ne'
    have hz := inv_smul_mem hy hs'
    -- `g` near `s` is `s ↦ s⁻² F(y/s)(u, v)`
    have hev : g =ᶠ[𝓝 s] fun r => (r ^ 2)⁻¹ * F (r⁻¹ • y) u v := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hr0 : r ≠ 0 := hr.1.ne'
      simp only [hg, hF.scale y hy r ⟨hr.1, hr.2.le⟩, _root_.smul_apply,
        smul_eq_mul]
      field_simp
    have h0 : HasDerivAt (fun r : ℝ => r⁻¹ • y) ((-(s ^ 2)⁻¹) • y) s := by
      simpa using (hasDerivAt_inv hs0).smul_const y
    have h1 : HasDerivAt (fun r : ℝ => F (r⁻¹ • y)) (fderiv ℝ F (s⁻¹ • y) ((-(s ^ 2)⁻¹) • y)) s :=
      (hF.hasFDerivAt_F hz).comp_hasDerivAt s h0
    have h2 : HasDerivAt (fun r : ℝ => F (r⁻¹ • y) u v)
        (fderiv ℝ F (s⁻¹ • y) ((-(s ^ 2)⁻¹) • y) u v) s :=
      (evalBil u v).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-2 * (s ^ 3)⁻¹) s := by
      have h := (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)
      refine (h.congr_of_eventuallyEq (f₁ := fun r : ℝ => (r ^ 2)⁻¹)
        (Eventually.of_forall fun r => rfl)).congr_deriv ?_
      field_simp
      ring
    have h4 := h3.mul h2
    refine (h4.congr_of_eventuallyEq hev).congr_deriv ?_
    -- identify the derivative with `D(s)(v, u) - D(s)(u, v)`
    simp only [hg', hF.partialD_apply hy hs', map_smul, _root_.smul_apply, smul_eq_mul]
    have hc := hF.closed _ hz y u v
    have ha1 := hF.anti' hz u y v
    have ha3 := hF.anti (s⁻¹ • y) v u
    linear_combination (-(s⁻¹) ^ 4) * hc + (s⁻¹) ^ 4 * ha1 - (s ^ 3)⁻¹ * ha3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hgc hderiv
    (hg'c.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  have hsplit : ∫ s in Ioc (0 : ℝ) 1, g' s =
      (∫ s in Ioc (0 : ℝ) 1, partialD G y s v u) - ∫ s in Ioc (0 : ℝ) 1, partialD G y s u v := by
    simp only [hg']
    exact integral_sub (Integrable.apply_continuousLinearMap hiv u)
      (Integrable.apply_continuousLinearMap hiu v)
  have hG1 : G (y, 1) = F y := by
    rw [hF.scale y hy 1 ⟨one_pos, le_rfl⟩]; simp
  simp only [hg, hG1, one_mul, zero_mul, sub_zero] at hftc
  linarith

/-- The radial component of the compactified primitive vanishes: `α_y(y) = 0`. -/
theorem compactPrimitive_self (hF : ScaledClosedForm F G R K) {y : E} (hy : y ∈ exterior R) :
    compactPrimitive G y y = 0 := by
  have hint : IntegrableOn (fun s => G (y, s) y) (Ioc 0 1) :=
    integrableOn_Ioc ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) y).continuous.comp_continuousOn
      (hF.continuousOn_slice hy))
  rw [compactPrimitive, neg_apply, ContinuousLinearMap.integral_apply hint]
  have h0 : ∫ s in Ioc (0 : ℝ) 1, G (y, s) y y = ∫ _s in Ioc (0 : ℝ) 1, (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      rw [hF.scale y hy s hs, _root_.smul_apply, _root_.smul_apply,
        hF.self_eq_zero, smul_zero]
  rw [h0, integral_zero, neg_zero]

/-- **Decay of the compactified primitive**: `‖α_y‖ ≤ K ‖y‖⁻²`. -/
theorem norm_compactPrimitive_le (hF : ScaledClosedForm F G R K) {y : E} (hy : y ∈ exterior R) :
    ‖compactPrimitive G y‖ ≤ K / ‖y‖ ^ 2 := by
  have hy0 : 0 < ‖y‖ := hF.pos.trans hy
  rw [compactPrimitive, norm_neg]
  have hb : ∀ s ∈ Ioc (0 : ℝ) 1, ‖G (y, s) y‖ ≤ K / ‖y‖ ^ 2 := fun s hs => by
    have hs0 := hs.1
    have hz := inv_smul_mem hy hs
    have hd := hF.decay _ hz
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0] at hd
    rw [hF.scale y hy s hs, _root_.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (pow_pos hs0 3)]
    calc (s ^ 3)⁻¹ * ‖F (s⁻¹ • y) y‖ ≤ (s ^ 3)⁻¹ * (‖F (s⁻¹ • y)‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left ((F (s⁻¹ • y)).le_opNorm y) (by positivity)
      _ ≤ (s ^ 3)⁻¹ * (K / (s⁻¹ * ‖y‖) ^ 3 * ‖y‖) := by gcongr
      _ = K / ‖y‖ ^ 2 := by field_simp
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp) hb
  simpa using this

end ScaledClosedForm

/-- **The `C³` shift primitive** (`J₀ = 0`): a closed two-form with `|F| = O(R⁻³)` whose
rescaling `s⁻³ F(y/s)` extends to a `C³` field on the exterior times `[0, 1]` has a `C³` primitive
`dα = F` on the exterior with vanishing radial component and `‖α‖ = O(R⁻²)`. -/
theorem exists_C3_shift_primitive {F : E → E →L[ℝ] E →L[ℝ] ℝ}
    {G : E × ℝ → E →L[ℝ] E →L[ℝ] ℝ} {R K : ℝ} (hF : ScaledClosedForm F G R K) :
    ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ 3 α (exterior R) ∧ ∀ y ∈ exterior R,
      (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) ∧ α y y = 0 ∧
      ‖α y‖ ≤ K / ‖y‖ ^ 2 :=
  ⟨compactPrimitive G, hF.contDiffOn_compactPrimitive, fun _ hy =>
    ⟨hF.compactPrimitive_d hy, hF.compactPrimitive_self hy, hF.norm_compactPrimitive_le hy⟩⟩

end CompactPrimitive

end StationaryEnds
