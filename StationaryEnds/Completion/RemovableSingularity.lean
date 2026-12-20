module

public import Mathlib

/-!
# Removable singularity across the added point (Lemma 14 `lem:rem`)

Section 7 of `Stationary-Ends.tex` (lines 536–560).

* **Radial Euler integration** (`radial_ode_integral_rep`, `radial_ode_quad_gain`): on a punctured
  ball, a differentiable `W` with `(E - 1) W = F_W`, i.e. `DW(x) x - W(x) = F_W(x)`, `W = o(|x|)`
  and `|F_W(x)| ≤ C |x|²` is the radial integral `W(x) = ∫₀¹ t⁻² F_W(t x) dt`, so `|W(x)| ≤ C |x|²`.
  Likewise `E g = W`, `g → g₀` gives `g(x) - g₀ = ∫₀¹ t⁻¹ W(t x) dt` and `|g(x) - g₀| ≤ ½ C |x|²`
  (`euler_integral_rep`, `euler_quad_gain`).
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set MeasureTheory

section Radial

/-- The punctured ball `0 < |x| < r₀`. -/
def punct {E : Type*} [NormedAddCommGroup E] (r₀ : ℝ) : Set E := ball (0 : E) r₀ \ {0}

theorem mem_punct {E : Type*} [NormedAddCommGroup E] {r₀ : ℝ} {x : E} :
    x ∈ punct r₀ ↔ 0 < ‖x‖ ∧ ‖x‖ < r₀ := by
  simp only [punct, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, norm_pos_iff]
  exact and_comm

theorem isOpen_punct {E : Type*} [NormedAddCommGroup E] (r₀ : ℝ) :
    IsOpen (punct r₀ : Set E) :=
  isOpen_ball.sdiff isClosed_singleton

/-- A function continuous and bounded on `(0, b]` is interval integrable on `[0, b]`. -/
theorem intervalIntegrable_of_continuousOn_Ioc {V : Type*} [NormedAddCommGroup V] {f : ℝ → V}
    {b K : ℝ} (hb : 0 ≤ b)
    (hc : ContinuousOn f (Ioc 0 b)) (hK : ∀ t ∈ Ioc 0 b, ‖f t‖ ≤ K) :
    IntervalIntegrable f volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  exact Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioc) K
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hK))

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem smul_mem_punct {r₀ t : ℝ} {x : E} (hx : x ∈ punct r₀) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t • x ∈ punct r₀ := by
  rw [mem_punct] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg ht0.le]
  exact ⟨mul_pos ht0 hx.1, lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht1) hx.2⟩

variable {r₀ : ℝ} {W : E → V} {W' : E → E →L[ℝ] V} {F : E → V}

/-- Derivative of `t ↦ t⁻¹ W(t x)` along a ray: `t⁻² ((E - 1) W)(t x)`. -/
theorem hasDerivAt_inv_smul_ray {x : E} {t : ℝ} (ht : 0 < t)
    (hW : HasFDerivAt W (W' (t • x)) (t • x)) :
    HasDerivAt (fun s : ℝ => s⁻¹ • W (s • x))
      ((t ^ 2)⁻¹ • (W' (t • x) (t • x) - W (t • x))) t := by
  have h1 : HasDerivAt (fun s : ℝ => s • x) ((1 : ℝ) • x) t := (hasDerivAt_id t).smul_const x
  have h2 := hW.comp_hasDerivAt t h1
  have h3 := (hasDerivAt_inv ht.ne').smul h2
  refine h3.congr_deriv ?_
  simp only [one_smul, map_smul, smul_sub, smul_smul]
  rw [show (t ^ 2)⁻¹ * t = t⁻¹ by field_simp]
  simp only [neg_smul, sub_eq_add_neg, Function.comp_def]

/-- The radial kernel `t ↦ t⁻² F(t x)` is interval integrable on `[0, 1]` when
`|F(y)| ≤ C |y|²`. -/
theorem intervalIntegrable_ray_inv_sq {x : E} (hx : x ∈ punct r₀) {C : ℝ}
    (hF : ContinuousOn F (punct r₀)) (hFb : ∀ y ∈ punct r₀, ‖F y‖ ≤ C * ‖y‖ ^ 2) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ • F (t • x)) volume 0 b := by
  refine intervalIntegrable_of_continuousOn_Ioc hb0 ?_ (K := C * ‖x‖ ^ 2) ?_
  · refine ContinuousOn.smul ?_ ?_
    · exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 ht.1.ne'
    · exact hF.comp (continuous_id.smul continuous_const).continuousOn
        fun t ht => smul_mem_punct hx ht.1 (ht.2.trans hb1)
  · intro t ht
    have htx := smul_mem_punct hx ht.1 (ht.2.trans hb1)
    rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg ht.1.le]
    calc (t ^ 2)⁻¹ * ‖F (t • x)‖ ≤ (t ^ 2)⁻¹ * (C * ‖t • x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hFb _ htx) (by positivity)
      _ = C * ‖x‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          field_simp [ht.1.ne']

variable [CompleteSpace V]

/-- The radial FTC on `[a, 1]`: `∫ₐ¹ t⁻² F(t x) dt = W(x) - a⁻¹ W(a x)`. -/
theorem integral_ray_inv_sq {x : E} (hx : x ∈ punct r₀) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hW : ∀ y ∈ punct r₀, HasFDerivAt W (W' y) y) (hE : ∀ y ∈ punct r₀, W' y y - W y = F y)
    (hF : ContinuousOn F (punct r₀)) :
    ∫ t in a..1, (t ^ 2)⁻¹ • F (t • x) = W x - a⁻¹ • W (a • x) := by
  have hmem : ∀ t ∈ uIcc a 1, 0 < t ∧ t • x ∈ punct r₀ := by
    intro t ht
    rw [uIcc_of_le ha1] at ht
    exact ⟨ha.trans_le ht.1, smul_mem_punct hx (ha.trans_le ht.1) ht.2⟩
  have hd : ∀ t ∈ uIcc a 1, HasDerivAt (fun s : ℝ => s⁻¹ • W (s • x))
      ((t ^ 2)⁻¹ • F (t • x)) t := by
    intro t ht
    obtain ⟨ht0, htx⟩ := hmem t ht
    rw [← hE _ htx]
    exact hasDerivAt_inv_smul_ray ht0 (hW _ htx)
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹ • F (t • x)) (uIcc a 1) := by
    refine ContinuousOn.smul ?_ ?_
    · exact (continuousOn_pow 2).inv₀ fun t ht => pow_ne_zero 2 (hmem t ht).1.ne'
    · exact hF.comp (continuous_id.smul continuous_const).continuousOn fun t ht => (hmem t ht).2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  simp

/-- **Radial Euler integration** (`lem:rem`): a differentiable solution of `(E - 1) W = F` on the
punctured ball with `W = o(|x|)` and `|F(y)| ≤ C |y|²` is `W(x) = ∫₀¹ t⁻² F(t x) dt`. -/
theorem radial_ode_integral_rep {C : ℝ}
    (hW : ∀ y ∈ punct r₀, HasFDerivAt W (W' y) y) (hE : ∀ y ∈ punct r₀, W' y y - W y = F y)
    (hF : ContinuousOn F (punct r₀)) (hFb : ∀ y ∈ punct r₀, ‖F y‖ ≤ C * ‖y‖ ^ 2)
    (hWo : Tendsto (fun y : E => ‖y‖⁻¹ * ‖W y‖) (𝓝[≠] 0) (𝓝 0))
    {x : E} (hx : x ∈ punct r₀) :
    W x = ∫ t in (0 : ℝ)..1, (t ^ 2)⁻¹ • F (t • x) := by
  have hx0 : 0 < ‖x‖ := (mem_punct.1 hx).1
  set I := ∫ t in (0 : ℝ)..1, (t ^ 2)⁻¹ • F (t • x) with hI
  -- `‖W x - I‖ ≤ a⁻¹ ‖W(a x)‖ + C ‖x‖² a` for every `a ∈ (0, 1]`.
  have key : ∀ a : ℝ, 0 < a → a ≤ 1 →
      ‖W x - I‖ ≤ ‖x‖ * (‖a • x‖⁻¹ * ‖W (a • x)‖) + C * ‖x‖ ^ 2 * a := by
    intro a ha ha1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_ray_inv_sq hx hF hFb ha.le ha1)
      (intervalIntegrable_ray_inv_sq hx hF hFb zero_le_one le_rfl |>.mono_set
        (by rw [uIcc_of_le ha1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.le le_rfl))
    rw [integral_ray_inv_sq hx ha ha1 hW hE hF] at hsplit
    have hWI : W x - I = a⁻¹ • W (a • x) - ∫ t in (0 : ℝ)..a, (t ^ 2)⁻¹ • F (t • x) := by
      rw [hI, ← hsplit]; abel
    rw [hWI]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, norm_smul, Real.norm_of_nonneg ha.le]
      field_simp
      exact le_rfl
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
        (C := C * ‖x‖ ^ 2) (f := fun t : ℝ => (t ^ 2)⁻¹ • F (t • x)) (by
          intro t ht
          rw [uIoc_of_le ha.le] at ht
          have htx := smul_mem_punct hx ht.1 (ht.2.trans ha1)
          rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg ht.1.le]
          calc (t ^ 2)⁻¹ * ‖F (t • x)‖ ≤ (t ^ 2)⁻¹ * (C * ‖t • x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hFb _ htx) (by positivity)
            _ = C * ‖x‖ ^ 2 := by
                rw [norm_smul, Real.norm_of_nonneg ht.1.le]
                field_simp [ht.1.ne'])
      simpa [abs_of_pos ha] using this
  -- Let `a ↓ 0`.
  have hlim : Tendsto (fun a : ℝ => ‖x‖ * (‖a • x‖⁻¹ * ‖W (a • x)‖) + C * ‖x‖ ^ 2 * a)
      (𝓝[>] 0) (𝓝 0) := by
    have hray : Tendsto (fun a : ℝ => a • x) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun a : ℝ => a • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
          (continuous_id.smul continuous_const).tendsto 0
        rw [zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact smul_ne_zero (ne_of_gt ha) (norm_pos_iff.1 hx0)
    have h1 := (hWo.comp hray).const_mul ‖x‖
    have h2 : Tendsto (fun a : ℝ => C * ‖x‖ ^ 2 * a) (𝓝[>] 0) (𝓝 (C * ‖x‖ ^ 2 * 0)) :=
      (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
    simpa using h1.add h2
  have hle : ‖W x - I‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact key a ha.1 ha.2.le
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

/-- The quadratic gain of `lem:rem`: `|W(x)| ≤ C |x|²`. -/
theorem radial_ode_quad_gain {C : ℝ}
    (hW : ∀ y ∈ punct r₀, HasFDerivAt W (W' y) y) (hE : ∀ y ∈ punct r₀, W' y y - W y = F y)
    (hF : ContinuousOn F (punct r₀)) (hFb : ∀ y ∈ punct r₀, ‖F y‖ ≤ C * ‖y‖ ^ 2)
    (hWo : Tendsto (fun y : E => ‖y‖⁻¹ * ‖W y‖) (𝓝[≠] 0) (𝓝 0))
    {x : E} (hx : x ∈ punct r₀) : ‖W x‖ ≤ C * ‖x‖ ^ 2 := by
  rw [radial_ode_integral_rep hW hE hF hFb hWo hx]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := C * ‖x‖ ^ 2) (f := fun t : ℝ => (t ^ 2)⁻¹ • F (t • x)) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have htx := smul_mem_punct hx ht.1 ht.2
      rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg ht.1.le]
      calc (t ^ 2)⁻¹ * ‖F (t • x)‖ ≤ (t ^ 2)⁻¹ * (C * ‖t • x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hFb _ htx) (by positivity)
        _ = C * ‖x‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le]
            field_simp [ht.1.ne'])
  simpa using this

omit [CompleteSpace V] in
/-- `t⁻¹ D(t x)` is interval integrable on `[0, 1]` when `|D(y)| ≤ N |y|²` and `D` is continuous on
the punctured ball. -/
theorem intervalIntegrable_ray_inv {D : E → V} {N : ℝ} (hc : ContinuousOn D (punct r₀))
    (hb : ∀ y ∈ punct r₀, ‖D y‖ ≤ N * ‖y‖ ^ 2) {x : E} (hx : x ∈ punct r₀) :
    IntervalIntegrable (fun t : ℝ => t⁻¹ • D (t • x)) volume 0 1 := by
  refine intervalIntegrable_of_continuousOn_Ioc zero_le_one ?_ (K := N * ‖x‖ ^ 2) ?_
  · refine ContinuousOn.smul ?_ ?_
    · exact continuousOn_inv₀.mono fun t ht => ht.1.ne'
    · exact hc.comp (continuous_id.smul continuous_const).continuousOn
        fun t ht => smul_mem_punct hx ht.1 ht.2
  · intro t ht
    have htx := smul_mem_punct hx ht.1 ht.2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le]
    calc t⁻¹ * ‖D (t • x)‖ ≤ t⁻¹ * (N * ‖t • x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hb _ htx) (inv_nonneg.2 ht.1.le)
      _ = N * ‖x‖ ^ 2 * t := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          field_simp [ht.1.ne']
      _ ≤ N * ‖x‖ ^ 2 := by
          have hN : 0 ≤ N * ‖x‖ ^ 2 := by
            have := (norm_nonneg _).trans (hb _ htx)
            rw [norm_smul, Real.norm_of_nonneg ht.1.le] at this
            have hpos : 0 < (t * ‖x‖) ^ 2 := pow_pos (mul_pos ht.1 (mem_punct.1 hx).1) 2
            have hN0 : 0 ≤ N := nonneg_of_mul_nonneg_left this hpos
            positivity
          exact mul_le_of_le_one_right hN ht.2

omit [CompleteSpace V] in
/-- The weight-`r²` mass `½` of the radial average `E⁻¹`: if `|D(y)| ≤ N |y|²` on the punctured
ball then `|∫₀¹ t⁻¹ D(t x) dt| ≤ ½ N |x|²`. -/
theorem norm_integral_ray_inv_le {D : E → V} {N : ℝ}
    (hb : ∀ y ∈ punct r₀, ‖D y‖ ≤ N * ‖y‖ ^ 2) {x : E} (hx : x ∈ punct r₀) :
    ‖∫ t in (0 : ℝ)..1, t⁻¹ • D (t • x)‖ ≤ N / 2 * ‖x‖ ^ 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1)
    (f := fun t : ℝ => t⁻¹ • D (t • x)) (g := fun t => N * ‖x‖ ^ 2 * t) zero_le_one
    (Eventually.of_forall fun t ht => by
      have htx := smul_mem_punct hx ht.1 ht.2
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le]
      calc t⁻¹ * ‖D (t • x)‖ ≤ t⁻¹ * (N * ‖t • x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hb _ htx) (by have := ht.1; positivity)
        _ = N * ‖x‖ ^ 2 * t := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le]
            field_simp [ht.1.ne'])
    (by exact (continuous_const.mul continuous_id).intervalIntegrable 0 1)
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **Radial integration of `E g = W`**: if `D g(y) y = W(y)` on the punctured ball, `g → g₀` at the
origin and `|W(y)| ≤ C |y|²`, then `g(x) - g₀ = ∫₀¹ t⁻¹ W(t x) dt`. -/
theorem euler_integral_rep {g : E → V} {g' : E → E →L[ℝ] V} {g₀ : V} {C : ℝ}
    (hg : ∀ y ∈ punct r₀, HasFDerivAt g (g' y) y) (hE : ∀ y ∈ punct r₀, g' y y = W y)
    (hWc : ContinuousOn W (punct r₀)) (hWb : ∀ y ∈ punct r₀, ‖W y‖ ≤ C * ‖y‖ ^ 2)
    (hg₀ : Tendsto g (𝓝[≠] 0) (𝓝 g₀)) {x : E} (hx : x ∈ punct r₀) :
    g x - g₀ = ∫ t in (0 : ℝ)..1, t⁻¹ • W (t • x) := by
  have hx0 : 0 < ‖x‖ := (mem_punct.1 hx).1
  set I := ∫ t in (0 : ℝ)..1, t⁻¹ • W (t • x) with hI
  have hint := intervalIntegrable_ray_inv hWc hWb hx
  -- FTC on `[a, 1]`.
  have hftc : ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∫ t in a..1, t⁻¹ • W (t • x) = g x - g (a • x) := by
    intro a ha ha1
    have hmem : ∀ t ∈ uIcc a 1, 0 < t ∧ t • x ∈ punct r₀ := by
      intro t ht
      rw [uIcc_of_le ha1] at ht
      exact ⟨ha.trans_le ht.1, smul_mem_punct hx (ha.trans_le ht.1) ht.2⟩
    have hd : ∀ t ∈ uIcc a 1, HasDerivAt (fun s : ℝ => g (s • x)) (t⁻¹ • W (t • x)) t := by
      intro t ht
      obtain ⟨ht0, htx⟩ := hmem t ht
      have h1 : HasDerivAt (fun s : ℝ => s • x) ((1 : ℝ) • x) t :=
        (hasDerivAt_id t).smul_const x
      refine ((hg _ htx).comp_hasDerivAt t h1).congr_deriv ?_
      rw [← hE _ htx, one_smul, map_smul, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hint.mono_set (by rw [uIcc_of_le ha1, uIcc_of_le zero_le_one]
                         exact Icc_subset_Icc ha.le le_rfl))]
    simp
  have key : ∀ a : ℝ, 0 < a → a ≤ 1 → ‖(g x - g₀) - I‖ ≤ ‖g (a • x) - g₀‖ + C * ‖x‖ ^ 2 * a := by
    intro a ha ha1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by rw [uIcc_of_le ha.le, uIcc_of_le zero_le_one]
                         exact Icc_subset_Icc le_rfl ha1))
      (hint.mono_set (by rw [uIcc_of_le ha1, uIcc_of_le zero_le_one]
                         exact Icc_subset_Icc ha.le le_rfl))
    rw [hftc a ha ha1] at hsplit
    have hWI : (g x - g₀) - I = (g (a • x) - g₀) - ∫ t in (0 : ℝ)..a, t⁻¹ • W (t • x) := by
      rw [hI, ← hsplit]; abel
    rw [hWI]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
      (C := C * ‖x‖ ^ 2) (f := fun t : ℝ => t⁻¹ • W (t • x)) (by
        intro t ht
        rw [uIoc_of_le ha.le] at ht
        have htx := smul_mem_punct hx ht.1 (ht.2.trans ha1)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le]
        calc t⁻¹ * ‖W (t • x)‖ ≤ t⁻¹ * (C * ‖t • x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hWb _ htx) (by have := ht.1; positivity)
          _ = C * ‖x‖ ^ 2 * t := by
              rw [norm_smul, Real.norm_of_nonneg ht.1.le]
              field_simp [ht.1.ne']
          _ ≤ C * ‖x‖ ^ 2 := by
              have hC : 0 ≤ C * ‖x‖ ^ 2 := by
                have := (norm_nonneg _).trans (hWb _ htx)
                rw [norm_smul, Real.norm_of_nonneg ht.1.le] at this
                have hpos : 0 < (t * ‖x‖) ^ 2 := by have := ht.1; positivity
                have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left this hpos
                positivity
              exact mul_le_of_le_one_right hC (ht.2.trans ha1))
    simpa [abs_of_pos ha] using this
  have hlim : Tendsto (fun a : ℝ => ‖g (a • x) - g₀‖ + C * ‖x‖ ^ 2 * a) (𝓝[>] 0) (𝓝 0) := by
    have hray : Tendsto (fun a : ℝ => a • x) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun a : ℝ => a • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
          (continuous_id.smul continuous_const).tendsto 0
        rw [zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact smul_ne_zero (ne_of_gt ha) (norm_pos_iff.1 hx0)
    have h1 : Tendsto (fun a : ℝ => ‖g (a • x) - g₀‖) (𝓝[>] 0) (𝓝 0) := by
      have := ((hg₀.comp hray).sub_const g₀).norm
      simpa using this
    have h2 : Tendsto (fun a : ℝ => C * ‖x‖ ^ 2 * a) (𝓝[>] 0) (𝓝 (C * ‖x‖ ^ 2 * 0)) :=
      (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
    simpa using h1.add h2
  have hle : ‖(g x - g₀) - I‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact key a ha.1 ha.2.le
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

/-- The quadratic gain for the metric: `|g(x) - g₀| ≤ ½ C |x|²` (the radial kernel `t⁻¹` has
weight-`r²` mass `½`). -/
theorem euler_quad_gain {g : E → V} {g' : E → E →L[ℝ] V} {g₀ : V} {C : ℝ}
    (hg : ∀ y ∈ punct r₀, HasFDerivAt g (g' y) y) (hE : ∀ y ∈ punct r₀, g' y y = W y)
    (hWc : ContinuousOn W (punct r₀)) (hWb : ∀ y ∈ punct r₀, ‖W y‖ ≤ C * ‖y‖ ^ 2)
    (hg₀ : Tendsto g (𝓝[≠] 0) (𝓝 g₀)) {x : E} (hx : x ∈ punct r₀) :
    ‖g x - g₀‖ ≤ C / 2 * ‖x‖ ^ 2 := by
  rw [euler_integral_rep hg hE hWc hWb hg₀ hx]
  exact norm_integral_ray_inv_le hWb hx

omit [NormedSpace ℝ E] [NormedSpace ℝ V] [CompleteSpace V] in
/-- A quadratic bound makes `W = o(|x|)`. -/
theorem tendsto_of_quad_bound {D : E → V} {N : ℝ} (hr : 0 < r₀)
    (hb : ∀ y ∈ punct r₀, ‖D y‖ ≤ N * ‖y‖ ^ 2) :
    Tendsto (fun y : E => ‖y‖⁻¹ * ‖D y‖) (𝓝[≠] 0) (𝓝 0) := by
  have hup : Tendsto (fun y : E => N * ‖y‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun y : E => N * ‖y‖) (𝓝 0) (𝓝 (N * ‖(0 : E)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ y in 𝓝[≠] (0 : E), y ∈ punct r₀ := by
    have : ball (0 : E) r₀ ∈ 𝓝[≠] (0 : E) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr)
    filter_upwards [this, self_mem_nhdsWithin] with y hy hy0
    exact ⟨hy, hy0⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun y => by positivity
  · filter_upwards [hev] with y hy
    have hy0 := (mem_punct.1 hy).1
    calc ‖y‖⁻¹ * ‖D y‖ ≤ ‖y‖⁻¹ * (N * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hb y hy) (by positivity)
      _ = N * ‖y‖ := by field_simp

end Radial

/-! ### Derivative versions: differentiation under the radial integrals -/

section RadialDeriv

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {r₀ : ℝ}

omit [CompleteSpace V] in
/-- Differentiation under a radial average: if `κ` is continuous on `(0, 1]` with `|κ(t)| t² ≤ 1`,
and `G` is `C¹` on the punctured ball with `|G(y)| ≤ N |y|²` and `|DG(y)| ≤ C |y|`, then
`x ↦ ∫₀¹ κ(t) G(t x) dt` has derivative `∫₀¹ κ(t) t DG(t x) dt`. -/
theorem hasFDerivAt_ray_integral {κ : ℝ → ℝ} (hκ : ContinuousOn κ (Ioc 0 1))
    (hκb : ∀ t ∈ Ioc (0 : ℝ) 1, |κ t| * t ^ 2 ≤ 1)
    {G : E → V} {G' : E → E →L[ℝ] V} {N C : ℝ}
    (hG : ∀ y ∈ punct r₀, HasFDerivAt G (G' y) y) (hGc : ContinuousOn G' (punct r₀))
    (hGb : ∀ y ∈ punct r₀, ‖G y‖ ≤ N * ‖y‖ ^ 2) (hG'b : ∀ y ∈ punct r₀, ‖G' y‖ ≤ C * ‖y‖)
    {x : E} (hx : x ∈ punct r₀) :
    HasFDerivAt (fun z => ∫ t in (0 : ℝ)..1, κ t • G (t • z))
      (∫ t in (0 : ℝ)..1, (κ t * t) • G' (t • x)) x := by
  have hx0 : 0 < ‖x‖ := (mem_punct.1 hx).1
  have hGcont : ContinuousOn G (punct r₀) := fun y hy =>
    (hG y hy).continuousAt.continuousWithinAt
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hG'b x hx)) hx0
  have hN : 0 ≤ N :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hGb x hx)) (pow_pos hx0 2)
  have hray : ∀ z : E, ContinuousOn (fun t : ℝ => t • z) (Ioc 0 1) := fun z =>
    (continuous_id.smul continuous_const).continuousOn
  have hmaps : ∀ z : E, z ∈ punct r₀ → MapsTo (fun t : ℝ => t • z) (Ioc 0 1) (punct r₀) :=
    fun z hz t ht => smul_mem_punct hz ht.1 ht.2
  have hI : Set.uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := 0) (b := 1) (bound := fun _ => C * r₀)
    (F := fun z t => κ t • G (t • z)) (F' := fun z t => (κ t * t) • G' (t • z))
    ((isOpen_punct r₀).mem_nhds hx) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [(isOpen_punct r₀).mem_nhds hx] with z hz
    rw [hI]
    exact (hκ.smul (hGcont.comp (hray z) (hmaps z hz))).aestronglyMeasurable measurableSet_Ioc
  · refine intervalIntegrable_of_continuousOn_Ioc zero_le_one
      (hκ.smul (hGcont.comp (hray x) (hmaps x hx))) (K := N * ‖x‖ ^ 2) ?_
    intro t ht
    have htx := smul_mem_punct hx ht.1 ht.2
    rw [norm_smul, Real.norm_eq_abs]
    calc |κ t| * ‖G (t • x)‖ ≤ |κ t| * (N * ‖t • x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hGb _ htx) (abs_nonneg _)
      _ = (|κ t| * t ^ 2) * (N * ‖x‖ ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]; ring
      _ ≤ 1 * (N * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hκb t ht) (by positivity)
      _ = N * ‖x‖ ^ 2 := one_mul _
  · rw [hI]
    exact ((hκ.mul continuousOn_id).smul (hGc.comp (hray x) (hmaps x hx))).aestronglyMeasurable
      measurableSet_Ioc
  · refine Eventually.of_forall fun t ht z hz => ?_
    rw [hI] at ht
    have htz := smul_mem_punct hz ht.1 ht.2
    have hkt : 0 ≤ |κ t| * t := mul_nonneg (abs_nonneg _) ht.1.le
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    calc |κ t| * t * ‖G' (t • z)‖ ≤ |κ t| * t * (C * ‖t • z‖) :=
          mul_le_mul_of_nonneg_left (hG'b _ htz) hkt
      _ = (|κ t| * t ^ 2) * (C * ‖z‖) := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]; ring
      _ ≤ 1 * (C * r₀) :=
          mul_le_mul (hκb t ht) (mul_le_mul_of_nonneg_left (mem_punct.1 hz).2.le hC)
            (mul_nonneg hC (norm_nonneg _)) zero_le_one
      _ = C * r₀ := one_mul _
  · refine Eventually.of_forall fun t ht z hz => ?_
    rw [hI] at ht
    have htz := smul_mem_punct hz ht.1 ht.2
    have h1 : HasFDerivAt (fun z : E => t • z) (t • ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).const_smul t
    refine (((hG _ htz).comp z h1).const_smul (κ t)).congr_fderiv ?_
    ext v
    simp [smul_smul]

omit [CompleteSpace V] in
/-- The weighted mass of the differentiated radial kernel: if `|κ(t)| t² ≤ t^j` on `(0, 1]` and
`|DG(y)| ≤ C |y|`, then `|∫₀¹ κ(t) t DG(t x) dt| ≤ C / (j + 1) |x|`. -/
theorem norm_ray_deriv_integral_le {κ : ℝ → ℝ} {j : ℕ}
    (hκm : ∀ t ∈ Ioc (0 : ℝ) 1, |κ t| * t ^ 2 ≤ t ^ j)
    {G' : E → E →L[ℝ] V} {C : ℝ} (hG'b : ∀ y ∈ punct r₀, ‖G' y‖ ≤ C * ‖y‖)
    {x : E} (hx : x ∈ punct r₀) :
    ‖∫ t in (0 : ℝ)..1, (κ t * t) • G' (t • x)‖ ≤ C / (j + 1) * ‖x‖ := by
  have hx0 : 0 < ‖x‖ := (mem_punct.1 hx).1
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hG'b x hx)) hx0
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1)
    (f := fun t : ℝ => (κ t * t) • G' (t • x)) (g := fun t => C * ‖x‖ * t ^ j) zero_le_one
    (Eventually.of_forall fun t ht => by
      have htx := smul_mem_punct hx ht.1 ht.2
      have hkt : 0 ≤ |κ t| * t := mul_nonneg (abs_nonneg _) ht.1.le
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      calc |κ t| * t * ‖G' (t • x)‖ ≤ |κ t| * t * (C * ‖t • x‖) :=
            mul_le_mul_of_nonneg_left (hG'b _ htx) hkt
        _ = (|κ t| * t ^ 2) * (C * ‖x‖) := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le]; ring
        _ ≤ t ^ j * (C * ‖x‖) :=
            mul_le_mul_of_nonneg_right (hκm t ht) (mul_nonneg hC hx0.le)
        _ = C * ‖x‖ * t ^ j := by ring)
    ((continuous_const.mul (continuous_pow j)).intervalIntegrable 0 1)
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  ring

variable {W : E → V} {W' : E → E →L[ℝ] V} {F : E → V}

/-- **Derivative version of `lem:rem` for `W`**: if moreover `F` is `C¹` with `|DF(y)| ≤ C' |y|`,
then `DW(x) = ∫₀¹ t⁻² t DF(t x) dt` and `|DW(x)| ≤ C' |x|`. -/
theorem radial_ode_deriv_gain {C C' : ℝ} {F' : E → E →L[ℝ] V}
    (hW : ∀ y ∈ punct r₀, HasFDerivAt W (W' y) y) (hE : ∀ y ∈ punct r₀, W' y y - W y = F y)
    (hFb : ∀ y ∈ punct r₀, ‖F y‖ ≤ C * ‖y‖ ^ 2)
    (hWo : Tendsto (fun y : E => ‖y‖⁻¹ * ‖W y‖) (𝓝[≠] 0) (𝓝 0))
    (hF : ∀ y ∈ punct r₀, HasFDerivAt F (F' y) y) (hF'c : ContinuousOn F' (punct r₀))
    (hF'b : ∀ y ∈ punct r₀, ‖F' y‖ ≤ C' * ‖y‖) {x : E} (hx : x ∈ punct r₀) :
    W' x = (∫ t in (0 : ℝ)..1, ((t ^ 2)⁻¹ * t) • F' (t • x)) ∧ ‖W' x‖ ≤ C' * ‖x‖ := by
  have hFc : ContinuousOn F (punct r₀) := fun y hy => (hF y hy).continuousAt.continuousWithinAt
  have hκ : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioc 0 1) :=
    (continuous_pow 2).continuousOn.inv₀ fun t ht => (pow_pos ht.1 2).ne'
  have hκ1 : ∀ t ∈ Ioc (0 : ℝ) 1, |(t ^ 2)⁻¹| * t ^ 2 ≤ t ^ 0 := fun t ht => by
    rw [abs_of_pos (inv_pos.2 (pow_pos ht.1 2)), inv_mul_cancel₀ (pow_pos ht.1 2).ne', pow_zero]
  have hD := hasFDerivAt_ray_integral hκ (fun t ht => (hκ1 t ht).trans (by rw [pow_zero]))
    hF hF'c hFb hF'b hx
  have hev : W =ᶠ[𝓝 x] fun z => ∫ t in (0 : ℝ)..1, (t ^ 2)⁻¹ • F (t • z) := by
    filter_upwards [(isOpen_punct r₀).mem_nhds hx] with z hz
    exact radial_ode_integral_rep hW hE hFc hFb hWo hz
  have heq := (hW x hx).unique (hD.congr_of_eventuallyEq hev)
  refine ⟨heq, ?_⟩
  rw [heq]
  have := norm_ray_deriv_integral_le hκ1 hF'b hx
  simpa using this

/-- **Derivative version of `lem:rem` for `g`**: if `W` is `C¹` with `|DW(y)| ≤ C' |y|`, then
`|Dg(x)| ≤ ½ C' |x|`. -/
theorem euler_deriv_gain {g : E → V} {g' : E → E →L[ℝ] V} {g₀ : V} {C C' : ℝ}
    (hg : ∀ y ∈ punct r₀, HasFDerivAt g (g' y) y) (hE : ∀ y ∈ punct r₀, g' y y = W y)
    (hWb : ∀ y ∈ punct r₀, ‖W y‖ ≤ C * ‖y‖ ^ 2) (hg₀ : Tendsto g (𝓝[≠] 0) (𝓝 g₀))
    (hW : ∀ y ∈ punct r₀, HasFDerivAt W (W' y) y) (hW'c : ContinuousOn W' (punct r₀))
    (hW'b : ∀ y ∈ punct r₀, ‖W' y‖ ≤ C' * ‖y‖) {x : E} (hx : x ∈ punct r₀) :
    g' x = (∫ t in (0 : ℝ)..1, (t⁻¹ * t) • W' (t • x)) ∧ ‖g' x‖ ≤ C' / 2 * ‖x‖ := by
  have hWc : ContinuousOn W (punct r₀) := fun y hy => (hW y hy).continuousAt.continuousWithinAt
  have hκ : ContinuousOn (fun t : ℝ => t⁻¹) (Ioc 0 1) :=
    continuousOn_inv₀.mono fun t ht => ht.1.ne'
  have hκ1 : ∀ t ∈ Ioc (0 : ℝ) 1, |t⁻¹| * t ^ 2 ≤ t ^ 1 := fun t ht => by
    rw [abs_of_pos (inv_pos.2 ht.1), pow_one, sq, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
  have hD := (hasFDerivAt_ray_integral hκ (fun t ht => (hκ1 t ht).trans (by simpa using ht.2))
    hW hW'c hWb hW'b hx).const_add g₀
  have hev : g =ᶠ[𝓝 x] fun z => g₀ + ∫ t in (0 : ℝ)..1, t⁻¹ • W (t • z) := by
    filter_upwards [(isOpen_punct r₀).mem_nhds hx] with z hz
    exact sub_eq_iff_eq_add'.1 (euler_integral_rep hg hE hWc hWb hg₀ hz)
  have heq := (hg x hx).unique (hD.congr_of_eventuallyEq hev)
  refine ⟨heq, ?_⟩
  rw [heq]
  have := norm_ray_deriv_integral_le hκ1 hW'b hx
  norm_num at this ⊢
  exact this

end RadialDeriv

/-! ### Radial integration with a homogeneous quadratic leading term -/

section Leading

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {r₀ : ℝ} {W : E → V} {W' : E → E →L[ℝ] V} {F : E → V}

/-- **Cubic remainder of `(E - 1)⁻¹`**: if `(E - 1) W = F` with `W = o(|x|)` and
`F = L + O(|x|³)` for a homogeneous quadratic `L` (`L(t y) = t² L(y)`, so `(E - 1) L = L`), then
`W = L + O(|x|³)`: `|W(x) - L(x)| ≤ ½ C |x|³`. -/
theorem radial_ode_leading_gain {L : E → V} {C CF : ℝ}
    (hW : ∀ y ∈ punct r₀, HasFDerivAt W (W' y) y) (hE : ∀ y ∈ punct r₀, W' y y - W y = F y)
    (hF : ContinuousOn F (punct r₀)) (hFb : ∀ y ∈ punct r₀, ‖F y‖ ≤ CF * ‖y‖ ^ 2)
    (hWo : Tendsto (fun y : E => ‖y‖⁻¹ * ‖W y‖) (𝓝[≠] 0) (𝓝 0))
    (hL : ∀ (t : ℝ) (y : E), L (t • y) = t ^ 2 • L y)
    (hR : ∀ y ∈ punct r₀, ‖F y - L y‖ ≤ C * ‖y‖ ^ 3) {x : E} (hx : x ∈ punct r₀) :
    ‖W x - L x‖ ≤ C / 2 * ‖x‖ ^ 3 := by
  rw [radial_ode_integral_rep hW hE hF hFb hWo hx]
  have hconst : ∫ t in (0 : ℝ)..1, (t ^ 2)⁻¹ • L (t • x) = L x := by
    have : EqOn (fun t : ℝ => (t ^ 2)⁻¹ • L (t • x)) (fun _ => L x) (Ioc 0 1) := by
      intro t ht
      simp only [hL, smul_smul]
      rw [inv_mul_cancel₀ (pow_ne_zero 2 ht.1.ne'), one_smul]
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
        (t ^ 2)⁻¹ • L (t • x) = (fun _ : ℝ => L x) t := Eventually.of_forall fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht; exact this ht
    rw [intervalIntegral.integral_congr_ae hae]
    simp
  have hI1 := intervalIntegrable_ray_inv_sq hx hF hFb zero_le_one le_rfl
  have hI2 : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ • L (t • x)) volume 0 1 := by
    refine (intervalIntegrable_const (c := L x)).congr ?_
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    simp only [hL, smul_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero 2 ht.1.ne'), one_smul]
  rw [← hconst, ← intervalIntegral.integral_sub hI1 hI2]
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1)
    (f := fun t : ℝ => (t ^ 2)⁻¹ • F (t • x) - (t ^ 2)⁻¹ • L (t • x))
    (g := fun t => C * ‖x‖ ^ 3 * t) zero_le_one
    (Eventually.of_forall fun t ht => by
      have htx := smul_mem_punct hx ht.1 ht.2
      rw [← smul_sub, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg ht.1.le]
      calc (t ^ 2)⁻¹ * ‖F (t • x) - L (t • x)‖ ≤ (t ^ 2)⁻¹ * (C * ‖t • x‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (hR _ htx) (by have := ht.1; positivity)
        _ = C * ‖x‖ ^ 3 * t := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le]
            field_simp [ht.1.ne'])
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

omit [CompleteSpace V] in
/-- **Cubic remainder of `E⁻¹`**: if `E g = W` with `g → g₀` and `W = L + O(|x|³)` for a homogeneous
quadratic `L`, then `g = g₀ + ½ L + O(|x|³)`: `|g(x) - g₀ - ½ L(x)| ≤ ⅓ C |x|³`. -/
theorem euler_leading_gain [CompleteSpace V] {g : E → V} {g' : E → E →L[ℝ] V} {g₀ : V}
    {L : E → V} {C CW : ℝ}
    (hg : ∀ y ∈ punct r₀, HasFDerivAt g (g' y) y) (hE : ∀ y ∈ punct r₀, g' y y = W y)
    (hWc : ContinuousOn W (punct r₀)) (hWb : ∀ y ∈ punct r₀, ‖W y‖ ≤ CW * ‖y‖ ^ 2)
    (hg₀ : Tendsto g (𝓝[≠] 0) (𝓝 g₀))
    (hL : ∀ (t : ℝ) (y : E), L (t • y) = t ^ 2 • L y)
    (hR : ∀ y ∈ punct r₀, ‖W y - L y‖ ≤ C * ‖y‖ ^ 3) {x : E} (hx : x ∈ punct r₀) :
    ‖g x - g₀ - (1 / 2 : ℝ) • L x‖ ≤ C / 3 * ‖x‖ ^ 3 := by
  rw [euler_integral_rep hg hE hWc hWb hg₀ hx]
  have hconst : ∫ t in (0 : ℝ)..1, t⁻¹ • L (t • x) = (1 / 2 : ℝ) • L x := by
    have : EqOn (fun t : ℝ => t⁻¹ • L (t • x)) (fun t => t • L x) (Ioc 0 1) := by
      intro t ht
      simp only [hL, smul_smul]
      congr 1
      field_simp [ht.1.ne']
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
        t⁻¹ • L (t • x) = (fun t : ℝ => t • L x) t := Eventually.of_forall fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht; exact this ht
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_smul_const, integral_id]
    norm_num
  have hI1 := intervalIntegrable_ray_inv hWc hWb hx
  have hI2 : IntervalIntegrable (fun t : ℝ => t⁻¹ • L (t • x)) volume 0 1 := by
    refine ((continuous_id.smul continuous_const).intervalIntegrable (μ := volume) 0 1
      (u := fun t : ℝ => t • L x)).congr ?_
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    simp only [hL, smul_smul]
    congr 1
    field_simp [ht.1.ne']
  rw [← hconst, ← intervalIntegral.integral_sub hI1 hI2]
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 1)
    (f := fun t : ℝ => t⁻¹ • W (t • x) - t⁻¹ • L (t • x))
    (g := fun t => C * ‖x‖ ^ 3 * t ^ 2) zero_le_one
    (Eventually.of_forall fun t ht => by
      have htx := smul_mem_punct hx ht.1 ht.2
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le]
      calc t⁻¹ * ‖W (t • x) - L (t • x)‖ ≤ t⁻¹ * (C * ‖t • x‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (hR _ htx) (by have := ht.1; positivity)
        _ = C * ‖x‖ ^ 3 * t ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le]
            field_simp [ht.1.ne'])
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

end Leading

/-! ### Factored metric coincidence (line 559) -/

section Factored

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {r₀ : ℝ}

/-- **Factored metric coincidence** (line 559): two radial-gauge pairs `(W₁, g₁)`, `(W₂, g₂)` on the
punctured ball solving `(E - 1) Wᵢ = Φ(gᵢ, Wᵢ)` with `gᵢ = g₀ + ∫₀¹ t⁻¹ Wᵢ(t x) dt`, vanishing
quadratically (`Wᵢ = O(r²)`), whose right-hand sides differ by at most
`κ (|g₁ - g₂| + |W₁ - W₂|)` with `κ ≤ ⅓`, coincide. In the weighted norm
`N = sup |W₁ - W₂| / r²` the radial average `E⁻¹` has mass `½` and `(E - 1)⁻¹` has mass `1`, so
`N ≤ (3κ/2) N ≤ ½ N`. -/
theorem factored_metric_unique_on_ball {W₁ W₂ g₁ g₂ : E → V} {W₁' W₂' : E → E →L[ℝ] V}
    {g₀ : V} {Φ : E → V → V → V} {κ C₁ C₂ : ℝ}
    (hW₁ : ∀ y ∈ punct r₀, HasFDerivAt W₁ (W₁' y) y)
    (hW₂ : ∀ y ∈ punct r₀, HasFDerivAt W₂ (W₂' y) y)
    (hE₁ : ∀ y ∈ punct r₀, W₁' y y - W₁ y = Φ y (g₁ y) (W₁ y))
    (hE₂ : ∀ y ∈ punct r₀, W₂' y y - W₂ y = Φ y (g₂ y) (W₂ y))
    (hc₁ : ContinuousOn (fun y => Φ y (g₁ y) (W₁ y)) (punct r₀))
    (hc₂ : ContinuousOn (fun y => Φ y (g₂ y) (W₂ y)) (punct r₀))
    (hq₁ : ∀ y ∈ punct r₀, ‖W₁ y‖ ≤ C₁ * ‖y‖ ^ 2) (hq₂ : ∀ y ∈ punct r₀, ‖W₂ y‖ ≤ C₂ * ‖y‖ ^ 2)
    (hg₁ : ∀ x ∈ punct r₀, g₁ x = g₀ + ∫ t in (0 : ℝ)..1, t⁻¹ • W₁ (t • x))
    (hg₂ : ∀ x ∈ punct r₀, g₂ x = g₀ + ∫ t in (0 : ℝ)..1, t⁻¹ • W₂ (t • x))
    (hΦ : ∀ y ∈ punct r₀, ‖Φ y (g₁ y) (W₁ y) - Φ y (g₂ y) (W₂ y)‖ ≤
      κ * (‖g₁ y - g₂ y‖ + ‖W₁ y - W₂ y‖))
    (hκ : 0 ≤ κ) (hκ3 : κ ≤ 1 / 3) :
    ∀ x ∈ punct r₀, W₁ x = W₂ x ∧ g₁ x = g₂ x := by
  intro x hx
  have hr : 0 < r₀ := (mem_punct.1 hx).1.trans (mem_punct.1 hx).2
  -- Continuity of the `Wᵢ` on the punctured ball.
  have hWc₁ : ContinuousOn W₁ (punct r₀) := fun y hy => (hW₁ y hy).continuousAt.continuousWithinAt
  have hWc₂ : ContinuousOn W₂ (punct r₀) := fun y hy => (hW₂ y hy).continuousAt.continuousWithinAt
  -- The difference of the metrics is the radial average of the difference.
  have hgdiff : ∀ y ∈ punct r₀,
      g₁ y - g₂ y = ∫ t in (0 : ℝ)..1, t⁻¹ • (W₁ - W₂) (t • y) := by
    intro y hy
    rw [hg₁ y hy, hg₂ y hy, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (intervalIntegrable_ray_inv hWc₁ hq₁ hy)
        (intervalIntegrable_ray_inv hWc₂ hq₂ hy)]
    simp only [Pi.sub_apply, smul_sub]
  -- The contraction step `N ↦ N / 2`.
  have step : ∀ N : ℝ, (∀ y ∈ punct r₀, ‖(W₁ - W₂) y‖ ≤ N * ‖y‖ ^ 2) →
      ∀ y ∈ punct r₀, ‖(W₁ - W₂) y‖ ≤ N / 2 * ‖y‖ ^ 2 := by
    intro N hN
    have hN0 : ∀ y ∈ punct r₀, ‖(W₁ - W₂) y‖ ≤ N * ‖y‖ ^ 2 := hN
    have hFb : ∀ y ∈ punct r₀,
        ‖Φ y (g₁ y) (W₁ y) - Φ y (g₂ y) (W₂ y)‖ ≤ N / 2 * ‖y‖ ^ 2 := by
      intro y hy
      have hg := norm_integral_ray_inv_le hN0 hy
      rw [← hgdiff y hy] at hg
      have hw := hN0 y hy
      simp only [Pi.sub_apply] at hw
      have hNn : 0 ≤ N * ‖y‖ ^ 2 := (norm_nonneg _).trans (hN0 y hy)
      calc _ ≤ κ * (‖g₁ y - g₂ y‖ + ‖W₁ y - W₂ y‖) := hΦ y hy
        _ ≤ κ * (N / 2 * ‖y‖ ^ 2 + N * ‖y‖ ^ 2) := by gcongr
        _ = (3 * κ) * (N * ‖y‖ ^ 2) / 2 := by ring
        _ ≤ 1 * (N * ‖y‖ ^ 2) / 2 := by gcongr; linarith
        _ = N / 2 * ‖y‖ ^ 2 := by ring
    intro y hy
    refine radial_ode_quad_gain (W' := W₁' - W₂')
      (F := fun y => Φ y (g₁ y) (W₁ y) - Φ y (g₂ y) (W₂ y))
      (fun y hy => (hW₁ y hy).sub (hW₂ y hy)) (fun y hy => ?_) (hc₁.sub hc₂) hFb
      (tendsto_of_quad_bound hr hN0) hy
    rw [← hE₁ y hy, ← hE₂ y hy]
    simp only [Pi.sub_apply, sub_apply]
    abel
  -- Iterate from the a priori bound `N₀ = C₁ + C₂`.
  have hiter : ∀ k : ℕ, ∀ y ∈ punct r₀, ‖(W₁ - W₂) y‖ ≤ (C₁ + C₂) / 2 ^ k * ‖y‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [pow_zero, div_one, Pi.sub_apply]
      calc ‖W₁ y - W₂ y‖ ≤ ‖W₁ y‖ + ‖W₂ y‖ := norm_sub_le _ _
        _ ≤ C₁ * ‖y‖ ^ 2 + C₂ * ‖y‖ ^ 2 := add_le_add (hq₁ y hy) (hq₂ y hy)
        _ = (C₁ + C₂) * ‖y‖ ^ 2 := by ring
    | succ k ih =>
      intro y hy
      have := step _ ih y hy
      rw [pow_succ, ← div_div]
      exact this
  have hzero : ∀ y ∈ punct r₀, (W₁ - W₂) y = 0 := by
    intro y hy
    have : Tendsto (fun k : ℕ => (C₁ + C₂) / 2 ^ k) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 < 1 by norm_num)).const_mul (C₁ + C₂)
      simp only [mul_zero] at h
      refine h.congr fun k => ?_
      rw [div_pow, one_pow]; ring
    have hlim := this.mul_const (‖y‖ ^ 2)
    rw [zero_mul] at hlim
    exact norm_le_zero_iff.1 (ge_of_tendsto hlim (Eventually.of_forall fun k => hiter k y hy))
  refine ⟨sub_eq_zero.1 (hzero x hx), sub_eq_zero.1 ?_⟩
  rw [hgdiff x hx]
  have hcongr : EqOn (fun t : ℝ => t⁻¹ • (W₁ - W₂) (t • x)) (fun _ => (0 : V)) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rcases ht.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · simp only
      rw [hzero _ (smul_mem_punct hx h0 ht.2), smul_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

end Factored

/-! ### Quasiconvex Lipschitz extension across the puncture -/

section Lipschitz

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In dimension at least two, every line through the origin misses some vector. -/
theorem exists_not_mem_span_singleton (h2 : 2 ≤ Module.finrank ℝ E) (x : E) :
    ∃ u : E, u ∉ (ℝ ∙ x) := by
  by_contra hcon
  push Not at hcon
  have htop : (ℝ ∙ x) = ⊤ := eq_top_iff.2 fun u _ => hcon u
  have h1 := finrank_span_le_card (R := ℝ) ({x} : Set E)
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h1
  rw [htop, finrank_top] at h1
  omega

/-- A segment from a nonzero point `x` to a point `t u` with `t > 0` and `u ∉ ℝ x` avoids the
origin. -/
theorem zero_not_mem_segment_of_not_mem_span {x u : E} (hx : x ≠ 0) (hu : u ∉ (ℝ ∙ x))
    {t : ℝ} (ht : 0 < t) : (0 : E) ∉ segment ℝ x (t • u) := by
  rintro ⟨a, b, ha, hb, hab, h⟩
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    simp only [zero_smul, add_zero] at h
    rw [show a = 1 by linarith, one_smul] at h
    exact hx h
  · apply hu
    rw [Submodule.mem_span_singleton]
    refine ⟨-(a / (b * t)), ?_⟩
    have h' : (b * t) • u = -(a • x) := by
      rw [mul_smul]; exact eq_neg_of_add_eq_zero_right h
    have hbt : b * t ≠ 0 := (mul_pos hb0 ht).ne'
    calc -(a / (b * t)) • x = (b * t)⁻¹ • -(a • x) := by
          rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      _ = u := by rw [← h', smul_smul, inv_mul_cancel₀ hbt, one_smul]

/-- **The punctured ball is quasiconvex with constant one**: a differentiable map with
`|Df| ≤ L` on `0 < |x| < r` is `L`-Lipschitz there, by detouring around the origin along
`[x, t u] ∪ [t u, y]` with `u ∉ ℝ x` and letting `t ↓ 0`. -/
theorem lipschitzOnWith_punct (h2 : 2 ≤ Module.finrank ℝ E) {f : E → V} {f' : E → E →L[ℝ] V}
    {L : NNReal} {r : ℝ} (hf : ∀ y ∈ punct r, HasFDerivAt f (f' y) y)
    (hb : ∀ y ∈ punct r, ‖f' y‖ ≤ L) : LipschitzOnWith L f (punct r) := by
  -- Mean value inequality on a segment inside the punctured ball.
  have mvt : ∀ x ∈ punct r, ∀ y ∈ punct r, (0 : E) ∉ segment ℝ x y →
      ‖f y - f x‖ ≤ L * ‖y - x‖ := by
    intro x hx y hy h0
    have hsub : segment ℝ x y ⊆ punct r := by
      intro z hz
      exact ⟨(convex_ball (0 : E) r).segment_subset hx.1 hy.1 hz,
        fun hz0 => h0 (by simpa [mem_singleton_iff.1 hz0] using hz)⟩
    exact (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hf z (hsub hz)).hasFDerivWithinAt) (fun z hz => hb z (hsub hz))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (f x), norm_sub_rev x]
  by_cases h0 : (0 : E) ∈ segment ℝ x y
  swap
  · exact mvt x hx y hy h0
  -- The segment passes through the origin: detour.
  have hx0 : x ≠ 0 := norm_pos_iff.1 (mem_punct.1 hx).1
  have hy0 : y ≠ 0 := norm_pos_iff.1 (mem_punct.1 hy).1
  have hr : 0 < r := (mem_punct.1 hx).1.trans (mem_punct.1 hx).2
  have hsum : ‖x‖ + ‖y‖ = ‖y - x‖ := by
    have := dist_add_dist_of_mem_segment h0
    simp only [dist_eq_norm, sub_zero, zero_sub, norm_neg] at this
    rw [norm_sub_rev]; exact this
  -- `y` lies on the line through `x`.
  have hyx : y ∈ (ℝ ∙ x) := by
    obtain ⟨a, b, ha, hb, hab, h⟩ := h0
    rcases hb.eq_or_lt with hb0 | hb0
    · subst hb0
      simp only [zero_smul, add_zero] at h
      rw [show a = 1 by linarith, one_smul] at h
      exact absurd h hx0
    · rw [Submodule.mem_span_singleton]
      refine ⟨-(a / b), ?_⟩
      have h' : b • y = -(a • x) := eq_neg_of_add_eq_zero_right h
      calc -(a / b) • x = b⁻¹ • -(a • x) := by
            rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
        _ = y := by rw [← h', smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]
  obtain ⟨u, hu⟩ := exists_not_mem_span_singleton h2 x
  have hu0 : u ≠ 0 := fun h => hu (h ▸ Submodule.zero_mem _)
  have huy : u ∉ (ℝ ∙ y) := fun h => hu (Submodule.span_le.2
    (Set.singleton_subset_iff.2 hyx) h)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t : ℝ := min (r / (2 * (‖u‖ + 1))) (ε / (2 * ((L : ℝ) + 1) * (‖u‖ + 1))) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have hz : t • u ∈ punct r := by
    rw [mem_punct, norm_smul, Real.norm_of_nonneg ht0.le]
    refine ⟨mul_pos ht0 (norm_pos_iff.2 hu0), ?_⟩
    calc t * ‖u‖ ≤ r / (2 * (‖u‖ + 1)) * (‖u‖ + 1) :=
          mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg _) (by positivity)
      _ < r := by field_simp; linarith
  have h1 := mvt x hx (t • u) hz (zero_not_mem_segment_of_not_mem_span hx0 hu ht0)
  have h2' := mvt y hy (t • u) hz (zero_not_mem_segment_of_not_mem_span hy0 huy ht0)
  have htu : t * ‖u‖ * (2 * ((L : ℝ) + 1)) ≤ ε := by
    calc t * ‖u‖ * (2 * ((L : ℝ) + 1)) ≤ ε / (2 * ((L : ℝ) + 1) * (‖u‖ + 1)) * (‖u‖ + 1) *
          (2 * ((L : ℝ) + 1)) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε := by field_simp
  calc ‖f y - f x‖ = ‖(f (t • u) - f x) - (f (t • u) - f y)‖ := by congr 1; abel
    _ ≤ ‖f (t • u) - f x‖ + ‖f (t • u) - f y‖ := norm_sub_le _ _
    _ ≤ L * ‖t • u - x‖ + L * ‖t • u - y‖ := add_le_add h1 h2'
    _ ≤ L * (‖x‖ + t * ‖u‖) + L * (‖y‖ + t * ‖u‖) := by
        gcongr
        · calc ‖t • u - x‖ ≤ ‖t • u‖ + ‖x‖ := norm_sub_le _ _
            _ = ‖x‖ + t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]; ring
        · calc ‖t • u - y‖ ≤ ‖t • u‖ + ‖y‖ := norm_sub_le _ _
            _ = ‖y‖ + t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]; ring
    _ = L * ‖y - x‖ + t * ‖u‖ * (2 * (L : ℝ)) := by rw [← hsum]; ring
    _ ≤ L * ‖y - x‖ + ε := by
        have : t * ‖u‖ * (2 * (L : ℝ)) ≤ t * ‖u‖ * (2 * ((L : ℝ) + 1)) := by
          have : 0 ≤ t * ‖u‖ := by positivity
          nlinarith
        linarith

/-- The origin is adherent to the punctured ball. -/
theorem zero_mem_closure_punct [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    (0 : E) ∈ closure (punct r) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(min ε r / 2) • e, ?_, ?_⟩
  · rw [mem_punct, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    exact ⟨by positivity, by linarith [min_le_right ε r]⟩
  · rw [dist_eq_norm, zero_sub, norm_neg, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith [min_le_left ε r]

variable [CompleteSpace V]

open scoped Classical in
/-- **Lipschitz extension across the puncture**: a differentiable map on `0 < |x| < r` with
`|Df| ≤ L` (in dimension at least two) has a limit at the origin, and setting it there gives an
`L`-Lipschitz map on the whole ball `|x| < r`. The extension is unique among maps continuous on the
ball and agreeing with `f` off the origin. -/
theorem lipschitz_extension_punctured_ball (h2 : 2 ≤ Module.finrank ℝ E) {f : E → V}
    {f' : E → E →L[ℝ] V} {L : NNReal} {r : ℝ} (hr : 0 < r)
    (hf : ∀ y ∈ punct r, HasFDerivAt f (f' y) y) (hb : ∀ y ∈ punct r, ‖f' y‖ ≤ L) :
    ∃ f₀ : V, Tendsto f (𝓝[punct r] 0) (𝓝 f₀) ∧
      LipschitzOnWith L (Function.update f 0 f₀) (ball 0 r) ∧
      ∀ g : E → V, ContinuousOn g (ball 0 r) → EqOn g f (punct r) →
        EqOn g (Function.update f 0 f₀) (ball 0 r) := by
  have hE : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hlip := lipschitzOnWith_punct h2 hf hb
  have hne : NeBot (𝓝[punct r] (0 : E)) :=
    mem_closure_iff_nhdsWithin_neBot.1 (zero_mem_closure_punct hr)
  -- The image filter is Cauchy.
  have hcauchy : Cauchy (map f (𝓝[punct r] (0 : E))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set δ := ε / (4 * ((L : ℝ) + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    refine ⟨f '' (punct r ∩ ball 0 δ), image_mem_map ?_, ?_⟩
    · exact inter_mem_nhdsWithin _ (ball_mem_nhds 0 hδ0)
    · rintro _ ⟨a, ⟨hap, ha⟩, rfl⟩ _ ⟨b, ⟨hbp, hb'⟩, rfl⟩
      have hab : dist a b ≤ 2 * δ := by
        calc dist a b ≤ dist a 0 + dist 0 b := dist_triangle _ _ _
          _ ≤ δ + δ := by
              rw [mem_ball] at ha hb'
              rw [dist_comm 0 b]
              exact add_le_add ha.le hb'.le
          _ = 2 * δ := by ring
      calc dist (f a) (f b) ≤ L * dist a b := hlip.dist_le_mul a hap b hbp
        _ ≤ ((L : ℝ) + 1) * (2 * δ) := by
            gcongr
            linarith
        _ = ε / 2 := by rw [hδ]; field_simp; ring
        _ < ε := by linarith
  obtain ⟨f₀, hf₀⟩ := CompleteSpace.complete hcauchy
  have hf₀' : Tendsto f (𝓝[punct r] 0) (𝓝 f₀) := hf₀
  -- The limit is within `L |y|` of `f y`.
  have hdist : ∀ y ∈ punct r, dist f₀ (f y) ≤ L * dist 0 y := by
    intro y hy
    have h1 : Tendsto (fun z => dist (f z) (f y)) (𝓝[punct r] 0) (𝓝 (dist f₀ (f y))) :=
      hf₀'.dist tendsto_const_nhds
    have h2 : Tendsto (fun z : E => (L : ℝ) * dist z y) (𝓝[punct r] 0) (𝓝 (L * dist 0 y)) :=
      ((continuous_const.mul (continuous_id.dist continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto h1 h2
      (eventually_nhdsWithin_of_forall fun z hz => hlip.dist_le_mul z hz y hy)
  refine ⟨f₀, hf₀', ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · subst hx0; subst hy0; simp
    · subst hx0
      rw [Function.update_self, Function.update_of_ne hy0]
      exact hdist y ⟨hy, hy0⟩
    · subst hy0
      rw [Function.update_self, Function.update_of_ne hx0, dist_comm, dist_comm x]
      exact hdist x ⟨hx, hx0⟩
    · rw [Function.update_of_ne hx0, Function.update_of_ne hy0]
      exact hlip.dist_le_mul x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
  · intro g hg hgf x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [Function.update_self]
      have hg0 : Tendsto g (𝓝[punct r] 0) (𝓝 (g 0)) :=
        (ContinuousWithinAt.mono (hg 0 hx) (fun z (hz : z ∈ punct r) => hz.1)).tendsto
      have hgf' : Tendsto g (𝓝[punct r] 0) (𝓝 f₀) :=
        hf₀'.congr' (eventually_nhdsWithin_of_forall fun z hz => (hgf hz).symm)
      exact tendsto_nhds_unique hg0 hgf'
    · rw [Function.update_of_ne hx0]
      exact hgf ⟨hx, hx0⟩

end Lipschitz

/-! ### The distributional equation across the puncture -/

section GreenAux

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second directional derivative: `D²g(x)(v, v) = ∂_v (∂_v g)(x)` for `g ∈ C²` near `x`. -/
theorem iteratedFDeriv_two_eq_fderiv_fderiv {g : E → F} {x : E} (hg : ContDiffAt ℝ 2 g x)
    (v : E) :
    iteratedFDeriv ℝ 2 g x ![v, v] = fderiv ℝ (fun y => fderiv ℝ g y v) x v := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [h.fderiv]
  simp

omit [NormedSpace ℝ E] in
/-- A product `h • k` with `h` continuous, `tsupport h ⊆ O` (open) and `k` continuous on `O` is
continuous. -/
theorem continuous_smul_of_tsupport {h : E → ℝ} {k : E → F} {O : Set E} (hO : IsOpen O)
    (hh : Continuous h) (hsub : tsupport h ⊆ O) (hk : ContinuousOn k O) :
    Continuous fun x => h x • k x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · exact hh.continuousAt.smul (hk.continuousAt (hO.mem_nhds hx))
  · have hx' : x ∉ tsupport h := fun h' => hx (hsub h')
    have hev : h =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
    refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [hev] with y hy
    simp [hy]

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
theorem integrable_smul_of_tsupport {h : E → ℝ} {k : E → F} {O : Set E} (hO : IsOpen O)
    (hh : Continuous h) (hc : HasCompactSupport h) (hsub : tsupport h ⊆ O)
    (hk : ContinuousOn k O) {μ : Measure E} [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun x => h x • k x) μ :=
  (continuous_smul_of_tsupport hO hh hsub hk).integrable_of_hasCompactSupport
    (hc.smul_right (f' := k))

/-- **Double integration by parts in one direction**: for `φ ∈ C²_c` with `tsupport φ ⊆ O` and
`U ∈ C²(O)`, `∫ ∂_v∂_v φ • U = ∫ φ • ∂_v∂_v U`. -/
theorem integral_second_deriv_smul_eq [FiniteDimensional ℝ E] {φ : E → ℝ} {U : E → F}
    {O : Set E} (hO : IsOpen O)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O)
    (hU : ContDiffOn ℝ 2 U O) (v : E) {μ : Measure E} [μ.IsAddHaarMeasure] :
    ∫ x, fderiv ℝ (fun y => fderiv ℝ φ y v) x v • U x ∂μ =
      ∫ x, φ x • fderiv ℝ (fun y => fderiv ℝ U y v) x v ∂μ := by
  set φ1 : E → ℝ := fun y => fderiv ℝ φ y v with hφ1
  set U1 : E → F := fun y => fderiv ℝ U y v with hU1
  -- Regularity.
  have hφ1C : ContDiff ℝ 1 φ1 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hφ1d : Differentiable ℝ φ1 := hφ1C.differentiable one_ne_zero
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1' : Continuous fun x => fderiv ℝ φ1 x v :=
    (hφ1C.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsub1 : tsupport φ1 ⊆ O := (tsupport_fderiv_apply_subset ℝ v).trans hφO
  have hsub2 : tsupport (fun x => fderiv ℝ φ1 x v) ⊆ O :=
    (tsupport_fderiv_apply_subset ℝ v).trans hsub1
  have hc1 : HasCompactSupport φ1 := hφc.fderiv_apply (𝕜 := ℝ) v
  have hc2 : HasCompactSupport fun x => fderiv ℝ φ1 x v := hc1.fderiv_apply (𝕜 := ℝ) v
  have hUc : ContinuousOn U O := hU.continuousOn
  have hU1C : ContDiffOn ℝ 1 U1 O :=
    (hU.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hU1c : ContinuousOn U1 O := hU1C.continuousOn
  have hU2c : ContinuousOn (fun x => fderiv ℝ U1 x v) O :=
    (hU1C.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hUd : ∀ x ∈ O, DifferentiableAt ℝ U x := fun x hx =>
    (hU.differentiableOn (by norm_num) x hx).differentiableAt (hO.mem_nhds hx)
  have hU1d : ∀ x ∈ O, DifferentiableAt ℝ U1 x := fun x hx =>
    (hU1C.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  -- First integration by parts: `∫ φ1 • ∂_v U = -∫ ∂_v φ1 • U`.
  have ibp1 : ∫ x, φ1 x • fderiv ℝ U x v ∂μ = -∫ x, fderiv ℝ φ1 x v • U x ∂μ :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (integrable_smul_of_tsupport hO hφ1' hc2 hsub2 hUc)
      (integrable_smul_of_tsupport hO hφ1d.continuous hc1 hsub1 hU1c)
      (integrable_smul_of_tsupport hO hφ1d.continuous hc1 hsub1 hUc)
      (fun x _ => hφ1d x) (fun x hx => hUd x (hsub1 hx))
  -- Second integration by parts: `∫ φ • ∂_v U1 = -∫ ∂_v φ • U1`.
  have ibp2 : ∫ x, φ x • fderiv ℝ U1 x v ∂μ = -∫ x, fderiv ℝ φ x v • U1 x ∂μ :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (integrable_smul_of_tsupport hO hφ1d.continuous hc1 hsub1 hU1c)
      (integrable_smul_of_tsupport hO hφd.continuous hφc hφO hU2c)
      (integrable_smul_of_tsupport hO hφd.continuous hφc hφO hU1c)
      (fun x _ => hφd x) (fun x hx => hU1d x (hφO hx))
  have e1 : (∫ x, φ1 x • fderiv ℝ U x v ∂μ) = ∫ x, fderiv ℝ φ x v • U1 x ∂μ := rfl
  rw [ibp2, ← e1, ibp1, neg_neg]

end GreenAux

section Green

open Laplacian InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian as a sum of second directional derivatives along an orthonormal basis. -/
theorem laplacian_eq_sum_fderiv {g : E → F} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_congr rfl fun i _ => iteratedFDeriv_two_eq_fderiv_fderiv hg _

variable [MeasurableSpace E] [BorelSpace E]

/-- **Punctured Green identity**: `∫ Δφ • U = ∫ φ • ΔU` for `φ ∈ C²_c` supported in an open set
`O` on which `U ∈ C²`. -/
theorem integral_laplacian_smul_eq {φ : E → ℝ} {U : E → F} {O : Set E} (hO : IsOpen O)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O)
    (hU : ContDiffOn ℝ 2 U O) {μ : Measure E} [μ.IsAddHaarMeasure] :
    ∫ x, Δ φ x • U x ∂μ = ∫ x, φ x • Δ U x ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hφ1C : ∀ v : E, ContDiff ℝ 1 fun y => fderiv ℝ φ y v := fun v =>
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hL : ∀ x, Δ φ x • U x = ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) • U x := by
    intro x
    rw [laplacian_eq_sum_fderiv hφ.contDiffAt, Finset.sum_smul]
  have hR : ∀ x, φ x • Δ U x = ∑ i, φ x • fderiv ℝ (fun y => fderiv ℝ U y (b i)) x (b i) := by
    intro x
    by_cases hx : x ∈ O
    · rw [laplacian_eq_sum_fderiv ((hU.contDiffAt (hO.mem_nhds hx))), Finset.smul_sum]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hφO h)
      simp [this]
  simp_rw [hL, hR]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_second_deriv_smul_eq hO hφ hφc hφO hU (b i)
  · intro i _
    have hU2c : ContinuousOn (fun x => fderiv ℝ (fun y => fderiv ℝ U y (b i)) x (b i)) O :=
      (((hU.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply
        contDiffOn_const).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
    exact integrable_smul_of_tsupport hO hφ.continuous hφc hφO hU2c
  · intro i _
    have hc : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) :=
      ((hφ1C (b i)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsub : tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i)) ⊆ O :=
      (tsupport_fderiv_apply_subset ℝ (b i)).trans
        ((tsupport_fderiv_apply_subset ℝ (b i)).trans hφO)
    have hcs : HasCompactSupport fun x => fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) :=
      (hφc.fderiv_apply (𝕜 := ℝ) (b i)).fderiv_apply (𝕜 := ℝ) (b i)
    exact integrable_smul_of_tsupport hO hc hcs hsub hU.continuousOn

omit [MeasurableSpace E] [BorelSpace E] in
/-- `|Δg(x)| ≤ dim E · |D²g(x)|`. -/
theorem norm_laplacian_le (g : E → F) (x : E) :
    ‖Δ g x‖ ≤ Module.finrank ℝ E * ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖iteratedFDeriv ℝ 2 g x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]‖
      ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
    intro i
    refine ((iteratedFDeriv ℝ 2 g x).le_opNorm _).trans (le_of_eq ?_)
    simp [Fin.prod_univ_two, (stdOrthonormalBasis ℝ E).orthonormal.1 i]
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem laplacian_eq_zero_of_notMem_tsupport {g : E → F} {x : E} (hx : x ∉ tsupport g) :
    Δ g x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have : iteratedFDeriv ℝ 2 g x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_iteratedFDeriv_subset 2 h)
  simp [this]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_laplacian {g : E → F} (hg : ContDiff ℝ 2 g) : Continuous (Δ g) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (hg.continuous_iteratedFDeriv (m := 2) le_rfl)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Derivatives of the rescaled function `x ↦ b(x/ε)`. -/
theorem norm_iteratedFDeriv_rescale_le {b : E → ℝ} (hb : ContDiff ℝ 2 b) {ε : ℝ} (hε : 0 < ε)
    (x : E) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => b (ε⁻¹ • y)) x‖ ≤
      ‖iteratedFDeriv ℝ k b (ε⁻¹ • x)‖ * ε⁻¹ ^ k := by
  set L : E →L[ℝ] E := ε⁻¹ • ContinuousLinearMap.id ℝ E
  have hfun : (fun y => b (ε⁻¹ • y)) = b ∘ L := by funext y; simp [L]
  rw [hfun, L.iteratedFDeriv_comp_right hb x (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ ε⁻¹ := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hε.le) ContinuousLinearMap.norm_id_le
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hLx : L x = ε⁻¹ • x := by simp [L]
  rw [hLx]
  gcongr

variable [Nontrivial E]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem ae_ne_zero_volume : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by
  rw [ae_iff]
  simp

omit [NormedSpace ℝ F] in
/-- An a.e.-measurable function bounded off the origin and vanishing off a compact set is
integrable. -/
theorem integrable_of_bound_off_zero {g : E → F} {K : Set E} (hK : IsCompact K)
    (hgm : AEStronglyMeasurable g volume) {C : ℝ} (hC : ∀ x, x ≠ 0 → ‖g x‖ ≤ C)
    (hs : ∀ x ∉ K, g x = 0) : Integrable g := by
  have hon : IntegrableOn g K := by
    refine Measure.integrableOn_of_bounded hK.measure_lt_top.ne hgm (M := C) ?_
    exact ae_restrict_of_ae (by filter_upwards [ae_ne_zero_volume] with x hx using hC x hx)
  exact (integrableOn_iff_integrable_of_support_subset
    (fun x hx => by_contra fun h => hx (hs x h))).1 hon

/-- An integral of a function vanishing off `closedBall 0 r`, bounded by `C` off the origin, is at
most `C · vol(closedBall 0 r)`. -/
theorem norm_integral_le_of_closedBall {g : E → F} {r C : ℝ} (hr : 0 ≤ r)
    (hC : ∀ x, x ≠ 0 → ‖g x‖ ≤ C) (hs : ∀ x ∉ closedBall (0 : E) r, g x = 0) :
    ‖∫ x, g x‖ ≤ C * (r ^ Module.finrank ℝ E * (volume (ball (0 : E) 1)).toReal) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have hfin : volume (closedBall (0 : E) r) < ⊤ := (isCompact_closedBall 0 r).measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const_ae (C := C) hfin ?_).trans (le_of_eq ?_)
  · exact ae_restrict_of_ae (by filter_upwards [ae_ne_zero_volume] with x hx using hC x hx)
  · rw [measureReal_def, Measure.addHaar_closedBall _ _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]

omit [Nontrivial E] in
/-- **The distributional equation across the puncture** (`lem:rem`): if `U ∈ C²` on the punctured
ball `0 < |x| < R` is bounded there, `ΔU = f` there with `f` bounded and measurable, and
`dim E ≥ 3`, then `∫ U Δψ = ∫ f ψ` for every `ψ ∈ C²_c(B_R)`. The proof multiplies `ψ` by the
radial cutoff `1 - b(x/ε)` vanishing near the origin; the commutator is `O(ε^{-2})` on the ball
`|x| ≤ 2ε` of volume `O(ε^d)`, so it is `O(ε^{d-2}) → 0`. Only boundedness of `U` is used. -/
theorem distributional_laplacian_across_puncture (hd : 3 ≤ Module.finrank ℝ E) {R M Mf : ℝ}
    {U f : E → F} (hU : ContDiffOn ℝ 2 U (punct R)) (hUb : ∀ x ∈ punct R, ‖U x‖ ≤ M)
    (hΔ : ∀ x ∈ punct R, Δ U x = f x) (hfm : AEStronglyMeasurable f volume)
    (hfb : ∀ x ∈ punct R, ‖f x‖ ≤ Mf)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψR : tsupport ψ ⊆ ball 0 R) :
    ∫ x, Δ ψ x • U x = ∫ x, ψ x • f x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := Module.finrank ℝ E
  set M' := max M 0
  set Mf' := max Mf 0
  have hUb' : ∀ x ∈ punct R, ‖U x‖ ≤ M' := fun x hx => (hUb x hx).trans (le_max_left _ _)
  have hfb' : ∀ x ∈ punct R, ‖f x‖ ≤ Mf' := fun x hx => (hfb x hx).trans (le_max_left _ _)
  have hM' : 0 ≤ M' := le_max_right _ _
  have hMf' : 0 ≤ Mf' := le_max_right _ _
  have hψ0 : ∀ x, x ∉ ball (0 : E) R → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψR h)
  have hUc : ContinuousOn U (punct R) := hU.continuousOn
  -- The bump function and its derivative bounds.
  let bump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  set b : E → ℝ := ⇑bump with hbdef
  have hbC : ContDiff ℝ 2 b := bump.contDiff
  have hb1 : ∀ x : E, ‖x‖ ≤ 1 → b x = 1 := fun x hx =>
    bump.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hx)
  have hb0 : ∀ x : E, 2 ≤ ‖x‖ → b x = 0 := by
    intro x hx
    by_contra h
    have : x ∈ Function.support b := h
    rw [bump.support_eq, mem_ball_zero_iff] at this
    exact absurd hx (not_le.2 this)
  have hbn : ∀ x, ‖b x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (bump.nonneg' x)]; exact bump.le_one
  obtain ⟨B1, hB1⟩ := (hbC.continuous_iteratedFDeriv (m := 1) (by norm_num)).bounded_above_of_compact_support
    (bump.hasCompactSupport.iteratedFDeriv 1)
  obtain ⟨B2, hB2⟩ := (hbC.continuous_iteratedFDeriv (m := 2) le_rfl).bounded_above_of_compact_support
    (bump.hasCompactSupport.iteratedFDeriv 2)
  obtain ⟨P0, hP0⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨P1, hP1⟩ := (hψ.continuous_iteratedFDeriv (m := 1) (by norm_num)).bounded_above_of_compact_support
    (hψc.iteratedFDeriv 1)
  obtain ⟨P2, hP2⟩ := (hψ.continuous_iteratedFDeriv (m := 2) le_rfl).bounded_above_of_compact_support
    (hψc.iteratedFDeriv 2)
  have hB1n : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  have hB2n : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  have hP0n : 0 ≤ P0 := (norm_nonneg _).trans (hP0 0)
  have hP1n : 0 ≤ P1 := (norm_nonneg _).trans (hP1 0)
  have hP2n : 0 ≤ P2 := (norm_nonneg _).trans (hP2 0)
  set K := P2 + 2 * B1 * P1 + B2 * P0 with hK
  have hKn : 0 ≤ K := by positivity
  -- The cutoff products `g ε = b(x/ε) ψ`.
  set g : ℝ → E → ℝ := fun ε x => b (ε⁻¹ • x) * ψ x with hgdef
  have hbε : ∀ ε : ℝ, ContDiff ℝ 2 (fun y : E => b (ε⁻¹ • y)) := fun ε =>
    hbC.comp (contDiff_const.smul contDiff_id)
  have hgC : ∀ ε, ContDiff ℝ 2 (g ε) := fun ε => (hbε ε).mul hψ
  have hgsub : ∀ ε, tsupport (g ε) ⊆ tsupport ψ := fun ε => tsupport_mul_subset_right
  have hD2 : ∀ ε, 0 < ε → ε ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ 2 (g ε) x‖ ≤ K * ε⁻¹ ^ 2 := by
    intro ε hε hε1 x
    have h := norm_iteratedFDeriv_mul_le (hbε ε) hψ x (n := 2) le_rfl
    norm_num [Finset.sum_range_succ] at h
    have e0 : ‖b (ε⁻¹ • x)‖ ≤ 1 := hbn _
    have e1 : ‖iteratedFDeriv ℝ 1 (fun y => b (ε⁻¹ • y)) x‖ ≤ B1 * ε⁻¹ ^ 1 :=
      (norm_iteratedFDeriv_rescale_le hbC hε x (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (hB1 _) (by positivity))
    have e2 : ‖iteratedFDeriv ℝ 2 (fun y => b (ε⁻¹ • y)) x‖ ≤ B2 * ε⁻¹ ^ 2 :=
      (norm_iteratedFDeriv_rescale_le hbC hε x le_rfl).trans
        (mul_le_mul_of_nonneg_right (hB2 _) (by positivity))
    have f0 : ‖ψ x‖ ≤ P0 := hP0 x
    have f1 := hP1 x
    have f2 := hP2 x
    have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
    rw [pow_one] at e1
    have a0 : |b (ε⁻¹ • x)| ≤ 1 := by rw [← Real.norm_eq_abs]; exact hbn _
    have a1 : ‖fderiv ℝ (fun y => b (ε⁻¹ • y)) x‖ ≤ B1 * ε⁻¹ := by
      rwa [← norm_iteratedFDeriv_one]
    have a2 : ‖iteratedFDeriv ℝ (2 - 0) ψ x‖ ≤ P2 := f2
    have a3 : ‖iteratedFDeriv ℝ (2 - 1) ψ x‖ ≤ P1 := f1
    have a4 : ‖iteratedFDeriv ℝ (2 - 2) ψ x‖ ≤ P0 := by
      rw [show 2 - 2 = 0 from rfl, norm_iteratedFDeriv_zero]; exact f0
    calc ‖iteratedFDeriv ℝ 2 (g ε) x‖ ≤ _ := h
      _ ≤ 1 * P2 + 2 * (B1 * ε⁻¹) * P1 + B2 * ε⁻¹ ^ 2 * P0 := by gcongr
      _ ≤ K * ε⁻¹ ^ 2 := by
          have h1 : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
          have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith
          rw [hK]
          nlinarith [mul_nonneg hB1n hP1n, mul_nonneg hB2n hP0n]
  -- `g ε` vanishes for `|x| ≥ 2ε`.
  have hg2 : ∀ ε, 0 < ε → ∀ x : E, 2 * ε ≤ ‖x‖ → g ε x = 0 := by
    intro ε hε x hx
    simp only [hgdef]
    rw [hb0, zero_mul]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    rw [le_inv_mul_iff₀ hε]
    linarith
  have hgts : ∀ ε, 0 < ε → tsupport (g ε) ⊆ closedBall 0 (2 * ε) := by
    intro ε hε
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (hg2 ε hε x (not_le.1 h).le)
  -- Measurability and integrability.
  have hmeasL : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → tsupport φ ⊆ ball 0 R →
      AEStronglyMeasurable (fun x => Δ φ x • U x) volume := by
    intro φ hφ hφR
    have hcont : ContinuousOn (fun x => Δ φ x • U x) {0}ᶜ := by
      intro x hx
      by_cases hxR : x ∈ ball (0 : E) R
      · exact ((continuous_laplacian hφ).continuousAt.smul
          (hUc.continuousAt ((isOpen_punct R).mem_nhds ⟨hxR, hx⟩))).continuousWithinAt
      · have hxt : x ∉ tsupport φ := fun h => hxR (hφR h)
        refine (continuousAt_const (y := (0 : F))).congr ?_ |>.continuousWithinAt
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
        rw [laplacian_eq_zero_of_notMem_tsupport hy, zero_smul]
    have := hcont.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
    rwa [restrict_compl_singleton] at this
  have hintL : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ C, (∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ C) → Integrable (fun x => Δ φ x • U x) := by
    intro φ hφ hφc hφR C hC
    refine integrable_of_bound_off_zero hφc (hmeasL φ hφ hφR) (C := d * C * M') ?_ ?_
    · intro x hx
      by_cases hxR : x ∈ ball (0 : E) R
      · rw [norm_smul]
        exact mul_le_mul ((norm_laplacian_le φ x).trans (by gcongr; exact hC x))
          (hUb' x ⟨hxR, hx⟩) (norm_nonneg _) (by have := (norm_nonneg _).trans (hC x); positivity)
      · rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hxR (hφR h)), zero_smul, norm_zero]
        have := (norm_nonneg _).trans (hC x); positivity
    · intro x hx
      rw [laplacian_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hintR : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ C, (∀ x, ‖φ x‖ ≤ C) → Integrable (fun x => φ x • f x) := by
    intro φ hφ hφc hφR C hC
    refine integrable_of_bound_off_zero hφc (hφ.aestronglyMeasurable.smul hfm) (C := C * Mf')
      ?_ ?_
    · intro x hx
      by_cases hxR : x ∈ ball (0 : E) R
      · rw [norm_smul]
        exact mul_le_mul (hC x) (hfb' x ⟨hxR, hx⟩) (norm_nonneg _)
          ((norm_nonneg _).trans (hC x))
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hxR (hφR h)), zero_smul, norm_zero]
        exact mul_nonneg ((norm_nonneg _).trans (hC x)) hMf'
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hψL := hintL ψ hψ hψc hψR P2 hP2
  have hψR' := hintR ψ hψ.continuous hψc hψR P0 hP0
  -- The key identity for each `ε ∈ (0, 1]`.
  have key : ∀ ε, 0 < ε → ε ≤ 1 → (∫ x, Δ ψ x • U x) - ∫ x, ψ x • f x =
      (∫ x, Δ (g ε) x • U x) - ∫ x, g ε x • f x := by
    intro ε hε hε1
    have hgc : HasCompactSupport (g ε) := hψc.mul_left
    have hgR : tsupport (g ε) ⊆ ball 0 R := (hgsub ε).trans hψR
    have hgL := hintL (g ε) (hgC ε) hgc hgR (K * ε⁻¹ ^ 2) (hD2 ε hε hε1)
    have hgRR := hintR (g ε) (hgC ε).continuous hgc hgR P0 (fun x => by
      simp only [hgdef, norm_mul]
      calc ‖b (ε⁻¹ • x)‖ * ‖ψ x‖ ≤ 1 * P0 := mul_le_mul (hbn _) (hP0 x) (norm_nonneg _) zero_le_one
        _ = P0 := one_mul _)
    set φ : E → ℝ := ψ - g ε with hφdef
    have hφC : ContDiff ℝ 2 φ := hψ.sub (hgC ε)
    have hφc : HasCompactSupport φ := hψc.sub hgc
    have hφO : tsupport φ ⊆ punct R := by
      have hsupp : Function.support φ ⊆ Function.support ψ ∩ {x : E | ε < ‖x‖} := by
        intro x hx
        refine ⟨fun h => hx ?_, ?_⟩
        · simp [hφdef, hgdef, h]
        · by_contra h
          apply hx
          have hb : b (ε⁻¹ • x) = 1 := hb1 _ (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_le_iff₀ hε]
            simpa using not_lt.1 h)
          simp [hφdef, hgdef, hb]
      intro x hx
      have h1 : x ∈ tsupport ψ := closure_mono (hsupp.trans inter_subset_left) hx
      have h2 : x ∈ {x : E | ε ≤ ‖x‖} := closure_minimal (hsupp.trans inter_subset_right |>.trans
        fun y (hy : ε < ‖y‖) => le_of_lt hy) (isClosed_le continuous_const continuous_norm) hx
      refine ⟨hψR h1, fun h0 => ?_⟩
      rw [mem_singleton_iff] at h0
      subst h0
      have h3 : ε ≤ ‖(0 : E)‖ := h2
      rw [norm_zero] at h3
      linarith
    have hgreen := integral_laplacian_smul_eq (μ := volume) (isOpen_punct R) hφC hφc hφO hU
    have hL : (fun x => Δ φ x • U x) = fun x => Δ ψ x • U x - Δ (g ε) x • U x := by
      funext x
      rw [hφdef, ContDiffAt.laplacian_sub hψ.contDiffAt (hgC ε).contDiffAt, sub_smul]
    have hR : (fun x => φ x • Δ U x) = fun x => ψ x • f x - g ε x • f x := by
      funext x
      by_cases hx : x ∈ punct R
      · rw [hΔ x hx, hφdef, Pi.sub_apply, sub_smul]
      · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hφO h)
        have hψg : ψ x - g ε x = 0 := this
        rw [this, zero_smul, ← sub_smul, hψg, zero_smul]
    rw [hL, hR, integral_sub hψL hgL, integral_sub hψR' hgRR] at hgreen
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact hgreen
  -- Estimate the right-hand side.
  set V := (volume (ball (0 : E) 1)).toReal with hV
  have hVn : 0 ≤ V := ENNReal.toReal_nonneg
  set A := (d * K * M' + P0 * Mf') * 2 ^ d * V with hA
  have hAn : 0 ≤ A := by positivity
  have hbound : ∀ ε, 0 < ε → ε ≤ 1 →
      ‖(∫ x, Δ ψ x • U x) - ∫ x, ψ x • f x‖ ≤ A * ε := by
    intro ε hε hε1
    rw [key ε hε hε1]
    have hgR : tsupport (g ε) ⊆ ball 0 R := (hgsub ε).trans hψR
    have t1 : ‖∫ x, Δ (g ε) x • U x‖ ≤ d * (K * ε⁻¹ ^ 2) * M' *
        ((2 * ε) ^ d * V) := by
      refine norm_integral_le_of_closedBall (by positivity) (fun x hx => ?_) (fun x hx => ?_)
      · by_cases hxR : x ∈ ball (0 : E) R
        · rw [norm_smul]
          exact mul_le_mul ((norm_laplacian_le _ x).trans (by gcongr; exact hD2 ε hε hε1 x))
            (hUb' x ⟨hxR, hx⟩) (norm_nonneg _) (by positivity)
        · rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hxR (hgR h)), zero_smul, norm_zero]
          positivity
      · rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hx (hgts ε hε h)), zero_smul]
    have t2 : ‖∫ x, g ε x • f x‖ ≤ P0 * Mf' * ((2 * ε) ^ d * V) := by
      refine norm_integral_le_of_closedBall (by positivity) (fun x hx => ?_) (fun x hx => ?_)
      · by_cases hxR : x ∈ ball (0 : E) R
        · rw [norm_smul]
          refine mul_le_mul ?_ (hfb' x ⟨hxR, hx⟩) (norm_nonneg _) hP0n
          simp only [hgdef, norm_mul]
          calc ‖b (ε⁻¹ • x)‖ * ‖ψ x‖ ≤ 1 * P0 :=
                mul_le_mul (hbn _) (hP0 x) (norm_nonneg _) zero_le_one
            _ = P0 := one_mul _
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hxR (hgR h)), zero_smul, norm_zero]
          positivity
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgts ε hε h)), zero_smul]
    have hd2 : 2 ≤ d := by omega
    have hpow : ε⁻¹ ^ 2 * (2 * ε) ^ d ≤ 2 ^ d * ε := by
      have e : ε ^ d = ε ^ 2 * ε ^ (d - 2) := by rw [← pow_add]; congr 1; omega
      rw [mul_pow, e]
      have h1 : ε ^ (d - 2) ≤ ε := pow_le_of_le_one hε.le hε1 (by omega)
      have h2 : ε⁻¹ ^ 2 * (2 ^ d * (ε ^ 2 * ε ^ (d - 2))) = 2 ^ d * ε ^ (d - 2) := by
        field_simp
      rw [h2]
      gcongr
    have hpow' : (2 * ε) ^ d ≤ 2 ^ d * ε := by
      rw [mul_pow]
      gcongr
      exact pow_le_of_le_one hε.le hε1 (by omega)
    calc ‖(∫ x, Δ (g ε) x • U x) - ∫ x, g ε x • f x‖
        ≤ ‖∫ x, Δ (g ε) x • U x‖ + ‖∫ x, g ε x • f x‖ := norm_sub_le _ _
      _ ≤ d * (K * ε⁻¹ ^ 2) * M' * ((2 * ε) ^ d * V) + P0 * Mf' * ((2 * ε) ^ d * V) :=
          add_le_add t1 t2
      _ = d * K * M' * V * (ε⁻¹ ^ 2 * (2 * ε) ^ d) + P0 * Mf' * V * (2 * ε) ^ d := by ring
      _ ≤ d * K * M' * V * (2 ^ d * ε) + P0 * Mf' * V * (2 ^ d * ε) := by gcongr
      _ = A * ε := by rw [hA]; ring
  -- Conclude.
  have hzero : ‖(∫ x, Δ ψ x • U x) - ∫ x, ψ x • f x‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := min 1 (δ / (A + 1))
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have h := hbound ε hε (min_le_left _ _)
    have : A * ε ≤ δ := by
      calc A * ε ≤ A * (δ / (A + 1)) := by gcongr; exact min_le_right _ _
        _ ≤ (A + 1) * (δ / (A + 1)) := by gcongr; linarith
        _ = δ := by field_simp
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hzero)


end Green

/-! ### The leading quadratic expansion at the origin (lines 548–555) -/

section Expansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `a ⊗ b : z ↦ ⟨b, z⟩ a` (`a bᵀ`). -/
noncomputable def tens (a b : E) : E →L[ℝ] E := (innerSL ℝ b).smulRight a

omit [FiniteDimensional ℝ E] in
theorem tens_apply (a b z : E) : tens a b z = inner ℝ b z • a := by
  simp [tens]

omit [FiniteDimensional ℝ E] in
theorem norm_tens_le (a b : E) : ‖tens a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [tens, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]

/-- `Q(x) = |x|² I - x xᵀ`. -/
noncomputable def qOp (x : E) : E →L[ℝ] E := ‖x‖ ^ 2 • ContinuousLinearMap.id ℝ E - tens x x

omit [FiniteDimensional ℝ E] in
theorem norm_qOp_le (x : E) : ‖qOp x‖ ≤ 2 * ‖x‖ ^ 2 := by
  calc ‖qOp x‖ ≤ ‖‖x‖ ^ 2 • ContinuousLinearMap.id ℝ E‖ + ‖tens x x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ ^ 2 * 1 + ‖x‖ * ‖x‖ := by
        refine add_le_add ?_ (norm_tens_le x x)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
    _ = 2 * ‖x‖ ^ 2 := by ring

omit [FiniteDimensional ℝ E] in
/-- `Q` is homogeneous of degree two. -/
theorem qOp_smul (t : ℝ) (x : E) : qOp (t • x) = t ^ 2 • qOp x := by
  ext z
  simp only [qOp, tens_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, smul_sub, smul_smul]
  ring_nf

/-- The trace of an operator. -/
noncomputable def trOp (A : E →L[ℝ] E) : ℝ := LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)

theorem abs_trOp_le (A : E →L[ℝ] E) : |trOp A| ≤ Module.finrank ℝ E * ‖A‖ := by
  set b := stdOrthonormalBasis ℝ E
  rw [trOp, LinearMap.trace_eq_sum_inner _ b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i, |inner ℝ (b i) ((A : E →ₗ[ℝ] E) (b i))| ≤ ‖A‖ := by
    intro i
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
    calc ‖(A : E →ₗ[ℝ] E) (b i)‖ = ‖A (b i)‖ := rfl
      _ ≤ ‖A‖ * ‖b i‖ := A.le_opNorm _
      _ = ‖A‖ := by rw [b.orthonormal.1 i, mul_one]
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  simp

omit [FiniteDimensional ℝ E] in
theorem trOp_sub (A B : E →L[ℝ] E) : trOp (A - B) = trOp A - trOp B := by
  simp [trOp, map_sub]

omit [FiniteDimensional ℝ E] in
theorem trOp_smul (c : ℝ) (A : E →L[ℝ] E) : trOp (c • A) = c * trOp A := by
  simp [trOp, map_smul]

/-- `tr Q(x) = (dim E - 1) |x|²`. -/
theorem trOp_qOp (x : E) : trOp (qOp x) = (Module.finrank ℝ E - 1) * ‖x‖ ^ 2 := by
  have h1 : trOp (ContinuousLinearMap.id ℝ E) = Module.finrank ℝ E := by
    simp [trOp, ContinuousLinearMap.coe_id, LinearMap.trace_id]
  have h2 : trOp (tens x x) = ‖x‖ ^ 2 := by
    have : ((tens x x : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        ((innerSL ℝ x : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ).smulRight x := by
      ext z; simp [tens]
    rw [trOp, this, LinearMap.trace_smulRight]
    simp
  rw [qOp, trOp_sub, trOp_smul, h1, h2]
  ring

/-- The operator `K_g(D) = s D + D(X, X) g - b ⊗ D(X, ·) - D(X, ·) ⊗ b - ½ (tr_g D)(s g - b b)`
of the radial equations (`gi` stands for `g⁻¹`). -/
noncomputable def kOp (g gi : E →L[ℝ] E) (x : E) (D : E →L[ℝ] E) : E →L[ℝ] E :=
  ‖x‖ ^ 2 • D + inner ℝ x (D x) • g - tens x (D x) - tens (D x) x -
    ((1 / 2) * trOp (gi * D)) • (‖x‖ ^ 2 • g - tens x x)

/-- `K` is homogeneous of degree two in `x`: `|K_g(D)| ≤ C |x|² |D|`. -/
theorem norm_kOp_le {g gi D : E →L[ℝ] E} {G : ℝ} (hg : ‖g‖ ≤ G) (hgi : ‖gi‖ ≤ G) (x : E) :
    ‖kOp g gi x D‖ ≤ (3 + G + Module.finrank ℝ E * G * (G + 1)) * ‖x‖ ^ 2 * ‖D‖ := by
  have hG : 0 ≤ G := (norm_nonneg _).trans hg
  have hD := norm_nonneg D
  have hDx : ‖D x‖ ≤ ‖D‖ * ‖x‖ := D.le_opNorm x
  have htr : |trOp (gi * D)| ≤ Module.finrank ℝ E * (G * ‖D‖) :=
    (abs_trOp_le _).trans (by gcongr; exact (norm_mul_le _ _).trans (by gcongr))
  have hsg : ‖‖x‖ ^ 2 • g - tens x x‖ ≤ ‖x‖ ^ 2 * (G + 1) := by
    calc ‖‖x‖ ^ 2 • g - tens x x‖ ≤ ‖x‖ ^ 2 * G + ‖x‖ * ‖x‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_tens_le x x))
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
      _ = ‖x‖ ^ 2 * (G + 1) := by ring
  have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  calc ‖kOp g gi x D‖
      ≤ ‖‖x‖ ^ 2 • D‖ + ‖inner ℝ x (D x) • g‖ + ‖tens x (D x)‖ + ‖tens (D x) x‖ +
        ‖((1 / 2) * trOp (gi * D)) • (‖x‖ ^ 2 • g - tens x x)‖ := by
        simp only [kOp]
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ ‖x‖ ^ 2 * ‖D‖ + (‖x‖ * (‖D‖ * ‖x‖)) * G + ‖x‖ * (‖D‖ * ‖x‖) +
        (‖D‖ * ‖x‖) * ‖x‖ + (1 / 2 * (Module.finrank ℝ E * (G * ‖D‖))) * (‖x‖ ^ 2 * (G + 1)) := by
        gcongr
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        · rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact (abs_real_inner_le_norm _ _).trans (by gcongr)
        · exact (norm_tens_le _ _).trans (by gcongr)
        · exact (norm_tens_le _ _).trans (by gcongr)
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          gcongr
    _ ≤ (3 + G + Module.finrank ℝ E * G * (G + 1)) * ‖x‖ ^ 2 * ‖D‖ := by
        have : 0 ≤ Module.finrank ℝ E * G * (G + 1) * ‖x‖ ^ 2 * ‖D‖ := by positivity
        nlinarith [sq_nonneg ‖x‖]

/-- The constant of the cubic remainder in the leading term of `-2 K(T) + ½ W g⁻¹ W`. -/
noncomputable def ktConst (d : ℕ) (p0 C1 C2 C3 C4 G : ℝ) : ℝ :=
  4 * C1 + 2 * (|p0| + C1) * C2 + 4 * (3 + G + d * G * (G + 1)) * C3 + C4 ^ 2 * G / 2

/-- The regular right-hand side of the radial metric equation (eq. (metric) with eq. (KT)):
`-2 K(T) + ½ W g⁻¹ W`, `K(T) = Π (s g - b b) + 2 s K(H)`. -/
noncomputable def metricRHS (g gi H W : E →L[ℝ] E) (Pi : ℝ) (x : E) : E →L[ℝ] E :=
  (-2 : ℝ) • (Pi • (‖x‖ ^ 2 • g - tens x x) + (2 * ‖x‖ ^ 2) • kOp g gi x H) +
    (1 / 2 : ℝ) • (W * gi * W)

/-- **The leading term of `(E - 1) W`** (pointwise): with `Π = p₀ + O(r)`, `g = I + O(r²)`,
`|g|, |g⁻¹| ≤ G`, `H = O(1)` and `W = O(r²)`, the right-hand side of the metric equation is
`-2 p₀ (|x|² I - x xᵀ) + O(|x|³)`. -/
theorem kt_leading_term {x : E} (hx : ‖x‖ ≤ 1) {Pi p0 C1 C2 C3 C4 G : ℝ}
    {g gi H W : E →L[ℝ] E} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hPiC : |Pi - p0| ≤ C1 * ‖x‖) (hg1 : ‖g - 1‖ ≤ C2 * ‖x‖ ^ 2) (hg : ‖g‖ ≤ G)
    (hgi : ‖gi‖ ≤ G) (hH : ‖H‖ ≤ C3) (hW : ‖W‖ ≤ C4 * ‖x‖ ^ 2) :
    ‖metricRHS g gi H W Pi x - (-2 * p0) • qOp x‖ ≤
      ktConst (Module.finrank ℝ E) p0 C1 C2 C3 C4 G * ‖x‖ ^ 3 := by
  set r := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hG : 0 ≤ G := (norm_nonneg _).trans hg
  have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hone : (1 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := rfl
  have e : metricRHS g gi H W Pi x - (-2 * p0) • qOp x =
      (-2 * (Pi - p0)) • qOp x + (-2 * Pi * r ^ 2) • (g - 1) + (-4 * r ^ 2) • kOp g gi x H +
        (1 / 2 : ℝ) • (W * gi * W) := by
    simp only [metricRHS, qOp, hone]
    module
  rw [e]
  have hPi : |Pi| ≤ |p0| + C1 := by
    calc |Pi| = |p0 + (Pi - p0)| := by ring_nf
      _ ≤ |p0| + |Pi - p0| := abs_add_le _ _
      _ ≤ |p0| + C1 * 1 := by gcongr; exact hPiC.trans (by gcongr)
      _ = |p0| + C1 := by ring
  have r43 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hx (by norm_num)
  have t1 : ‖(-2 * (Pi - p0)) • qOp x‖ ≤ 4 * C1 * r ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
    calc 2 * |Pi - p0| * ‖qOp x‖ ≤ 2 * (C1 * r) * (2 * r ^ 2) := by
          gcongr; exact norm_qOp_le x
      _ = 4 * C1 * r ^ 3 := by ring
  have t2 : ‖(-2 * Pi * r ^ 2) • (g - 1)‖ ≤ 2 * (|p0| + C1) * C2 * r ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_nonneg (by positivity : 0 ≤ r ^ 2)]
    calc 2 * |Pi| * r ^ 2 * ‖g - 1‖ ≤ 2 * (|p0| + C1) * r ^ 2 * (C2 * r ^ 2) := by gcongr
      _ = 2 * (|p0| + C1) * C2 * r ^ 4 := by ring
      _ ≤ 2 * (|p0| + C1) * C2 * r ^ 3 := by gcongr
  have t3 : ‖(-4 * r ^ 2) • kOp g gi x H‖ ≤
      4 * (3 + G + Module.finrank ℝ E * G * (G + 1)) * C3 * r ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (by positivity : 0 ≤ r ^ 2)]
    calc 4 * r ^ 2 * ‖kOp g gi x H‖ ≤
          4 * r ^ 2 * ((3 + G + Module.finrank ℝ E * G * (G + 1)) * r ^ 2 * C3) := by
          gcongr; exact (norm_kOp_le hg hgi x).trans (by gcongr)
      _ = 4 * (3 + G + Module.finrank ℝ E * G * (G + 1)) * C3 * r ^ 4 := by ring
      _ ≤ 4 * (3 + G + Module.finrank ℝ E * G * (G + 1)) * C3 * r ^ 3 := by gcongr
  have t4 : ‖(1 / 2 : ℝ) • (W * gi * W)‖ ≤ C4 ^ 2 * G / 2 * r ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc 1 / 2 * ‖W * gi * W‖ ≤ 1 / 2 * (C4 * r ^ 2 * G * (C4 * r ^ 2)) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul hW hgi (norm_nonneg _) (by positivity))) hW (norm_nonneg _)
            (by positivity))
      _ = C4 ^ 2 * G / 2 * r ^ 4 := by ring
      _ ≤ C4 ^ 2 * G / 2 * r ^ 3 := by gcongr
  calc _ ≤ ‖(-2 * (Pi - p0)) • qOp x‖ + ‖(-2 * Pi * r ^ 2) • (g - 1)‖ +
        ‖(-4 * r ^ 2) • kOp g gi x H‖ + ‖(1 / 2 : ℝ) • (W * gi * W)‖ := norm_add₄_le
    _ ≤ _ := by
        simp only [ktConst]
        nlinarith

/-- **Leading Schwarzschild-type expansion at the origin** (lines 548–555). On the punctured ball
`0 < |x| < r₀ ≤ 1`, let `(W, g)` solve the radial metric equations `(E - 1) W = -2 K(T) + ½ W g⁻¹ W`
(`metricRHS`) and `E g = W`, `g → I`, with `Π = p₀ + O(r)` (where `p₀ = U₀ · U₀`), `g, g⁻¹ = I + O(r²)`,
`|g|, |g⁻¹| ≤ G`, `H = O(1)`, `W = O(r²)`, and let `U = U₀ + O(r)` and `(Δ_δ - Δ_g) U = O(r)`.
Then, with `Q(x) = |x|² I - x xᵀ`, `τ = 2 (Π + s tr_g H)`, `Σ = tr_g W` and
`f = (2τ - Σ/(2s)) U + (Δ_δ - Δ_g) U` (in dimension three):
`W = -2 p₀ Q + O(r³)`, `g = I - p₀ Q + O(r³)`, `τ = 2 p₀ + O(r)`, `Σ/s = -4 p₀ + O(r)` and
`f = 6 p₀ U₀ + O(r)`. -/
theorem leading_expansion_at_origin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h3 : Module.finrank ℝ E = 3) {r₀ : ℝ} (hr₀ : r₀ ≤ 1)
    {W g gi H : E → E →L[ℝ] E} {W' g' : E → E →L[ℝ] E →L[ℝ] E} {Pi : E → ℝ}
    {U Ddiff : E → F} {U₀ : F} {p0 C1 C2 C3 C4 C5 C6 G : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) (hC5 : 0 ≤ C5)
    (hW : ∀ y ∈ punct r₀, HasFDerivAt W (W' y) y)
    (hEW : ∀ y ∈ punct r₀, W' y y - W y = metricRHS (g y) (gi y) (H y) (W y) (Pi y) y)
    (hRc : ContinuousOn (fun y => metricRHS (g y) (gi y) (H y) (W y) (Pi y) y) (punct r₀))
    (hg : ∀ y ∈ punct r₀, HasFDerivAt g (g' y) y) (hEg : ∀ y ∈ punct r₀, g' y y = W y)
    (hg₀ : Tendsto g (𝓝[≠] 0) (𝓝 1))
    (hPiC : ∀ y ∈ punct r₀, |Pi y - p0| ≤ C1 * ‖y‖)
    (hg1 : ∀ y ∈ punct r₀, ‖g y - 1‖ ≤ C2 * ‖y‖ ^ 2)
    (hgi1 : ∀ y ∈ punct r₀, ‖gi y - 1‖ ≤ C2 * ‖y‖ ^ 2)
    (hgG : ∀ y ∈ punct r₀, ‖g y‖ ≤ G) (hgiG : ∀ y ∈ punct r₀, ‖gi y‖ ≤ G)
    (hH : ∀ y ∈ punct r₀, ‖H y‖ ≤ C3) (hWb : ∀ y ∈ punct r₀, ‖W y‖ ≤ C4 * ‖y‖ ^ 2)
    (hU : ∀ y ∈ punct r₀, ‖U y - U₀‖ ≤ C5 * ‖y‖) (hD : ∀ y ∈ punct r₀, ‖Ddiff y‖ ≤ C6 * ‖y‖)
    {x : E} (hx : x ∈ punct r₀) :
    let K := ktConst (Module.finrank ℝ E) p0 C1 C2 C3 C4 G
    let τ := 2 * (Pi x + ‖x‖ ^ 2 * trOp (gi x * H x))
    let Sig := trOp (gi x * W x)
    let Cτ := 2 * C1 + 2 * 3 * G * C3
    let CSig := 3 * (G * (K / 2) + 4 * |p0| * C2)
    ‖W x - (-2 * p0) • qOp x‖ ≤ K / 2 * ‖x‖ ^ 3 ∧
    ‖g x - 1 - (-p0) • qOp x‖ ≤ K / 6 * ‖x‖ ^ 3 ∧
    |τ - 2 * p0| ≤ Cτ * ‖x‖ ∧
    |Sig / ‖x‖ ^ 2 + 4 * p0| ≤ CSig * ‖x‖ ∧
    ‖((2 * τ - Sig / (2 * ‖x‖ ^ 2)) • U x + Ddiff x) - (6 * p0) • U₀‖ ≤
      ((2 * Cτ + CSig / 2) * (‖U₀‖ + C5) + 6 * |p0| * C5 + C6) * ‖x‖ := by
  intro K τ Sig Cτ CSig
  have hy1 : ∀ y : E, y ∈ punct r₀ → ‖y‖ ≤ 1 := fun y hy => ((mem_punct.1 hy).2).le.trans hr₀
  have hr : 0 < r₀ := (mem_punct.1 hx).1.trans (mem_punct.1 hx).2
  have hG : 0 ≤ G := (norm_nonneg _).trans (hgG x hx)
  have hd3 : (Module.finrank ℝ E : ℝ) = 3 := by exact_mod_cast h3
  have hK0 : 0 ≤ K := by simp only [K, ktConst]; positivity
  set r := ‖x‖ with hrdef
  have hr0 : 0 < r := (mem_punct.1 hx).1
  have hx1 : r ≤ 1 := hy1 x hx
  -- (1) `W = -2 p₀ Q + O(r³)`.
  have hlead : ∀ y ∈ punct r₀, ‖metricRHS (g y) (gi y) (H y) (W y) (Pi y) y -
      (-2 * p0) • qOp y‖ ≤ K * ‖y‖ ^ 3 := fun y hy =>
    kt_leading_term (hy1 y hy) hC1 hC2 hC3 hC4 (hPiC y hy) (hg1 y hy) (hgG y hy) (hgiG y hy)
      (hH y hy) (hWb y hy)
  have hFb : ∀ y ∈ punct r₀, ‖metricRHS (g y) (gi y) (H y) (W y) (Pi y) y‖ ≤
      (K + 4 * |p0|) * ‖y‖ ^ 2 := by
    intro y hy
    have h1 := hlead y hy
    have h2 : ‖(-2 * p0) • qOp y‖ ≤ 4 * |p0| * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
      calc 2 * |p0| * ‖qOp y‖ ≤ 2 * |p0| * (2 * ‖y‖ ^ 2) := by gcongr; exact norm_qOp_le y
        _ = 4 * |p0| * ‖y‖ ^ 2 := by ring
    have h3' : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) (hy1 y hy) (by norm_num)
    calc _ ≤ ‖metricRHS (g y) (gi y) (H y) (W y) (Pi y) y - (-2 * p0) • qOp y‖ +
          ‖(-2 * p0) • qOp y‖ := norm_le_norm_sub_add _ _
      _ ≤ K * ‖y‖ ^ 3 + 4 * |p0| * ‖y‖ ^ 2 := add_le_add h1 h2
      _ ≤ K * ‖y‖ ^ 2 + 4 * |p0| * ‖y‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hL : ∀ (t : ℝ) (y : E), (-2 * p0) • qOp (t • y) = t ^ 2 • ((-2 * p0) • qOp y) := by
    intro t y; rw [qOp_smul, smul_comm]
  have hWexp : ∀ y ∈ punct r₀, ‖W y - (-2 * p0) • qOp y‖ ≤ K / 2 * ‖y‖ ^ 3 := fun y hy =>
    radial_ode_leading_gain (L := fun y => (-2 * p0) • qOp y) hW hEW hRc hFb
      (tendsto_of_quad_bound hr hWb) hL hlead hy
  have hTau : |τ - 2 * p0| ≤ Cτ * ‖x‖ := by
    -- (3) `τ = 2 p₀ + O(r)`.
      have htr : |trOp (gi x * H x)| ≤ 3 * (G * C3) := by
        rw [← hd3]
        have hm : ‖gi x * H x‖ ≤ G * C3 :=
          (norm_mul_le _ _).trans (mul_le_mul (hgiG x hx) (hH x hx) (norm_nonneg _) hG)
        exact (abs_trOp_le _).trans (by gcongr)
      have e : τ - 2 * p0 = 2 * (Pi x - p0) + 2 * r ^ 2 * trOp (gi x * H x) := by
        simp only [τ]; ring
      rw [e]
      calc |2 * (Pi x - p0) + 2 * r ^ 2 * trOp (gi x * H x)|
          ≤ 2 * |Pi x - p0| + 2 * r ^ 2 * |trOp (gi x * H x)| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r ^ 2)]
        _ ≤ 2 * (C1 * r) + 2 * r ^ 2 * (3 * (G * C3)) := by gcongr; exact hPiC x hx
        _ ≤ Cτ * r := by
            simp only [Cτ]
            have : r ^ 2 ≤ r := by nlinarith
            nlinarith [mul_nonneg hG hC3]
  have hSig : |Sig / ‖x‖ ^ 2 + 4 * p0| ≤ CSig * ‖x‖ := by
    -- (4) `Σ / s = -4 p₀ + O(r)`.
      have htrQ : trOp ((-2 * p0) • qOp x) = -4 * p0 * r ^ 2 := by
        rw [trOp_smul, trOp_qOp, hd3]; ring
      have e : Sig + 4 * p0 * r ^ 2 =
          trOp (gi x * (W x - (-2 * p0) • qOp x) + (gi x - 1) * ((-2 * p0) • qOp x)) := by
        have : gi x * (W x - (-2 * p0) • qOp x) + (gi x - 1) * ((-2 * p0) • qOp x) =
            gi x * W x - (-2 * p0) • qOp x := by rw [mul_sub, sub_mul, one_mul]; abel
        rw [this, trOp_sub, htrQ]
        simp only [Sig]; ring
      have hbound : |Sig + 4 * p0 * r ^ 2| ≤ CSig * r ^ 3 := by
        rw [e]
        refine (abs_trOp_le _).trans ?_
        rw [hd3]
        have hA : ‖gi x * (W x - (-2 * p0) • qOp x)‖ ≤ G * (K / 2 * r ^ 3) :=
          (norm_mul_le _ _).trans (mul_le_mul (hgiG x hx) (hWexp x hx) (norm_nonneg _) hG)
        have hB : ‖(gi x - 1) * ((-2 * p0) • qOp x)‖ ≤ C2 * r ^ 2 * (4 * |p0| * r ^ 2) := by
          refine (norm_mul_le _ _).trans (mul_le_mul (hgi1 x hx) ?_ (norm_nonneg _) (by positivity))
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
          calc 2 * |p0| * ‖qOp x‖ ≤ 2 * |p0| * (2 * r ^ 2) := by gcongr; exact norm_qOp_le x
            _ = 4 * |p0| * r ^ 2 := by ring
        have r43 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr0.le hx1 (by norm_num)
        calc 3 * ‖gi x * (W x - (-2 * p0) • qOp x) + (gi x - 1) * ((-2 * p0) • qOp x)‖
            ≤ 3 * (G * (K / 2 * r ^ 3) + C2 * r ^ 2 * (4 * |p0| * r ^ 2)) := by
              gcongr; exact (norm_add_le _ _).trans (add_le_add hA hB)
          _ = 3 * (G * (K / 2) * r ^ 3 + 4 * |p0| * C2 * r ^ 4) := by ring
          _ ≤ 3 * (G * (K / 2) * r ^ 3 + 4 * |p0| * C2 * r ^ 3) := by gcongr
          _ = CSig * r ^ 3 := by simp only [CSig]; ring
      have hs : 0 < r ^ 2 := by positivity
      rw [show Sig / r ^ 2 + 4 * p0 = (Sig + 4 * p0 * r ^ 2) / r ^ 2 by field_simp, abs_div,
        abs_of_pos hs, div_le_iff₀ hs]
      calc |Sig + 4 * p0 * r ^ 2| ≤ CSig * r ^ 3 := hbound
        _ = CSig * r * r ^ 2 := by ring
  refine ⟨hWexp x hx, ?_, hTau, hSig, ?_⟩
  · -- (2) `g = I - p₀ Q + O(r³)`.
    have hWc : ContinuousOn W (punct r₀) := fun y hy =>
      (hW y hy).continuousAt.continuousWithinAt
    have h := euler_leading_gain (L := fun y => (-2 * p0) • qOp y) hg hEg hWc hWb hg₀ hL hWexp hx
    have e : (1 / 2 : ℝ) • ((-2 * p0) • qOp x) = (-p0) • qOp x := by
      rw [smul_smul]; congr 1; ring
    rw [e] at h
    calc ‖g x - 1 - (-p0) • qOp x‖ ≤ K / 2 / 3 * r ^ 3 := h
      _ = K / 6 * r ^ 3 := by ring
  · -- (5) `f = 6 p₀ U₀ + O(r)`.
    have hUn : ‖U x‖ ≤ ‖U₀‖ + C5 := by
      calc ‖U x‖ ≤ ‖U₀‖ + ‖U x - U₀‖ := norm_le_insert' _ _
        _ ≤ ‖U₀‖ + C5 * 1 := by gcongr; exact (hU x hx).trans (by gcongr)
        _ = ‖U₀‖ + C5 := by ring
    have hc : |2 * τ - Sig / (2 * r ^ 2) - 6 * p0| ≤ (2 * Cτ + CSig / 2) * r := by
      have e : 2 * τ - Sig / (2 * r ^ 2) - 6 * p0 = 2 * (τ - 2 * p0) - (Sig / r ^ 2 + 4 * p0) / 2 := by
        field_simp; ring
      rw [e]
      calc |2 * (τ - 2 * p0) - (Sig / r ^ 2 + 4 * p0) / 2|
          ≤ 2 * |τ - 2 * p0| + |Sig / r ^ 2 + 4 * p0| / 2 := by
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_two, abs_div, abs_two]
        _ ≤ 2 * (Cτ * r) + CSig * r / 2 := by gcongr
        _ = (2 * Cτ + CSig / 2) * r := by ring
    have e : ((2 * τ - Sig / (2 * r ^ 2)) • U x + Ddiff x) - (6 * p0) • U₀ =
        (2 * τ - Sig / (2 * r ^ 2) - 6 * p0) • U x + (6 * p0) • (U x - U₀) + Ddiff x := by
      simp only [sub_smul, smul_sub]; abel
    rw [e]
    calc ‖(2 * τ - Sig / (2 * r ^ 2) - 6 * p0) • U x + (6 * p0) • (U x - U₀) + Ddiff x‖
        ≤ |2 * τ - Sig / (2 * r ^ 2) - 6 * p0| * ‖U x‖ + |6 * p0| * ‖U x - U₀‖ + ‖Ddiff x‖ := by
          refine (norm_add₃_le).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (2 * Cτ + CSig / 2) * r * (‖U₀‖ + C5) + 6 * |p0| * (C5 * r) + C6 * r := by
          gcongr
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          · exact hU x hx
          · exact hD x hx
      _ = ((2 * Cτ + CSig / 2) * (‖U₀‖ + C5) + 6 * |p0| * C5 + C6) * r := by ring

end Expansion


/-! ### The Schwarzschild check `6 p₀ U₀ = Δ_δ U_M(0) = 6 m³` -/

section Schwarzschild

open Laplacian InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The completed Schwarzschild conformal factor `U_M(x) = m / (1 - m² ‖x‖²)`. -/
noncomputable def schwU (m : ℝ) (x : E) : ℝ := m / (1 - m ^ 2 * ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_schwU (m : ℝ) {y : E} (hy : 1 - m ^ 2 * ‖y‖ ^ 2 ≠ 0) :
    HasFDerivAt (schwU m)
      ((2 * m ^ 3 * ((1 - m ^ 2 * ‖y‖ ^ 2) ^ 2)⁻¹) • (innerSL ℝ y : E →L[ℝ] ℝ)) y := by
  have hs : HasFDerivAt (fun z : E => 1 - m ^ 2 * ‖z‖ ^ 2)
      (0 - m ^ 2 • (2 • (innerSL ℝ y).comp (ContinuousLinearMap.id ℝ E))) y :=
    (hasFDerivAt_const (1 : ℝ) y).sub (((hasFDerivAt_id y).norm_sq).const_mul (m ^ 2))
  have hU := ((hasDerivAt_inv hy).comp_hasFDerivAt y hs).const_mul m
  have e : schwU m = fun z : E => m * ((fun t : ℝ => t⁻¹) ∘ fun z : E => 1 - m ^ 2 * ‖z‖ ^ 2) z :=
    funext fun z => div_eq_mul_inv _ _
  rw [e]
  refine hU.congr_fderiv ?_
  ext v
  simp
  ring

/-- **Schwarzschild check.** For `U_M = m / (1 - m² |x|²)` in dimension three, the flat
Laplacian at the puncture is `6 m³`, which equals the leading coefficient `6 p₀ U₀` of
`leading_expansion_at_origin` with `p₀ = m²`, `U₀ = U_M(0) = m`. -/
theorem schwU_laplacian_zero (h3 : Module.finrank ℝ E = 3) (m : ℝ) :
    Δ (schwU m : E → ℝ) 0 = 6 * m ^ 3 ∧ 6 * m ^ 2 * schwU m (0 : E) = 6 * m ^ 3 := by
  refine ⟨?_, by simp only [schwU, norm_zero]; ring⟩
  set c : E → ℝ := fun y => 2 * m ^ 3 * ((1 - m ^ 2 * ‖y‖ ^ 2) ^ 2)⁻¹ with hc
  let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hev : fderiv ℝ (schwU m) =ᶠ[𝓝 (0 : E)] fun y => c y • L y := by
    have hcont : Continuous fun y : E => 1 - m ^ 2 * ‖y‖ ^ 2 := by fun_prop
    have h0 : (1 : ℝ) - m ^ 2 * ‖(0 : E)‖ ^ 2 ≠ 0 := by simp
    filter_upwards [hcont.continuousAt.eventually_ne h0] with y hy
    exact (hasFDerivAt_schwU m hy).fderiv
  have hcd : DifferentiableAt ℝ c 0 := by
    have hq : DifferentiableAt ℝ (fun y : E => 1 - m ^ 2 * ‖y‖ ^ 2) 0 :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul
        (differentiableAt_id.norm_sq ℝ))
    exact (differentiableAt_const _).mul ((hq.pow 2).inv (by simp))
  have hD : HasFDerivAt (fun y => c y • L y) (c 0 • L + (fderiv ℝ c 0).smulRight (L 0)) 0 :=
    hcd.hasFDerivAt.smul L.hasFDerivAt
  have h2 : ∀ v : E, iteratedFDeriv ℝ 2 (schwU m) 0 ![v, v] = 2 * m ^ 3 * ‖v‖ ^ 2 := by
    intro v
    rw [iteratedFDeriv_two_apply, hev.fderiv_eq, hD.fderiv]
    have hLv : L v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hL0 : L 0 = 0 := map_zero L
    simp [hc, hLv, hL0]
  have hb : ∀ i, ‖(stdOrthonormalBasis ℝ E) i‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [h2, hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h3, nsmul_eq_mul]
  push_cast
  ring

end Schwarzschild

end StationaryEnds.Completion
