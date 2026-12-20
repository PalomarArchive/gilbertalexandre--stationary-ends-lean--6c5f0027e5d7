module

public import StationaryEnds.Completion.ContinuousProfiles
public import StationaryEnds.Completion.FixedPointDecay

/-!
# Scaling the coefficients along outgoing rays

For a coefficient of order p, the family τ^(p+1/4) f(x/τ) extends by zero
at τ = 0 on a fixed large exterior. Taking a Cartesian derivative lowers
p by one and leaves the same positive quarter power at the endpoint.
In particular the top derivative is continuous there under the stated
finite decay bounds.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set ADM
open scoped ContDiff

set_option maxSynthPendingDepth 6

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R p : ℝ} {n : ℕ} {f : E3 → Y}

/-- Finitely many asymptotic bounds on a common exterior. -/
structure ExteriorBounds (R p : ℝ) (n : ℕ) (f : E3 → Y) : Prop where
  positive : 0 < R
  regular : ∀ x, R < ‖x‖ → ContDiffAt ℝ n f x
  bound : ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x, R < ‖x‖ → ‖iteratedFDeriv ℝ j f x‖ ≤ C * ‖x‖ ^ (p - j)

/-- A common radius suffices for every derivative used in the equation. -/
theorem Estimate.exterior_bounds (h : Estimate cartesian n p f) :
    ∃ R, ExteriorBounds R p n f := by
  obtain ⟨C, hC, h'⟩ := h.growth
  obtain ⟨r, hr, hh⟩ := ADM.eventually_iff.mp (h.smooth.and h')
  have hb : ∀ x, r < ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ p := fun x hx => (hh x hx).2
  have hs : ∀ x, r < ‖x‖ → ContDiffAt ℝ n f x := fun x hx => (hh x hx).1
  clear hh h'
  induction n generalizing Y p C r with
  | zero =>
    refine ⟨r, hr, hs, fun j hj => ⟨C, hC, fun x hx => ?_⟩⟩
    have hz : j = 0 := by omega
    subst j
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] using hb x hx
  | succ n ih =>
    obtain ⟨D, hD, hd⟩ := h.derivative.growth
    obtain ⟨a, ha, hb'⟩ := ADM.eventually_iff.mp (h.derivative.smooth.and hd)
    obtain ⟨s, h₁⟩ := ih h.derivative D hD a ha (fun x hx => (hb' x hx).2) (fun x hx => (hb' x hx).1)
    refine ⟨max r s, lt_max_of_lt_left hr, fun x hx => hs x ((le_max_left _ _).trans_lt hx),
      fun j hj => ?_⟩
    cases j with
    | zero =>
      refine ⟨C, hC, fun x hx => ?_⟩
      simpa using hb x ((le_max_left r s).trans_lt hx)
    | succ j =>
      obtain ⟨B, hB, he⟩ := h₁.bound j (Nat.le_of_succ_le_succ hj)
      refine ⟨B, hB, fun x hx => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, Nat.cast_succ, show p - (j + 1 : ℝ) = p - 1 - j by ring]
      exact he x ((le_max_right r s).trans_lt hx)

theorem ExteriorBounds.derivative (h : ExteriorBounds R p (n + 1) f) :
    ExteriorBounds R (p - 1) n (fderiv ℝ f) where
  positive := h.positive
  regular x hx := (h.regular x hx).fderiv_right (by simp)
  bound j hj := by
    obtain ⟨C, hC, hb⟩ := h.bound (j + 1) (Nat.succ_le_succ hj)
    refine ⟨C, hC, fun x hx => ?_⟩
    rw [norm_iteratedFDeriv_fderiv, show p - 1 - j = p - ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact hb x hx

theorem ExteriorBounds.rate (h : ExteriorBounds R p n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, R < ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ p := by
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] using h.bound 0 (Nat.zero_le _)

/-- Linear cutoff in the unused interior. It is constant on every point
where the derivatives of the scaled coefficient will be evaluated. -/
noncomputable def radialCutoff (R : ℝ) (x : E3) : ℝ := min 1 (max 0 (‖x‖ - (R + 1)))

theorem radialCutoff_continuous (R : ℝ) : Continuous (radialCutoff R) := by
  unfold radialCutoff
  fun_prop

theorem radialCutoff_zero {x : E3} (hx : ‖x‖ < R + 1) : radialCutoff R x = 0 := by
  rw [radialCutoff, max_eq_left (by linarith), min_eq_right zero_le_one]

theorem radialCutoff_one {x : E3} (hx : R + 2 < ‖x‖) : radialCutoff R x = 1 := by
  rw [radialCutoff, min_eq_left ((show 1 ≤ ‖x‖ - (R + 1) by linarith).trans (le_max_right _ _))]

noncomputable def rayCoefficient (p : ℝ) (f : E3 → Y) (t : RayTime) (x : E3) : Y :=
  if (t : ℝ) = 0 then 0 else (t : ℝ) ^ (p + 1 / 4) • f ((t : ℝ)⁻¹ • x)

theorem norm_ray_scale {t : RayTime} (ht : (t : ℝ) ≠ 0) (x : E3) :
    ‖x‖ ≤ ‖(t : ℝ)⁻¹ • x‖ := by
  have ht0 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ ht0 |>.mpr t.2.2)

theorem rayCoefficient_bound {C : ℝ}
    (h : ∀ x, R < ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ p)
    (t : RayTime) {x : E3} (hx : R < ‖x‖) :
    ‖rayCoefficient p f t x‖ ≤ (t : ℝ) ^ (1 / 4 : ℝ) * (C * ‖x‖ ^ p) := by
  by_cases ht : (t : ℝ) = 0
  · rw [rayCoefficient, ite_eq_left ht, norm_zero, ht, Real.zero_rpow (by norm_num), zero_mul]
  have ht0 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
  rw [rayCoefficient, ite_eq_right ht, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he := norm_ray_scale ht x
  apply (mul_le_mul_of_nonneg_left (h _ (hx.trans_le he)) (by positivity)).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0),
    Real.mul_rpow (inv_pos.mpr ht0).le (norm_nonneg _), Real.inv_rpow ht0.le, Real.rpow_add ht0]
  have htp := (Real.rpow_pos_of_pos ht0 p).ne'
  exact le_of_eq (by field_simp)

theorem ExteriorBounds.ray_continuous (h : ExteriorBounds R p n f)
    {z : RayTime × E3} (hz : R < ‖z.2‖) :
    ContinuousAt (fun q : RayTime × E3 => rayCoefficient p f q.1 q.2) z := by
  have hT : Continuous (fun q : RayTime × E3 => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hne := (h.positive.trans hz).ne'
  by_cases ht : (z.1 : ℝ) = 0
  · obtain ⟨C, -, hb⟩ := h.rate
    have hpow := hT.continuousAt.rpow_const (x := z) (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))
    have hb' : ContinuousAt (fun q : RayTime × E3 => (q.1 : ℝ) ^ (1 / 4 : ℝ) *
        (C * ‖q.2‖ ^ p)) z := hpow.mul
      (continuousAt_const.mul (continuous_snd.continuousAt.norm.rpow_const (Or.inl hne)))
    rw [ContinuousAt, show rayCoefficient p f z.1 z.2 = 0 by simp [rayCoefficient, ht],
      tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun q : RayTime × E3 => (q.1 : ℝ) ^ (1 / 4 : ℝ) * (C * ‖q.2‖ ^ p))
    · filter_upwards [continuous_snd.continuousAt.norm.eventually (lt_mem_nhds hz)] with q hq
      exact rayCoefficient_bound hb q.1 hq
    · simpa [ht, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using hb'.tendsto
  · have hs := h.regular _ (hz.trans_le (norm_ray_scale ht z.2))
    have hc : ContinuousAt (fun q : RayTime × E3 => (q.1 : ℝ) ^ (p + 1 / 4) •
        f ((q.1 : ℝ)⁻¹ • q.2)) z :=
      (hT.continuousAt.rpow_const (Or.inl ht)).smul
        (hs.continuousAt.comp (f := fun q : RayTime × E3 => (q.1 : ℝ)⁻¹ • q.2) ((hT.continuousAt.inv₀ ht).smul continuous_snd.continuousAt))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hT.continuousAt.eventually_ne ht] with q hq
    rw [rayCoefficient, ite_eq_right hq]

/-- Continuous family of scaled coefficients on the compactified half ray. -/
noncomputable def ExteriorBounds.family (h : ExteriorBounds R p n f) : C(RayTime × E3, Y) := by
  refine ⟨fun z => radialCutoff R z.2 • rayCoefficient p f z.1 z.2,
    continuous_iff_continuousAt.mpr fun z => ?_⟩
  by_cases hz : R < ‖z.2‖
  · exact ((radialCutoff_continuous R).comp continuous_snd).continuousAt.smul
      (h.ray_continuous hz)
  · refine (continuousAt_const (y := (0 : Y))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖z.2‖ < R + 1 by linarith))] with q hq
    rw [radialCutoff_zero hq, zero_smul]

theorem ExteriorBounds.family_apply (h : ExteriorBounds R p n f) {x : E3}
    (hx : R + 2 < ‖x‖) (t : RayTime) :
    h.family (t, x) = rayCoefficient p f t x := by
  change radialCutoff R x • rayCoefficient p f t x = _
  rw [radialCutoff_one hx, one_smul]

theorem ExteriorBounds.family_derivative (h : ExteriorBounds R p (n + 1) f)
    {x : E3} (hx : R + 2 < ‖x‖) (t : RayTime) :
    HasFDerivAt (fun z => h.family (t, z)) (h.derivative.family (t, x)) x := by
  rw [h.derivative.family_apply hx t]
  have he : (fun z => h.family (t, z)) =ᶠ[𝓝 x] rayCoefficient p f t := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with z hz
    exact h.family_apply hz t
  refine HasFDerivAt.congr_of_eventuallyEq ?_ he
  unfold rayCoefficient
  by_cases ht : (t : ℝ) = 0
  · simp only [ht, ite_true]
    exact hasFDerivAt_const (𝕜 := ℝ) (0 : Y) x
  have ht0 := lt_of_le_of_ne t.2.1 (Ne.symm ht)
  have hr : R < ‖x‖ := by linarith
  have hd := ((h.regular _ (hr.trans_le (norm_ray_scale ht x))).differentiableAt
    (by simp)).hasFDerivAt
  have hd' := (hd.comp x ((hasFDerivAt_id x).const_smul (t : ℝ)⁻¹)).const_smul
    ((t : ℝ) ^ (p + 1 / 4))
  have eq : (t : ℝ) ^ (p - 1 + 1 / 4) =
      (t : ℝ) ^ (p + 1 / 4) * (t : ℝ)⁻¹ := by
    rw [show p - 1 + 1 / 4 = p + 1 / 4 - 1 by ring, Real.rpow_sub ht0,
      Real.rpow_one, div_eq_mul_inv]
  simp only [ite_eq_right ht, eq]
  have hL : ((t : ℝ) ^ (p + 1 / 4) * (t : ℝ)⁻¹) • fderiv ℝ f ((t : ℝ)⁻¹ • x) =
      (t : ℝ) ^ (p + 1 / 4) • (fderiv ℝ f ((t : ℝ)⁻¹ • x) ∘L
        ((t : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E3)) := by
    ext v
    simp [mul_smul]
  rw [hL]
  exact hd'

theorem ExteriorBounds.profile_derivative (h : ExteriorBounds R p (n + 1) f)
    {u : C(RayTime, E3)} (hu : ∀ t, R + 3 < ‖u t‖) :
    HasFDerivAt (superpose h.family)
      (pointwise RayTime E3 Y (superpose h.derivative.family u)) u := by
  apply superpose_derivative
  filter_upwards [ball_mem_nhds u zero_lt_one] with v hv
  rw [mem_ball, dist_eq_norm] at hv
  intro t
  apply h.family_derivative
  have hb : ‖v t - u t‖ < 1 := ((v - u).norm_coe_le_norm t).trans_lt hv
  linarith [hu t, norm_sub_norm_le (u t) (v t), norm_sub_rev (u t) (v t)]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Scale X}
    {P : X →L[ℝ] C(RayTime, E3)}

theorem ExteriorBounds.profile_growth (h : ExteriorBounds R p n f) (hp : p ≤ 0)
    (hP : ∀ᶠ z in S.tail, ∀ t, S.radius z / 2 ≤ ‖P z t‖) :
    Growth S p (fun z => superpose h.family (P z)) := by
  obtain ⟨C, hC, hb⟩ := h.rate
  refine ⟨C / 2 ^ p, by positivity, ?_⟩
  filter_upwards [hP, S.large.eventually (eventually_gt_atTop (2 * (R + 2)))] with z hz hr
  have hrp := h.positive
  have h₁ : 0 < S.radius z := by linarith
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hx : R + 2 < ‖P z t‖ := by linarith [hz t]
  have ht : (t : ℝ) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one t.2.1 t.2.2 (by norm_num)
  rw [superpose_apply, h.family_apply hx]
  apply (rayCoefficient_bound hb t (show R < ‖P z t‖ by linarith)).trans
  calc
    _ ≤ 1 * (C * (S.radius z / 2) ^ p) := by
      exact mul_le_mul ht
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (hz t) hp) hC)
        (by positivity) zero_le_one
    _ = _ := by rw [Real.div_rpow h₁.le (by norm_num)]; ring

/-- Uniform parameter estimates up to and including the top derivative. -/
theorem ExteriorBounds.profile_estimate (h : ExteriorBounds R p n f) (hp : p ≤ 0)
    (hP : ∀ᶠ z in S.tail, ∀ t, S.radius z / 2 ≤ ‖P z t‖) :
    Estimate S n p (fun z => superpose h.family (P z)) := by
  induction n generalizing Y p with
  | zero =>
    refine Estimate.zero (Eventually.of_forall fun x => ?_) (h.profile_growth hp hP)
    exact contDiffAt_zero.mpr ⟨univ, univ_mem,
      ((superpose h.family).continuous.comp P.continuous).continuousOn⟩
  | succ n ih =>
    have hd : ∀ᶠ z in S.tail,
        HasFDerivAt (fun y => superpose h.family (P y))
          (pointwise RayTime E3 Y (superpose h.derivative.family (P z)) ∘L P) z := by
      filter_upwards [hP, S.large.eventually (eventually_gt_atTop (2 * (R + 3)))] with z hz hr
      exact (h.profile_derivative (u := P z) (fun t => by linarith [hz t])).comp z P.hasFDerivAt
    have h' := ih h.derivative (by linarith)
    have h'' := (h'.map (pointwise RayTime E3 Y)).map
      ((ContinuousLinearMap.compL ℝ X C(RayTime, E3) C(RayTime, Y)).flip P)
    exact Estimate.succ (hd.mono fun _ hx => hx.differentiableAt) (h.profile_growth hp hP)
      (h''.congr (hd.mono fun _ hx => hx.fderiv.symm))

end StationaryEnds.Completion
