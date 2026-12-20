module

public import StationaryEnds.Completion.RescaledCoefficients

/-!
# The tail integration operator on compactified rays

The time parameter s ranges from one to infinity. Profiles live on the
compact interval in τ = 1/s. The forcing is multiplied by s^(9/4) before
compactification and by the reciprocal weight inside these integrals.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set MeasureTheory ADM
open scoped ContDiff

set_option maxSynthPendingDepth 6

abbrev RayProfile := C(RayTime, E3 × E3)
abbrev ForceProfile := C(RayTime, E3)

noncomputable def rayTime (s : ℝ) : RayTime :=
  ⟨(max s 1)⁻¹, inv_nonneg.mpr (le_max_of_le_right zero_le_one),
    inv_le_one_of_one_le₀ (le_max_right _ _)⟩

theorem rayTime_coe {s : ℝ} (hs : 1 ≤ s) : (rayTime s : ℝ) = s⁻¹ := by
  simp [rayTime, max_eq_left hs]

theorem rayTime_positive (s : ℝ) : 0 < (rayTime s : ℝ) :=
  inv_pos.mpr (zero_lt_one.trans_le (le_max_right _ _))

theorem continuous_rayTime : Continuous rayTime :=
  ((continuous_id.max continuous_const).inv₀
    (fun s => (zero_lt_one.trans_le (le_max_right s (1 : ℝ))).ne')).subtype_mk _

theorem rayTime_inverse {t : RayTime} (ht : (t : ℝ) ≠ 0) : rayTime (t : ℝ)⁻¹ = t := by
  have h1 := (one_le_inv₀ (lt_of_le_of_ne t.2.1 (Ne.symm ht))).mpr t.2.2
  exact Subtype.ext ((rayTime_coe h1).trans (inv_inv _))

noncomputable def rayForce (H : ForceProfile) (s : ℝ) : E3 :=
  (max s 1) ^ (-(9 / 4 : ℝ)) • H (rayTime s)

theorem rayForce_continuous (H : ForceProfile) : Continuous (rayForce H) :=
  ((continuous_id.max continuous_const).rpow_const
    (fun s => Or.inl (zero_lt_one.trans_le (le_max_right s (1 : ℝ))).ne')).smul
    (H.continuous.comp continuous_rayTime)

theorem rayForce_bound (H : ForceProfile) {s : ℝ} (hs : 1 ≤ s) :
    ‖rayForce H s‖ ≤ ‖H‖ * s ^ (-(9 / 4 : ℝ)) := by
  have hs₀ := zero_lt_one.trans_le hs
  rw [rayForce, max_eq_left hs, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (H.norm_coe_le_norm _) (by positivity)

theorem rayForce_weighted_bound (H : ForceProfile) {s : ℝ} (hs : 1 ≤ s) :
    s * ‖rayForce H s‖ ≤ ‖H‖ * s ^ (-(5 / 4 : ℝ)) := by
  have hs₀ := zero_lt_one.trans_le hs
  apply (mul_le_mul_of_nonneg_left (rayForce_bound H hs) hs₀.le).trans
  rw [mul_left_comm, mul_rpow_neg hs₀, show (9 / 4 : ℝ) - 1 = 5 / 4 by norm_num]

theorem rayForce_integrable (H : ForceProfile) {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (rayForce H) (Ioi t) := by
  refine Integrable.mono' (g := fun s : ℝ => ‖H‖ * s ^ (-(9 / 4 : ℝ)))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(9 / 4 : ℝ) < -1)
      (zero_lt_one.trans_le ht)).const_mul ‖H‖)
    (rayForce_continuous H).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun _ hs => rayForce_bound H (ht.trans (le_of_lt hs)))

theorem rayForce_smul_integrable (H : ForceProfile) {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun s => s • rayForce H s) (Ioi t) := by
  refine Integrable.mono' (g := fun s : ℝ => ‖H‖ * s ^ (-(5 / 4 : ℝ)))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1)
      (zero_lt_one.trans_le ht)).const_mul ‖H‖)
    (continuous_id.smul (rayForce_continuous H)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
  have hs₀ := ht.trans (le_of_lt (show t < s from hs))
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs₀)]
  exact rayForce_weighted_bound H hs₀

theorem rayForce_diff_integrable (H : ForceProfile) {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun s => (s - t) • rayForce H s) (Ioi t) := by
  simp_rw [sub_smul]
  exact (rayForce_smul_integrable H ht).sub ((rayForce_integrable H ht).smul t)

/-- The position and velocity corrections of the integral equation. -/
noncomputable def rayIntegral (H : ForceProfile) (t : ℝ) : E3 × E3 :=
  (-(∫ s in Ioi (max t 1), (s - max t 1) • rayForce H s),
    ∫ s in Ioi (max t 1), rayForce H s)

theorem rayIntegral_apply (H : ForceProfile) {t : ℝ} (ht : 1 ≤ t) :
    rayIntegral H t = (-(∫ s in Ioi t, (s - t) • rayForce H s), ∫ s in Ioi t, rayForce H s) := by
  simp [rayIntegral, max_eq_left ht]

theorem rayIntegral_continuous (H : ForceProfile) : Continuous (rayIntegral H) := by
  have h₂ := continuous_tail_integral (rayForce_continuous H) (rayForce_integrable H le_rfl)
  have h₁ := continuous_tail_integral (continuous_id.smul (rayForce_continuous H))
    (rayForce_smul_integrable H le_rfl)
  have he : rayIntegral H = fun t =>
      (-((∫ s in Ioi (max t 1), s • rayForce H s) -
        max t 1 • ∫ s in Ioi (max t 1), rayForce H s),
       ∫ s in Ioi (max t 1), rayForce H s) := by
    funext t
    simp only [rayIntegral, sub_smul]
    have hB : IntegrableOn (fun s => max t 1 • rayForce H s) (Ioi (max t 1)) :=
      (rayForce_integrable H (le_max_right t 1)).smul (max t 1)
    rw [integral_sub (rayForce_smul_integrable H (le_max_right t 1)) hB, integral_smul]
  rw [he]
  exact ((h₁.sub ((continuous_id.max continuous_const).smul h₂)).neg).prodMk h₂

theorem rayIntegral_position (H : ForceProfile) {t : ℝ} (ht : 1 ≤ t) :
    ‖(rayIntegral H t).1‖ ≤ 4 * ‖H‖ * t ^ (-(1 / 4 : ℝ)) := by
  have ht₀ := zero_lt_one.trans_le ht
  rw [rayIntegral_apply H ht, norm_neg]
  have hg : Integrable (fun s : ℝ => ‖H‖ * s ^ (-(5 / 4 : ℝ))) (volume.restrict (Ioi t)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ht₀).const_mul _
  refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun s hs => ?_))).trans (le_of_eq ?_)
  · have hst : t < s := hs
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst.le)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ ht₀.le) (norm_nonneg _)).trans
      (rayForce_weighted_bound H (ht.trans hst.le))
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ht₀,
      show -(5 / 4 : ℝ) + 1 = -(1 / 4) by norm_num]
    ring

theorem rayIntegral_velocity (H : ForceProfile) {t : ℝ} (ht : 1 ≤ t) :
    ‖(rayIntegral H t).2‖ ≤ 4 / 5 * ‖H‖ * t ^ (-(5 / 4 : ℝ)) := by
  have ht₀ := zero_lt_one.trans_le ht
  rw [rayIntegral_apply H ht]
  have hg : Integrable (fun s : ℝ => ‖H‖ * s ^ (-(9 / 4 : ℝ))) (volume.restrict (Ioi t)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ht₀).const_mul _
  refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun s hs => rayForce_bound H (ht.trans (le_of_lt hs))))).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ht₀,
    show -(9 / 4 : ℝ) + 1 = -(5 / 4) by norm_num]
  ring

theorem rayIntegral_weighted (H : ForceProfile) {t : ℝ} (ht : 1 ≤ t) :
    t * ‖(rayIntegral H t).2‖ ≤ 4 * ‖H‖ * t ^ (-(1 / 4 : ℝ)) := by
  have ht₀ := zero_lt_one.trans_le ht
  apply (mul_le_mul_of_nonneg_left (rayIntegral_velocity H ht) ht₀.le).trans
  rw [mul_left_comm, mul_rpow_neg ht₀, show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
    (by positivity)

theorem rayIntegral_bound (H : ForceProfile) {t : ℝ} (ht : 1 ≤ t) :
    ‖rayIntegral H t‖ ≤ 4 * ‖H‖ * t ^ (-(1 / 4 : ℝ)) := by
  rw [Prod.norm_def]
  exact max_le (rayIntegral_position H ht)
    ((le_mul_of_one_le_left (norm_nonneg _) ht).trans (rayIntegral_weighted H ht))

/-- The allowed endpoint τ = 0 records the vanishing of both corrections. -/
noncomputable def compactRayIntegral (H : ForceProfile) (τ : RayTime) : E3 × E3 :=
  if (τ : ℝ) = 0 then 0 else rayIntegral H (τ : ℝ)⁻¹

theorem compactRayIntegral_bound (H : ForceProfile) (τ : RayTime) :
    ‖compactRayIntegral H τ‖ ≤ 4 * ‖H‖ * (τ : ℝ) ^ (1 / 4 : ℝ) := by
  by_cases hτ : (τ : ℝ) = 0
  · simp [compactRayIntegral, hτ]
  have ht := lt_of_le_of_ne τ.2.1 (Ne.symm hτ)
  have h₁ := (one_le_inv₀ ht).mpr τ.2.2
  rw [compactRayIntegral, ite_eq_right hτ]
  apply (rayIntegral_bound H h₁).trans
  rw [Real.rpow_neg (inv_pos.mpr ht).le, Real.inv_rpow ht.le, inv_inv]

theorem compactRayIntegral_continuous (H : ForceProfile) : Continuous (compactRayIntegral H) := by
  refine continuous_iff_continuousAt.mpr fun τ => ?_
  by_cases hτ : (τ : ℝ) = 0
  · rw [ContinuousAt, show compactRayIntegral H τ = 0 by simp [compactRayIntegral, hτ],
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (compactRayIntegral_bound H)) ?_
    have hc : Continuous (fun t : RayTime => 4 * ‖H‖ * (t : ℝ) ^ (1 / 4 : ℝ)) :=
      continuous_const.mul (continuous_subtype_val.rpow_const (fun _ => Or.inr (by norm_num)))
    simpa [hτ, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using hc.tendsto τ
  · refine ((rayIntegral_continuous H).continuousAt.comp
      (f := fun t : RayTime => (t : ℝ)⁻¹)
      (continuous_subtype_val.continuousAt.inv₀ hτ)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually_ne hτ] with t ht
    rw [compactRayIntegral, ite_eq_right ht]
    rfl

theorem compactRayIntegral_add (H K : ForceProfile) (τ : RayTime) :
    compactRayIntegral (H + K) τ = compactRayIntegral H τ + compactRayIntegral K τ := by
  by_cases hτ : (τ : ℝ) = 0
  · simp [compactRayIntegral, hτ]
  have h₁ := (one_le_inv₀ (lt_of_le_of_ne τ.2.1 (Ne.symm hτ))).mpr τ.2.2
  have he : ∀ s, rayForce (H + K) s = rayForce H s + rayForce K s := fun s => by
    simp [rayForce, smul_add]
  simp only [compactRayIntegral, ite_eq_right hτ, rayIntegral_apply _ h₁, he, smul_add]
  rw [integral_add (rayForce_diff_integrable H h₁) (rayForce_diff_integrable K h₁),
    integral_add (rayForce_integrable H h₁) (rayForce_integrable K h₁),
    neg_add]
  rfl

theorem compactRayIntegral_smul (a : ℝ) (H : ForceProfile) (τ : RayTime) :
    compactRayIntegral (a • H) τ = a • compactRayIntegral H τ := by
  by_cases hτ : (τ : ℝ) = 0
  · simp [compactRayIntegral, hτ]
  have h₁ := (one_le_inv₀ (lt_of_le_of_ne τ.2.1 (Ne.symm hτ))).mpr τ.2.2
  have he : ∀ s, rayForce (a • H) s = a • rayForce H s := fun s => by
    simp [rayForce, smul_comm _ a]
  simp only [compactRayIntegral, ite_eq_right hτ, rayIntegral_apply _ h₁, he,
    smul_comm (_ - _) a, integral_smul, ← smul_neg]
  rfl

/-- Tail integration as a bounded linear operator in the supremum norm. -/
noncomputable def rayTail : ForceProfile →L[ℝ] RayProfile := by
  let L : ForceProfile →ₗ[ℝ] RayProfile := {
    toFun := fun H => ⟨compactRayIntegral H, compactRayIntegral_continuous H⟩
    map_add' := fun H K => ContinuousMap.ext (compactRayIntegral_add H K)
    map_smul' := fun a H => ContinuousMap.ext (compactRayIntegral_smul a H) }
  refine L.mkContinuous 4 (fun H => (ContinuousMap.norm_le _ (by positivity)).mpr ?_)
  intro τ
  exact (compactRayIntegral_bound H τ).trans
    (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one τ.2.1 τ.2.2 (by norm_num)))

theorem rayTail_apply (H : ForceProfile) {s : ℝ} (hs : 1 ≤ s) :
    rayTail H (rayTime s) = rayIntegral H s := by
  change compactRayIntegral H (rayTime s) = _
  rw [compactRayIntegral, ite_eq_right (rayTime_positive s).ne', rayTime_coe hs, inv_inv]

theorem rayTail_zero (H : ForceProfile) {τ : RayTime} (hτ : (τ : ℝ) = 0) :
    rayTail H τ = 0 := by
  change compactRayIntegral H τ = _
  rw [compactRayIntegral, ite_eq_left hτ]

/-- Changing the starting point on a ray changes τ to τ/a. -/
noncomputable def stretchTime {a : ℝ} (ha : 1 ≤ a) (τ : RayTime) : RayTime :=
  ⟨(τ : ℝ) / a, div_nonneg τ.2.1 (zero_le_one.trans ha),
    (div_le_one (zero_lt_one.trans_le ha)).mpr (τ.2.2.trans ha)⟩

theorem stretchTime_apply {a s : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    stretchTime ha (rayTime s) = rayTime (a * s) := by
  apply Subtype.ext
  change (rayTime s : ℝ) / a = _
  rw [rayTime_coe hs, rayTime_coe (one_le_mul_of_one_le_of_one_le ha hs),
    div_eq_mul_inv, _root_.mul_inv_rev]

noncomputable def stretch {a : ℝ} (ha : 1 ≤ a) (u : RayProfile) : RayProfile := by
  have hc : Continuous (stretchTime ha) :=
    (continuous_subtype_val.div_const a).subtype_mk _
  exact ⟨fun τ => ((u (stretchTime ha τ)).1, a • (u (stretchTime ha τ)).2),
    (u.continuous.comp hc).fst.prodMk ((u.continuous.comp hc).snd.const_smul a)⟩

theorem stretch_apply {a s : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s) (u : RayProfile) :
    stretch ha u (rayTime s) =
      ((u (rayTime (a * s))).1, a • (u (rayTime (a * s))).2) := by
  simp [stretch, stretchTime_apply ha hs]

theorem stretch_bound {a : ℝ} (ha : 1 ≤ a) (H : ForceProfile) :
    ‖stretch ha (rayTail H)‖ ≤ 4 * ‖H‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun τ => ?_
  by_cases hτ : (τ : ℝ) = 0
  · have h0 : (stretchTime ha τ : ℝ) = 0 := by simp [stretchTime, hτ]
    simp [stretch, rayTail_zero H h0]
  let s := (τ : ℝ)⁻¹
  have hs : 1 ≤ s := (one_le_inv₀ (lt_of_le_of_ne τ.2.1 (Ne.symm hτ))).mpr τ.2.2
  have h₁ := one_le_mul_of_one_le_of_one_le ha hs
  have h₂ : a ≤ a * s := le_mul_of_one_le_right (zero_le_one.trans ha) hs
  have hp := rpow_neg_le_one' (a := 1 / 4) h₁ (by norm_num)
  rw [← rayTime_inverse hτ, stretch_apply ha hs, rayTail_apply H h₁, Prod.norm_def,
    norm_smul, Real.norm_of_nonneg (zero_le_one.trans ha)]
  exact max_le ((rayIntegral_position H h₁).trans (mul_le_of_le_one_right (by positivity) hp))
    ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans
      ((rayIntegral_weighted H h₁).trans (mul_le_of_le_one_right (by positivity) hp)))

theorem rayIntegral_scale {a s : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s) {H K : ForceProfile}
    (he : ∀ t, 1 ≤ t → rayForce K t = a ^ 2 • rayForce H (a * t)) :
    rayIntegral K s =
      ((rayIntegral H (a * s)).1, a • (rayIntegral H (a * s)).2) := by
  have ha₀ := zero_lt_one.trans_le ha
  have hw : (∫ t in Ioi s, (t - s) • rayForce K t) =
      ∫ t in Ioi (a * s), (t - a * s) • rayForce H t := by
    rw [← integral_comp_mul_left_Ioi' (fun t => (t - a * s) • rayForce H t) s ha₀,
      ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [he t (hs.trans (le_of_lt ht)), smul_smul, smul_smul]
    congr 1
    ring
  have hv : (∫ t in Ioi s, rayForce K t) = a • ∫ t in Ioi (a * s), rayForce H t := by
    rw [← integral_comp_mul_left_Ioi' (rayForce H) s ha₀, smul_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [he t (hs.trans (le_of_lt ht)), sq]
  simp only [rayIntegral_apply K hs, rayIntegral_apply H
    (one_le_mul_of_one_le_of_one_le ha hs), hw, hv]

theorem rayTail_scale {a : ℝ} (ha : 1 ≤ a) {H K : ForceProfile}
    (he : ∀ t, 1 ≤ t → rayForce K t = a ^ 2 • rayForce H (a * t)) :
    rayTail K = stretch ha (rayTail H) := by
  apply ContinuousMap.ext
  intro τ
  by_cases hτ : (τ : ℝ) = 0
  · have h0 : (stretchTime ha τ : ℝ) = 0 := by simp [stretchTime, hτ]
    simp [stretch, rayTail_zero H h0, rayTail_zero K hτ]
    rfl
  have hs := (one_le_inv₀ (lt_of_le_of_ne τ.2.1 (Ne.symm hτ))).mpr τ.2.2
  rw [← rayTime_inverse hτ, stretch_apply ha hs, rayTail_apply K hs,
    rayTail_apply H (one_le_mul_of_one_le_of_one_le ha hs)]
  exact rayIntegral_scale ha hs he

theorem rayTail_derivatives (H : ForceProfile) {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun t => (rayTail H (rayTime t)).1) (rayTail H (rayTime s)).2 s ∧
    HasDerivAt (fun t => (rayTail H (rayTime t)).2) (-rayForce H s) s := by
  have he : (fun t => rayTail H (rayTime t)) =ᶠ[𝓝 s] fun t =>
      (-∫ a in Ioi t, (a - t) • rayForce H a, ∫ a in Ioi t, rayForce H a) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    have ht' := le_of_lt (show 1 < t from ht)
    rw [rayTail_apply H ht', rayIntegral_apply H ht']
  have hc := rayForce_continuous H
  have hi := rayForce_integrable H (t := 1) le_rfl
  constructor
  · rw [rayTail_apply H hs.le, rayIntegral_apply H hs.le]
    refine (hasDerivAt_weighted_tail hc hi (rayForce_smul_integrable H le_rfl) hs).congr_of_eventuallyEq ?_
    exact he.mono fun _ hx => congrArg Prod.fst hx
  · exact (hasDerivAt_tail_integral hc hi hs).congr_of_eventuallyEq
      (he.mono fun _ hx => congrArg Prod.snd hx)

end StationaryEnds.Completion
