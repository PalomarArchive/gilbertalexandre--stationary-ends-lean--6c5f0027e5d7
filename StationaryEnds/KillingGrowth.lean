module

public import StationaryEnds.PowerEstimates

/-!
# Growth and terminal uniqueness for a Killing transport system

A coupled first-order system on the slice gives linear growth and a
limiting first derivative. If this derivative vanishes, a supremum on
the whole ray bounds the remaining derivative in terms of the value at
the starting point. A second integration then gives a limit and terminal
uniqueness for every positive power, without a power-series iteration.
-/

@[expose] public section

namespace StationaryEnds.Killing

open Filter Topology Set SectionChange Marked
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure System (β C : ℝ) (Y : E3 → E) (A : E3 → F) (x : E3) : Prop where
  diff : DifferentiableAt ℝ Y x
  diff' : DifferentiableAt ℝ A x
  first : ‖fderiv ℝ Y x‖ ≤ 4 * ‖A x‖
  second : ‖fderiv ℝ A x‖ ≤ C * (‖A x‖ + ‖Y x‖ / ‖x‖) / (‖x‖ * ‖x‖ ^ β)

variable {β C a b M : ℝ} {Y : E3 → E} {A : E3 → F} {u : E3}

theorem value_bound (ha : 0 < a) (hu : ‖u‖ = 1) (hb : a ≤ b)
    (hs : ∀ t ∈ Icc a b, System β C Y A (t • u))
    (hm : ∀ t ∈ Icc a b, ‖A (t • u)‖ ≤ M) :
    ‖Y (b • u)‖ / b ≤ ‖Y (a • u)‖ / a + 4 * M := by
  have hm' := (norm_nonneg _).trans (hm a (left_mem_Icc.mpr hb))
  have hv := variation (f := Y) (C := 4 * M) hu hb (fun t ht =>
    ⟨(hs t ht).diff, (hs t ht).first.trans (by gcongr; exact hm t ht)⟩)
  have h₁ := (norm_sub_norm_le (Y (b • u)) (Y (a • u))).trans hv
  have h₂ := div_le_div_of_nonneg_left (norm_nonneg (Y (a • u))) ha hb
  refine le_trans ?_ (add_le_add_left h₂ (4 * M))
  rw [div_le_iff₀ (ha.trans_le hb), add_mul, div_mul_cancel₀ _ (ha.trans_le hb).ne']
  nlinarith

theorem derivative_control (hC : 0 ≤ C) (ha : 0 < a) (hu : ‖u‖ = 1)
    (hb : a ≤ b) (hs : ∀ t ∈ Icc a b, System β C Y A (t • u))
    (hm : ∀ t ∈ Icc a b, ‖A (t • u)‖ ≤ M) :
    DifferentiableAt ℝ A (b • u) ∧ ‖fderiv ℝ A (b • u)‖ ≤
      C * (5 * M + ‖Y (a • u)‖ / a) / (b * b ^ β) := by
  have h := hs b (right_mem_Icc.mpr hb)
  have hp := ha.trans_le hb
  have h₂ := h.second
  rw [radius_unit hu hp.le] at h₂
  refine ⟨h.diff', h₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC)
    (by positivity))⟩
  linarith [value_bound ha hu hb hs hm, hm b (right_mem_Icc.mpr hb)]

theorem growth_ray (hβ : 0 < β) (hC : 0 ≤ C) (ha : 0 < a) (hu : ‖u‖ = 1)
    (hsmall : C / β / a ^ β ≤ 1/20) (hb : a ≤ b)
    (hs : ∀ t ∈ Icc a b, System β C Y A (t • u)) :
    ‖A (b • u)‖ + ‖Y (b • u)‖ / b ≤ 11 * (‖A (a • u)‖ + ‖Y (a • u)‖ / a) := by
  have hc : ContinuousOn (fun t : ℝ => ‖A (t • u)‖) (Icc a b) := by
    intro t ht
    exact (((hs t ht).diff'.continuousAt.comp (f := fun r : ℝ => r • u)
      (continuousAt_id.smul continuousAt_const)).norm)
      |>.continuousWithinAt
  obtain ⟨s, hs', hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hc
  let M := ‖A (s • u)‖
  have hm (t : ℝ) (ht : t ∈ Icc a b) : ‖A (t • u)‖ ≤ M := hmax ht
  have hlim := radial (f := A) (C := C * (5 * M + ‖Y (a • u)‖ / a)) hβ hu ha hs'.1
    (fun t ht => derivative_control hC ha hu ht.1
      (fun v hv => hs v ⟨hv.1, hv.2.trans (ht.2.trans hs'.2)⟩)
      (fun v hv => hm v ⟨hv.1, hv.2.trans (ht.2.trans hs'.2)⟩))
  have hM : 0 ≤ M := norm_nonneg _
  have hv : 0 ≤ ‖Y (a • u)‖ / a := by positivity
  have hbasic : M - ‖A (a • u)‖ ≤ (1:ℝ)/20 * (5 * M + ‖Y (a • u)‖ / a) := by
    refine (norm_sub_norm_le _ _).trans (hlim.trans ?_)
    convert mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 5 * M + ‖Y (a • u)‖ / a)
      using 1
    ring
  linarith [hm b (right_mem_Icc.mpr hb), value_bound ha hu hb hs hm, norm_nonneg (A (a • u))]

theorem choose_radius {P : E3 → Prop} (hβ : 0 < β)
    (h : ∀ᶠ x in ADM.infinity, P x) :
    ∃ a > 0, C / β / a ^ β ≤ 1/20 ∧ ∀ x : E3, a ≤ ‖x‖ → P x := by
  obtain ⟨R, hR, hr⟩ := ADM.eventually_iff.mp h
  obtain ⟨a, ha, hsmall⟩ := ((eventually_gt_atTop R).and
    ((rate_tends hβ (C/β)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/20)))).exists
  exact ⟨a, hR.trans ha, hsmall.le, fun x hx => hr x (ha.trans_le hx)⟩

theorem growth (hβ : 0 < β) (hC : 0 ≤ C) (hs : ∀ᶠ x in ADM.infinity, System β C Y A x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in ADM.infinity, ‖A x‖ + ‖Y x‖ / ‖x‖ ≤ B := by
  obtain ⟨a, ha, hsmall, hs⟩ := choose_radius hβ hs
  have hc : ContinuousOn (fun x : E3 => ‖A x‖ + ‖Y x‖ / a) (Metric.sphere 0 a) := by
    intro x hx
    have h := hs x (by simpa using (Metric.mem_sphere.mp hx).ge)
    exact (h.diff'.continuousAt.norm.add (h.diff.continuousAt.norm.div_const a)).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0:E3) a).exists_bound_of_continuousOn hc
  refine ⟨11 * max B 0, by positivity, ?_⟩
  filter_upwards [ADM.eventually_gt a] with x hx
  obtain ⟨u, hu, hux⟩ := polar (ha.trans hx)
  have hm := growth_ray hβ hC ha hu hsmall hx.le (fun t ht => hs (t • u) (by
    rw [radius_unit hu (ha.trans_le ht.1).le]
    exact ht.1))
  rw [hux] at hm
  have hb := hB (a • u) (by simp [radius_unit hu ha.le])
  rw [Real.norm_eq_abs] at hb
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hb.trans (le_max_left _ _))) (by norm_num))

theorem derivative_limit [CompleteSpace F] (hβ : 0 < β) (hC : 0 ≤ C)
    (hs : ∀ᶠ x in ADM.infinity, System β C Y A x) :
    ∃ l : F, Tendsto A ADM.infinity (𝓝 l) := by
  obtain ⟨B, hB, hb⟩ := growth hβ hC hs
  refine power_limit hβ (mul_nonneg hC hB) ?_
  filter_upwards [hs, hb, ADM.eventually_gt 0] with x hx ht hp
  exact ⟨hx.diff', hx.second.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht hC) (by positivity))⟩

theorem derivative_small (hβ : 0 < β) (hC : 0 ≤ C) (ha : 0 < a) (hu : ‖u‖ = 1)
    (hsmall : C / β / a ^ β ≤ 1/20)
    (hs : ∀ t : ℝ, a ≤ t → System β C Y A (t • u))
    (hl : Tendsto A ADM.infinity (𝓝 0)) :
    ‖A (a • u)‖ ≤ 2 * C / β * ‖Y (a • u)‖ / (a * a ^ β) := by
  let S := (fun t : ℝ => ‖A (t • u)‖) '' Ici a
  have hb : BddAbove S := by
    refine ⟨11 * (‖A (a • u)‖ + ‖Y (a • u)‖ / a), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h := growth_ray hβ hC ha hu hsmall ht (fun v hv => hs v hv.1)
    exact le_trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (ha.trans_le ht).le)) h
  let M := sSup S
  have hm (t : ℝ) (ht : a ≤ t) : ‖A (t • u)‖ ≤ M := le_csSup hb ⟨t, ht, rfl⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm a le_rfl)
  let K := C * (5 * M + ‖Y (a • u)‖ / a)
  have hk : 0 ≤ K := by unfold K; positivity
  have hsup : M ≤ K / β / a ^ β := by
    refine csSup_le ⟨_, a, le_rfl, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have he := radial_limit (C := K) hβ hu (ha.trans_le ht)
      (fun v hv => derivative_control hC ha hu (le_trans ht hv)
        (fun w hw => hs w hw.1) (fun w hw => hm w hw.1)) hl
    rw [zero_sub, norm_neg] at he
    exact he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow ha.le ht hβ.le))
  have he : K / β / a ^ β = C / β / a ^ β * (5*M + ‖Y (a • u)‖ / a) := by
    unfold K
    ring
  rw [he, mul_add] at hsup
  have hM' := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 5*M)
  refine (hm a le_rfl).trans ?_
  rw [show 2 * C / β * ‖Y (a • u)‖ / (a * a ^ β) =
    2 * (C / β / a ^ β * (‖Y (a • u)‖ / a)) from by ring]
  linarith

theorem first_small (hβ : 0 < β) (hC : 0 ≤ C) (hs : ∀ᶠ x in ADM.infinity, System β C Y A x)
    (hl : Tendsto A ADM.infinity (𝓝 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in ADM.infinity,
      DifferentiableAt ℝ Y x ∧ ‖fderiv ℝ Y x‖ ≤ K * ‖Y x‖ / (‖x‖ * ‖x‖ ^ β) := by
  obtain ⟨R, hR, hr⟩ := ADM.eventually_iff.mp hs
  refine ⟨4 * (2 * C / β), by positivity, ?_⟩
  filter_upwards [ADM.eventually_gt R, (tendsto_comap (f := fun y : E3 => ‖y‖)).eventually
    ((rate_tends hβ (C/β)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/20)))]
    with x hx hsmall
  have hp := hR.trans hx
  obtain ⟨u, hu, hux⟩ := polar hp
  have hd := derivative_small hβ hC hp hu hsmall.le (fun t ht =>
    hr (t • u) (by rw [radius_unit hu (hp.trans_le ht).le]; exact hx.trans_le ht)) hl
  rw [hux] at hd
  exact ⟨(hr x hx).diff, (hr x hx).first.trans ((mul_le_mul_of_nonneg_left hd (by norm_num :
    (0:ℝ) ≤ 4)).trans (le_of_eq (by ring)))⟩

theorem contraction_ray (hβ : 0 < β) (hC : 0 ≤ C) (ha : 0 < a) (hu : ‖u‖ = 1)
    (hsmall : C / β / a ^ β ≤ 1/20) (hb : a ≤ b)
    (hs : ∀ t ∈ Icc a b, DifferentiableAt ℝ Y (t • u) ∧
      ‖fderiv ℝ Y (t • u)‖ ≤ C * ‖Y (t • u)‖ / (t * t ^ β)) :
    ‖Y (b • u) - Y (a • u)‖ ≤ ‖Y (a • u)‖ / 2 := by
  have hc : ContinuousOn (fun t : ℝ => ‖Y (t • u)‖) (Icc a b) := by
    intro t ht
    exact (((hs t ht).1.continuousAt.comp (f := fun r : ℝ => r • u)
      (continuousAt_id.smul continuousAt_const)).norm).continuousWithinAt
  obtain ⟨s, hs', hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hc
  have hm (t : ℝ) (ht : t ∈ Icc a b) : ‖Y (t • u)‖ ≤ ‖Y (s • u)‖ := hmax ht
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      ‖Y (t • u) - Y (a • u)‖ ≤ 1/20 * ‖Y (s • u)‖ := by
    have hr := radial (f := Y) (C := C * ‖Y (s • u)‖) hβ hu ha ht.1
      (fun v hv => by
        have hv' : v ∈ Icc a b := ⟨hv.1, hv.2.trans ht.2⟩
        have hp := ha.trans_le hv.1
        exact ⟨(hs v hv').1, (hs v hv').2.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hm v hv') hC) (by positivity))⟩)
    refine hr.trans ?_
    convert mul_le_mul_of_nonneg_right hsmall (norm_nonneg (Y (s • u))) using 1
    ring
  linarith [he b (right_mem_Icc.mpr hb), he s hs',
    norm_sub_norm_le (Y (s • u)) (Y (a • u)), norm_nonneg (Y (a • u))]

theorem contraction (hβ : 0 < β) (hC : 0 ≤ C)
    (hs : ∀ᶠ x in ADM.infinity,
      DifferentiableAt ℝ Y x ∧ ‖fderiv ℝ Y x‖ ≤ C * ‖Y x‖ / (‖x‖ * ‖x‖ ^ β)) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : E3, ‖u‖ = 1 → ∀ r ≥ a, ∀ t ≥ r,
      ‖Y (t • u) - Y (r • u)‖ ≤ ‖Y (r • u)‖ / 2 := by
  obtain ⟨a, ha, hsmall, hr⟩ := choose_radius hβ hs
  refine ⟨a, ha, fun u hu r h t ht => ?_⟩
  have hsmall' := (div_le_div_of_nonneg_left (by positivity : 0 ≤ C / β) (by positivity)
    (Real.rpow_le_rpow ha.le h hβ.le)).trans hsmall
  refine contraction_ray hβ hC (ha.trans_le h) hu hsmall' ht ?_
  intro s hs
  have he := radius_unit hu (ha.le.trans (h.trans hs.1))
  have h' := hr (s • u) (by rw [he]; exact h.trans hs.1)
  rwa [he] at h'

theorem value_limit [CompleteSpace E] (hβ : 0 < β) (hC : 0 ≤ C)
    (hs : ∀ᶠ x in ADM.infinity, System β C Y A x)
    (hl : Tendsto A ADM.infinity (𝓝 0)) :
    ∃ l : E, Tendsto Y ADM.infinity (𝓝 l) := by
  obtain ⟨K, hK, hk⟩ := first_small hβ hC hs hl
  obtain ⟨a, ha, he⟩ := contraction hβ hK hk
  obtain ⟨R, _, hr⟩ := ADM.eventually_iff.mp hk
  let r := max a (R+1)
  have hr₀ : a ≤ r := le_max_left _ _
  have hr₁ : R < r := lt_of_lt_of_le (by linarith : R < R+1) (le_max_right _ _)
  have hc : ContinuousOn Y (Metric.sphere 0 r) := by
    intro x hx
    exact (hr x (by simpa [show ‖x‖ = r from by simpa using hx] using hr₁)).1
      |>.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0:E3) r).exists_bound_of_continuousOn hc
  refine power_limit hβ (by positivity : 0 ≤ K * (2 * max B 0)) ?_
  filter_upwards [ADM.eventually_gt r, hk] with x hx h
  have hp := (ha.trans_le hr₀).trans hx
  obtain ⟨u, hu, hux⟩ := polar hp
  have hb := hB (r • u) (by simp [radius_unit hu (ha.le.trans hr₀)])
  have h' := he u hu r hr₀ ‖x‖ hx.le
  rw [hux] at h'
  refine ⟨h.1, h.2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ hK) (by positivity))⟩
  linarith [norm_sub_norm_le (Y x) (Y (r • u)), hb.trans (le_max_left B 0), le_max_right B 0]

theorem terminal_zero (hβ : 0 < β) (hC : 0 ≤ C)
    (hs : ∀ᶠ x in ADM.infinity, System β C Y A x)
    (hl : Tendsto A ADM.infinity (𝓝 0)) (hy : Tendsto Y ADM.infinity (𝓝 0)) :
    ∀ᶠ x in ADM.infinity, Y x = 0 ∧ A x = 0 := by
  obtain ⟨K, hK, hk⟩ := first_small hβ hC hs hl
  obtain ⟨a, ha, he⟩ := contraction hβ hK hk
  obtain ⟨R, _, hr⟩ := ADM.eventually_iff.mp hs
  filter_upwards [ADM.eventually_gt a, ADM.eventually_gt R,
    (tendsto_comap (f := fun y : E3 => ‖y‖)).eventually
    ((rate_tends hβ (C/β)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/20)))]
    with x hx hR hsmall
  have hp := ha.trans hx
  obtain ⟨u, hu, hux⟩ := polar hp
  have hv : ‖(0:E) - Y x‖ ≤ ‖Y x‖ / 2 := by
    refine le_of_tendsto (((hy.comp (ray_tends hu)).sub_const (Y x)).norm) ?_
    filter_upwards [eventually_ge_atTop ‖x‖] with t ht
    have h := he u hu ‖x‖ hx.le t ht
    rw [hux] at h
    exact h
  rw [zero_sub, norm_neg] at hv
  have hy₀ : Y x = 0 := norm_le_zero_iff.mp (by linarith)
  have hd := derivative_small hβ hC hp hu hsmall.le (fun t ht =>
    hr (t • u) (by rw [radius_unit hu (hp.trans_le ht).le]; exact hR.trans_le ht)) hl
  rw [hux, hy₀, norm_zero, mul_zero, zero_div] at hd
  exact ⟨hy₀, norm_le_zero_iff.mp hd⟩

end

end StationaryEnds.Killing
