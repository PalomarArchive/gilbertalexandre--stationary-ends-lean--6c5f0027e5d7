module

public import StationaryEnds.RiemannianAppendix.InteriorStokes

/-!
# Normal cutoffs and concentration at a regular collar

A single nonincreasing smooth profile, constant to the left and
to the right of its transition zone, approximates the closed domain.
Its derivative has mass minus one and concentrates on the boundary.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Stokes.Region

variable {δ t : ℝ}

def profile (δ t : ℝ) := inc (t/δ)

theorem profile_smooth (δ : ℝ) : ContDiff ℝ 1 (profile δ) :=
  inc_smooth.comp (contDiff_id.div_const _)

theorem profile_unit (δ t : ℝ) : profile δ t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (smoothTransition.le_one _),sub_le_self _ (smoothTransition.nonneg _)⟩

theorem profile_left (hd : 0 < δ) (ht : t ≤ 0) : profile δ t = 1 :=
  inc_start (div_nonpos_of_nonpos_of_nonneg ht hd.le)

theorem profile_right (hd : 0 < δ) (ht : δ ≤ t) : profile δ t = 0 :=
  inc_end ((one_le_div hd).mpr ht)

theorem profile_slope (hd : 0 < δ) (t : ℝ) : deriv (profile δ) t ≤ 0 := by
  have hs : Antitone (profile δ) := fun _ _ h => sub_le_sub_left
    (smoothTransition.monotone (div_le_div_of_nonneg_right h hd.le)) _
  exact hs.deriv_nonpos

theorem profile_flat (hd : 0 < δ) (ht : δ < t) : deriv (profile δ) t = 0 := by
  have hh : profile δ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds ht] with y hy using profile_right hd (le_of_lt hy)
  rw [hh.deriv_eq,deriv_const]

theorem profile_mass (hd : 0 < δ) (hd' : δ ≤ 1) :
    (∫ t in Icc (0:ℝ) 1, deriv (profile δ) t) = -1 := by
  have h := profile_smooth δ
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ =>
      (h.differentiable one_ne_zero t).hasDerivAt)
      ((h.continuous_deriv le_rfl).intervalIntegrable _ _),
    profile_right hd hd',profile_left hd le_rfl,zero_sub]

theorem concentration {F : ℝ → ℝ} (hf : Continuous F) :
    Tendsto (fun δ => ∫ t in Icc (0:ℝ) 1, deriv (profile δ) t * F t)
      (𝓝[>] 0) (𝓝 (-F 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) _ (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with δ hd hδ hδ'
  have hm := profile_mass hd (le_of_lt hδ')
  have hc := (profile_smooth δ).continuous_deriv le_rfl
  have hj : IntegrableOn (fun t => deriv (profile δ) t * F t) (Icc 0 1) := (hc.mul hf).continuousOn.integrableOn_compact isCompact_Icc
    (μ := volume) (K := Icc (0:ℝ) 1)
  have hk := hc.continuousOn.integrableOn_compact isCompact_Icc (μ := volume) (K := Icc (0:ℝ) 1)
  have hg : (∫ t in Icc (0:ℝ) 1, deriv (profile δ) t * F 0) = -F 0 := by
    rw [integral_mul_const,hm,neg_one_mul]
  rw [Real.dist_eq,← hg,← integral_sub hj (hk.mul_const _)]
  refine lt_of_le_of_lt (abs_integral_le_integral_abs.trans
    (setIntegral_mono_on (hj.sub (hk.mul_const _)).abs (hk.neg.mul_const (ε/2))
      measurableSet_Icc ?_)) ?_
  · intro t ht
    change |deriv (profile δ) t * F t - deriv (profile δ) t * F 0| ≤
      -deriv (profile δ) t * (ε/2)
    by_cases ht' : δ < t
    · simp [profile_flat hd ht']
    have he := h (x := t) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
                              exact (le_of_not_gt ht').trans_lt hδ)
    rw [Real.dist_eq] at he
    rw [← mul_sub,abs_mul,abs_of_nonpos (profile_slope hd _)]
    exact mul_le_mul_of_nonneg_left he.le (neg_nonneg.mpr (profile_slope hd _))
  · simp only [Pi.neg_apply,integral_mul_const,integral_neg,hm,neg_neg,one_mul]
    exact half_lt_self hε


variable {n : ℕ} (R : Region n) {x : E3}

def thin (δ : ℝ) := profile δ ∘ R.depth

theorem thin_off (hd : 0 < δ) (hδ : δ ≤ 1) (hx : R.depth x ∉ Icc 0 1) :
    ∃ c : ℝ, R.thin δ =ᶠ[𝓝 x] fun _ => c := by
  rcases not_and_or.mp hx with h|h
  · refine ⟨1,?_⟩
    filter_upwards [R.depth_continuous.continuousAt (gt_mem_nhds (lt_of_not_ge h))] with y hy
    exact profile_left hd (le_of_lt hy)
  refine ⟨0,?_⟩
  filter_upwards [R.depth_continuous.continuousAt (lt_mem_nhds (lt_of_not_ge h))] with y hy
  exact profile_right hd (hδ.trans (le_of_lt hy))

theorem thin_smooth (hd : 0 < δ) (hδ : δ ≤ 1) : ContDiff ℝ 1 (R.thin δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : R.depth x ∈ Icc 0 1
  · have he := R.depth_smooth (show |R.depth x| < 3 by
      rw [abs_of_nonneg h.1]; linarith [h.2])
    exact (profile_smooth _).contDiffAt.comp x (he.of_le (by norm_num))
  obtain ⟨c,hc⟩ := R.thin_off hd hδ h
  exact contDiffAt_const.congr_of_eventuallyEq hc


theorem thin_compact (hd : 0 < δ) (hδ : δ ≤ 1) : HasCompactSupport (R.thin δ) := by
  refine (R.compact_depth (by norm_num : (1:ℝ) < 3)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal ?_ (isClosed_le R.depth_continuous continuous_const))
  intro x hx
  exact le_of_not_gt (fun h => (Function.mem_support.mp hx) (profile_right hd (hδ.trans h.le)))

theorem thin_profile (hd : 0 < δ) (hδ : δ ≤ 1) (i : Fin n) :
    (R.T i).Profile (R.thin δ) (profile δ) := by
  apply (R.T i).profile
  intro x hx
  rw [thin,Function.comp_apply,R.depth_zone hx]
  by_cases hh : |(R.T i).height x| ≤ 3
  · rw [clamp_eq hh]
  rcases le_total ((R.T i).height x) 0 with he|he
  · rw [profile_left hd (clamp_nonpos.mpr he),profile_left hd he]
  rw [abs_of_nonneg he] at hh
  rw [clamp,min_eq_left (le_of_not_ge hh),max_eq_right (by norm_num),
    profile_right hd (by linarith),profile_right hd (by linarith)]


theorem thin_integral {F : E3 → ℝ} (hf : Continuous F) :
    Tendsto (fun δ => ∫ x, R.thin δ x * F x) (𝓝[>] 0) (𝓝 (∫ x in R.K, F x)) := by
  classical
  let Z := {x | R.depth x ≤ 1}
  have hZ : IsCompact Z := R.compact_depth (by norm_num)
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc 0 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  rw [← integral_indicator R.compact.measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence (Z.indicator fun x => ‖F x‖)
  · filter_upwards [hδ] with δ hd
    exact ((R.thin_smooth hd.1 hd.2).continuous.mul hf).aestronglyMeasurable
  · filter_upwards [hδ] with δ hd
    filter_upwards with x
    rw [norm_mul]
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx,Real.norm_eq_abs,thin,Function.comp_apply,
        abs_of_nonneg (profile_unit _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (profile_unit _ _).2
    rw [indicator_of_notMem hx,thin,Function.comp_apply,profile_right hd.1
      (hd.2.trans (le_of_not_ge hx)),norm_zero,zero_mul]
  · exact (hf.norm.continuousOn.integrableOn_compact hZ).integrable_indicator hZ.measurableSet
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ R.K
  · filter_upwards [hδ] with δ hd
    rw [indicator_of_mem hx,thin,Function.comp_apply,profile_left hd.1 (R.depth_sign.mpr hx),one_mul]
  have hp := lt_of_not_ge (mt R.depth_sign.mp hx)
  filter_upwards [hδ,Ioc_mem_nhdsGT hp] with δ hd hd'
  rw [indicator_of_notMem hx,thin,Function.comp_apply,profile_right hd.1 hd'.2,zero_mul]

end Cut.Stokes.Region

end StationaryEnds.RiemannianAppendix
