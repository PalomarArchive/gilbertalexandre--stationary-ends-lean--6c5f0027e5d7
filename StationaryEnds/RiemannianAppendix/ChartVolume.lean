module

public import StationaryEnds.RiemannianAppendix.AsymptoticDistortion

/-!
# Uniform volume distortion outside the chart core

The density of the physical volume in exterior coordinates is uniformly
close to one. The distortion bound applies to any compact set contained
in the common tail, with no dependence on its center.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Completion
open ADM (infinity)
open scoped ContDiff

namespace FlatExterior

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {o : X}
    (B : FlatExterior g Φ o)

theorem volume_tail (h : Physical μ Φ g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ (∀ u, T ≤ ‖u‖ → u ∈ B.e.target) ∧
    ∀ K : Set E3, IsCompact K → (∀ u ∈ K, T ≤ ‖u‖) →
      |μ.real ((Φ ∘ B.e.symm) '' K) - volume.real K| ≤ δ * volume.real K := by
  have hd := (density_continuous.continuousAt (x := flatMetric)).tendsto.comp B.metric
  rw [density_flat,← infinity_eq_cocompact] at hd
  have he := B.target_tail.and (hd.eventually (Metric.ball_mem_nhds _ hδ))
  rw [infinity,eventually_comap,eventually_atTop] at he
  obtain ⟨T,ht⟩ := he
  refine ⟨max T 1,by positivity,fun u hu => (ht _ ((le_max_left _ _).trans hu) u rfl).1,?_⟩
  intro K hk hK
  let f (u : E3) := density (scaledPullback g 1 B.e.symm u)
  have hh u hu := ht _ ((le_max_left _ _).trans (hK u hu)) u rfl
  have hs : K ⊆ B.e.target := fun u hu => (hh u hu).1
  have hfc : ContinuousOn f K := density_continuous.comp_continuousOn
    (fun u hu => (smooth_pullback h.smooth (B.inverse _ (hs hu))).continuousAt.continuousWithinAt)
  have hb := norm_setIntegral_le_of_norm_le_const
    (f := fun x => f x - 1) (μ := volume) (C := δ) hk.measure_lt_top
    (fun x hx => by rw [← dist_eq_norm]; exact (mem_ball.mp (hh _ hx).2).le)
  rw [integral_sub (hfc.integrableOn_compact hk) (continuousOn_const.integrableOn_compact hk),
    setIntegral_const,smul_eq_mul,mul_one,Real.norm_eq_abs] at hb
  rw [h.volume_pull one_pos B.e.symm B.inverse hs hk,integral_const_mul,one_pow,one_mul]
  exact hb

/-- Trim a fixed central ball from a translated ball. -/
def trimmed (u : E3) (R T : ℝ) : Set E3 := closedBall u R \ ball 0 T

theorem compact_trimmed (u : E3) (R T : ℝ) : IsCompact (trimmed u R T) :=
  (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl

theorem far_trimmed {u x : E3} {R T : ℝ} (hx : x ∈ trimmed u R T) : T ≤ ‖x‖ := by
  rw [← dist_zero_right]
  exact not_lt.mp (mt mem_ball.mpr hx.2)

theorem volume_trimmed (u : E3) {R T : ℝ} (hR : 0 ≤ R) :
    π*4/3 * R^3 - volume.real (ball (0:E3) T) ≤ volume.real (trimmed u R T) ∧
    volume.real (trimmed u R T) ≤ π*4/3 * R^3 := by
  have hv : volume.real (closedBall u R) = π*4/3 * R^3 := by
    rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal hR,ENNReal.toReal_ofReal (by positivity),mul_comm]
  rw [← hv]
  have hf := (isCompact_closedBall u R).measure_lt_top (μ := volume)
  refine ⟨sub_le_iff_le_add.mpr ?_, measureReal_mono Set.sdiff_subset hf.ne⟩
  refine (measureReal_mono (subset_sdiff_union _ _) ?_).trans (measureReal_union_le _ _)
  exact ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(measure_mono Set.sdiff_subset).trans_lt hf,measure_ball_lt_top⟩)).ne

variable [ProperSpace X]

omit [MeasurableSpace X] in
theorem model_core (T : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ dist (Φ x) o → x ∈ B.e.source ∧ T ≤ ‖B.toModel x‖ := by
  have he := B.source_tail.and (B.model_limit.eventually (ADM.eventually_gt T))
  obtain ⟨r,hr,hr₀⟩ := (((at_infinity_iff Φ o).mp he).and (eventually_gt_atTop 0)).exists
  exact ⟨r+1,by positivity,fun x hx => (hr x (by linarith)).imp_right le_of_lt⟩

variable (h : Physical μ Φ g) (ha : LengthApprox Φ g)

include h in
theorem small_ball_inclusion {δ T : ℝ} (hδ : 0 < δ)
    (ht : ∀ u, T ≤ ‖u‖ → u ∈ B.e.target) :
    ∀ᶠ R : ℝ in atTop, ∀ x : E3, (Φ ∘ B.e.symm) '' trimmed (B.toModel x) ((1-δ)*R) T ⊆
      ball (Φ x) R := by
  have hδ' := half_pos hδ
  obtain ⟨D,hD,hd⟩ := B.space_upper h (C:=1+δ/2) (by linarith)
  filter_upwards [eventually_gt_atTop ((D+3*B.R)/(δ/2)),eventually_gt_atTop 0] with R hR hR₀ x
  rintro _ ⟨u,hu,rfl⟩
  have hv := B.space_on (ht _ (far_trimmed hu))
  have hr := (div_lt_iff₀ hδ').mp hR
  have hh := mem_closedBall.mp hu.1
  rw [mem_ball,Function.comp_apply,← hv]
  refine (dist_triangle _ (Φ (B.toSpace (B.toModel x))) _).trans_lt ?_
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+δ/2 by linarith)
  linarith [B.space_model_error x,hd u (B.toModel x),mul_nonneg (sq_nonneg δ) hR₀.le]

include h ha in
theorem large_ball_inclusion {δ T Q : ℝ} (hδ : 0 < δ)
    (ht : ∀ x, Q ≤ dist (Φ x) o → x ∈ B.e.source ∧ T ≤ ‖B.toModel x‖) :
    ∀ᶠ R : ℝ in atTop, ∀ x : E3, ball (Φ x) R ⊆
      (Φ ∘ B.e.symm) '' trimmed (B.toModel x) ((1+δ)*R) T ∪ ball o Q := by
  have hδ' := half_pos hδ
  obtain ⟨D,hD,hd⟩ := B.model_upper h ha (C:=1+δ/2) (by linarith)
  filter_upwards [eventually_gt_atTop (D/(δ/2))] with R hR x y hy
  obtain ⟨z,rfl⟩ := Φ.surjective y
  by_cases hz : dist (Φ z) o < Q
  · exact Or.inr (mem_ball.mpr hz)
  obtain ⟨hs,hm⟩ := ht _ (not_lt.mp hz)
  left
  refine ⟨B.toModel z, ⟨mem_closedBall.mpr ?_,?_⟩,?_⟩
  · have hh := mul_le_mul_of_nonneg_left (mem_ball.mp hy).le (show 0 ≤ 1+δ/2 by linarith)
    linarith [hd z x,(div_lt_iff₀ hδ').mp hR]
  · rw [mem_ball,dist_zero_right]
    exact not_lt.mpr hm
  rw [Function.comp_apply,B.model_on hs,B.e.left_inv hs]

include B h ha in
theorem ball_bounds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ L : ℝ, ∀ᶠ R : ℝ in atTop, ∀ p : X,
      π*4/3 * (1-δ)^4 * R^3 - L ≤ μ.real (ball p R) ∧
      μ.real (ball p R) ≤ π*4/3 * (1+δ)^4 * R^3 + L := by
  let : IsFiniteMeasureOnCompacts μ := h.finite_compacts
  obtain ⟨T,hT,ht,hvol⟩ := B.volume_tail h hδ
  obtain ⟨Q,hQ,hq⟩ := B.model_core T
  refine ⟨max ((1-δ)*volume.real (ball (0:E3) T)) (μ.real (ball o Q)),?_⟩
  filter_upwards [B.small_ball_inclusion h hδ ht,B.large_ball_inclusion h ha hδ hq,
    eventually_gt_atTop 0] with R hl hu hR p
  obtain ⟨x,rfl⟩ := Φ.surjective p
  have v (a : ℝ) := abs_le.mp (hvol _ (compact_trimmed (B.toModel x) (a*R) T)
    (fun _ hz => far_trimmed hz))
  constructor
  · have hh := volume_trimmed (B.toModel x) (T:=T)
      (mul_nonneg (sub_nonneg.mpr hδ'.le) hR.le)
    have he := mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr hδ'.le)
    have hm := measureReal_mono (hl x) (μ:=μ) measure_ball_lt_top.ne
    have hk := le_max_left ((1-δ)*volume.real (ball (0:E3) T)) (μ.real (ball o Q))
    linarith only [he,hm,(v (1-δ)).1,hk]
  have hh := volume_trimmed (B.toModel x) (T:=T)
    (mul_nonneg (show 0 ≤ 1+δ by linarith) hR.le)
  have he := mul_le_mul_of_nonneg_left hh.2 (show 0 ≤ 1+δ by linarith)
  have hs : trimmed (B.toModel x) ((1+δ)*R) T ⊆ B.e.symm.source :=
    fun u hz => ht _ (far_trimmed hz)
  have hi := (compact_trimmed _ _ _).image_of_continuousOn
    (Φ.continuous.comp_continuousOn (B.e.symm.continuousOn.mono hs))
  have hm := (measureReal_mono (hu x) (μ:=μ) (by
    exact ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hi.measure_lt_top,measure_ball_lt_top⟩)).ne)).trans (measureReal_union_le _ _)
  have hk := le_max_right ((1-δ)*volume.real (ball (0:E3) T)) (μ.real (ball o Q))
  linarith only [he,hm,(v (1+δ)).2,hk]

include B h ha in
/-- The Euclidean volume asymptotic is uniform over every center of the complete space. -/
theorem uniform_ball_ratio :
    TendstoUniformly (fun R : ℝ => fun p : X => μ.real (ball p R) / R^3)
      (fun _ => π*4/3) atTop := by
  refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
  have he := half_pos hε
  have hp : Continuous (fun t : ℝ => π*4/3 * (1+t)^4) := by fun_prop
  have hm : Continuous (fun t : ℝ => π*4/3 * (1-t)^4) := by fun_prop
  have hu : Tendsto (fun t : ℝ => π*4/3 * (1+t)^4) (𝓝[>] 0) (𝓝 (π*4/3)) := by
    simpa only [add_zero,one_pow,mul_one] using
      (hp.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have hl : Tendsto (fun t : ℝ => π*4/3 * (1-t)^4) (𝓝[>] 0) (𝓝 (π*4/3)) := by
    simpa only [sub_zero,one_pow,mul_one] using
      (hm.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  obtain ⟨δ,hδ,hδ',h₁,h₂⟩ :=
    (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)).and
      ((hu.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).and
      (hl.eventually (lt_mem_nhds (sub_lt_self _ he)))))).exists
  obtain ⟨L,hL⟩ := B.ball_bounds h ha hδ hδ'
  have ht : Tendsto (fun R : ℝ => L/R^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  filter_upwards [hL,ht.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with R hr ht' hR p
  have hr' := pow_pos hR 3
  have hk := (div_lt_iff₀ hr').mp ht'
  rw [Real.dist_eq,abs_sub_lt_iff]
  constructor
  · rw [sub_lt_comm,lt_div_iff₀ hr']
    linarith only [hk,mul_lt_mul_of_pos_right h₂ hr',(hr p).1]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hr']
  linarith only [hk,mul_lt_mul_of_pos_right h₁ hr',(hr p).2]

end FlatExterior

end StationaryEnds.RiemannianAppendix
