module

public import StationaryEnds.RiemannianAppendix.AnnularMeasureLimit

/-!
# The asymptotic volume ratio of an end covered by Euclidean shells

Sandwich one physical dyadic annulus between images of Euclidean
annuli with a vanishing radial tolerance. Their volumes identify the
limit without any assumption on the measure of either physical sphere.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Blowdown

def belt (a b : ℝ) : Set E3 := closedBall 0 b \ ball 0 a

theorem mem_belt {a b : ℝ} {z : E3} : z ∈ belt a b ↔ a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by
  simp [belt,and_comm]

theorem compact_belt (a b : ℝ) : IsCompact (belt a b) :=
  (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl

theorem sub_belt {a b : ℝ} (ha : 1/8 ≤ a) (hb : b ≤ 16) :
    belt a b ⊆ standardAnnulus :=
  fun _ h => ⟨ha.trans (mem_belt.mp h).1,(mem_belt.mp h).2.trans hb⟩

theorem volume_belt {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    volume.real (belt a b) = π*4/3 * (b^3 - a^3) := by
  rw [belt,measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hb))
    measurableSet_ball (isCompact_closedBall _ _).measure_lt_top.ne]
  simp only [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,
    EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal (ha.trans hb),
    ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  ring

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3} {S : ℕ → ℝ} {e : ℕ → ShellChart} {v : ℝ}

omit [MeasurableSpace X] in
theorem SmoothAnnularLimit.belt_contains (h : SmoothAnnularLimit Φ o g S e)
    (hS : ∀ j, 0 < S j)
    (hb : ∀ᶠ j in atTop, ∀ x, 1 ≤ dist (Φ x) o / S j → dist (Φ x) o / S j ≤ 2 →
      x ∈ (e j).F '' standardAnnulus)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      (Φ ∘ (e j).F) '' belt (1+δ) (2-δ) ⊆ ball o (2*S j) \ ball o (S j) ∧
      ball o (2*S j) \ ball o (S j) ⊆ (Φ ∘ (e j).F) '' belt (1-δ) (2+δ) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.radius δ hδ,hb] with j hj hband
  simp only [Real.dist_eq] at hj
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    have hh := abs_lt.mp (hj z (sub_belt (by linarith) (by linarith) hz))
    have hz' := mem_belt.mp hz
    simp only [Function.comp_apply,Set.mem_sdiff,mem_ball,not_lt]
    constructor
    · exact (div_lt_iff₀ (hS j)).mp (by linarith)
    exact (one_le_div (hS j)).mp (by linarith)
  intro y hy
  obtain ⟨x,rfl⟩ := Φ.surjective y
  have hl := (one_le_div (hS j)).mpr (not_lt.mp (mt mem_ball.mpr hy.2))
  have hu := (div_lt_iff₀ (hS j)).mpr (mem_ball.mp hy.1)
  obtain ⟨z,hz,rfl⟩ := hband x hl hu.le
  have hh := abs_lt.mp (hj z hz)
  exact ⟨z,mem_belt.mpr ⟨by linarith,by linarith⟩,rfl⟩

variable [ProperSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ]

theorem physical_shell_limit (hS : ∀ j, 0 < S j) (hlim : Tendsto S atTop atTop)
    (hv : Tendsto (fun R : ℝ => μ.real (ball o R) / R^3) atTop (𝓝 v)) :
    Tendsto (fun j => μ.real (ball o (2*S j) \ ball o (S j)) / S j^3)
      atTop (𝓝 (7*v)) := by
  have ht := ((hv.comp (hlim.const_mul_atTop (by norm_num : (0:ℝ) < 2))).const_mul 8).sub
    (hv.comp hlim)
  rw [show (8:ℝ)*v-v=7*v by ring] at ht
  exact ht.congr' (Eventually.of_forall fun j => by
    simp only [Function.comp_apply]
    rw [measureReal_sdiff (ball_subset_ball (by linarith [hS j])) measurableSet_ball
      measure_ball_lt_top.ne]
    ring)

theorem SmoothAnnularLimit.ratio (h : SmoothAnnularLimit Φ o g S e)
    (hS : ∀ j, 0 < S j) (hlim : Tendsto S atTop atTop)
    (hb : ∀ᶠ j in atTop, ∀ x, 1 ≤ dist (Φ x) o / S j → dist (Φ x) o / S j ≤ 2 →
      x ∈ (e j).F '' standardAnnulus)
    (hg : Physical μ Φ g)
    (hv : Tendsto (fun R : ℝ => μ.real (ball o R) / R^3) atTop (𝓝 v)) :
    v = π*4/3 := by
  let V (δ : ℝ) := π*4/3 * ((2+δ)^3 - (1-δ)^3)
  have hv' := physical_shell_limit hS hlim hv
  have bounds : ∀ᶠ δ in 𝓝[>] (0:ℝ), V (-δ) ≤ 7*v ∧ 7*v ≤ V δ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with δ hδ hd
    change 0 < δ at hδ
    change δ < 1/4 at hd
    have hs := h.belt_contains hS hb hδ
    have hsub : belt (1-δ) (2+δ) ⊆ standardAnnulus := sub_belt (by linarith) (by linarith)
    have hl := h.volume hS hg (compact_belt (1+δ) (2-δ)) (sub_belt (by linarith) (by linarith))
    have hu := h.volume hS hg (compact_belt _ _) hsub
    rw [volume_belt (by linarith) (by linarith)] at hl hu
    constructor
    · unfold V
      rw [← sub_eq_add_neg,sub_neg_eq_add]
      refine le_of_tendsto_of_tendsto hl hv' ?_
      filter_upwards [hs] with j hj
      exact div_le_div_of_nonneg_right (measureReal_mono hj.1
        (measure_mono Set.sdiff_subset |>.trans_lt measure_ball_lt_top |>.ne))
        (pow_nonneg (hS j).le 3)
    refine le_of_tendsto_of_tendsto hv' hu ?_
    filter_upwards [hs] with j hj
    have hc := Φ.continuous.comp_continuousOn
      ((e j).F.continuousOn.mono (hsub.trans (h.smooth j).domain))
    have hm := (compact_belt _ _).image_of_continuousOn hc
    exact div_le_div_of_nonneg_right (measureReal_mono hj.2 hm.measure_lt_top.ne)
      (pow_nonneg (hS j).le 3)
  have h₁ : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (V 0)) :=
    (show Continuous V by unfold V; fun_prop).continuousWithinAt
  have h₂ : Tendsto (fun δ => V (-δ)) (𝓝[>] (0:ℝ)) (𝓝 (V 0)) := by
    have hh := (show Continuous (fun δ => V (-δ)) by unfold V; fun_prop).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0)
    change Tendsto (fun δ => V (-δ)) (𝓝[>] (0:ℝ)) (𝓝 (V (-0))) at hh
    rwa [neg_zero] at hh
  have hl := le_of_tendsto h₂ (bounds.mono fun _ b => b.1)
  have hu := ge_of_tendsto h₁ (bounds.mono fun _ b => b.2)
  unfold V at hl hu
  linarith

end Blowdown

end StationaryEnds.RiemannianAppendix
