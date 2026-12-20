module

public import StationaryEnds.RiemannianAppendix.BlowdownNormalPairs
public import StationaryEnds.RiemannianAppendix.BlowdownNormalDistance

/-!
# Limits of matched physical points in a disk

In either direction of travel the radial ratio and distance identities
survive rescaling. A small prescribed change in height is therefore
realized by a nearby point in the same limiting chart.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

variable {r₀ t s : ℝ} {x y : E3} {u w : ℕ → X} {σ : ℕ → ℕ}

lemma perturb_distance {Y : Type*} [MetricSpace Y] {a b c : ℕ → Y}
    (hS : Tendsto S atTop atTop) (ha : Tendsto (fun n => dist (a n) (c n) / S n) atTop (𝓝 t))
    (hb : Tendsto (fun n => dist (a n) (b n) / S n) atTop (𝓝 0)) :
    Tendsto (fun n => dist (b n) (c n) / S n) atTop (𝓝 t) := by
  apply tendsto_of_tendsto_of_dist ha
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ hb
  filter_upwards [hS.eventually (eventually_gt_atTop 0)] with n hn
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hn.le

lemma matched_limits (hS : Tendsto S atTop atTop) (hσ : Tendsto σ atTop atTop)
    (hs : 0 < s) (hm : ∀ n, Match o r₀ t s (u n) (w n))
    (hu : Tendsto (fun n => dist (u n) o / S (σ n)) atTop (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun n => dist (w n) o / S (σ n)) atTop (𝓝 s) ∧
    Tendsto (fun n => dist (u n) (w n) / S (σ n)) atTop (𝓝 |s-t|) := by
  have he := (tendsto_const_nhds (x:=r₀)).div_atTop (hS.comp hσ)
  have h₁ : Tendsto (fun n => height o r₀ (S (σ n)) (u n)) atTop (𝓝 t) := by
    simpa only [height,Function.comp_def,sub_div,sub_zero] using hu.sub he
  have h₂ := (h₁.div_const t).mul_const s
  rw [div_self ht.ne',one_mul] at h₂
  constructor
  · have h := h₂.add he
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [] with n
    rw [← (hm n).ratio_scaled,div_mul_cancel₀ _ hs.ne',height,sub_div,Function.comp_apply,sub_add_cancel]
  apply (h₂.sub h₁).abs.congr'
  filter_upwards [(hS.comp hσ).eventually (eventually_gt_atTop 0)] with n hn
  exact ((hm n).separation hn hs).symm

lemma lifted_limit (hS : Tendsto S atTop atTop) (hσ : Tendsto σ atTop atTop)
    (i : Fin D.m) (hy : y ∈ closedBall 0 8)
    {K : Set E3} (hk : IsCompact K) (hk' : K ⊆ closedBall 0 8)
    (hw : ∀ᶠ n in atTop, w n ∈ (Φ ∘ D.F (σ n) i) '' K)
    (hr : Tendsto (fun n => dist (w n) o / S (σ n)) atTop (𝓝 s))
    (hd : Tendsto (fun n => dist (Φ (D.F (σ n) i y)) (w n) / S (σ n)) atTop (𝓝 t)) :
    ∃ z ∈ K, D.radius i z = s ∧ D.sep i y z = t := by
  let f := fun n => Φ ∘ D.F (σ n) i
  let b := fun n => Function.invFunOn (f n) K (w n)
  have he : ∀ᶠ n in atTop, b n ∈ K ∧ Φ (D.F (σ n) i (b n)) = w n := by
    filter_upwards [hw] with n hn
    exact ⟨Function.invFunOn_mem hn,Function.invFunOn_eq hn⟩
  obtain ⟨z,hz,τ,hτ,ht⟩ := hk.tendsto_subseq' (he.mono fun _ h => h.1).frequently
  have hh := hτ.tendsto_atTop
  have hq := hh.eventually he
  have hb : Tendsto (b ∘ τ) atTop (𝓝[closedBall 0 8] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hq.mono fun _ h => hk' h.1⟩
  have hy' : Tendsto (fun _ : ℕ => y) atTop (𝓝[closedBall 0 8] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => hy⟩
  refine ⟨z,hz,?_,?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq
      (D.radius_limit hS i (hσ.comp hh) (hk' hz) hb) (hr.comp hh) ?_
    filter_upwards [hq] with n hn
    simp only [Function.comp_apply,hn.2]
  · refine tendsto_nhds_unique_of_eventuallyEq
      (D.distance_limit hS i (hσ.comp hh) hy (hk' hz) hy' hb) (hd.comp hh) ?_
    filter_upwards [hq] with n hn
    simp only [Function.comp_apply,hn.2]

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {v : ℝ}

lemma radial_step (hS : Tendsto S atTop atTop) (hb : P.Thick μ)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hal : AlignedNormals μ o r₀) (i : Fin D.m)
    (hx : x ∈ closedBall 0 8) (hy : y ∈ closedBall 0 8)
    (hs : 0 < s) (hne : D.radius i y ≠ s)
    {K : Set E3} (hk : IsCompact K) (hk' : K ⊆ closedBall 0 8)
    {r : ℝ} (hc : ∀ᶠ n in atTop, ball (Φ (D.F n i x)) (r * S n) ⊆ (Φ ∘ D.F n i) '' K)
    (hr : D.sep i y x + |s - D.radius i y| < r) :
    ∃ z ∈ K, D.radius i z = s ∧ D.sep i y z = |s - D.radius i y| := by
  have ht : 0 < D.radius i y := lt_of_lt_of_le (by norm_num) (D.interior_band hS i hy).1
  obtain ⟨σ,u,w,hσ,hm,hd⟩ := D.matching_sequence hS hb hvol hal i hy ht hs hne
  have hs' := hS.comp hσ
  have hu := perturb_distance (a:=fun n => Φ (D.F (σ n) i y)) (b := u) (c := fun _ => o) hs'
    (((D.uniform_radius hS i).tendsto_at hy).comp hσ) (hd.congr (fun n => by rw [dist_comm]; rfl))
  obtain ⟨h₁,h₂⟩ := matched_limits hS hσ hs hm hu ht
  have h₃ := perturb_distance (a:=u) (b:=fun n => Φ (D.F (σ n) i y)) (c := w) hs' h₂ hd
  refine D.lifted_limit hS hσ i hy hk hk' ?_ h₁ h₃
  have hh := ((D.distance_tendsto hS i hy hx).comp hσ).add h₃
  filter_upwards [hσ.eventually hc,hh.eventually (gt_mem_nhds hr),
    hs'.eventually (eventually_gt_atTop 0)] with n hn hv hn'
  apply hn
  rw [Function.comp_apply] at hn'
  rw [mem_ball,← div_lt_iff₀ hn']
  simp only [Function.comp_apply] at hv
  rw [← add_div] at hv
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by
    rw [add_comm,dist_comm (Φ (D.F (σ n) i y)) (w n)]
    exact dist_triangle _ _ _) hn'.le) hv

theorem both_steps (hS : Tendsto S atTop atTop) (hb : P.Thick μ)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    (hal : AlignedNormals μ o r₀) (hg : UnitSegments Φ g)
    (i : Fin D.m) (hx : x ∈ ball 0 8) :
    ∀ U ∈ 𝓝 x, ∃ δ > (0:ℝ), ∀ᶠ y in 𝓝 x, ∃ p ∈ U, ∃ q ∈ U,
      D.radius i p = D.radius i y + δ ∧ D.radius i q = D.radius i y - δ ∧
        D.sep i y p = δ ∧ D.sep i y q = δ := by
  intro U hU
  obtain ⟨a,ha,hk⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (isOpen_ball.mem_nhds hx))
  let K := closedBall x (a/2)
  have ha' := half_pos ha
  have hK : K ⊆ U ∩ ball 0 8 := (closedBall_subset_ball (half_lt_self ha)).trans hk
  have hk' : K ⊆ closedBall 0 8 := fun _ hy => ball_subset_closedBall (hK hy).2
  obtain ⟨r,hr,hc⟩ := D.physical_cover hg hS i hx (closedBall_mem_nhds _ ha')
  let δ := min (r/2) (1/40)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ₁ : δ ≤ r/2 := min_le_left _ _
  have hδ₂ : δ ≤ 1/40 := min_le_right _ _
  refine ⟨δ,hδ,?_⟩
  filter_upwards [closedBall_mem_nhds x ha',
    (D.continuous_at i hx).eventually (ball_mem_nhds (D.f i x) (half_pos hr))]
    with y hy hd
  have hl : 1/20 ≤ D.radius i y := (D.interior_band hS i (hk' hy)).1
  have hb' (s : ℝ) (hs : |s - D.radius i y| = δ) :
      ∃ q ∈ U, D.radius i q = s ∧ D.sep i y q = δ := by
    have hs' := abs_le.mp hs.le
    have h₁ : 0 < s := by linarith [hs'.1]
    have h₂ : D.radius i y ≠ s := by rintro rfl; simp at hs; linarith
    have h₃ : D.sep i y x + |s - D.radius i y| < r := by
      have he : D.sep i y x < r/2 := hd
      linarith
    obtain ⟨q,hq,hu,hv⟩ := D.radial_step hS hb hvol hal i (ball_subset_closedBall hx)
      (hk' hy) h₁ h₂ (isCompact_closedBall _ _) hk' hc h₃
    exact ⟨q,(hK hq).1,hu,hv.trans hs⟩
  obtain ⟨p,hp,h₁,h₂⟩ := hb' (D.radius i y + δ) (by rw [add_sub_cancel_left,abs_of_pos hδ])
  obtain ⟨q,hq,h₃,h₄⟩ := hb' (D.radius i y - δ) (by rw [sub_right_comm,sub_self,zero_sub,
    abs_neg,abs_of_pos hδ])
  exact ⟨p,hp,q,hq,h₁,h₃,h₂,h₄⟩

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
