module

public import StationaryEnds.RiemannianAppendix.BlowdownGradientDistance
public import StationaryEnds.RiemannianAppendix.DistanceVariation

/-!
# Normal distance in a limiting coordinate disk

A radial geodesic gives the upper bound on distance. The squared
normal distance has the eikonal derivative needed for the reverse
bound on the lifts of physical minimizing segments.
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

open MetricConnection

private lemma remove_loss {a b : ℝ} (h : ∀ ε > (0:ℝ), a ≤ (1+ε)*b) :
    a ≤ b := by
  have he : Tendsto (fun ε => (1+ε)*b) (𝓝[>] (0:ℝ)) (𝓝 b) :=
    by simpa using (show ContinuousWithinAt (fun ε => (1+ε)*b) (Ioi 0) 0 by fun_prop).tendsto
  exact ge_of_tendsto he (eventually_mem_nhdsWithin.mono fun _ hε => h _ hε)

variable {u w : E3}

private lemma big {x : E3} (hx : x ∈ closedBall 0 4) : x ∈ closedBall 0 8 :=
  closedBall_subset_closedBall (by norm_num : (4:ℝ) ≤ 8) hx

lemma sep_le_path [MeasurableSpace X] {μ : Measure X} (hp : Physical μ Φ g)
    (hS : Tendsto S atTop atTop) (i : Fin D.m)
    {η v : ℝ → E3} {B : ℝ} (hB : 0 ≤ B)
    (hm : MapsTo η (Icc 0 1) (closedBall 0 4))
    (hd : ∀ t ∈ Icc 0 1, HasDerivAt η (v t) t)
    (hb : ∀ t ∈ Icc 0 1, Extension.metric (D.H i) (η t) (v t) (v t) ≤ B^2) :
    D.sep i (η 0) (η 1) ≤ B := by
  refine remove_loss fun ε hε => ?_
  apply le_of_tendsto (D.distance_tendsto hS i (big (hm (left_mem_Icc.mpr zero_le_one)))
    (big (hm (right_mem_Icc.mpr zero_le_one))))
  filter_upwards [D.metric_chart hS i,D.metric_compare hS i hε] with n h hn
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 1) :=
    ((h.maps _ (h.collar (hm ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hd t ht)
  have hs := h.scale
  have he : dist (Φ ((D.F n i ∘ η) 1)) (Φ ((D.F n i ∘ η) 0)) ≤ S n * ((1+ε)*B)*1 := by
    refine hp.distance_of_speed (fun t ht => (h₁ t ht).continuousAt.continuousWithinAt)
      zero_lt_one (by positivity) ?_
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨_,h₁ t ht',h.chain_speed ?_⟩
    rw [mul_pow]
    exact (hn _ (hm ht') _).1.trans (mul_le_mul_of_nonneg_left (hb _ ht') (sq_nonneg _))
  rw [div_le_iff₀ hs,dist_comm,mul_comm _ (S n)]
  simpa only [Function.comp_apply,mul_one] using he

lemma gradient_le_sep (C : MetricConnection g) (hg : UnitSegments Φ g)
    (hS : Tendsto S atTop atTop) (i : Fin D.m)
    (hu : u ∈ ball 0 4) (hw : w ∈ ball 0 4) {δ : ℝ}
    (hr : δ ≤ 4 - ‖u‖) (ht : D.sep i u w < (D.a/2)*δ)
    {f : E3 → ℝ} (h₀ : f u = 0)
    (hf : ∀ x ∈ ball u δ, DifferentiableAt ℝ f x ∧
      (D.connection C i).gradientSq f x = 4 * f x) :
    √(f w) ≤ D.sep i u w := by
  by_cases hne : u = w
  · rw [← hne,h₀,Real.sqrt_zero]; exact dist_nonneg
  have hdist := D.distance_tendsto hS i (big (ball_subset_closedBall hu))
    (big (ball_subset_closedBall hw))
  refine remove_loss fun ε hε => ?_
  apply ge_of_tendsto (hdist.const_mul (1+ε))
  filter_upwards [D.metric_chart hS i,D.metric_compare hS i hε,
    hdist.eventually (gt_mem_nhds ht)] with n h hn ht'
  obtain ⟨η,hc,hk,hy,hz,hs⟩ := short_segment h hg hu hw hne hr ht'
  have he : ball u δ ⊆ closedBall (0:E3) 4 := by
    intro y hy'
    rw [mem_closedBall,dist_zero_right]
    have ha := norm_le_norm_sub_add y u
    rw [mem_ball,dist_eq_norm] at hy'
    linarith
  have hp := h.scale
  have hh := eikonal_estimate (D.connection C i) hc (h.positive (Φ := Φ) hu hw hne)
    (by positivity : 0 ≤ (1+ε) / S n) (by rw [hy]; exact h₀)
    (fun _ hq => hf _ (hk hq)) (fun t hq => by
      obtain ⟨v,hv,hg'⟩ := hs t hq
      refine ⟨v,hv,(hn _ (he (hk (Ioo_subset_Icc_self hq))) v).2.trans ?_⟩
      rw [hg',div_pow,div_eq_mul_inv])
  rw [hz] at hh
  exact hh.trans_eq (by ring)

private lemma paths_stay {H : E3 → Bil3} {C : MetricConnection H}
    (A : C.Endpoint) {x : E3} (hx : x ∈ ball 0 4)
    {L : E3 × E3 → E3} (hl : ContinuousAt L (x,x)) (hz : L (x,x) = 0) :
    ∀ᶠ p in 𝓝 (x,x), MapsTo (A.path (p.1,L p)) (Icc 0 1) (closedBall 0 4) := by
  have hd : A.point (x,0) ∈ ball 0 4 := by rwa [A.point_zero]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (A.smooth.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hd))
  have ht : Tendsto (fun p : E3 × E3 => (p.1,L p)) (𝓝 (x,x)) (𝓝 (x,0)) := by
    simpa only [hz] using continuousAt_fst.tendsto.prodMk_nhds hl.tendsto
  filter_upwards [ht.eventually (ball_mem_nhds _ hr)] with p hp t ht'
  rw [Prod.dist_eq,dist_zero_right,max_lt_iff] at hp
  change A.point (p.1,t • L p) ∈ closedBall 0 4
  apply ball_subset_closedBall
  apply hb
  rw [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht'.1]
  exact ⟨hp.1,(mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt hp.2⟩

private lemma path_speed {H : E3 → Bil3} {C : MetricConnection H}
    (A : C.Endpoint) (p : E3 × E3) (t : ℝ) :
    H (A.path p t) (A.speed p t) (A.speed p t) ≤ (√(H p.1 p.2 p.2))^2 := by
  have hd (s) := C.geodesic_speed (A.path_deriv p s) (A.speed_deriv p s)
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [A.path_zero,A.speed_zero] at he
  apply he.trans_le
  have hn : 0 ≤ H p.1 p.2 p.2 := by
    by_cases h : p.2 = 0
    · simp [h]
    exact (C.pos _ _ h).le
  exact (Real.sq_sqrt hn).symm.le

variable [MeasurableSpace X] {μ : Measure X} {x : E3} {L : E3 × E3 → E3}

lemma distance_upper (C : MetricConnection g) (hp : Physical μ Φ g)
    (hS : Tendsto S atTop atTop) (i : Fin D.m) (hx : x ∈ ball 0 4)
    (hl : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p ∧ (D.endpoint C i).point (p.1,L p) = p.2)
    (hz : L (x,x) = 0) :
    ∀ᶠ p in 𝓝 (x,x), D.sep i p.1 p.2 ≤ √(Extension.metric (D.H i) p.1 (L p) (L p)) := by
  filter_upwards [hl,paths_stay (D.endpoint C i) hx hl.self_of_nhds.1.continuousAt hz]
    with q hq hm
  have h := D.sep_le_path hp hS i (Real.sqrt_nonneg _) hm
    (fun t _ => (D.endpoint C i).path_deriv _ t)
    (fun t _ => path_speed (D.endpoint C i) (q.1,L q) t)
  rwa [Endpoint.path_zero,Endpoint.path_one,hq.2] at h

omit [MeasurableSpace X] in
lemma distance_lower (C : MetricConnection g) (hg : UnitSegments Φ g)
    (hS : Tendsto S atTop atTop) (i : Fin D.m) (hx : x ∈ ball 0 4)
    (hl : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p ∧ (D.endpoint C i).point (p.1,L p) = p.2)
    (hL : ∀ᶠ p in 𝓝 (x,(0:E3)), L (p.1,(D.endpoint C i).point p) = p.2) :
    ∀ᶠ p in 𝓝 (x,x), √(Extension.metric (D.H i) p.1 (L p) (L p)) ≤ D.sep i p.1 p.2 := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hl.and ((D.endpoint C i).log_second hl))
  have he : 0 < 4 - ‖x‖ := by simpa [sub_pos] using hx
  let δ := min (r/2) ((4-‖x‖)/2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos he)
  have hδ₁ : δ ≤ r/2 := min_le_left _ _
  have hδ₂ : δ ≤ (4-‖x‖)/2 := min_le_right _ _
  have ha := D.continuous_at i (ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hx)
  have hs : ContinuousAt (fun p : E3 × E3 => D.sep i p.1 p.2) (x,x) :=
    (ha.tendsto.comp continuousAt_fst.tendsto).dist (ha.tendsto.comp continuousAt_snd.tendsto)
  have hs₀ : D.sep i x x < (D.a/2)*δ := by
    rw [sep,dist_self]
    exact mul_pos (half_pos D.pos) hδ
  have hv := (continuousAt_fst.prodMk continuousAt_const :
    ContinuousAt (fun p : E3 × E3 => (p.1,(0:E3))) (x,x)).eventually hL
  filter_upwards [ball_mem_nhds (x,x) hδ,hv,hs.eventually (gt_mem_nhds hs₀)] with p hp hl' ht
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp
  have h₁ := norm_le_norm_sub_add p.1 x
  have h₂ := norm_le_norm_sub_add p.2 x
  rw [← dist_eq_norm] at h₁ h₂
  apply D.gradient_le_sep C hg hS i (by rw [mem_ball,dist_zero_right]; linarith [hp.1])
    (by rw [mem_ball,dist_zero_right]; linarith [hp.2]) (by linarith [hp.1]) ht
    (f := fun y => Extension.metric (D.H i) p.1 (L (p.1,y)) (L (p.1,y)))
  · have h0 : L (p.1,p.1) = 0 := by simpa only [Endpoint.point_zero] using hl'
    simp [h0]
  intro y hy
  have hm := hb (show (p.1,y) ∈ ball (x,x) r by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    rw [mem_ball] at hy
    exact ⟨by linarith [hp.1],by linarith [dist_triangle y p.1 x,hp.1]⟩)
  refine ⟨?_,hm.2.2⟩
  have hd := Endpoint.logSquare_smooth (D.connection C i) hm.1.1
  exact (hd.differentiableAt (by simp)).comp y ((differentiableAt_const p.1).prodMk differentiableAt_id)

theorem normal_distance (C : MetricConnection g) (hp : Physical μ Φ g)
    (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (i : Fin D.m)
    (hx : x ∈ ball 0 4)
    (hl : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ L p ∧ (D.endpoint C i).point (p.1,L p) = p.2)
    (hL : ∀ᶠ p in 𝓝 (x,(0:E3)), L (p.1,(D.endpoint C i).point p) = p.2) :
    ∀ᶠ p in 𝓝 (x,x), 0 ≤ D.sep i p.1 p.2 ∧
      (D.sep i p.1 p.2)^2 = Extension.metric (D.H i) p.1 (L p) (L p) ∧
      |D.radius i p.1 - D.radius i p.2| ≤ D.sep i p.1 p.2 ∧
      D.sep i p.1 p.2 = D.sep i p.2 p.1 := by
  have h₀ : L (x,x) = 0 := by simpa only [Endpoint.point_zero] using hL.self_of_nhds
  filter_upwards [D.distance_upper C hp hS i hx hl h₀,
    D.distance_lower C hg hS i hx hl hL] with p ha hb
  refine ⟨dist_nonneg,?_,D.radius_le_sep hS i _ _,dist_comm _ _⟩
  rw [le_antisymm ha hb]
  apply Real.sq_sqrt
  by_cases h : L p = 0
  · simp [h]
  exact ((D.connection C i).pos _ _ h).le

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
