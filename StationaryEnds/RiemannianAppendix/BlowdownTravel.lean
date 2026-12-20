module

public import StationaryEnds.RiemannianAppendix.BlowdownGerm

/-!
# Following minimizing rays in local blowdown coordinates

The radius changes by a fixed nearby factor. Coverage first keeps the
physical segment in the patch. The compactness argument then puts its
other endpoint in the prescribed box up to a quadratic enlargement of
width. This works starting at either endpoint.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : X}
  {U : ℕ → ℝ × Y → X} {S : ℕ → ℝ} {t s r₀ : ℝ} {y : Y}

lemma mesh_tube_subset (ht : 0 < t) {V : Set (ℝ × Y)} (h : V ∈ 𝓝 (t,y)) :
    ∀ᶠ p in mesh, tube t y p.1 ⊆ V :=
  eventually_curry_iff.mpr ((tube_subset ht h).mono fun _ hh => Eventually.of_forall fun _ => hh)

lemma tube_limit {F : ℕ → ℝ × Y → ℝ} {f : ℝ × Y → ℝ} {K : Set (ℝ × Y)}
    (ht : 0 < t) (hk : K ∈ 𝓝 (t,y))
    (hf : TendstoUniformlyOn F f atTop K) (hc : ContinuousAt f (t,y))
    {V : Set ℝ} (hV : V ∈ 𝓝 (f (t,y))) :
    ∀ᶠ p in mesh, ∀ z ∈ tube t y p.1, F p.2 z ∈ V := by
  obtain ⟨ε,hε,hv⟩ := Metric.mem_nhds_iff.mp hV
  have h₁ := mesh_tube_subset ht (inter_mem hk (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))))
  have h₂ := mesh_snd.eventually (Metric.tendstoUniformlyOn_iff.mp hf _ (half_pos hε))
  filter_upwards [h₁,h₂] with p hp hq
  intro z hz
  obtain ⟨hzk,hzb⟩ := hp hz
  apply hv
  rw [mem_ball]
  refine (dist_triangle _ (f z) _).trans_lt ?_
  rw [dist_comm _ (f z)]
  exact (add_lt_add (hq z hzk) (mem_ball.mp hzb)).trans_eq (add_halves _)

namespace Germ

variable {a : ℝ × Y} (G : Germ o S U a)

def Good (t : ℝ) (y : Y) :=
  (t,y) ∈ interior G.K ∧ G.D ((t,y),a) < G.ρ / 2 ∧ |t - a.1| < G.ρ / 4

lemma anchor : a ∈ G.K := interior_subset G.center

lemma distance_continuous : ContinuousOn (fun z => G.D (z,a)) G.K :=
  G.continuous_D.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hz => ⟨hz,G.anchor⟩)

lemma good_near (t : ℝ) (y : Y) (G : Germ o S U (t,y)) :
    ∀ᶠ s in 𝓝 t, G.Good s y := by
  have hp := G.pos
  have h₁ : Tendsto (fun s : ℝ => (s,y)) (𝓝 t) (𝓝 (t,y)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have h₂ := G.distance_continuous.continuousAt (mem_interior_iff_mem_nhds.mp G.center)
  have hd : G.D ((t,y),(t,y)) < G.ρ / 2 := by rw [G.diagonal _ G.anchor]; positivity
  filter_upwards [h₁.eventually (isOpen_interior.mem_nhds G.center),
    (h₂.tendsto.comp h₁).eventually (gt_mem_nhds hd),
    ball_mem_nhds t (show 0 < G.ρ / 4 by positivity)] with s hs hd' hdist
  exact ⟨hs,hd',by simpa only [mem_ball,Real.dist_eq] using hdist⟩

lemma good_self (t : ℝ) (y : Y) (G : Germ o S U (t,y)) : G.Good t y :=
  (G.good_near t y).self_of_nhds

lemma dist_near (ht : 0 < t) (hg : G.Good t y) :
    ∀ᶠ p in mesh, ∀ z ∈ tube t y p.1, dist (U p.2 z) (U p.2 a) / S p.2 < G.ρ / 2 := by
  have hk := mem_interior_iff_mem_nhds.mp hg.1
  have hf : TendstoUniformlyOn (fun n z => dist (U n z) (U n a) / S n)
      (fun z => G.D (z,a)) atTop G.K :=
    (G.metric.comp fun z => (z,a)).mono (fun _ h => ⟨h,G.anchor⟩)
  exact tube_limit ht hk hf (G.distance_continuous.continuousAt hk) (gt_mem_nhds hg.2.1)

lemma measured_boxes [MeasurableSpace X] [BorelSpace X]
    (ht : 0 < t) (hg : G.Good t y) : ∀ᶠ p in mesh, MeasurableSet (box U t y p) := by
  filter_upwards [mesh_tube_subset ht (mem_interior_iff_mem_nhds.mp hg.1),
    mesh_snd.eventually G.continuous] with p hp hc
  exact ((G.compact.of_isClosed_subset (closed_tube t y p.1) hp).image_of_continuousOn
    (hc.mono hp)).measurableSet

lemma in_window (hS : Tendsto S atTop atTop) (r₀ : ℝ)
    (ht : 0 < t) (hg : G.Good t y) {R : ℝ} (hR : t < R) :
    ∀ᶠ p in mesh, box U t y p ⊆ window o r₀ (R * S p.2) := by
  have h := tube_limit ht (mem_interior_iff_mem_nhds.mp hg.1)
    (G.heights hS r₀) continuous_fst.continuousAt (Ioo_mem_nhds ht hR)
  filter_upwards [h,(hS.comp mesh_snd).eventually (eventually_gt_atTop 0)] with p hp hs
  change 0 < S p.2 at hs
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨h₁,h₂⟩ := hp z hz
  unfold height at h₁ h₂
  exact ⟨mem_ball.mpr (by linarith [(div_lt_iff₀ hs).mp h₂]),
    fun hx => by linarith [mem_closedBall.mp hx,(lt_div_iff₀ hs).mp h₁]⟩

lemma stays_in_patch (hS : Tendsto S atTop atTop) (r₀ : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hg : G.Good t y) (hg' : G.Good s y) :
    ∀ᶠ p in mesh, ∀ z ∈ tube t y p.1, ∀ x, Match o r₀ t s (U p.2 z) x →
      x ∈ U p.2 '' G.K := by
  have hd : |s - t| < G.ρ / 2 := by
    have h₀ := abs_sub_le s a.1 t
    rw [abs_sub_comm a.1 t] at h₀
    linarith [hg.2.2,hg'.2.2]
  let f (u : ℝ) := |u / t * s - u|
  have he : f t < G.ρ / 2 := by simpa only [f,div_self ht.ne',one_mul] using hd
  have hf : Continuous f := by unfold f; fun_prop
  have h := tube_limit ht (mem_interior_iff_mem_nhds.mp hg.1)
    (G.heights hS r₀) continuous_fst.continuousAt
    (hf.continuousAt.preimage_mem_nhds (gt_mem_nhds he))
  filter_upwards [h,G.dist_near ht hg,mesh_snd.eventually G.covered,
    (hS.comp mesh_snd).eventually (eventually_gt_atTop 0)] with p hp hq hc hpos
  change 0 < S p.2 at hpos
  intro z hz x hx
  apply hc
  rw [mem_ball,← div_lt_iff₀ hpos]
  have he' : f (height o r₀ (S p.2) (U p.2 z)) < G.ρ / 2 := hp z hz
  refine (div_le_div_of_nonneg_right (dist_triangle _ (U p.2 z) _) hpos.le).trans_lt ?_
  rw [add_div,dist_comm x,hx.separation hpos hs]
  exact (add_lt_add he' (hq z hz)).trans_eq (add_halves _)

theorem capture (hS : Tendsto S atTop atTop) (r₀ : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hg : G.Good t y) (hg' : G.Good s y) :
    ∀ᶠ p in mesh, ∀ u ∈ box U t y p, ∀ x, Match o r₀ t s u x →
      x ∈ box U s y (wider p) := by
  have h₀ : ∀ᶠ p in mesh, ∀ z ∈ G.K, ∀ w ∈ G.K,
      Match o r₀ t s (U p.2 z) (U p.2 w) →
      |w.1 / s - z.1 / t| < p.1 ^ 2 ∧ dist z.2 w.2 < p.1 ^ 2 := by
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_mem_nhdsWithin] with d hd
    exact G.match_close hS r₀ t s (pow_pos (show 0 < d from hd) 2)
  filter_upwards [h₀,G.stays_in_patch hS r₀ ht hs hg hg',
    mesh_tube_subset ht (mem_interior_iff_mem_nhds.mp hg.1)] with p hp hq hk
  rintro _ ⟨z,hz,rfl⟩ x hx
  obtain ⟨w,hw,rfl⟩ := hq z hz x hx
  obtain ⟨h₁,h₂⟩ := hp z (hk hz) w hw hx
  refine ⟨w,?_,rfl⟩
  change |w.1 / s - 1| ≤ p.1 * (1 + p.1) ∧ dist w.2 y ≤ p.1 * (1 + p.1)
  constructor
  · linarith [abs_sub_le (w.1 / s) (z.1 / t) 1,hz.1]
  · rw [dist_comm] at h₂
    linarith [dist_triangle w.2 z.2 y,hz.2]

end Germ

end StationaryEnds.RiemannianAppendix.Blowdown
