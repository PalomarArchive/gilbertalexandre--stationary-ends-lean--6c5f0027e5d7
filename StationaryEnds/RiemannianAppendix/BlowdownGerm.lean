module

public import StationaryEnds.RiemannianAppendix.BlowdownMass

/-!
# Measured pointed limits of the radial metric

On a compact neighborhood the rescaled distances have a continuous
limit. The shortest paths in that limit between distinct radial levels
which realize the difference in radius lie on individual rays. This
local property is enough to control the feet of the actual minimizing
normal segments in both directions of travel.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : X}
  {U : ℕ → ℝ × Y → X} {S : ℕ → ℝ} {t s r₀ : ℝ} {y : Y}

/-- A closed box with fixed relative thickness in the radial direction. -/
def tube (t : ℝ) (y : Y) (d : ℝ) :=
  {z : ℝ × Y | |z.1 / t - 1| ≤ d ∧ dist z.2 y ≤ d}

def box (U : ℕ → ℝ × Y → X) (t : ℝ) (y : Y) (p : ℝ × ℕ) :=
  U p.2 '' tube t y p.1

lemma closed_tube (t : ℝ) (y : Y) (d : ℝ) : IsClosed (tube t y d) :=
  (isClosed_le (by fun_prop : Continuous (fun z : ℝ × Y => |z.1 / t - 1|))
    (continuous_const (y := d))).inter (isClosed_le
    (by fun_prop : Continuous (fun z : ℝ × Y => dist z.2 y)) (continuous_const (y := d)))

lemma tube_subset (ht : 0 < t) {V : Set (ℝ × Y)} (h : V ∈ 𝓝 (t,y)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), tube t y d ⊆ V := by
  let f (z : ℝ × Y) := (t * z.1,z.2)
  have h0 : f (1,y) = (t,y) := by simp [f]
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hf.tendsto (1,y)) (show V ∈ 𝓝 (f (1,y)) by rwa [h0]))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with d hd
  rintro ⟨u,z⟩ hz
  have hx : (u/t,z) ∈ closedBall ((1:ℝ),y) δ := by
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff]
    exact ⟨hz.1.trans hd.le,hz.2.trans hd.le⟩
  have he : f (u/t,z) = (u,z) := by simp [f,mul_div_cancel₀ _ ht.ne']
  exact he ▸ hs hx

/-- Two points at corresponding radii on a common minimizing ray.
The definition is symmetric to allow following a contraction backwards. -/
structure Match (o : X) (r₀ t s : ℝ) (x z : X) : Prop where
  ratio : (dist z o - r₀) / s = (dist x o - r₀) / t
  length : dist x z = |dist z o - dist x o|

def height (o : X) (r₀ R : ℝ) (x : X) := (dist x o - r₀) / R

namespace Match

variable {x z : X}

lemma symm (h : Match o r₀ t s x z) : Match o r₀ s t z x :=
  ⟨h.ratio.symm,by rw [dist_comm,h.length,abs_sub_comm]⟩

lemma ratio_scaled (h : Match o r₀ t s x z) (R : ℝ) :
    height o r₀ R z / s = height o r₀ R x / t := by
  rw [height,height,div_right_comm,h.ratio,div_right_comm]

lemma length_scaled (h : Match o r₀ t s x z) {R : ℝ} (hR : 0 < R) :
    dist x z / R = |height o r₀ R z - height o r₀ R x| := by
  rw [h.length,height,height,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hR]

lemma separation (h : Match o r₀ t s x z) {R : ℝ} (hR : 0 < R) (hs : 0 < s) :
    dist x z / R = |height o r₀ R x / t * s - height o r₀ R x| := by
  rw [h.length_scaled hR,← h.ratio_scaled R,div_mul_cancel₀ _ hs.ne']

lemma normal [MeasurableSpace X] {μ : Measure X} {l : ℝ}
    (C : NormalContraction μ (closedBall o r₀)ᶜ o l r₀)
    (hl : l = s/t) (hs : 0 < s) (ht : 0 < t)
    (hx : x ∈ (closedBall o r₀)ᶜ \ C.cut)
    (he : dist x (C.f x) = dist x o - dist (C.f x) o) :
    Match o r₀ t s x (C.f x) := by
  constructor
  · rw [C.radial x hx,hl]
    field_simp
    ring
  · rw [abs_sub_comm,← he,abs_of_nonneg dist_nonneg]

end Match

/-- Local pointed convergence on a compact neighborhood. The last
hypothesis is the radial equality case of the limiting metric's length
inequality. There is no convergence assumption on normal derivatives. -/
structure Germ (o : X) (S : ℕ → ℝ) (U : ℕ → ℝ × Y → X) (a : ℝ × Y) where
  K : Set (ℝ × Y)
  compact : IsCompact K
  center : a ∈ interior K
  ρ : ℝ
  pos : 0 < ρ
  covered : ∀ᶠ n in atTop, ball (U n a) (ρ * S n) ⊆ U n '' K
  continuous : ∀ᶠ n in atTop, ContinuousOn (U n) K
  D : (ℝ × Y) × (ℝ × Y) → ℝ
  radius : TendstoUniformlyOn (fun n z => dist (U n z) o / S n) Prod.fst atTop K
  metric : TendstoUniformlyOn (fun n p => dist (U n p.1) (U n p.2) / S n) D atTop (K ×ˢ K)
  radial : ∀ z ∈ K, ∀ w ∈ K, D (z,w) = |w.1 - z.1| → z.2 = w.2

namespace Germ

variable {a : ℝ × Y} (G : Germ o S U a)

lemma continuous_D : ContinuousOn G.D (G.K ×ˢ G.K) := by
  apply G.metric.continuousOn
  refine G.continuous.frequently.mono fun n hn => ?_
  have h₁ := hn.comp continuousOn_fst (s := G.K ×ˢ G.K) (fun _ h => h.1)
  have h₂ := hn.comp continuousOn_snd (s := G.K ×ˢ G.K) (fun _ h => h.2)
  intro p hp
  exact ((h₁ p hp).dist (h₂ p hp)).div_const _

lemma diagonal (z : ℝ × Y) (hz : z ∈ G.K) : G.D (z,z) = 0 := by
  have h := G.metric.tendsto_at (x := (z,z)) ⟨hz,hz⟩
  simp only [dist_self,zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

lemma heights (hS : Tendsto S atTop atTop) (r₀ : ℝ) :
    TendstoUniformlyOn (fun n z => height o r₀ (S n) (U n z)) Prod.fst atTop G.K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have h0 : Tendsto (fun n => r₀ / S n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hS
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp G.radius _ (half_pos he),
    h0.eventually (ball_mem_nhds _ (half_pos he))] with n hn hr
  intro z hz
  refine lt_of_le_of_lt (dist_triangle _ (dist (U n z) o / S n) _) ?_
  have hh := mem_ball.mp hr
  rw [Real.dist_eq,sub_zero] at hh
  rw [Real.dist_eq (dist (U n z) o / S n),height,sub_div,sub_sub_cancel]
  exact (add_lt_add (hn z hz) hh).trans_eq (add_halves _)

lemma match_limit (hS : Tendsto S atTop atTop)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {q : (ℝ × Y) × (ℝ × Y)} (hq : q ∈ G.K ×ˢ G.K)
    {w : ℕ → (ℝ × Y) × (ℝ × Y)} (hw : ∀ n, w n ∈ G.K ×ˢ G.K)
    (hc : Tendsto w atTop (𝓝 q))
    (hm : ∀ n, Match o r₀ t s (U (σ n) (w n).1) (U (σ n) (w n).2)) :
    q.2.1 / s = q.1.1 / t ∧ q.1.2 = q.2.2 := by
  have hh := (G.heights hS r₀).seq_tendstoUniformlyOn σ hσ
  have h₁ := hh.tendsto_comp (x := q.1) continuous_fst.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hc.fst_nhds,Eventually.of_forall fun n => (hw n).1⟩)
  have h₂ := hh.tendsto_comp (x := q.2) continuous_fst.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hc.snd_nhds,Eventually.of_forall fun n => (hw n).2⟩)
  have hD := (G.metric.seq_tendstoUniformlyOn σ hσ).tendsto_comp (G.continuous_D q hq)
    (tendsto_nhdsWithin_iff.mpr ⟨hc,Eventually.of_forall hw⟩)
  constructor
  · exact tendsto_nhds_unique_of_eventuallyEq (h₂.div_const s) (h₁.div_const t)
      (Eventually.of_forall fun n => (hm n).ratio_scaled _)
  · apply G.radial _ hq.1 _ hq.2
    exact tendsto_nhds_unique_of_eventuallyEq hD (h₂.sub h₁).abs
      (((hS.comp hσ).eventually (eventually_gt_atTop 0)).mono fun n hn =>
        (hm n).length_scaled hn)

/-- Uniformly on a compact patch, corresponding points on the physical
minimizing normals have the same limiting angular coordinate, and
the same relative radial displacement from corresponding centers. -/
theorem match_close (hS : Tendsto S atTop atTop) (r₀ t s : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ G.K, ∀ w ∈ G.K, Match o r₀ t s (U n z) (U n w) →
      |w.1 / s - z.1 / t| < ε ∧ dist z.2 w.2 < ε := by
  by_contra h
  obtain ⟨σ,hσ,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at hbad
  choose z hz w hw hm hb using hbad
  let f (n : ℕ) := (z n,w n)
  have hf : ∀ n, f n ∈ G.K ×ˢ G.K := fun n => ⟨hz n,hw n⟩
  obtain ⟨q,hq,τ,hτ,hc⟩ := (G.compact.prod G.compact).tendsto_subseq hf
  obtain ⟨hr,ha⟩ := G.match_limit hS (hσ.comp hτ.tendsto_atTop) hq
    (fun n => hf (τ n)) hc (fun n => hm (τ n))
  have hu := ((hc.snd_nhds.fst_nhds.div_const s).sub (hc.fst_nhds.fst_nhds.div_const t)).abs
  have hv := hc.fst_nhds.snd_nhds.dist hc.snd_nhds.snd_nhds
  rw [hr,sub_self,abs_zero] at hu
  rw [ha,dist_self] at hv
  obtain ⟨n,h₁,h₂⟩ := ((hu.eventually (gt_mem_nhds he)).and
    (hv.eventually (gt_mem_nhds he))).exists
  exact (hb (τ n) h₁).not_gt h₂

end Germ

end StationaryEnds.RiemannianAppendix.Blowdown
