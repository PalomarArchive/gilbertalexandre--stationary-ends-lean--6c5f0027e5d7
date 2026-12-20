module

public import StationaryEnds.RiemannianAppendix.BlowdownGluedGeometry

/-!
# Radial tests on the glued realization

A compact radial bump inside the open annulus can be extended by
zero on the physical end. Its pullback agrees locally with the same
smooth function in every converging patch.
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

namespace Glued

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} {D : Disks P g} (G : Glued D)

open MetricConnection

variable {x : E3} {r : ℝ} {B : ContDiffBump r}

lemma small_coords (D : Disks P g) {z : P.Z} (hz : P.s z ∈ glueBand) :
    ∃ i, ∃ x ∈ ball 0 4, D.f i x = z := by
  obtain ⟨i,x,hx,he⟩ := D.small_coords (show P.s z ∈ diskBand from
    ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  exact ⟨i,x,ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hx,he⟩

lemma transfer (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (i : Fin D.m)
    (hx : x ∈ ball 0 4) {Q : ℕ → P.Z → Prop}
    (h : ∀ᶠ q in around x, Q q.1 (D.f i q.2)) :
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 (D.f i x), Q q.1 q.2 := by
  have hx' : x ∈ ball 0 8 := ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hx
  have hz : D.f i x ∈ D.f i '' ball 0 8 := ⟨x,hx',rfl⟩
  have hc := (D.coord_continuous hg hS i hz).tendsto
  rw [D.coord_at i (ball_subset_closedBall hx')] at hc
  have ht := (show Tendsto (fun q : ℕ × P.Z => (q.1,D.coord i q.2))
      ((atTop : Filter ℕ) ×ˢ 𝓝 (D.f i x)) (around x) from
    tendsto_fst.prodMk (hc.comp tendsto_snd))
  filter_upwards [ht.eventually h,tendsto_snd.eventually
    ((D.open_image hg hS i isOpen_ball Subset.rfl).mem_nhds hz)] with q hq hm
  rwa [(D.coord_mem i hm).2] at hq

def zone (P : PointedGH Φ o S p) (B : ContDiffBump r) := P.s ⁻¹' closedBall r B.rOut

def test (B : ContDiffBump r) (n : ℕ) (x : E3) : ℝ := by
  classical
  letI : Nonempty P.Z := ⟨P.z₀⟩
  exact if x ∈ G.U n '' (P.s ⁻¹' glueBand) then
    B (P.s (Function.invFunOn (G.U n) (P.s ⁻¹' glueBand) x)) else 0

def supportPatch (B : ContDiffBump r) (n : ℕ) := G.U n '' zone P B

lemma test_nonneg (n : ℕ) : 0 ≤ G.test B n := by
  intro x
  unfold test
  split
  · exact B.nonneg
  exact le_rfl

lemma test_at (B : ContDiffBump r) {n : ℕ} (hi : InjOn (G.U n) (P.s ⁻¹' glueBand))
    {z : P.Z} (hz : P.s z ∈ glueBand) : G.test B n (G.U n z) = B (P.s z) := by
  let : Nonempty P.Z := ⟨P.z₀⟩
  have hz' : z ∈ P.s ⁻¹' glueBand := hz
  unfold test
  rw [ite_eq_left (mem_image_of_mem _ hz'),hi.leftInvOn_invFunOn hz']

lemma band_glue : band ⊆ glueBand := Ioo_subset_Icc_self

lemma zone_compact (P : PointedGH Φ o S p) (B : ContDiffBump r) : IsCompact (zone P B) :=
  (isClosed_closedBall.preimage P.continuous).isCompact

lemma through_chart (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (i : Fin D.m) (hx : x ∈ ball 0 4) {n : ℕ}
    (hc : ContinuousAt (G.patch i n) x) : ContinuousAt (G.U n) (D.f i x) := by
  have hx' : x ∈ ball 0 8 := ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hx
  have hz : D.f i x ∈ D.f i '' ball 0 8 := ⟨x,hx',rfl⟩
  have he := D.coord_continuous hg hS i hz
  have hh : ContinuousAt (G.patch i n) (D.coord i (D.f i x)) := by
    rwa [D.coord_at i (ball_subset_closedBall hx')]
  apply (hh.comp he).congr_of_eventuallyEq
  filter_upwards [(D.open_image hg hS i isOpen_ball Subset.rfl).mem_nhds hz] with z hu
  exact congrArg (G.U n) (D.coord_mem i hu).2.symm

lemma all_regular (hS : Tendsto S atTop atTop) :
    ∀ᶠ n in atTop, ∀ i, ∀ x ∈ ball 0 4, RegularAt (G.patch i n) x := by
  filter_upwards [eventually_all.mpr (G.metric_chart hS)] with n hn i x hx
  exact (hn i).regular (by convert hx using 2; norm_num)

lemma compact_patch (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (hB : closedBall r B.rOut ⊆ band) :
    ∀ᶠ n in atTop, IsCompact (G.supportPatch B n) := by
  filter_upwards [G.all_regular hS] with n hn
  apply (zone_compact P B).image_of_continuousOn
  intro z hz
  obtain ⟨i,x,hx,rfl⟩ := small_coords D (band_glue (hB hz))
  exact (G.through_chart hg hS i hx (hn i x hx).1.continuousAt).continuousWithinAt

lemma test_local (B : ContDiffBump r)
    {n : ℕ} (hi : InjOn (G.U n) (P.s ⁻¹' glueBand))
    (i : Fin D.m) (hx : x ∈ ball 0 4) (hz : D.radius i x ∈ band) :
    G.test B n ∘ G.patch i n =ᶠ[𝓝 x] B ∘ D.radius i := by
  have he : ContinuousAt (D.radius i) x := P.continuous.continuousAt.comp
    (D.continuous_at i (ball_subset_ball (by norm_num : (4:ℝ) ≤ 8) hx))
  filter_upwards [he.eventually (isOpen_Ioo.mem_nhds hz)] with y hy
  exact G.test_at B hi (band_glue hy)

lemma support_bound {n : ℕ} (hi : InjOn (G.U n) (P.s ⁻¹' glueBand))
    (hc : IsCompact (G.supportPatch B n)) :
    tsupport (G.test B n) ⊆ G.supportPatch B n := by
  apply closure_minimal _ hc.isClosed
  intro y hy
  by_cases h : y ∈ G.U n '' (P.s ⁻¹' glueBand)
  · obtain ⟨z,hz,rfl⟩ := h
    refine ⟨z,?_,rfl⟩
    by_contra hn
    exact hy ((G.test_at B hi hz).trans (B.zero_of_le_dist
      (le_of_not_ge (show ¬ dist (P.s z) r ≤ B.rOut from hn))))
  exact False.elim (hy (by unfold test; rw [ite_eq_right h]))

lemma test_smooth (hg : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    {C : MetricConnection g} (h : D.Rigid C) (hB : closedBall r B.rOut ⊆ band) :
    ∀ᶠ n in atTop, IsCompact (G.supportPatch B n) ∧ ContDiff ℝ ∞ (G.test B n) ∧
      0 ≤ G.test B n ∧ tsupport (G.test B n) ⊆ G.supportPatch B n := by
  filter_upwards [G.all_regular hS,G.inj,G.compact_patch hg hS hB] with n hn hi hc
  have hu := G.support_bound hi hc
  refine ⟨hc,contDiff_iff_contDiffAt.mpr ?_,G.test_nonneg n,hu⟩
  intro y
  by_cases hy : y ∈ G.supportPatch B n
  · obtain ⟨z,hz,rfl⟩ := hy
    obtain ⟨i,x,hx,rfl⟩ := small_coords D (band_glue (hB hz))
    apply smooth_from_comp (hn i x hx)
    have hs : ContDiff ℝ ∞ B := B.contDiff
    exact (hs.contDiffAt.comp x (h.smooth i x hx)).congr_of_eventuallyEq
      (G.test_local B hi i hx (hB hz))
  exact contDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@hu y) hy))

lemma patch_volume [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {r₀ : ℝ} (hal : AlignedNormals μ o r₀)
    (hS : Tendsto S atTop atTop) (hB : closedBall r B.rOut ⊆ band) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, μ.real (Φ '' G.supportPatch B n) / S n^3 ≤ c := by
  obtain ⟨v,hv,hlim,_⟩ := hal.endNormals.limit
  have hh : Tendsto (fun n => 21 * S n) atTop atTop := hS.const_mul_atTop (by norm_num)
  refine ⟨21^3 * (v+1),by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (G.radius_uniform hS) _ one_pos,
    hS.eventually (eventually_gt_atTop (0:ℝ)),
    (hlim.comp hh).eventually (gt_mem_nhds (show v < v + 1 by linarith))] with n hn hs hb
  have hu : Φ '' G.supportPatch B n ⊆ ball o (21*S n) := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hd := hn z (band_glue (hB hz))
    rw [Real.dist_eq,abs_lt] at hd
    rw [mem_ball,← div_lt_iff₀ hs]
    linarith [hd.1,(hB hz).2]
  apply (div_le_div_of_nonneg_right (measureReal_mono hu measure_ball_lt_top.ne)
    (pow_nonneg hs.le 3)).trans
  change μ.real (ball o (21*S n)) / (21 * S n)^3 < v+1 at hb
  rw [div_lt_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (by positivity)]
  linarith

end Glued

end StationaryEnds.RiemannianAppendix.Blowdown
