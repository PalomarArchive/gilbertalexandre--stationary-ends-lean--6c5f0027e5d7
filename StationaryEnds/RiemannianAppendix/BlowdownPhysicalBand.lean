module

public import StationaryEnds.RiemannianAppendix.BlowdownTestSupport

/-!
# Uniform control of the compact middle subband

The radial cutoff has compact support in the original half, remains
inside the physical vacuum region and meets each unit ray in an open
set of positive normalized measure.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Completion.Coupled.Ernst

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Φ : E3 ≃ₜ X} {o : X}
  {g : E3 → Bil3} {S : ℕ → ℝ} {U : ℕ → ℝ × Y → E3} {D : Y → RadialJacobi}

structure PhysicalBand (Φ : E3 ≃ₜ X) (o : X) (g : E3 → Bil3) (S : ℕ → ℝ)
    (U : ℕ → ℝ × Y → E3) (D : Y → RadialJacobi) where
  inj : ∀ᶠ n in atTop, InjOn (U n) (cylinder radii Y)
  rays : ∀ y, Rays Φ o g S U (D y) y

lemma middle_band : middle ⊆ band := middle_radii.trans radii_subset

lemma middle_compact [CompactSpace Y] : IsCompact (cylinder middle Y) :=
  isCompact_Icc.prod isCompact_univ

namespace PhysicalBand

variable [CompactSpace Y] (B : PhysicalBand Φ o g S U D)

include B in
theorem compact : ∀ᶠ n in atTop, IsCompact (U n '' cylinder middle Y) := by
  have hh := compact_uniform (K := cylinder middle Y) (P := fun n z => ContinuousAt (U n) z) middle_compact
    (fun z hz => ((B.rays z.2).patch z.1 (middle_band hz.1)).transfer_cont
      (band_pos (middle_band hz.1)))
  exact hh.mono fun _ h => middle_compact.image_of_continuousOn
    (fun z hz => (h z hz).continuousWithinAt)

include B in
theorem test [Nonempty Y] (hg : ContDiff ℝ ∞ g) (hS : Tendsto S atTop atTop) :
    ∀ᶠ n in atTop, IsCompact (U n '' cylinder middle Y) ∧ ContDiff ℝ ∞ (cut (U n)) ∧
      0 ≤ cut (U n) ∧ tsupport (cut (U n)) ⊆ U n '' cylinder middle Y := by
  have hh := compact_uniform (K := cylinder middle Y) (P := fun n z => ContDiffAt ℝ ∞ (cut (U n)) (U n z))
    middle_compact (fun z hz =>
      ((B.rays z.2).patch z.1 (middle_band hz.1)).cut_smooth hz.1 hg hS B.inj)
  filter_upwards [B.compact,B.inj,hh] with n hc hi hs
  have hu := cut_support hi hc
  refine ⟨hc,contDiff_iff_contDiffAt.mpr ?_,cut_nonneg _,hu⟩
  intro x
  by_cases hx : x ∈ U n '' cylinder middle Y
  · obtain ⟨z,hz,rfl⟩ := hx
    exact hs _ hz
  exact contDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@hu x) hx))

include B in
theorem distances (hS : Tendsto S atTop atTop) :
    ∀ᶠ n in atTop, ∀ x ∈ U n '' cylinder middle Y,
      S n / 4 < dist (Φ x) o ∧ dist (Φ x) o < 2 * S n := by
  have hh := compact_uniform (K := cylinder middle Y) (P := fun n z =>
    dist (Φ (U n z)) o / S n ∈ Ioo (1/4:ℝ) 2)
    middle_compact (fun z hz =>
      ((B.rays z.2).patch z.1 (middle_band hz.1)).radius_control hz.1)
  filter_upwards [hh,hS.eventually (eventually_gt_atTop (0:ℝ))] with n hn hs
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨by linarith [(lt_div_iff₀ hs).mp (hn z hz).1],
    (div_lt_iff₀ hs).mp (hn z hz).2⟩

omit [CompactSpace Y] in
theorem covers [Nonempty Y] (y : Y) :
    ∀ᶠ p in around 0,
      U p.1 (normalMap 1 (B.rays y).e p.2) ∈ U p.1 '' cylinder middle Y ∧
        cut (U p.1) (U p.1 (normalMap 1 (B.rays y).e p.2)) = 1 := by
  have h : Continuous (fun u => (normalMap 1 (B.rays y).e u).1) :=
    ((B.rays y).patch 1 band_one).map_cont.fst
  have h₀ : (normalMap 1 (B.rays y).e 0).1 = 1 := by simp [normalMap]
  have h₁ : Tendsto (fun p => (normalMap 1 (B.rays y).e p.2).1) (around 0) (𝓝 1) := by
    simpa only [h₀,Function.comp_def] using (h.tendsto 0).comp
      (show Tendsto Prod.snd (around 0) (𝓝 (0:E3)) from tendsto_snd)
  filter_upwards [tendsto_fst.eventually B.inj,
    h₁.eventually (show ∀ᶠ t in 𝓝 (1:ℝ), t ∈ middle from Icc_mem_nhds
      (by norm_num) (by norm_num)),
    h₁.eventually (show ∀ᶠ t in 𝓝 (1:ℝ), t ∈ closedBall 1 bump.rIn from
      closedBall_mem_nhds _ bump.rIn_pos)] with p hi hm hb
  exact ⟨mem_image_of_mem _ ⟨hm,mem_univ _⟩,
    (cut_eval hi (middle_radii hm)).trans (bump.one_of_mem_closedBall hb)⟩

include B in
theorem mass [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {r₀ : ℝ} (hal : AlignedNormals μ o r₀)
    (hS : Tendsto S atTop atTop) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, μ.real (Φ '' (U n '' cylinder middle Y)) / S n^3 ≤ B := by
  obtain ⟨v,hv,hlim,_⟩ := hal.endNormals.limit
  have hh : Tendsto (fun n => 2 * S n) atTop atTop :=
    hS.const_mul_atTop (by norm_num)
  refine ⟨8 * (v+1),by positivity,?_⟩
  filter_upwards [B.distances hS,hS.eventually (eventually_gt_atTop (0:ℝ)),
    (hlim.comp hh).eventually (gt_mem_nhds (show v < v + 1 by linarith))] with n hn hs hb
  have hu : Φ '' (U n '' cylinder middle Y) ⊆ ball o (2*S n) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hn x hx).2
  apply (div_le_div_of_nonneg_right (measureReal_mono hu measure_ball_lt_top.ne)
    (pow_nonneg hs.le 3)).trans
  change μ.real (ball o (2*S n)) / (2 * S n)^3 < v+1 at hb
  rw [div_lt_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma exterior {P : E3 → Prop} (h : ∀ᶠ x in ADM.infinity, P x) :
    ∃ R : ℝ, ∀ x, R < dist (Φ x) o → ∀ᶠ y in 𝓝 x, P y := by
  rw [ADM.infinity,eventually_comap] at h
  obtain ⟨r,hr⟩ := eventually_atTop.1 h
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall o).mp
    ((isCompact_closedBall (0:E3) r).image Φ.continuous).isBounded
  refine ⟨R,fun x hx => ?_⟩
  filter_upwards [((Φ.continuous.dist continuous_const).tendsto x).eventually (lt_mem_nhds hx)]
    with y hy
  have hy' : r ≤ ‖y‖ := by
    by_contra! hh
    have hz := hR (mem_image_of_mem Φ (show y ∈ closedBall (0:E3) r by
      rw [mem_closedBall,dist_zero_right]
      exact hh.le))
    exact hy.not_ge (mem_closedBall.mp hz)
  exact hr _ hy' _ rfl

include B in
theorem stationary {v w : E3 → ℝ} (hS : Tendsto S atTop atTop)
    (h : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    ∀ᶠ n in atTop, ∀ x ∈ U n '' cylinder middle Y,
      ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y := by
  obtain ⟨R,hR⟩ := exterior (Φ := Φ) (o := o) h
  filter_upwards [B.distances hS,hS.eventually (eventually_gt_atTop (4*R))] with n hn hs
  exact fun x hx => hR x (by linarith [(hn x hx).1])

end PhysicalBand

end StationaryEnds.RiemannianAppendix.Blowdown
