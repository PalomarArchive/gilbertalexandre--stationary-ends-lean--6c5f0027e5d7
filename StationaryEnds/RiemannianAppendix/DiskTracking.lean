module

public import StationaryEnds.RiemannianAppendix.DiskCoordinates

/-!
# Lifting close points to converging coordinates

A sequence in the physical end tracks a limit point if its distance
from the marked approximation is sublinear in the scale. Every local
chart then lifts the sequence to the corresponding parameter.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

variable {α : Type*} {L : Filter α} {N : α → ℕ}

def PointedGH.Tracks (P : PointedGH Φ o S p) (L : Filter α) (N : α → ℕ)
    (Y : α → E3) (z : P.Z) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ t in L, dist (Φ (Y t)) (P.l (N t) z) / S (N t) < ε

namespace Disks

variable (D : Disks P g)

def precoord (n : ℕ) (i : Fin D.m) := Function.invFunOn (D.F n i) (closedBall 0 8)

theorem precoord_at (i : Fin D.m) :
    ∀ᶠ n in atTop, ∀ x ∈ closedBall 0 8, D.precoord n i (D.F n i x) = x := by
  filter_upwards [(D.chart i).inj] with n hn x hx
  rw [D.domain] at hn
  exact hn.leftInvOn_invFunOn hx

theorem precoord_smooth (hS : Tendsto S atTop atTop) (i : Fin D.m) :
    ∀ᶠ n in atTop, ∀ x ∈ ball 0 8, ContDiffAt ℝ ∞ (D.precoord n i) (D.F n i x) := by
  filter_upwards [D.precoord_at i,D.metric_chart hS i] with n hn ha x hx
  have hr := ha.regular (show x ∈ ball _ _ by norm_num at hx ⊢; exact hx)
  obtain ⟨L,hL⟩ := hr.isomorphism
  have he := (hr.1.hasStrictFDerivAt hL (by simp)).localInverse_unique
    (g := D.precoord n i) ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).mono
      fun y hy => hn y (ball_subset_closedBall hy))
  exact (hr.1.to_localInverse hL (by simp)).congr_of_eventuallyEq he

theorem tracks (hS : Tendsto S atTop atTop) (hN : Tendsto N L atTop) (i : Fin D.m)
    {u : α → E3} {x : E3} (hx : x ∈ ball 0 8) (hu : Tendsto u L (𝓝 x)) :
    P.Tracks L N (fun t => D.F (N t) i (u t)) (D.f i x) := by
  intro ε hε
  have hc := (D.continuous_at i hx).tendsto.comp hu
  filter_upwards [hu.eventually (isOpen_ball.eventually_mem hx),
    hc.eventually (ball_mem_nhds _ (by positivity : 0 < ε/3)),
    hN.eventually (D.close (ε/3) (by positivity)),
    hN.eventually (P.distortion (ε/3) (by positivity)),
    hN.eventually (hS.eventually (eventually_gt_atTop 0))] with t ht hd hl hm hs
  change dist (D.f i (u t)) (D.f i x) < ε/3 at hd
  have hb := div_le_div_of_nonneg_right
    (dist_triangle (Φ (D.F (N t) i (u t))) (P.l (N t) (D.f i (u t))) (P.l (N t) (D.f i x))) hs.le
  rw [add_div] at hb
  linarith [hl i _ (ball_subset_closedBall ht), (abs_lt.mp (hm (D.f i (u t)) (D.f i x))).2]

theorem precoord_lift (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (hN : Tendsto N L atTop) (i : Fin D.m)
    {Y : α → E3} {x : E3} (hx : x ∈ ball 0 8) (hy : P.Tracks L N Y (D.f i x))
    {U : Set E3} (hu : U ∈ 𝓝 x) :
    ∀ᶠ t in L, D.precoord (N t) i (Y t) ∈ U ∧
      D.F (N t) i (D.precoord (N t) i (Y t)) = Y t := by
  obtain ⟨δ,hδ,hc⟩ := D.physical_cover h hS i hx (inter_mem hu (isOpen_ball.mem_nhds hx))
  filter_upwards [hN.eventually hc,hy (δ/2) (by positivity),
    hN.eventually (D.close (δ/2) (by positivity)),hN.eventually (D.precoord_at i),
    hN.eventually (hS.eventually (eventually_gt_atTop 0))] with t ht hy' hl hp hs
  have hb := div_le_div_of_nonneg_right
    (dist_triangle_right (Φ (Y t)) (Φ (D.F (N t) i x)) (P.l (N t) (D.f i x))) hs.le
  rw [add_div] at hb
  obtain ⟨y,⟨hu',hy''⟩,he⟩ := ht (show Φ (Y t) ∈ ball _ _ from
    mem_ball.mpr ((div_lt_iff₀ hs).mp (by linarith [hl i x (ball_subset_closedBall hx)])))
  have he' : D.F (N t) i y = Y t := Φ.injective he
  rw [← he',hp y (ball_subset_closedBall hy'')]
  exact ⟨hu',rfl⟩

theorem precoord_tendsto (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (hN : Tendsto N L atTop) (i : Fin D.m)
    {Y : α → E3} {z : P.Z} (hz : z ∈ D.f i '' ball 0 8) (hy : P.Tracks L N Y z) :
    Tendsto (fun t => D.precoord (N t) i (Y t)) L (𝓝 (D.coord i z)) := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [D.coord_at i (ball_subset_closedBall hx)]
  intro U hu
  exact (D.precoord_lift h hS hN i hx hy hu).mono fun _ hp => hp.1

def overlap (i j : Fin D.m) : Set E3 := ball 0 8 ∩ (D.f j ⁻¹' (D.f i '' ball 0 8))

theorem overlap_open (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (i j : Fin D.m) :
    IsOpen (D.overlap i j) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact inter_mem (isOpen_ball.mem_nhds hx.1) ((D.continuous_at j hx.1).preimage_mem_nhds
    ((D.open_image h hS i isOpen_ball Subset.rfl).mem_nhds hx.2))

def switchMap (n : ℕ) (i j : Fin D.m) := D.precoord n i ∘ D.F n j

theorem switch_tendsto (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (i j : Fin D.m) {x : E3} (hx : x ∈ D.overlap i j) :
    Tendsto (fun r : ℕ × E3 => D.switchMap r.1 i j r.2) (around x)
      (𝓝 ((D.coord i ∘ D.f j) x)) :=
  D.precoord_tendsto h hS tendsto_fst i hx.2
    (D.tracks hS tendsto_fst j hx.1 tendsto_snd)

theorem switch_eventually (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop)
    (i j : Fin D.m) {x : E3} (hx : x ∈ D.overlap i j) :
    ∀ᶠ r in around x, D.switchMap r.1 i j r.2 ∈ ball 0 8 ∧
      D.F r.1 i (D.switchMap r.1 i j r.2) = D.F r.1 j r.2 ∧
      ContDiffAt ℝ ∞ (D.switchMap r.1 i j) r.2 := by
  have ht : P.Tracks (around x) Prod.fst (fun t => D.F t.1 j t.2)
      (D.f i (D.coord i (D.f j x))) := by
    rw [(D.coord_mem i hx.2).2]
    exact D.tracks hS tendsto_fst j hx.1 tendsto_snd
  have hm := (D.coord_mem i hx.2).1
  filter_upwards [D.precoord_lift h hS tendsto_fst i hm ht (isOpen_ball.mem_nhds hm),
    tendsto_fst.eventually (D.precoord_smooth hS i),
    tendsto_fst.eventually (D.metric_chart hS j),tendsto_snd.eventually (isOpen_ball.eventually_mem hx.1)]
    with r hr hs hj hy
  refine ⟨hr.1,hr.2,?_⟩
  have hsm := hs _ hr.1
  rw [hr.2] at hsm
  exact hsm.comp r.2 (hj.maps _ (by norm_num at hy ⊢; exact hy))

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
