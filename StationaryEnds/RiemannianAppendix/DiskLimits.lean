module

public import StationaryEnds.RiemannianAppendix.ChartSampling

/-!
# Images and domains of limiting chart disks

Uniform convergence of the lifted coordinates and small distortion
identify both distance bounds and the center. Compactness of the closed
parameter disk gives coverage of an open ball in the limit.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Prelimit.Joint

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}
    {A : Prelimit P g} {σ : ℕ → ℕ} (D : A.Joint σ) (hσ : StrictMono σ)
    (hS : Tendsto S atTop atTop)

include hσ hS

theorem close (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ∀ x ∈ unitDisk,
      dist (Φ (A.F (σ n) i x)) (P.l (σ n) (D.f i x)) / S (σ n) < ε := by
  have h₀ : 0 < ε/4 := by positivity
  filter_upwards [hσ.tendsto_atTop.eventually (A.approximation hS h₀),
    hσ.tendsto_atTop.eventually (P.distortion _ h₀),
    hσ.tendsto_atTop.eventually (hS.eventually (eventually_gt_atTop 0)),
    eventually_all.mpr (fun i => Metric.tendstoUniformlyOn_iff.mp (D.image i) _ h₀)]
    with n ha hd hs hi i x hx
  have he := hi i x hx
  rw [dist_comm] at he
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (dist_triangle _
      (P.l (σ n) (A.image (σ n) i x)) _) hs.le) ?_
  rw [add_div]
  linarith [ha i x hx,abs_lt.mp (hd (A.image (σ n) i x) (D.f i x))]

theorem center (i : Fin A.m) : D.f i 0 = A.z i := by
  by_contra hn
  have hp := half_pos (dist_pos.mpr hn)
  obtain ⟨n,hd,hm,hc⟩ := ((hσ.tendsto_atTop.eventually (P.distortion _ hp)).and
    ((hσ.tendsto_atTop.eventually A.mark).and (D.close hσ hS _ hp))).exists
  have hh := hc i 0 zero_mem_disk
  rw [hm,dist_comm] at hh
  linarith [abs_lt.mp (hd (D.f i 0) (A.z i))]

theorem distances (i : Fin A.m) {x y : E3} (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) :
    Tendsto (fun n => distS Φ (S (σ n)) (A.F (σ n) i) x y) atTop
      (𝓝 (dist (D.f i x) (D.f i y))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ : 0 < ε/4 := by positivity
  filter_upwards [hσ.tendsto_atTop.eventually (P.distortion _ h₀),
    hσ.tendsto_atTop.eventually (hS.eventually (eventually_gt_atTop 0)), D.close hσ hS _ h₀]
    with n hd hs hc
  rw [Real.dist_eq,distS,abs_lt]
  have hh := abs_lt.mp (paired_error hs (hc i x hx) (hc i y hy))
  have ht := abs_lt.mp (hd (D.f i x) (D.f i y))
  constructor <;> linarith

theorem lower (hg : UnitSegments Φ g) (i : Fin A.m) {x y : E3}
    (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) :
    (A.a/2)*dist x y ≤ dist (D.f i x) (D.f i y) := by
  apply ge_of_tendsto (D.distances hσ hS i hx hy)
  filter_upwards [hσ.tendsto_atTop.eventually A.controls,
    hσ.tendsto_atTop.eventually (hS.eventually (eventually_gt_atTop 0))] with n hn hs
  exact (hn i).local_lower hs A.pos hg hx hy

theorem upper [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g) (i : Fin A.m)
    {x y : E3} (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) :
    dist (D.f i x) (D.f i y) ≤ (2*A.a)*dist x y := by
  apply le_of_tendsto (D.distances hσ hS i hx hy)
  filter_upwards [hσ.tendsto_atTop.eventually A.controls,
    hσ.tendsto_atTop.eventually (hS.eventually (eventually_gt_atTop 0))] with n hn hs
  exact (hn i).local_upper hs A.pos h hx hy

theorem onto [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
    (hg : UnitSegments Φ g) (i : Fin A.m) :
    ball (A.z i) (4*A.a) ⊆ D.f i '' unitDisk := by
  have he : ContinuousOn (D.f i) unitDisk := by
    apply LipschitzOnWith.continuousOn (K:=⟨2*A.a,by linarith [A.pos]⟩)
    exact LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => D.upper hσ hS h i hx hy
  have hc : IsClosed (D.f i '' unitDisk) :=
    ((isCompact_closedBall _ _).image_of_continuousOn he).isClosed
  intro z hz
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have h₀ := half_pos hε
  have ht := hσ.tendsto_atTop
  obtain ⟨n,hn,hs,hm,hd,hz',hp⟩ := ((ht.eventually A.controls).and
    ((ht.eventually (hS.eventually (eventually_gt_atTop 0))).and
    ((ht.eventually A.mark).and ((ht.eventually (P.distortion _ h₀)).and
    ((ht.eventually ((P.dist_tendsto z (A.z i)).eventually
      (gt_mem_nhds (mem_ball.mp hz)))).and (D.close hσ hS _ h₀)))))).exists
  have hb : P.l (σ n) z ∈ ball (Φ (A.F (σ n) i 0)) (4*A.a*S (σ n)) := by
    rw [hm,mem_ball]
    exact (div_lt_iff₀ hs).mp hz'
  obtain ⟨x,hx,hh⟩ := (hn i).covers hs A.pos hg hb
  have hq := hp i x hx
  change Φ (A.F (σ n) i x) = P.l (σ n) z at hh
  rw [hh] at hq
  exact ⟨D.f i x,mem_image_of_mem _ hx,by linarith [abs_lt.mp (hd z (D.f i x))]⟩

omit hS in
theorem elliptic (i : Fin A.m) {x : E3} (hx : x ∈ unitDisk) (v : E3) :
    (1/2)*A.a^2*‖v‖^2 ≤ D.H i x v v ∧ D.H i x v v ≤ 2*A.a^2*‖v‖^2 := by
  have hh := (D.metric i).tendsto_at hx
  have hc : Continuous (fun B : Bil3 => B v v) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have ht : Tendsto (fun n => A.metric (σ n) i x v v) atTop (𝓝 (D.H i x v v)) :=
    hc.continuousAt.tendsto.comp hh
  exact ⟨ge_of_tendsto ht ((hσ.tendsto_atTop.eventually A.controls).mono fun _ hn =>
    ((hn i).elliptic x (disk_subset hx) v).1),
    le_of_tendsto ht ((hσ.tendsto_atTop.eventually A.controls).mono fun _ hn =>
      ((hn i).elliptic x (disk_subset hx) v).2)⟩

def chart (D : A.Joint σ) (hσ : StrictMono σ) (i : Fin A.m) :
    Parametrization g (S ∘ σ) (fun n => A.F (σ n) i) (D.H i) where
  K := unitDisk
  center := closedBall_mem_nhds _ (by norm_num)
  inj := (hσ.tendsto_atTop.eventually A.controls).mono fun _ hn => (hn i).inj.mono disk_subset
  maps := (hσ.tendsto_atTop.eventually A.controls).mono fun _ hn _ hx =>
    (hn i).maps _ (disk_subset hx)
  metric := D.metric i

omit hS in
theorem bounded (i : Fin A.m) : (D.chart hσ i).bounded := by
  intro j
  obtain ⟨M,hM⟩ := A.jets j
  exact ⟨M,(hσ.tendsto_atTop.eventually hM).mono fun _ hn => hn i⟩

/-- Package all the disks on the same marked subsequence. -/
def disks [MeasurableSpace X] {μ : Measure X} (D : A.Joint σ)
    (hσ : StrictMono σ) (hS : Tendsto S atTop atTop)
    (h : Physical μ Φ g) (hg : UnitSegments Φ g) :
    Disks (P.subseq hσ) g where
  a := A.a
  pos := A.pos
  small := A.small
  m := A.m
  z := A.z
  adjacent := A.adjacent
  cover := A.cover
  f := D.f
  center := D.center hσ hS
  lower := fun i _ hx _ hy => D.lower hσ hS hg i hx hy
  upper := fun i _ hx _ hy => D.upper hσ hS h i hx hy
  onto := D.onto hσ hS h hg
  F := A.F ∘ σ
  mark := hσ.tendsto_atTop.eventually A.mark
  close := D.close hσ hS
  H := D.H
  chart := D.chart hσ
  domain := fun _ => rfl
  bounded := D.bounded hσ
  elliptic := fun i _ hx => D.elliptic hσ i hx

end Prelimit.Joint

end StationaryEnds.RiemannianAppendix.Blowdown
