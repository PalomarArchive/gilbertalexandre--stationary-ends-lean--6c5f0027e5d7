module

public import StationaryEnds.RiemannianAppendix.PrelimitDisks

/-!
# Approximate chart realizations into the metric limit

Pointwise choices of approximate inverse images introduce an error
tending uniformly to zero. A simultaneous compactness argument controls
the chosen images and the smooth pulled-back metrics.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Sampling

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

namespace PointedGH

theorem closest (P : PointedGH Φ o S p) {n : ℕ} (hn : 0 < S n) (x : X) :
    ∃ z, ∀ y, dist x (P.l n z) / S n < dist x (P.l n y) / S n + step n := by
  have : Nonempty P.Z := ⟨P.z₀⟩
  let f (y : P.Z) := dist x (P.l n y) / S n
  have hb : BddBelow (range f) := ⟨0,by rintro _ ⟨y,rfl⟩; exact div_nonneg dist_nonneg hn.le⟩
  obtain ⟨z,hz⟩ := exists_lt_of_ciInf_lt (f:=f)
    (show iInf f < iInf f + step n from lt_add_of_pos_right _ (step_pos n))
  exact ⟨z,fun y => hz.trans_le (add_le_add_left (ciInf_le hb y) _)⟩

def select (P : PointedGH Φ o S p) (n : ℕ) (x : X) : P.Z :=
  if h : 0 < S n then (P.closest h x).choose else P.z₀

theorem select_lt (P : PointedGH Φ o S p) {n : ℕ} (hn : 0 < S n)
    (x : X) (y : P.Z) :
    dist x (P.l n (P.select n x)) / S n < dist x (P.l n y) / S n + step n := by
  rw [select,dite_eq_left hn]
  exact (P.closest hn x).choose_spec y

end PointedGH

namespace Prelimit

variable (A : Prelimit P g)

def image (n : ℕ) (i : Fin A.m) (x : E3) := P.select n (Φ (A.F n i x))

theorem approximation (hS : Tendsto S atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ∀ x ∈ unitDisk,
      dist (Φ (A.F n i x)) (P.l n (A.image n i x)) / S n < ε := by
  have hp : 0 < ε/2 := by positivity
  filter_upwards [hS.eventually (eventually_gt_atTop 0),step_zero.eventually
    (gt_mem_nhds hp),A.buffer _ hp] with n hs hn hb i x hx
  obtain ⟨z,hz⟩ := hb i x hx
  exact (P.select_lt hs _ z).trans (by linarith)

end Prelimit

theorem paired_error {r ε : ℝ} (hr : 0 < r) {x y u v : X}
    (hx : dist x u / r < ε) (hy : dist y v / r < ε) :
    |dist x y / r - dist u v / r| < 2*ε := by
  have h₁ := (div_lt_iff₀ hr).mp hx
  have h₂ := (div_lt_iff₀ hr).mp hy
  rw [← sub_div, abs_div,abs_of_pos hr,div_lt_iff₀ hr,abs_lt]
  have h₃ := abs_le.mp (abs_dist_sub_le x u y)
  have h₄ := abs_le.mp (abs_dist_sub_le y v u)
  rw [dist_comm y u,dist_comm v u] at h₄
  constructor <;> linarith

namespace Prelimit

variable (A : Prelimit P g)

theorem uniform_image [MeasurableSpace X] {μ : Measure X}
    (h : Physical μ Φ g) (hS : Tendsto S atTop atTop) : RegularFamily unitDisk A.image := by
  apply RegularFamily.of_lip (B:=2*A.a) (by linarith [A.pos])
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  filter_upwards [A.controls,hS.eventually (eventually_gt_atTop 0),
    A.approximation hS hp,P.distortion _ hp] with n hn hs he hd i x hx y hy
  have hb := (hn i).local_upper hs A.pos h hx hy
  unfold distS at hb
  have h₁ := paired_error hs (he i x hx) (he i y hy)
  linarith [abs_lt.mp h₁,abs_lt.mp (hd (A.image n i x) (A.image n i y))]

structure Joint (σ : ℕ → ℕ) where
  f : Fin A.m → E3 → P.Z
  H : Fin A.m → E3 → Bil3
  image : ∀ i, TendstoUniformlyOn (fun n => A.image (σ n) i) (f i) atTop unitDisk
  metric : ∀ i, TendstoUniformlyOn (fun n => A.metric (σ n) i) (H i) atTop unitDisk

theorem extraction [MeasurableSpace X] {μ : Measure X}
    (h : Physical μ Φ g) (hS : Tendsto S atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (A.Joint σ) := by
  obtain ⟨M,hM⟩ := A.bounded_metric
  have hU : IsCompact ((univ : Set P.Z) ×ˢ closedBall (0:Bil3) M) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have he := (A.uniform_image h hS).prod (A.uniform_metric h.smooth)
  let u (n : ℕ) (i : Fin A.m) (x : E3) := (A.image n i x,A.metric n i x)
  have hb : ∀ᶠ n in atTop, ∀ i, MapsTo (u n i) unitDisk
      ((univ : Set P.Z) ×ˢ closedBall (0:Bil3) M) :=
    hM.mono fun n hn i x hx => ⟨mem_univ _,hn i hx⟩
  obtain ⟨σ,hσ,G,hg⟩ := Sampling.ascoli (f:=u) (K:=unitDisk)
    (isCompact_closedBall _ _) hU hb he
  refine ⟨σ,hσ,⟨⟨fun i x => (G i x).1,fun i x => (G i x).2,?_,?_⟩⟩⟩
  · intro i
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (Metric.tendstoUniformlyOn_iff.mp (hg i) ε hε).mono fun n hn x hx =>
        (max_lt_iff.mp (show max (dist (G i x).1 (A.image (σ n) i x))
          (dist (G i x).2 (A.metric (σ n) i x)) < ε from hn x hx)).1
  · intro i
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (Metric.tendstoUniformlyOn_iff.mp (hg i) ε hε).mono fun n hn x hx =>
        (max_lt_iff.mp (show max (dist (G i x).1 (A.image (σ n) i x))
          (dist (G i x).2 (A.metric (σ n) i x)) < ε from hn x hx)).2

end Prelimit

end StationaryEnds.RiemannianAppendix.Blowdown
