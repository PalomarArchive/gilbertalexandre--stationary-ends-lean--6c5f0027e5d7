module

public import StationaryEnds.Completeness.AtlasConservation

/-!
# Bounded speed in the complete travel metric

The orbit speed squared is the momentum squared plus the product
of energy with the squared lapse. Dividing the orbit metric by one
plus the squared lapse thus gives a uniform speed bound from the two
first integrals alone. Properness traps any finite affine tail in a
compact set of spatial positions.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

variable {c : ℝ → ℝ × X} {r : ℝ → Event} {p : ℝ × ℝ}

def speedLimit (p : ℝ × ℝ) := Real.sqrt (p.2^2 + |p.1|)

def spaceCoord (A : Atlas I X) (i : I) (c : ℝ → ℝ × X) (t : ℝ) :=
  (patchCoord A i (c t)).2

def spaceVel (A : Atlas I X) (i : I) (c : ℝ → ℝ × X) (t : ℝ) :=
  (deriv (patchCoord A i ∘ c) t).2

lemma HasConstants.orbit (h : HasConstants S c t p) (hi : (c t).2 ∈ (A.patch i).target) :
    G.form i (spaceCoord A i c t) (spaceVel A i c t) (spaceVel A i c t) =
      p.2^2 + p.1 * S.lapse i (spaceCoord A i c t) := by
  let z := state (patchCoord A i ∘ c) t
  have hp : 0 < S.lapse i z.1.2 := (S.vacuum i _ ((A.patch i).map_target hi)).lapse
  change G.form i z.1.2 z.2.2 z.2.2 = p.2^2 + p.1 * S.lapse i z.1.2
  rw [← h i hi]
  change _ = momentum (S.spacetime i) z ^ 2 +
    Spacetime.energy (S.spacetime i) z * S.lapse i z.1.2
  rw [ProductMetric.spacetime,momentum,time_pair,Spacetime.energy,metric_apply]
  simp only [rest,smul_apply,smul_eq_mul]
  field_simp
  ring

lemma HasConstants.speed (h : HasConstants S c t p) (hi : (c t).2 ∈ (A.patch i).target) :
    Completeness.speed (S.travel.form i) (spaceCoord A i c) (spaceVel A i c) t ≤ speedLimit p := by
  have hv : spaceCoord A i c t ∈ (A.patch i).source := (A.patch i).map_target hi
  have hp : 0 < S.lapse i (spaceCoord A i c t) := (S.vacuum i _ hv).lapse
  apply Real.sqrt_le_sqrt
  rw [S.travel_eq i hv,smul_apply,smul_apply,smul_eq_mul,h.orbit hi]
  rw [inv_mul_le_iff₀ (add_pos one_pos hp)]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self p.1) hp.le,
    mul_nonneg hp.le (sq_nonneg p.2),abs_nonneg p.1]

lemma Geodesic.arc (h : Geodesic S c b) (hs : s ∈ Ioo (0:ℝ) b)
    (ht : t ∈ Ioo (0:ℝ) b) (hst : s ≤ t)
    (hi : ∀ r ∈ Icc s t, (c r).2 ∈ (A.patch i).target) :
    Arc A i s t (spaceCoord A i c) (spaceVel A i c) := by
  have hh (r : ℝ) (hr : r ∈ Icc s t) :=
    (h _ (segment_Ioo hs ht hr)).chart (hi _ hr)
  exact ⟨hst,⟨fun _ hr => (ContinuousLinearMap.snd ℝ ℝ E3).hasFDerivAt.comp_hasDerivAt _
    (hh _ hr).tangent,fun _ hr => (hh _ hr).velocity.continuousAt.snd.continuousWithinAt⟩,
    fun _ hr => (A.patch i).map_target (hi _ hr)⟩

lemma Geodesic.short_distance (h : Geodesic S c b) (hp : Conserved S c b p)
    (hs : s ∈ Ioo (0:ℝ) b) (ht : t ∈ Ioo (0:ℝ) b) (hst : s ≤ t)
    (hi : ∀ r ∈ Icc s t, (c r).2 ∈ (A.patch i).target) (D : Core A) :
    S.travel.distance D (c s).2 (c t).2 ≤ speedLimit p * (t-s) := by
  have ha := h.arc hs ht hst hi
  have hu := Riemannian.length_upper (G := S.travel) D ha
  have hm (r : ℝ) (hr : r ∈ Icc s t) : A.patch i (spaceCoord A i c r) = (c r).2 :=
    (A.patch i).right_inv (hi r hr)
  rw [hm _ (left_mem_Icc.mpr hst),hm _ (right_mem_Icc.mpr hst)] at hu
  refine hu.trans ?_
  have hh := intervalIntegral.integral_mono_on hst (ha.integrable S.travel)
    (intervalIntegrable_const (c := speedLimit p))
    (fun _ hr => (hp _ (segment_Ioo hs ht hr)).speed (hi _ hr))
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using! hh

lemma segment_bound {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → Y} {L : ℝ}
    (h : ∀ r ∈ Ioo (0:ℝ) b, ∃ U ∈ 𝓝 r, ∀ s t, s ∈ Ioo (0:ℝ) b → t ∈ Ioo (0:ℝ) b →
      s ≤ t → Icc s t ⊆ U → dist (f s) (f t) ≤ L * (t-s))
    (hs : s ∈ Ioo (0:ℝ) b) (ht : t ∈ Ioo (0:ℝ) b) (hst : s ≤ t) :
    dist (f s) (f t) ≤ L * (t-s) := by
  refine on_segment (P := fun u v => dist (f u) (f v) ≤ L * (v-u)) hst (by simp) ?_ ?_
  · intro u v _ _ _ hu hv
    linarith [dist_triangle (f s) (f u) (f v)]
  intro r hr
  obtain ⟨U,hU,h'⟩ := h _ (segment_Ioo hs ht hr)
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,fun u v hu huv hv =>
    h' u v (segment_Ioo hs ht ⟨hu,huv.trans hv⟩)
      (segment_Ioo hs ht ⟨hu.trans huv,hv⟩) huv⟩

variable [T2Space X] [PreconnectedSpace X]

lemma Geodesic.travel_distance (h : Geodesic S c b) (hp : Conserved S c b p)
    (hs : s ∈ Ioo (0:ℝ) b) (ht : t ∈ Ioo (0:ℝ) b) (hst : s ≤ t) (D : Core A) :
    dist (project S.travel D (c s).2) (project S.travel D (c t).2) ≤ speedLimit p * (t-s) := by
  refine segment_bound (f := fun r => project S.travel D (c r).2) ?_ hs ht hst
  intro r hr
  obtain ⟨i,hi⟩ := A.cover _ (h r hr).interior
  refine ⟨{u | (c u).2 ∈ (A.patch i).target},(h r hr).continuous.snd
    ((A.patch i).open_target.mem_nhds hi),?_⟩
  intro u v hu hv huv hm
  rw [dist_project]
  exact h.short_distance hp hu hv huv (i := i) (fun _ hw => hm hw) D

variable [LocallyCompactSpace X]

lemma Geodesic.spatial_cluster (h : Geodesic S c b) (D : Core A)
    (hc : Complete G) (hb : 0 < b) :
    ∃ x : X, MapClusterPt x (𝓝[>] (0:ℝ)) (fun r => (c r).2) := by
  have := proper_of_complete D (S.travel_complete D hc)
  obtain ⟨p,hp⟩ := h.conserved hb
  have ht : b/2 ∈ Ioo (0:ℝ) b := ⟨by linarith,by linarith⟩
  have hk := compact_preimage (isCompact_closedBall (project S.travel D (c (b/2)).2)
    (speedLimit p * (b/2)))
  have hu : ∀ᶠ r in 𝓝[>] (0:ℝ), project S.travel D (c r).2 ∈
      closedBall (project S.travel D (c (b/2)).2) (speedLimit p * (b/2)) := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
    exact mem_closedBall.mpr ((h.travel_distance hp ⟨hr.1,hr.2.trans ht.2⟩ ht hr.2.le D).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ hr.1.le) (Real.sqrt_nonneg _)))
  obtain ⟨x,_,hx⟩ := hk.exists_clusterPt (f := map (fun r => (c r).2) (𝓝[>] (0:ℝ)))
    (le_principal_iff.mpr hu)
  exact ⟨x,hx⟩

end StationaryEnds.Completeness.Full
