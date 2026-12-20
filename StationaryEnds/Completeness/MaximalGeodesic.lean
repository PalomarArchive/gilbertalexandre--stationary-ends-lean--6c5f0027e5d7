module

public import StationaryEnds.Completeness.LocalGeodesics

/-!
# The maximal affine interval

Take the union of all open intervals carrying the given affine germ.
Uniqueness identifies the local trajectories on overlaps, so the union
itself carries a solution and no choice of continuing chart remains.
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

variable {d e : ℝ → ℝ × X} {J K : Set ℝ}

structure Continuation (S : ProductMetric G) (c d : ℝ → ℝ × X) (J : Set ℝ) : Prop where
  start : 0 ∈ J
  domain : IsOpen J
  interval : OrdConnected J
  agrees : c =ᶠ[𝓝 (0:ℝ)] d
  affine : ∀ t ∈ J, GeoAt S d t

def lifetime (S : ProductMetric G) (c : ℝ → ℝ × X) :=
  {t : ℝ | ∃ J d, t ∈ J ∧ Continuation S c d J}

lemma Continuation.subset (h : Continuation S c d J) : J ⊆ lifetime S c :=
  fun _ ht => ⟨J,d,ht,h⟩

lemma lifetime_open (S : ProductMetric G) (c : ℝ → ℝ × X) : IsOpen (lifetime S c) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro t ⟨J,d,ht,h⟩
  exact mem_of_superset (h.domain.mem_nhds ht) h.subset

lemma lifetime_connected (S : ProductMetric G) (c : ℝ → ℝ × X) : OrdConnected (lifetime S c) := by
  constructor
  rintro s ⟨J,d,hs,h⟩ t ⟨K,e,ht,k⟩
  have hu := IsPreconnected.union 0 h.start k.start h.interval.isPreconnected
    k.interval.isPreconnected
  exact (hu.ordConnected.out (Or.inl hs) (Or.inr ht)).trans (union_subset h.subset k.subset)

lemma GeoAt.local_continuation (h : GeoAt S c 0) : ∃ J, Continuation S c c J := by
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp h.eventually
  exact ⟨ball 0 ε,mem_ball_self hε,isOpen_ball,isPreconnected_ball.ordConnected,
    EventuallyEq.rfl,fun _ ht => hε' ht⟩

lemma GeoAt.start_mem (h : GeoAt S c 0) : 0 ∈ lifetime S c := by
  obtain ⟨J,hJ⟩ := h.local_continuation
  exact hJ.subset hJ.start

def backward (c : ℝ → ℝ × X) (t : ℝ) := c (-t)

omit [TopologicalSpace X] in
lemma backward_backward (c : ℝ → ℝ × X) : backward (backward c) = c := by
  funext t
  rw [backward,backward,neg_neg]

lemma GeoAt.backward (h : GeoAt S c (-t)) : GeoAt S (Full.backward c) t :=
  h.change_time (f := fun r => -r) (fun r => (hasDerivAt_id' r).neg)

lemma Continuation.backward (h : Continuation S c d J) :
    Continuation S (Full.backward c) (Full.backward d) ((fun r => -r) ⁻¹' J) := by
  have he : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  refine ⟨by simpa using h.start,h.domain.preimage continuous_neg,?_,
    h.agrees.comp_tendsto he,fun _ ht => (h.affine _ ht).backward⟩
  constructor
  intro s hs t ht r hr
  exact h.interval.out ht hs ⟨neg_le_neg hr.2,neg_le_neg hr.1⟩

lemma backward_lifetime : t ∈ lifetime S (backward c) ↔ -t ∈ lifetime S c := by
  constructor
  · rintro ⟨J,d,ht,h⟩
    have h' := h.backward
    rw [backward_backward] at h'
    exact h'.subset (by simpa using ht)
  rintro ⟨J,d,ht,h⟩
  exact h.backward.subset ht

variable [T2Space X]

lemma Continuation.overlap (h : Continuation S c d J) (k : Continuation S c e K) :
    EqOn d e (J ∩ K) :=
  geo_unique_on (h.interval.inter k.interval).isPreconnected
    (fun _ ht => h.affine _ ht.1) (fun _ ht => k.affine _ ht.2)
    ⟨h.start,k.start⟩ (h.agrees.symm.trans k.agrees)

theorem GeoAt.maximal (h : GeoAt S c 0) :
    ∃ d, Continuation S c d (lifetime S c) := by
  have hv (t : ℝ) : ∃ z : ℝ × X, ∀ (J : Set ℝ) (e : ℝ → ℝ × X),
      t ∈ J → Continuation S c e J → z = e t := by
    by_cases ht : t ∈ lifetime S c
    · obtain ⟨K,d,ht,k⟩ := ht
      exact ⟨d t,fun _ _ hs l => k.overlap l ⟨ht,hs⟩⟩
    exact ⟨c t,fun _ _ hs l => False.elim (ht (l.subset hs))⟩
  choose d hd using hv
  have hg {t : ℝ} {J : Set ℝ} {e : ℝ → ℝ × X} (ht : t ∈ J) (k : Continuation S c e J) :
      d =ᶠ[𝓝 t] e :=
    (eventually_mem_set.mpr (k.domain.mem_nhds ht)).mono (fun _ hs => hd _ J e hs k)
  obtain ⟨J,hJ⟩ := h.local_continuation
  refine ⟨d,h.start_mem,lifetime_open _ _,lifetime_connected _ _,(hg hJ.start hJ).symm,?_⟩
  rintro t ⟨K,e,ht,k⟩
  exact (k.affine _ ht).congr (hg ht k).symm

end StationaryEnds.Completeness.Full
