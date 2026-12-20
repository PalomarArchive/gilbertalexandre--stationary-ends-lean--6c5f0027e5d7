module

public import StationaryEnds.Completeness.MaximalGeodesic

/-!
# Maximal affine geodesics can terminate only on the boundary

A finite endpoint on the maximal parameter interval has a boundary
limit. An interior continuation would glue to the original curve on
an open overlap and contradict maximality. With empty boundary every
initial event and velocity therefore gives a geodesic for all real
affine times.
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

lemma Continuation.glue (h : Continuation S c d J) (hk : IsOpen K)
    (hi : OrdConnected K) (hne : (J ∩ K).Nonempty)
    (ha : ∀ t ∈ K, GeoAt S e t) (he : EqOn d e (J ∩ K)) :
    K ⊆ lifetime S c := by
  classical
  let y := J.piecewise d e
  have h₁ {r : ℝ} (hr : r ∈ J) : d =ᶠ[𝓝 r] y := by
    filter_upwards [h.domain.mem_nhds hr] with z hz
    simp [y,hz]
  have h₂ {r : ℝ} (hr : r ∈ K) : e =ᶠ[𝓝 r] y := by
    filter_upwards [hk.mem_nhds hr] with z hz
    by_cases hz' : z ∈ J
    · simpa only [y,piecewise_eq_of_mem _ _ _ hz'] using (he ⟨hz',hz⟩).symm
    simp [y,hz']
  have hu : Continuation S c y (J ∪ K) := by
    refine ⟨Or.inl h.start,h.domain.union hk,
      (IsPreconnected.union' hne h.interval.isPreconnected hi.isPreconnected).ordConnected,
      h.agrees.trans (h₁ h.start),?_⟩
    intro t ht
    rcases ht with ht|ht
    · exact (h.affine _ ht).congr (h₁ ht)
    exact (ha _ ht).congr (h₂ ht)
  exact subset_union_right.trans hu.subset

lemma Continuation.cut (h : Continuation S c d J) (hb : 0 < b)
    (h₁ : Ioo (0:ℝ) b ⊆ J) (h₂ : J ⊆ Iio b)
    (ha : GeoAt S e b)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), e (b-s) = d (b-s)) :
    b ∈ lifetime S c := by
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp ha.eventually
  let δ := min ε (min b r)
  have hδ : 0 < δ := lt_min hε (lt_min hb hr)
  have hb' : δ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hr'' : δ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hh : (J ∩ ball b δ).Nonempty := by
    refine ⟨b-δ/2,h₁ ⟨by linarith,by linarith⟩,?_⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  refine h.glue isOpen_ball isPreconnected_ball.ordConnected hh
    (fun _ ht => hε' (ball_subset_ball (min_le_left _ _) ht)) ?_ (mem_ball_self hδ)
  intro t ht
  have ht' : t < b := h₂ ht.1
  have hle := ht.2
  rw [mem_ball,Real.dist_eq,abs_lt] at hle
  have hp : b-t ∈ Ioo (0:ℝ) r := ⟨by linarith,by linarith [hle.1]⟩
  simpa only [sub_sub_cancel] using (show e (b-(b-t)) = d (b-(b-t)) from hr' hp).symm

lemma Continuation.before_sup (h : Continuation S c d J) (hs : BddAbove J) (ht : t ∈ J) :
    t < sSup J := by
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (h.domain.mem_nhds ht)
  have hm : t + ε/2 ∈ ball t ε := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact (lt_add_of_pos_right _ (half_pos hε)).trans_le (le_csSup hs (hε' hm))

lemma Continuation.before (h : Continuation S c d J) : Ioo (0:ℝ) (sSup J) ⊆ J := by
  intro t ht
  obtain ⟨a,ha,hta⟩ := exists_lt_of_lt_csSup ⟨_,h.start⟩ ht.2
  exact h.interval.out h.start ha ⟨ht.1.le,hta.le⟩

theorem Continuation.hit_boundary (h : Continuation S c d (lifetime S c))
    (ha : AffineComplete S) (hb : BddAbove (lifetime S c)) :
    ∃ z : ℝ × X, z.2 ∈ A.boundary ∧
      Tendsto (fun t => d (sSup (lifetime S c)-t)) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  let b := sSup (lifetime S c)
  have hp : 0 < b := h.before_sup hb h.start
  have hm : lifetime S c ⊆ Iio b := fun _ ht => h.before_sup hb ht
  obtain ⟨z,hz,hh⟩ := (ha 0 b hp d (fun _ ht => h.affine _ (h.before ht))).2
  rcases hh with hx|⟨u,_,hu,he⟩
  · exact ⟨z,hx,hz⟩
  have hu' : GeoAt S (fun r => u (b-r)) b := by
    have ht : GeoAt S u (b-b) := by rwa [sub_self]
    exact ht.change_time (f := fun r => b-r) (fun r => (hasDerivAt_id' r).const_sub b)
  have ht : b ∈ lifetime S c := by
    apply h.cut hp h.before hm hu'
    filter_upwards [he] with s hs
    simpa only [sub_sub_cancel] using hs
  exact False.elim ((lt_irrefl b) (hm ht))

theorem Continuation.hit_left_boundary (h : Continuation S c d (lifetime S c))
    (ha : AffineComplete S) (hb : BddBelow (lifetime S c)) :
    ∃ z : ℝ × X, z.2 ∈ A.boundary ∧
      Tendsto (fun t => d (sInf (lifetime S c)+t)) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  have h₁ : lifetime S (Full.backward c) = (fun r => -r) ⁻¹' lifetime S c :=
    Set.ext fun _ => backward_lifetime
  have h' : Continuation S (Full.backward c) (Full.backward d) (lifetime S (Full.backward c)) :=
    h₁.symm ▸ h.backward
  have hh : BddAbove (lifetime S (Full.backward c)) := by
    obtain ⟨a,ha'⟩ := hb
    exact ⟨-a,fun _ ht => le_neg.mpr (ha' (backward_lifetime.mp ht))⟩
  obtain ⟨z,hz,ht⟩ := h'.hit_boundary ha hh
  have he : sSup (lifetime S (Full.backward c)) = -sInf (lifetime S c) := by
    refine le_antisymm (csSup_le ⟨_,h'.start⟩ fun _ ht =>
      le_neg.mpr (csInf_le hb (backward_lifetime.mp ht))) ?_
    rw [neg_le]
    exact le_csInf ⟨_,h.start⟩ fun t ht => neg_le.mp
      (le_csSup hh (show -t ∈ lifetime S (Full.backward c) from
        backward_lifetime.mpr (by simpa using ht)))
  refine ⟨z,hz,?_⟩
  simpa only [Full.backward,he,neg_sub,sub_neg_eq_add,add_comm] using ht

lemma Continuation.all_times (h : Continuation S c d (lifetime S c))
    (ha : AffineComplete S) (he : A.boundary = ∅) : ∀ t, GeoAt S d t := by
  have h₁ : ¬ BddAbove (lifetime S c) := by
    intro hb
    obtain ⟨_,hy,_⟩ := h.hit_boundary ha hb
    rw [he] at hy
    exact hy
  have h₂ : ¬ BddBelow (lifetime S c) := by
    intro hb
    obtain ⟨_,hy,_⟩ := h.hit_left_boundary ha hb
    rw [he] at hy
    exact hy
  intro t
  obtain ⟨u,hu,ht⟩ := not_bddBelow_iff.mp h₂ t
  obtain ⟨v,hv,ht'⟩ := not_bddAbove_iff.mp h₁ t
  exact h.affine _ (h.interval.out hu hv ⟨ht.le,ht'.le⟩)

def AllTimes (S : ProductMetric G) : Prop :=
  ∀ (z : ℝ × X) (i : I), z.2 ∈ (A.patch i).target → ∀ u : Event,
    ∃ c : ℝ → ℝ × X, c 0 = z ∧ deriv (patchCoord A i ∘ c) 0 = u ∧ ∀ t, GeoAt S c t

variable [T2Space X]

theorem ProductMetric.all_times (S : ProductMetric G) (ha : AffineComplete S)
    (he : A.boundary = ∅) : AllTimes S := by
  intro z i hi u
  obtain ⟨c,hc,hv,h⟩ := S.geo_exists hi u
  obtain ⟨d,h'⟩ := h.maximal
  refine ⟨d,h'.agrees.self_of_nhds.symm.trans hc,?_,h'.all_times ha he⟩
  exact (h'.agrees.fun_comp (patchCoord A i)).deriv_eq.symm.trans hv

theorem ProductMetric.maximal_ends (S : ProductMetric G) (ha : AffineComplete S)
    (z : ℝ × X) (i : I) (hi : z.2 ∈ (A.patch i).target) (u : Event) :
    ∃ (c : ℝ → ℝ × X) (J : Set ℝ), c 0 = z ∧ deriv (patchCoord A i ∘ c) 0 = u ∧
      0 ∈ J ∧ IsOpen J ∧ OrdConnected J ∧ (∀ t ∈ J, GeoAt S c t) ∧
      (∀ d K, Continuation S c d K → K ⊆ J) ∧
      (BddAbove J → ∃ z : ℝ × X, z.2 ∈ A.boundary ∧
        Tendsto (fun t => c (sSup J-t)) (𝓝[>] (0:ℝ)) (𝓝 z)) ∧
      (BddBelow J → ∃ z : ℝ × X, z.2 ∈ A.boundary ∧
        Tendsto (fun t => c (sInf J+t)) (𝓝[>] (0:ℝ)) (𝓝 z)) := by
  obtain ⟨c,hc,hv,h⟩ := S.geo_exists hi u
  obtain ⟨d,h'⟩ := h.maximal
  refine ⟨d,lifetime S c,h'.agrees.self_of_nhds.symm.trans hc,
    (h'.agrees.fun_comp (patchCoord A i)).deriv_eq.symm.trans hv,h'.start,h'.domain,
    h'.interval,h'.affine,?_,h'.hit_boundary ha,h'.hit_left_boundary ha⟩
  intro e K k
  exact Continuation.subset (show Continuation S c e K from
    {k with agrees := h'.agrees.trans k.agrees})

lemma AllTimes.extend (h : AllTimes S) (hab : a < b)
    (hg : ∀ t ∈ Ioo a b, GeoAt S c t) :
    ∃ d, (∀ t, GeoAt S d t) ∧ EqOn c d (Ioo a b) := by
  obtain ⟨s,hs₁,hs₂⟩ := exists_between hab
  have hs : s ∈ Ioo a b := ⟨hs₁,hs₂⟩
  obtain ⟨i,hi⟩ := A.cover _ (hg s hs).interior
  obtain ⟨e,he,hv,he'⟩ := h (c s) i hi (deriv (patchCoord A i ∘ c) s)
  let d := fun t => e (t-s)
  have hd (t : ℝ) : GeoAt S d t :=
    (he' (t-s)).change_time (f := fun r => r-s) (fun r => (hasDerivAt_id' r).sub_const s)
  have hz : c s = d s := by simp [d,he]
  have hi' : (e (s-s)).2 ∈ (A.patch i).target := by rwa [sub_self,he]
  let F := fun r => r-s
  have hh := ((he' (F s)).chart hi').tangent.scomp s ((hasDerivAt_id' s).sub_const s)
  rw [one_smul,show F s = 0 from sub_self _,hv] at hh
  have hv' : deriv (patchCoord A i ∘ c) s = deriv (patchCoord A i ∘ d) s := hh.deriv.symm
  exact ⟨d,hd,geo_unique_on isPreconnected_Ioo hg (fun _ _ => hd _) hs
    ((hg s hs).unique (hd s) hi hz hv')⟩

omit [T2Space X] in
lemma GeoAt.arrives (h : GeoAt S c 0) (he : c =ᶠ[𝓝[>] (0:ℝ)] d) : Arrives S d :=
  ⟨c 0,(h.continuous.continuousWithinAt (s := Ioi (0:ℝ))).congr' he,
    Or.inr ⟨c,rfl,h,he⟩⟩

theorem AllTimes.affine_complete (h : AllTimes S) : AffineComplete S := by
  intro a b hab c hg
  obtain ⟨d,hd,he⟩ := h.extend hab hg
  constructor
  · apply GeoAt.arrives ((hd (a+0)).change_time (t := 0) (f := fun r => a+r)
      (fun s => (hasDerivAt_id' s).const_add a))
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t ht
    exact (he (show a+t ∈ Ioo a b from ⟨by linarith [ht.1],by linarith [ht.2]⟩)).symm
  apply GeoAt.arrives ((hd (b-0)).change_time (t := 0) (f := fun r => b-r)
    (fun s => (hasDerivAt_id' s).const_sub b))
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t ht
  exact (he (show b-t ∈ Ioo a b from ⟨by linarith [ht.2],by linarith [ht.1]⟩)).symm

theorem ProductMetric.all_times_iff [PreconnectedSpace X] [LocallyCompactSpace X]
    (S : ProductMetric G) (D : Core A) (he : A.boundary = ∅) : AllTimes S ↔ Complete G := by
  have hs : SmoothBoundary S := by simp [SmoothBoundary,he]
  exact ⟨fun h => (S.affine_iff D hs).mp h.affine_complete,
    fun h => S.all_times ((S.affine_iff D hs).mpr h) he⟩

end StationaryEnds.Completeness.Full
