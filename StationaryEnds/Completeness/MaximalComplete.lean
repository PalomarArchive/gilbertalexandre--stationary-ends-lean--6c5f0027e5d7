module

public import StationaryEnds.Completeness.MaximalBoundary
public import StationaryEnds.Completeness.TheoremThreeA

/-!
# A maximal-geodesic formulation of physical completeness

Quantification over open intervals with a germ at time zero is enough.
Translate a finite test interval around an interior point and compare
its geodesic to the maximal geodesic with the same germ. A terminal
parameter outside the maximal interval must be its supremum.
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


variable {d : ℝ → ℝ × X} {J : Set ℝ}

/-- Every finite endpoint of a maximal affine geodesic is a boundary
arrival. The parameter origin is arbitrary. -/
def MaximalComplete (S : ProductMetric G) : Prop :=
  ∀ (c : ℝ → ℝ × X) (J : Set ℝ), 0 ∈ J → IsOpen J → OrdConnected J →
    (∀ t ∈ J, GeoAt S c t) → (∀ d K, Continuation S c d K → K ⊆ J) →
      (BddAbove J → ∃ z : ℝ × X, z.2 ∈ A.boundary ∧
        Tendsto (fun t => c (sSup J-t)) (𝓝[>] (0:ℝ)) (𝓝 z)) ∧
      (BddBelow J → ∃ z : ℝ × X, z.2 ∈ A.boundary ∧
        Tendsto (fun t => c (sInf J+t)) (𝓝[>] (0:ℝ)) (𝓝 z))

theorem maximal_of_affine (h : AffineComplete S) : MaximalComplete S := by
  intro c J h₁ h₂ h₃ hc hmax
  have hJ : Continuation S c c J := ⟨h₁,h₂,h₃,EventuallyEq.rfl,hc⟩
  have he : J = lifetime S c := by
    refine Subset.antisymm hJ.subset ?_
    rintro _ ⟨K,d,ht,hK⟩
    exact hmax d K hK ht
  rw [he] at hJ ⊢
  exact ⟨hJ.hit_boundary h,hJ.hit_left_boundary h⟩

lemma Continuation.sup_eq (h : Continuation S c d J)
    (hb : 0 < b) (h₁ : Ioo 0 b ⊆ J) (h₂ : b ∉ J) : BddAbove J ∧ sSup J = b := by
  have hu : b ∈ upperBounds J := by
    intro t ht
    exact le_of_not_ge (fun hbt => h₂ (h.interval.out h.start ht ⟨hb.le,hbt⟩))
  have hs : BddAbove J := ⟨b,hu⟩
  refine ⟨hs,le_antisymm (csSup_le ⟨_,h.start⟩ hu) (le_of_not_gt fun hlt => ?_)⟩
  obtain ⟨a,ha,ha'⟩ := exists_between hlt
  exact (not_le.mpr ha) (le_csSup hs (h₁ ⟨(h.before_sup hs h.start).trans ha,ha'⟩))

variable [T2Space X]

lemma MaximalComplete.arrives_right (h : MaximalComplete S) (hab : a < b)
    (hg : ∀ t ∈ Ioo a b, GeoAt S c t) : Arrives S (fun t => c (b-t)) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hab
  let u := fun t => c (s+t)
  have hu : Continuation S u u (Ioo (a-s) (b-s)) := by
    refine ⟨⟨by linarith,by linarith⟩,isOpen_Ioo,ordConnected_Ioo,EventuallyEq.rfl,?_⟩
    intro t ht
    exact (hg (s+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩).change_time
      (f := fun r => s+r) (fun r => (hasDerivAt_id' r).const_add s)
  obtain ⟨d,hd⟩ := (hu.affine _ hu.start).maximal
  have he : (fun r => d (b-s-r)) =ᶠ[𝓝[>] (0:ℝ)] (fun r => c (b-r)) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with r hr
    have ht : b-s-r ∈ Ioo (a-s) (b-s) := ⟨by linarith [hr.2],by linarith [hr.1]⟩
    exact (hd.overlap hu ⟨hu.subset ht,ht⟩).trans (congrArg c (by ring : s+(b-s-r) = b-r))
  by_cases hx : b-s ∈ lifetime S u
  · have h₀ : b-s-0 ∈ lifetime S u := by rwa [sub_zero]
    exact GeoAt.arrives ((hd.affine _ h₀).change_time (t := 0) (f := fun r => b-s-r)
      (fun r => (hasDerivAt_id' r).const_sub (b-s))) he
  have hm (e : ℝ → ℝ × X) (K : Set ℝ) (hk : Continuation S d e K) : K ⊆ lifetime S u :=
    Continuation.subset (show Continuation S u e K from
      {hk with agrees := hd.agrees.trans hk.agrees})
  obtain ⟨hbd,hsup⟩ := hd.sup_eq (sub_pos.mpr hs')
    ((Ioo_subset_Ioo_left (by linarith : a-s ≤ 0)).trans hu.subset) hx
  obtain ⟨z,hz,ht⟩ := (h d _ hd.start hd.domain hd.interval hd.affine hm).1 hbd
  rw [hsup] at ht
  exact ⟨z,ht.congr' he,Or.inl hz⟩

theorem MaximalComplete.affine (h : MaximalComplete S) : AffineComplete S := by
  intro a b hab c hg
  refine ⟨?_,h.arrives_right hab hg⟩
  have hh : ∀ t ∈ Ioo (-b) (-a), GeoAt S (backward c) t := fun t ht =>
    (hg _ ⟨by linarith [ht.2],by linarith [ht.1]⟩).backward
  simpa only [backward,neg_sub,sub_neg_eq_add,add_comm] using h.arrives_right (neg_lt_neg hab) hh

theorem maximal_iff_affine (S : ProductMetric G) : MaximalComplete S ↔ AffineComplete S :=
  ⟨MaximalComplete.affine,maximal_of_affine⟩

theorem ProductMetric.maximal_iff [PreconnectedSpace X] [LocallyCompactSpace X] [Nonempty X]
    (S : ProductMetric G) (hs : SmoothBoundary S) :
    MaximalComplete S ↔ CompleteAtInfinity G :=
  (maximal_iff_affine S).trans (S.completeness hs).2.1
end StationaryEnds.Completeness.Full
