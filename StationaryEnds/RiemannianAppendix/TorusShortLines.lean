module

public import StationaryEnds.RiemannianAppendix.BoundaryAlgebra

/-!
# Short representatives on a cut torus

If every point lies on a short essential curve, two independent short
classes force the intrinsic diameter to be small. We use actual rectifiable
loops, with length defined by total variation. Intersection of classes
is the only topological input.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set


namespace Cut

/-- A rectifiable closed curve on a metric space. -/
structure RectLoop (T : Type*) [MetricSpace T] where
  path : ℝ → T
  continuous : ContinuousOn path (Icc 0 1)
  closed : path 0 = path 1
  finite : BoundedVariationOn path (Icc 0 1)

namespace RectLoop

variable {T : Type*} [MetricSpace T] (γ : RectLoop T)

def trace : Set T := γ.path '' Icc 0 1

def length : ℝ := (eVariationOn γ.path (Icc 0 1)).toReal

theorem length_nonneg : 0 ≤ γ.length := ENNReal.toReal_nonneg

theorem dist_le {x y : T} (hx : x ∈ γ.trace) (hy : y ∈ γ.trace) : dist x y ≤ γ.length := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  exact γ.finite.dist_le hs ht

end RectLoop

/-- A cut with its intrinsic metric and rational homology coordinates.
Disjoint representatives have zero algebraic intersection. -/
structure Torus where
  T : Type
  [metric : MetricSpace T]
  [compact : CompactSpace T]
  cls : RectLoop T → Slope
  intersection : ∀ α β, Disjoint α.trace β.trace →
    (cls α).1 * (cls β).2 = (cls α).2 * (cls β).1

attribute [instance] Torus.metric Torus.compact

namespace Torus

variable (A : Torus)

def diam : ℝ := Metric.diam (univ : Set A.T)

/-- Every point is met by a short nonzero class. -/
def Through (c : ℝ) : Prop :=
  ∀ x : A.T, ∃ γ : RectLoop A.T, x ∈ γ.trace ∧ A.cls γ ≠ 0 ∧ γ.length ≤ c

/-- An actual short curve in the horizontal class, up to nonzero rational
multiple. -/
def Short (c : ℝ) (v : Slope) : Prop :=
  ∃ (γ : RectLoop A.T) (a : ℚ), a ≠ 0 ∧ A.cls γ = a • v ∧ γ.length ≤ c

theorem intersect_horizontal {α β : RectLoop A.T} (hα : (A.cls α).2 = 0)
    (ha : (A.cls α).1 ≠ 0) (hb : (A.cls β).2 ≠ 0) :
    ∃ p, p ∈ α.trace ∧ p ∈ β.trace := by
  apply Set.not_disjoint_iff.mp
  intro h
  have h0 := A.intersection α β h
  rw [hα,zero_mul] at h0
  exact mul_ne_zero ha hb h0

theorem diameter_of_independent {c : ℝ} (hall : A.Through c)
    (hshort : A.Short c horizontal) {w : Slope} (hother : A.Short c w) (hw : w.2 ≠ 0) :
    A.diam ≤ 4 * c := by
  obtain ⟨α,a,ha,hα,hα'⟩ := hshort
  obtain ⟨β,b,hb,hβ,hβ'⟩ := hother
  have h1 : (A.cls α).1 ≠ 0 := by simpa [hα,horizontal] using ha
  have h2 : (A.cls α).2 = 0 := by simp [hα,horizontal]
  have h3 : (A.cls β).2 ≠ 0 := by simpa [hβ] using mul_ne_zero hb hw
  obtain ⟨p,hp,hp'⟩ := A.intersect_horizontal h2 h1 h3
  have hnear : ∀ x : A.T, dist x p ≤ 2 * c := by
    intro x
    obtain ⟨γ,hx,hγ,hγ'⟩ := hall x
    by_cases hz : (A.cls γ).2 = 0
    · have hg : (A.cls γ).1 ≠ 0 := fun he => hγ (Prod.ext he hz)
      obtain ⟨q,hq,hq'⟩ := A.intersect_horizontal hz hg h3
      linarith [dist_triangle x q p, γ.dist_le hx hq, β.dist_le hq' hp']
    · obtain ⟨q,hq,hq'⟩ := A.intersect_horizontal h2 h1 hz
      linarith [dist_triangle x q p, γ.dist_le hx hq', α.dist_le hq hp]
  have hc := α.length_nonneg.trans hα'
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x _ y _
  linarith [dist_triangle_right x y p,hnear x,hnear y]

/-- In particular neighboring pieces share the same short line whenever
the torus has large diameter, in common units. -/
theorem shared_line {c : ℝ} (hall : A.Through c) (hshort : A.Short c horizontal)
    {w : Slope} (hother : A.Short c w) (hlarge : 4 * c < A.diam) :
    w.2 = 0 := by
  by_contra hw
  exact hlarge.not_ge (A.diameter_of_independent hall hshort hother hw)

end Torus

end Cut

end StationaryEnds.RiemannianAppendix
