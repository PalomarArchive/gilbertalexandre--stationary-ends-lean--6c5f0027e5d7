module

public import StationaryEnds.RiemannianAppendix.FacePatch

/-!
# Two-sided regular collars of each exterior component

The positive half of each trajectory stays on the same side.
The negative half lies in the interior of the core. This identifies
the closure of a complementary component in the whole collar.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Flow

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {P : Side T.core} (F : Flow T) (hw : 0 < w) (hR : 0 < R)

include hw hR

theorem forward {x : X} (hx : x ∈ frontier P.U) {s : ℝ} (hs : s ∈ Ioc 0 (width w)) :
    F.H s x ∈ P.U := by
  have hc := isPreconnected_Ioc.image (s := Ioc 0 (width w)) _ (F.along x).continuousOn
  apply P.maximal hc _ _ (mem_image_of_mem _ hs)
  · exact image_subset_iff.mpr fun t ht => F.outside hw hR (P.frontier_subset (T.closed hR) hx) ht
  exact ⟨_,mem_image_of_mem _ (right_mem_Ioc.mpr (width_pos hw)),F.positive_side hw hR P hx⟩

theorem signed_core {x : X} (hx : x ∈ frontier T.core) {s : ℝ} (hs : |s| ≤ width w) :
    F.H s x ∈ T.core ↔ s ≤ 0 := by
  constructor
  · intro h
    have he := T.sublevel h
    rwa [F.face_level hw hR hx hs,add_le_iff_nonpos_right] at he
  intro h
  exact (F.lower_path hw (T.boundary hR hx) ⟨(abs_le.mp hs).1,h⟩).mpr
    ((T.closed hR).frontier_subset hx)

theorem signed_side {x : X} (hx : x ∈ frontier P.U) {s : ℝ} (hs : |s| ≤ width w) :
    F.H s x ∈ closure P.U ↔ 0 ≤ s := by
  constructor
  · intro h
    by_contra! hn
    have h₀ := P.frontier_subset (T.closed hR) hx
    have hb := (F.signed_core hw hR h₀ hs).mpr hn.le
    have he := T.boundary hR (P.frontier_subset (T.closed hR)
      ((P.frontier_eq (T.closed hR)).symm.subset ⟨h,hb⟩))
    rw [F.face_level hw hR h₀ hs] at he
    linarith
  intro h
  rcases h.eq_or_lt with h|h
  · rw [← h,F.zero]
    exact hx.1
  exact subset_closure (F.forward hw hR hx ⟨h,(abs_le.mp hs).2⟩)

theorem tube_inner (P : Side T.core) {x : X} (hx : x ∈ F.tube P) : R < dist x o := by
  rcases hx with ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
  have hc := (abs_le.mp (T.close hR o (F.H s y))).2
  rw [F.face_level hw hR (P.frontier_subset (T.closed hR) hy) (abs_le.mpr hs)] at hc
  change R < dist (F.H s y) o
  have h : 1 < dist (F.H s y) o / R := by
    linarith [T.level.1,show -width w ≤ s from hs.1,show width w ≤ 1/100 from min_le_right _ _]
  rwa [lt_div_iff₀ hR,one_mul] at h

end Cut.Flow

end StationaryEnds.RiemannianAppendix
