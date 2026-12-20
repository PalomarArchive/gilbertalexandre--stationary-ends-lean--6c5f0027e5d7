module

public import StationaryEnds.RiemannianAppendix.TubeCoordinates

/-!
# Signed collar coordinate on an embedded region

A compact connected region in Euclidean space has a finite disjoint
family of oriented torus collars. Truncate their time functions to
constants away from the boundary. The extension is continuous globally
and smooth throughout the open transition region.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut.Stokes

structure Region (n : ℕ) where
  K : Set E3
  compact : IsCompact K
  connected : IsConnected K
  T : Fin n → Tube
  cover : (⋃ i, range ((T i).slice 0)) = frontier K
  disjoint : Pairwise fun i j => Disjoint (T i).zone (T j).zone
  sign : ∀ i x, x ∈ (T i).zone → (x ∈ K ↔ (T i).height x ≤ 0)

namespace Region

open scoped Classical

variable {n : ℕ} (R : Region n) {i j : Fin n} {x : E3}

def clamp (t : ℝ) := max (-3) (min 3 t)

theorem clamp_eq {t : ℝ} (h : |t| ≤ 3) : clamp t = t :=
  (show max (-3) (min 3 t) = t by rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1])

theorem clamp_nonpos {t : ℝ} : clamp t ≤ 0 ↔ t ≤ 0 := by
  unfold clamp
  rw [max_le_iff,min_le_iff]
  norm_num

theorem clamp_abs {t : ℝ} (h : |clamp t| < 3) : |t| < 3 := by
  have hl := abs_lt.mp h
  by_contra! hh
  rcases le_total t 0 with ht|ht
  · rw [abs_of_nonpos ht] at hh
    rw [clamp,min_eq_right (by linarith),max_eq_left (by linarith)] at hl
    exact lt_irrefl _ hl.1
  rw [abs_of_nonneg ht] at hh
  rw [clamp,min_eq_left hh,max_eq_right (by norm_num)] at hl
  exact lt_irrefl _ hl.2

def depth (x : E3) : ℝ :=
  if h : ∃ i, x ∈ (R.T i).zone then clamp ((R.T h.choose).height x)
    else if x ∈ R.K then -3 else 3

theorem unique (hi : x ∈ (R.T i).zone) (hj : x ∈ (R.T j).zone) : i = j :=
  Classical.byContradiction fun h => disjoint_left.mp (R.disjoint h) hi hj

theorem depth_zone (hx : x ∈ (R.T i).zone) :
    R.depth x = clamp ((R.T i).height x) := by
  have hh : ∃ j, x ∈ (R.T j).zone := ⟨i,hx⟩
  rw [depth,dite_eq_left hh,R.unique hh.choose_spec hx]

theorem depth_sign : R.depth x ≤ 0 ↔ x ∈ R.K := by
  by_cases h : ∃ i, x ∈ (R.T i).zone
  · obtain ⟨i,hi⟩ := h
    rw [R.depth_zone hi,clamp_nonpos,R.sign i _ hi]
  rw [depth,dite_eq_right h]
  split <;> simp_all

theorem near (hx : |R.depth x| < 3) :
    ∃ i, x ∈ (R.T i).zone ∧ |(R.T i).height x| < 3 ∧ R.depth x = (R.T i).height x := by
  by_cases h : ∃ i, x ∈ (R.T i).zone
  · obtain ⟨i,hi⟩ := h
    rw [R.depth_zone hi] at hx
    have hh := clamp_abs hx
    exact ⟨i,hi,hh,(R.depth_zone hi).trans (clamp_eq hh.le)⟩
  rw [depth,dite_eq_right h] at hx
  split at hx <;> norm_num at hx

theorem away (hx : ∀ i, x ∉ (R.T i).closedZone 3) :
    R.depth x = if x ∈ R.K then -3 else 3 := by
  classical
  by_cases h : ∃ i, x ∈ (R.T i).zone
  · obtain ⟨i,hi⟩ := h
    have hh : 3 < |(R.T i).height x| := not_le.mp fun he => hx i ⟨hi,he⟩
    rw [R.depth_zone hi,R.sign _ _ hi]
    split
    · rename_i he
      rw [abs_of_nonpos he] at hh
      rw [clamp,min_eq_right (by linarith),max_eq_left (by linarith)]
    rename_i he
    rw [abs_of_pos (lt_of_not_ge he)] at hh
    rw [clamp,min_eq_left hh.le,max_eq_right (by norm_num)]
  rw [depth,dite_eq_right h]

theorem in_zone_of_frontier (hx : x ∈ frontier R.K) : ∃ i, x ∈ (R.T i).zone := by
  rw [← R.cover] at hx
  obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
  exact ⟨i,(R.T i).slice_zone (by norm_num) z⟩

theorem depth_continuous : Continuous R.depth := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : ∃ i, x ∈ (R.T i).zone
  · obtain ⟨i,hi⟩ := h
    have hc : Continuous clamp := by unfold clamp; fun_prop
    exact (hc.continuousAt.comp ((R.T i).height_smooth hi).continuousAt).congr
      (show (clamp ∘ (R.T i).height) =ᶠ[𝓝 x] R.depth from
        (show ∀ᶠ y in 𝓝 x, y ∈ (R.T i).zone from (R.T i).open_zone.mem_nhds hi).mono fun _ hy =>
          (R.depth_zone hy).symm)
  push Not at h
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, y ∉ (R.T i).closedZone 3 := eventually_all.mpr fun i =>
    (((R.T i).closedZone_compact (by norm_num : (3:ℝ) < 4)).isClosed.isOpen_compl.mem_nhds
      (show x ∉ (R.T i).closedZone 3 from fun hm => h i hm.1))
  by_cases hx : x ∈ R.K
  · have hi : x ∈ interior R.K := by
      by_contra hn
      obtain ⟨i,hm⟩ := R.in_zone_of_frontier (show x ∈ frontier R.K by
        rw [R.compact.isClosed.frontier_eq]
        exact ⟨hx,hn⟩)
      exact h i hm
    refine (continuousAt_const (y := (-3:ℝ))).congr ?_
    filter_upwards [hh,mem_interior_iff_mem_nhds.mp hi] with y hy hy'
    rw [R.away hy,ite_eq_left hy']
  refine (continuousAt_const (y := (3:ℝ))).congr ?_
  filter_upwards [hh,R.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy hy'
  rw [R.away hy,ite_eq_right hy']

theorem depth_smooth (hx : |R.depth x| < 3) : ContDiffAt ℝ 2 R.depth x := by
  obtain ⟨i,hi,hh,-⟩ := R.near hx
  refine ((R.T i).height_smooth hi).congr_of_eventuallyEq ?_
  have hc := ((R.T i).height_smooth hi).continuousAt.abs
  filter_upwards [(R.T i).open_zone.mem_nhds hi,hc (gt_mem_nhds hh)] with y hy hy'
  exact (R.depth_zone hy).trans (clamp_eq (le_of_lt hy'))

theorem compact_depth {d : ℝ} (hd : d < 3) : IsCompact {x | R.depth x ≤ d} := by
  have hc := isCompact_iUnion (fun i => (R.T i).closedZone_compact (by norm_num : (3:ℝ) < 4))
  refine (R.compact.union hc).of_isClosed_subset
    (isClosed_le R.depth_continuous continuous_const) ?_
  intro y hy
  by_contra hm
  have h : y ∉ R.K := fun h => hm (.inl h)
  have h' : ∀ i, y ∉ (R.T i).closedZone 3 := fun i hi => hm (.inr (mem_iUnion.mpr ⟨i,hi⟩))
  change R.depth y ≤ d at hy
  rw [R.away h',ite_eq_right h] at hy
  exact hd.not_ge hy

theorem band_depth (hx : x ∈ (R.T i).band) : R.depth x ∈ Icc 0 1 := by
  have hh := (R.T i).band_height hx
  rw [R.depth_zone ((R.T i).band_subset hx),clamp_eq
    (show |(R.T i).height x| ≤ 3 by rw [abs_of_nonneg hh.1]; linarith [hh.2])]
  exact hh

theorem belongs (h : R.depth x ∈ Icc 0 1) : ∃ i, x ∈ (R.T i).band := by
  obtain ⟨i,hi,-,he⟩ := R.near (show |R.depth x| < 3 by
    rw [abs_of_nonneg h.1]; linarith [h.2])
  rw [he] at h
  exact ⟨i,(R.T i).mem_band hi h⟩

end Region

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
