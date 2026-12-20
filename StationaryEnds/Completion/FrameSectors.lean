module

public import StationaryEnds.Completion.FrameGeometry

/-!
# Angular sectors for parallel transport

Two sectors based at orthogonal rays cover the exterior. Their overlap
contains the band used to blend the transported coframes.
-/

@[expose] public section

namespace StationaryEnds.Completion

open MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff

set_option maxSynthPendingDepth 6


namespace Frame

open Elliptic
open scoped RealInnerProductSpace

/-- Points whose direction stays away from the antipode of the center. -/
def sector (p : R3) : Set R3 := {x | -(9/10:ℝ) * ‖x‖ < ⟪x,p⟫}

theorem sector_open (p : R3) : IsOpen (sector p) :=
  isOpen_lt (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const)

theorem mem_sector_iff (x : R3) (i : Fin 3) :
    x ∈ sector (ev i) ↔ -(9/10:ℝ) * ‖x‖ < x i := by
  simp only [sector,mem_ofPred_eq,inner_ev_right]

noncomputable def overlap := sector (ev 0) ∩ sector (ev 1)

theorem overlap_open : IsOpen overlap := (sector_open _).inter (sector_open _)

theorem overlap_ne_zero {x : R3} (hx : x ∈ overlap) : 0 < ‖x‖ := by
  apply norm_pos_iff.mpr
  rintro rfl
  have hh := (mem_sector_iff _ _).mp hx.1
  simp at hh

/-- A vector near the negative first coordinate axis lies in the
second sector, with room for a smooth transition. -/
theorem second_of_first {x : R3} (hx : 0 < ‖x‖) (hs : x 0 ≤ -(7/10:ℝ) * ‖x‖) :
    x ∈ sector (ev 1) := by
  rw [mem_sector_iff]
  by_contra! hh
  have hs' : (7/10 * ‖x‖)^2 ≤ (-x 0)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hh' : (9/10 * ‖x‖)^2 ≤ (-x 1)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hn := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hn
  nlinarith [sq_nonneg (x 2)]

theorem sector_cover {x : R3} (hx : 0 < ‖x‖) :
    x ∈ sector (ev 0) ∨ x ∈ sector (ev 1) := by
  rw [mem_sector_iff]
  exact or_iff_not_imp_left.mpr fun hh => second_of_first hx (by linarith)

end Frame

end StationaryEnds.Completion
