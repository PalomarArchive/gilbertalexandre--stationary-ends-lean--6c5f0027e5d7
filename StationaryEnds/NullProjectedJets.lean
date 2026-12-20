module

public import StationaryEnds.NullRicciProjection
public import StationaryEnds.NullEquivariance
public import StationaryEnds.PhysicalMoments

/-!
# Canonical null data with metric projection at every step

For both entries of the canonical null-data map the iterated operator
is the metric-STF projection of the covariant derivative at every
point. The same tensor lists satisfy the two power-series systems
and the explicit factorial bounds.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted Full4D
open scoped ContDiff

open SeriesL1 Marked

def projectedSpin (P : Orbit) (m : ℝ) : ListOfRank 0 :=
  fun n => atZero (projectedIter (metric P m) (inverse (metric P m))
    (scalarTensor (spinField P m)) n)

def projectedRicci (P : Orbit) (m : ℝ) : ListOfRank 2 :=
  fun n => atZero (projectedIter (metric P m) (inverse (metric P m))
    (tfRicciField (metric P m) (inverse (metric P m))) n)

variable {P : Orbit} {m C L : ℝ}

theorem Centered.projected_lists (h : Centered P m) :
    spinList P m = projectedSpin P m ∧ ricciList P m = projectedRicci P m := by
  obtain ⟨_,hD,hS⟩ := (Punctured.ChartAt.ofChart h.chart).frame_data h.spin_an
  have hx := Metric.mem_ball_self (x := (0 : Point)) hD.pos
  constructor
  · funext j
    have he := deferred_scalar hD hS hx j
    rw [h.chart.base,stfGT_one,atPt_zero,atPt_zero] at he
    exact he
  · funext j
    have he := deferred_ricci hD hx j
    rw [h.chart.base,stfGT_one,atPt_zero,atPt_zero] at he
    exact he

theorem Centered.projected_equations (h : Centered P m) :
    PairLaw m (momentSeries P.mass) (momentSeries P.current)
      (encode (projectedSpin P m)) (encode (projectedRicci P m)) := by
  rw [← h.projected_lists.1,← h.projected_lists.2]
  exact h.equations

theorem Centered.projected_estimate (h : Centered P m) (hL : 0 < L)
    (hb : ∀ n, ‖P.mass n‖ + ‖P.current n‖ ≤ C * L^n * n.factorial) (j : ℕ) :
    ‖projectedSpin P m j‖ + ‖projectedRicci P m j‖ ≤
      (|m| + 100 * (C/|m|)^2 * L^2) * (32 * (C/|m|) * L)^j * j.factorial := by
  rw [← h.projected_lists.1,← h.projected_lists.2]
  exact h.quantitative hL hb j

theorem Centered.projected_unit_bound (h : Centered P 1) (hL : 0 < L)
    (hb : ∀ n, ‖P.mass n‖ + ‖P.current n‖ ≤ C * L^n * n.factorial) (j : ℕ) :
    ‖projectedSpin P 1 j‖ + ‖projectedRicci P 1 j‖ ≤
      (1 + 100 * C^2 * L^2) * (32 * C * L)^j * j.factorial := by
  simpa only [abs_one,div_one] using h.projected_estimate hL hb j

theorem projected_isometry {A B : Representative}
    (h : Centered A.orbit m) (j : Centered B.orbit m) :
    A.Isometric B ↔ projectedSpin A.orbit m = projectedSpin B.orbit m ∧
      projectedRicci A.orbit m = projectedRicci B.orbit m := by
  rw [list_isometry h j,h.projected_lists.1,h.projected_lists.2,
    j.projected_lists.1,j.projected_lists.2]

theorem projected_image (hm : m ≠ 0) (ψ : ListOfRank 0) (Ψ : ListOfRank 2) :
    (∃ A : Representative, Centered A.orbit m ∧
      projectedSpin A.orbit m = ψ ∧ projectedRicci A.orbit m = Ψ) ↔ RegularLists ψ Ψ := by
  rw [← list_image hm]
  apply exists_congr
  intro A
  apply and_congr_right
  intro h
  rw [h.projected_lists.1,h.projected_lists.2]

end CanonicalJets

end StationaryEnds
