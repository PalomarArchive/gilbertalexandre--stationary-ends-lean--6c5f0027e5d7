module

public import StationaryEnds.Completeness.SchwarzschildLength
public import StationaryEnds.Completeness.SchwarzschildVacuum

/-!
# The sharp range of conformal exponents

At each excluded exponent one of the two mass signs gives an
actual stationary vacuum tail. Its rescaled metric is complete at
infinity, while the orbit metric, rest metric and affine geodesic
flow all fail completeness.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Sharpness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open Completion Completion.Coupled.Ernst
open scoped Matrix ENNReal


theorem sharpness {p : ℝ} (hp : 2 ≤ |p|) :
    ∃ pos : Bool,
      (∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric filled) (lapse pos) 0 x) ∧
      ¬ ADM.CompleteTowardInfinity (chartMetric filled) ∧
      ¬ ADM.CompleteTowardInfinity (fun x => (lapse pos x)⁻¹ • chartMetric filled x) ∧
      ¬ Spacetime.AffineComplete (Spacetime.metric filled (lapse pos) (Punctured.shiftOf 0)) ∧
      ADM.CompleteTowardInfinity (weighted pos p) := by
  have hs : ∃ pos : Bool, OnSide pos p := by
    rcases le_total 0 p with h|h
    · rw [abs_of_nonneg h] at hp
      exact ⟨true,hp⟩
    rw [abs_of_nonpos h] at hp
    exact ⟨false,show p ≤ -2 by linarith⟩
  obtain ⟨pos,hs⟩ := hs
  have hr := vacuum pos
  have hh := lapse_smooth pos
  have hv := lapse_pos pos
  exact ⟨pos,hr,exterior_incomplete,
    fun h => exterior_incomplete ((exterior_rest connection hr hh hv).mp h),
    fun h => exterior_incomplete ((Spacetime.affine_exterior connection hr hh hv
      contDiff_const).mp h),complete hs⟩

end StationaryEnds.Completeness.Sharpness
