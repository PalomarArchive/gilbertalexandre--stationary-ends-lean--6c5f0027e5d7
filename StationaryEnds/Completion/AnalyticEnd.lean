module

public import StationaryEnds.Completion.ExteriorCompletion
public import StationaryEnds.Completion.KelvinDiffeomorphism

/-!
# Analytic conformal completion across zero mass

The two entry clauses of Theorem 2 include the chart, cofinality in
both directions and the conformally rescaled analytic fields. The
comparison of two completions is a separate statement.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Eikonal
open scoped ContDiff

variable {Q : MetricField} {Z : Pair} {v w : Scalar} {α : Coords → Coords}

/-- A smooth conformal completion with an actual smooth diffeomorphism of
the punctured neighborhood onto a cofinal open exterior region. -/
structure AnalyticEnd (Q : MetricField) (Z : Pair) (Y : R3 → R3) : Prop where
  chart : Nonempty (KelvinDiffeo ∞ (Y ∘ ADM.invert))
  fields : ∃ r : ℝ, ∃ U : Pair, ExteriorCompletion Q Z Y r U

theorem AnalyticEnd.cofinal {Y : R3 → R3} (h : AnalyticEnd Q Z Y) :
    Filter.map (Y ∘ ADM.invert) (𝓝[≠] (0:R3)) = ADM.infinity :=
  h.chart.some.forward

theorem PhysicalEnd.radial_completion (h : PhysicalEnd 5 Q Z)
    (ha : ∀ᶠ y in ADM.infinity, Q y *ᵥ vec y = vec y) :
    AnalyticEnd Q Z id :=
  ⟨KelvinDiffeo.inversion,h.analytic_radial ha⟩

theorem PhysicalEnd.cartesian_completion (h : PhysicalEnd 7 Q Z)
    (hs : ∀ᶠ y in ADM.infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y) :
    ∃ d, Straightens 6 (exteriorConnection (physicalForm Q)) d ∧
      AnalyticEnd Q Z (displaced d) := by
  obtain ⟨d,R,hd,hb,ho⟩ := h.cartesian
  obtain ⟨r,U,he⟩ := ExteriorCompletion.of_bounds hb ho
    (hd.estimate_change.smooth.mono fun _ h' => h'.of_le (by norm_num))
  exact ⟨d,hd,h.smooth_chart hs hd hb he.metric_analytic,r,U,he⟩

/-- Theorem 2 for a chart satisfying the exact radial gauge and the
five-derivative bounds. The physical hypotheses include four-dimensional
Ricci-flatness and the twist equation in the physical orientation. -/
theorem theorem2_radial (h : VacuumExterior 5 Q v w α)
    (ha : ∀ᶠ y in ADM.infinity, Q y *ᵥ vec y = vec y) :
    AnalyticEnd Q (hansenPair v w) id :=
  h.orbit.radial_completion ha

/-- Theorem 2 after straightening outgoing rays. The smoothness of the
original orbit metric is used to upgrade the finite-order chart to a smooth
one after the analytic extension has been obtained. -/
theorem theorem2_cartesian (h : VacuumExterior 7 Q v w α)
    (hs : ∀ᶠ y in ADM.infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y) :
    ∃ d, Straightens 6 (exteriorConnection (physicalForm Q)) d ∧
      AnalyticEnd Q (hansenPair v w) (displaced d) :=
  h.orbit.cartesian_completion hs

end Ernst

end StationaryEnds.Completion.Coupled
