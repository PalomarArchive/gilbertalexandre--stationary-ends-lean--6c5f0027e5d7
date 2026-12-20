module

public import StationaryEnds.ExteriorShifts
public import StationaryEnds.ReverseReduction

/-!
# A compact-chart representative of a stationary vacuum germ

The hypotheses are the analytic compact fields, a global time section
with the prescribed twist, and vanishing of the actual spacetime Ricci
tensor. The radial chart and the complete reduced system are consequences.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

open SectionChange Marked

open CoordinateHansen

def orbitFields (Ω M J : Point → ℝ) (g : Point → Eikonal.Mat) : Fields :=
  ⟨confMetric (factor Ω) g, confInv (factor Ω) (inverse g),
    ernstVf (potentials Ω M J), ernstOmegaf (potentials Ω M J)⟩

structure Compact where
  Ω : Point → ℝ
  g : Point → Eikonal.Mat
  M : Point → ℝ
  J : Point → ℝ
  α : Form
  chart : Chart Ω g
  mass : AnalyticAt ℝ M 0
  current : AnalyticAt ℝ J 0
  primitive : ∀ᶠ x in puncture, (orbitFields Ω M J g).Primitive 1 α x
  vacuum : ∀ᶠ x in puncture, ∀ μ ν,
    ricci ((orbitFields Ω M J g).metric α)
      (fun p => ((orbitFields Ω M J g).metric α p)⁻¹) μ ν (slice x) = 0

namespace Compact

def fields (A : Compact) := orbitFields A.Ω A.M A.J A.g

def metric (A : Compact) : Spacetime := A.fields.metric A.α

def moments (A : Compact) : Moments × Moments :=
  (ghMoment A.g (inverse A.g) A.M, ghMoment A.g (inverse A.g) A.J)

theorem full (A : Compact) : FullCompletion A.Ω A.M A.J A.g := by
  refine fullCompletion_of_vacuum (α := A.α) A.chart A.mass A.current ?_
  filter_upwards [A.primitive, A.vacuum] with x ha hv
  refine ⟨ha.1, fun i j => ?_, hv⟩
  exact (ha.2 i j).trans (one_mul _)

end Compact

end

end StationaryEnds.Punctured
