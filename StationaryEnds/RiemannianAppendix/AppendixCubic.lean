module

public import StationaryEnds.RiemannianAppendix.AppendixGrowth
public import StationaryEnds.RiemannianAppendix.AppendixComplete

/-!
# Appendix A for the intrinsic metric of a smooth positive tensor

The Levi-Civita connection and its curvature tower are computed from
the tensor. Volume uses its determinant, and completeness refers to
the genuine Riemannian path distance.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Completion.Geometry

variable {g : E3 → Bil3}

theorem cubic_volume_growth (hg : ContDiff ℝ ∞ g)
    (hs : ∀ x u v, g x u v = g x v u) (hp : ∀ x v, v ≠ 0 → 0 < g x v v)
    (o : E3) (r₀ : ℝ) (hr : 0 ≤ r₀) :
    let C := MetricConnection.leviCivita hg hs hp
    let Φ := chart C
    let μ := measure C
    CompleteSpace (Space C) →
    (∀ y, r₀ < dist (Φ y) (Φ o) → ∀ u, 0 ≤ C.ricci y u) →
    C.tower.Decay Φ (Φ o) r₀ →
    AntitoneOn (fun R => μ.real (ball (Φ o) R \ ball (Φ o) r₀) / (R-r₀)^3) (Ioi r₀) ∧
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball (Φ o) R) / R^3) atTop (𝓝 v) ∧
      Tendsto (fun R => μ.real (ball (Φ o) R \ ball (Φ o) r₀) / (R-r₀)^3) atTop (𝓝 v) ∧
      (∀ R, r₀ < R → v ≤ μ.real (ball (Φ o) R \ ball (Φ o) r₀) / (R-r₀)^3) ∧
      ∀ᶠ R : ℝ in atTop, v/2 * R^3 ≤ μ.real (ball (Φ o) R) ∧
        μ.real (ball (Φ o) R) ≤ 2*v*R^3 := by
  intro C Φ μ hc hric hd
  let := (physical C).proper_of_metric (approximates C)
  exact (physical C).cubic_growth (approximates C) hd hr hric

end StationaryEnds.RiemannianAppendix
