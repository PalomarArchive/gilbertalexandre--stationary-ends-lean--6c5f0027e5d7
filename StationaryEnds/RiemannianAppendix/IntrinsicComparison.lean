module

public import StationaryEnds.RiemannianAppendix.LeviCivita
public import StationaryEnds.RiemannianAppendix.GeodesicComparison
public import StationaryEnds.RiemannianAppendix.BlowdownShell
public import StationaryEnds.Completion.IntrinsicEntry

/-!
## Comparison, volume growth and a stationary chart

Intrinsic distance, completeness in the form of compact closed balls and
exterior Ricci sign suffice for the polar comparison. We keep the local
cut estimates and smooth compactness of the rescalings explicit when
deducing noncollapse and asymptotic coordinates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown

open StationaryEnds.Elliptic Completion Completion.Coupled.Ernst
open ADM (infinity)

variable {g : E3 → Bil3} {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X} {r₀ : ℝ}

namespace Blowdown.Physical

variable (h : Physical μ Φ g) (ha : LengthApprox Φ g)

/-- Use the connection computed from the ambient metric. -/
def connection (h : Physical μ Φ g) : MetricConnection g :=
  MetricConnection.leviCivita h.smooth h.symm h.pos

variable [ProperSpace X] (hric : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ h.connection.ricci y u)

include ha hric in
theorem variations_of_intrinsic :
    ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀ := by
  intro x
  obtain ⟨A⟩ := MetricConnection.Exponential.nonempty h h.connection x
  exact ⟨A.radialMap h (A.reaches h ha), A.variations h (A.reaches h ha) hric⟩

variable [BorelSpace X] [IsFiniteMeasureOnCompacts μ] (hr : 0 ≤ r₀)

include ha hr hric in
theorem comparison_of_intrinsic :
    ExteriorNormals μ o r₀ ∧ AlignedNormals μ o r₀ :=
  aligned_of_variations h hr (h.variations_of_intrinsic ha hric)

variable [NoncompactSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  [μ.IsOpenPosMeasure] (H : Cut.Geometry μ Φ o r₀)

include ha hric hr H in
theorem cubic_of_intrinsic :
    AntitoneOn (excessRatio μ o r₀) (Ioi r₀) ∧
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R ^ 3) atTop (𝓝 v) ∧
      (∀ R, r₀ < R → v ≤ excessRatio μ o r₀ R) ∧
      ∀ᶠ R : ℝ in atTop, v/2 * R^3 ≤ μ.real (ball o R) ∧ μ.real (ball o R) ≤ 2*v*R^3 := by
  obtain ⟨G,A⟩ := h.comparison_of_intrinsic ha hric hr
  exact H.cubic G hr A.endNormals

variable (hc : SmoothCompactness μ Φ o g)

include ha hric hr H hc in
theorem chart_of_intrinsic : Nonempty (FlatExterior g Φ o) := by
  have hvar := h.variations_of_intrinsic ha hric
  exact H.flat_exterior h hr (hc.measured_of_variations h hr hvar) hvar

include ha hric hr H hc in
theorem entry_of_intrinsic {v : Coupled.Scalar} {α : Coords → Coords}
    (hv : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x) :
    ∃ w s d Y, (∀ᶠ x in infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  obtain ⟨B⟩ := h.chart_of_intrinsic ha hric hr H hc
  exact B.vacuum_entry h.smooth hv

end Blowdown.Physical
end StationaryEnds.RiemannianAppendix
