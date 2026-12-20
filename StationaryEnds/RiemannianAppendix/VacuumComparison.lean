module

public import StationaryEnds.RiemannianAppendix.IntrinsicComparison
public import StationaryEnds.RiemannianAppendix.OrbitRicci
public import StationaryEnds.RiemannianAppendix.BlowdownDiskLimit

/-!
## Entry from the vacuum equations

The hypotheses prior to noncollapse refer to the physical metric,
intrinsic distance and volume. Ricci comparison holds outside a ball
whose radius is obtained from the four-dimensional equations.
Regular cuts and the limiting chart are conclusions under the indicated
local geometric controls and compactness assumptions.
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

variable {g : E3 → Bil3} {X : Type*} [MetricSpace X] [ProperSpace X]
  {Φ : E3 ≃ₜ X} {v : Coupled.Scalar} {α : Coords → Coords}

theorem at_infinity_iff {p : E3 → Prop} (Φ : E3 ≃ₜ X) (o : X) :
    (∀ᶠ y in infinity, p y) ↔
      ∀ᶠ r : ℝ in atTop, ∀ y : E3, r < dist (Φ y) o → p y := by
  rw [infinity_eq_cocompact]
  constructor
  · intro he
    have h' := Φ.symm.isClosedEmbedding.tendsto_cocompact.eventually he
    rw [← comap_dist_left_atTop_eq_cocompact o,eventually_comap,eventually_atTop] at h'
    obtain ⟨R,hR⟩ := h'
    filter_upwards [eventually_ge_atTop R] with r hr
    intro y hy
    rw [dist_comm] at hy
    simpa using hR _ (hr.trans hy.le) (Φ y) rfl
  · intro he
    obtain ⟨r,hr⟩ := he.exists
    have ht := (tendsto_dist_right_cocompact_atTop o).comp Φ.isClosedEmbedding.tendsto_cocompact
    exact (ht.eventually (eventually_gt_atTop r)).mono fun y h => hr y h

namespace Blowdown.Physical

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g) (o : X)
    (hv : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x)

include hv in
theorem ricci_of_vacuum :
    ∀ᶠ r : ℝ in atTop, ∀ y : E3, r < dist (Φ y) o → ∀ u, 0 ≤ h.connection.ricci y u := by
  apply (at_infinity_iff Φ o).mp
  obtain ⟨w,hw⟩ := RawVacuumAt.stationary hv (chartMetric_smooth h.smooth)
  exact hw.mono fun _ hx => h.connection.ricci_nonneg hx.2

variable [BorelSpace X] [IsFiniteMeasureOnCompacts μ] (ha : LengthApprox Φ g)

include h hv ha in
theorem comparison_of_vacuum :
    ∀ᶠ r : ℝ in atTop, ExteriorNormals μ o r ∧ AlignedNormals μ o r := by
  filter_upwards [h.ricci_of_vacuum o hv,eventually_ge_atTop 0] with r hr hr₀
  exact h.comparison_of_intrinsic ha hr hr₀

variable [NoncompactSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  [μ.IsOpenPosMeasure] (hcuts : ∀ᶠ r : ℝ in atTop, Nonempty (Cut.Geometry μ Φ o r))

include h hv ha hcuts in
theorem cubic_of_vacuum :
    ∃ b, 0 < b ∧ Tendsto (fun R => μ.real (ball o R) / R ^ 3) atTop (𝓝 b) ∧
      ∀ᶠ R : ℝ in atTop, b/2 * R^3 ≤ μ.real (ball o R) ∧ μ.real (ball o R) ≤ 2*b*R^3 := by
  obtain ⟨r,hR,hr,⟨H⟩⟩ := ((h.ricci_of_vacuum o hv).and
    ((eventually_ge_atTop 0).and hcuts)).exists
  obtain ⟨_,b,hb,hvol,_,he⟩ := h.cubic_of_intrinsic ha hR hr H
  exact ⟨b,hb,hvol,he⟩

include h hv ha hcuts in
theorem entry_of_vacuum (hc : DiskCompactness μ Φ o g) :
    ∃ w s d Y, (∀ᶠ x in infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  obtain ⟨r,hR,hr,⟨H⟩⟩ := ((h.ricci_of_vacuum o hv).and
    ((eventually_ge_atTop 0).and hcuts)).exists
  exact h.entry_of_intrinsic ha hR hr H hc.smooth hv

end Blowdown.Physical
end StationaryEnds.RiemannianAppendix
