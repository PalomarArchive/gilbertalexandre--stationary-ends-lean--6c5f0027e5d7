module

public import StationaryEnds.RiemannianAppendix.DiskSection
public import StationaryEnds.RiemannianAppendix.FlatSection

/-!
# Euclidean rescaled shell charts from the flat limit

The global section in the flat limit is realized on each rescaled physical end
by the single smooth glued chart.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

theorem Disks.shell_from_flat [MeasurableSpace X] {μ : Measure X}
    (D : Disks P g) (C : MetricConnection g) (G : Glued D)
    (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (hf : D.FlatGeometry C)
    (hg : Physical μ Φ g)
    (k : ℕ) : ∀ᶠ n in atTop, ∃ e : ShellChart, p n ∈ e.F.target ∧
      RescaledShell μ Φ o (S n) (chartError k) e ∧ ExtendedJets g k (S n) e := by
  exact D.shell_of_flat_section C G h hS hf hg
    (fun A => A.section_exists P.continuous P.z₀ P.unit) k

end StationaryEnds.RiemannianAppendix.Blowdown
