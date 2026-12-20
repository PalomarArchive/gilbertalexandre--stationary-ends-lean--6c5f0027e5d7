module

public import StationaryEnds.RiemannianAppendix.DiskRotation
public import StationaryEnds.RiemannianAppendix.FlatDevelopment

/-!
# An oriented flat atlas on the limit band

The local Euclidean coordinates cover the entire open band,
carry the radial function to norm, and transform by rotations.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


namespace Disks
variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

variable (D : Disks P g)

theorem developed_atlas (C : MetricConnection g) (G : Glued D)
    (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (hf : D.FlatGeometry C) :
    ∃ (A : FlatAtlas P.s) (R : P.Z → E3), ∀ z, P.s z ∈ band →
      ∃ B : D.Development R z, A.chart z = (B.param h hS).symm := by
  obtain ⟨R,hR⟩ := D.orientation_reference G hS
  obtain ⟨B₀⟩ := hf.development hR (z := P.z₀) (P.unit.symm ▸ band_one)
  have hchart (z : P.Z) : ∃ c : OpenPartialHomeomorph P.Z E3, P.s z ∈ band →
      ∃ B : D.Development R z, c = (B.param h hS).symm := by
    by_cases hz : P.s z ∈ band
    · obtain ⟨B⟩ := hf.development hR hz
      exact ⟨(B.param h hS).symm,fun _ => ⟨B,rfl⟩⟩
    · exact ⟨(B₀.param h hS).symm,fun he => (hz he).elim⟩
  choose c hc using hchart
  have hcenter (z : P.Z) (hz : P.s z ∈ band) : z ∈ (c z).source := by
    obtain ⟨B,hB⟩ := hc z hz
    rw [hB]
    exact B.center_mem h hS
  have hradius (z : P.Z) (hz : P.s z ∈ band) : ∀ y ∈ (c z).source, ‖c z y‖ = P.s y := by
    obtain ⟨B,hB⟩ := hc z hz
    rw [hB]
    exact fun _ hy => B.radius h hS hy
  have hrot (z w : P.Z) (hz : P.s z ∈ band) (hw : P.s w ∈ band) :
      ∀ y ∈ (c z).source ∩ (c w).source, ∃ Q : Ortho3, 0 < (asCLM Q).det ∧
        ∀ᶠ u in 𝓝 y, c z u = Q (c w u) := by
    obtain ⟨B,hB⟩ := hc z hz
    obtain ⟨W,hW⟩ := hc w hw
    rw [hB,hW]
    exact fun _ hy => B.rotation W h hS C hR hy
  exact ⟨⟨c,hcenter,hradius,hrot⟩,R,hc⟩

theorem flat_atlas (C : MetricConnection g) (G : Glued D)
    (h : UnitSegments Φ g) (hS : Tendsto S atTop atTop) (hf : D.FlatGeometry C) :
    ∃ A : FlatAtlas P.s, ∀ z, P.s z ∈ band →
      ∃ i x, x ∈ ball 0 3 ∧ D.f i x = z ∧
        RegularAt (D.coord i ∘ (A.chart z).symm) (A.chart z z) ∧
        ∀ᶠ y in 𝓝 (A.chart z z),
          scaledPullback (D.H i) 1 (D.coord i ∘ (A.chart z).symm) y = flatMetric := by
  obtain ⟨A,R,hc⟩ := D.developed_atlas C G h hS hf
  refine ⟨A,?_⟩
  intro z hz
  obtain ⟨B,hB⟩ := hc z hz
  simp only [hB,OpenPartialHomeomorph.symm_symm]
  exact B.model h hS

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
