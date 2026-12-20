module

public import StationaryEnds.RiemannianAppendix.CollarStokes
public import StationaryEnds.RiemannianAppendix.SideRegion
public import StationaryEnds.RiemannianAppendix.ActualBoundary

/-!
# Oriented Stokes identities for the actual compact sides and pieces

The angular sweep is positively oriented by construction. Every
outward boundary normal comes first and every boundary multiplicity
is therefore one.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X]

namespace OrientedFace

variable {R c : ℝ} {T : RegularCut o R a D w}
variable {P : Side T.core} {B : MetricFace C Φ μ P} (Y : OrientedFace B c)

theorem boundaryStokes (hc : c < 0) (hb : Bornology.IsBounded P.U) :
    Spin.BoundaryStokes (Φ ⁻¹' closure P.U) (fun _ : Fin 1 => Y.A.u) (fun _ => 1) := by
  rw [← funext Y.center]
  exact (Y.region hc hb).boundaryStokes

include Y in
theorem frontier_null (hc : c < 0) (hb : Bornology.IsBounded P.U) :
    volume (frontier (Φ ⁻¹' closure P.U)) = 0 :=
  (Y.region hc hb).frontier_null

end OrientedFace

namespace Truncation

variable [PreconnectedSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G) (Y : ∀ i, J.Orient i)

def region : Stokes.Region J.count where
  K := Φ ⁻¹' J.S
  compact := Φ.isCompact_preimage.mpr J.compact
  connected := Φ.isConnected_preimage.mpr J.connected
  T i := (Y (J.enumerate i)).tube
  cover := J.indexed_cover Y
  disjoint := J.indexed_apart Y
  sign i _ hx := J.oriented_sign _ (Y (J.enumerate i)) hx

include Y in
theorem frontier_null : volume (frontier (Φ ⁻¹' J.S)) = 0 :=
  (J.region Y).frontier_null

theorem stokes_unit :
    Spin.BoundaryStokes (Φ ⁻¹' J.S) (fun i => (Y (J.enumerate i)).A.u) (fun _ => 1) := by
  have he : (fun i => (Y (J.enumerate i)).A.u) = fun i => ((J.region Y).T i).slice 0 :=
    funext fun i => funext fun z => ((Y (J.enumerate i)).center z).symm
  rw [he]
  exact (J.region Y).boundaryStokes

theorem boundaryStokes :
    ∃ sign : Fin J.count → ℤ, (∀ i, |sign i| = 1) ∧
    Spin.BoundaryStokes (Φ ⁻¹' J.S) (fun i => (Y (J.enumerate i)).A.u) sign :=
  ⟨fun _ => 1,fun _ => abs_one,J.stokes_unit Y⟩

end Truncation

end Cut

end StationaryEnds.RiemannianAppendix
