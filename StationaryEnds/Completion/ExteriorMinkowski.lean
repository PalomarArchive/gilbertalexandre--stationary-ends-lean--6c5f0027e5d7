module

public import StationaryEnds.Completion.CenteredExterior

/-!
# Zero data characterize a Minkowski exterior in any normalized chart
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section

open SectionChange Coupled.Ernst StationaryEnds.Punctured Elliptic
open ADM (infinity)
open Marked (Transform atEnd Admissible)
open Matrix

open StationaryEnds.Punctured (PhysicalEnd)

theorem compact_zero {A B : Compact} (hb : B.moments = 0) :
    A.Unmarked B ↔ A.moments = 0 := by
  constructor
  · rintro ⟨_,_,T,_⟩
    exact T.zero_iff.mpr hb
  exact fun ha => (Compact.isometric_iff.mpr (ha.trans hb.symm)).unmarked

theorem clock_minkowski {H : Spacetime} {Φ Ψ : Transform} (A : PhysicalEnd) (e : Frame (A.h 0))
    (T : Product.ChartChange innerEnd atEnd A.metric H Φ Ψ) :
    Product.OrientedIso atEnd H (fun _ => eta4) ↔ A.moments e = 0 := by
  let M := RawEnd.minkowski.compact
  let B := PhysicalEnd.ofCompact M
  let f : Frame (B.h 0) := Frame.standard M.chart.base
  obtain ⟨_,_,hk⟩ := RawEnd.minkowski.compact_spec
  have hB : (B.framed f).moments = 0 := by
    rw [← B.moments_framed f]
    exact (PhysicalEnd.moments_ofCompact M).trans RawEnd.minkowski_moments
  rw [← RawEnd.minkowski_metric,RawEnd.metric,T.oriented_iff hk.chart inner_stable outer_stable]
  change A.Unmarked B ↔ _
  rw [PhysicalEnd.unmarked_iff e f,compact_zero hB,A.moments_framed e]

end

end StationaryEnds.Completion.Geometry
