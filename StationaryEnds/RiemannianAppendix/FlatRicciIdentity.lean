module

public import StationaryEnds.RiemannianAppendix.FrameTensorBound
public import StationaryEnds.RiemannianAppendix.CurvatureConstruction

/-!
# Ricci-flat metrics in dimension three

The algebraic curvature identity kills every component in an
orthonormal frame. Multilinearity then gives the full pointwise
vanishing of curvature.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown Horizontal

variable {g : E3 → Bil3} (C : MetricConnection g) {x : E3}

theorem curvature_of_ricci_zero
    (h : ∀ a b, C.ricciPair x a b = 0) (a b c : E3) : C.curvature x a b c = 0 := by
  obtain ⟨W,hW⟩ := C.exists_orthonormal x
  let z : State := (x,W)
  have hz : regular g z := hW
  have hc (i j l k : Index) : R C i j l k z = 0 := by
    rw [riemann_identity C hz]
    simp [P,z,h]
  have he (i j l : Index) :
      C.curvature x (column i z) (column j z) (column l z) = 0 := by
    rw [← frame_resolution hW (C.curvature x (column i z) (column j z) (column l z))]
    apply Finset.sum_eq_zero
    intro k _
    have hk := hc i j l k
    change g x (W (axes k)) (C.curvature x (column i z) (column j z) (column l z)) = 0 at hk
    rw [hk,zero_smul]
  change Tensor.curvatureTensor C x ![a,b,c] = 0
  rw [expand_tensor hz]
  exact Finset.sum_eq_zero fun q _ => by rw [Tensor.curvatureTensor_apply,he,smul_zero]

end StationaryEnds.RiemannianAppendix.MetricConnection
