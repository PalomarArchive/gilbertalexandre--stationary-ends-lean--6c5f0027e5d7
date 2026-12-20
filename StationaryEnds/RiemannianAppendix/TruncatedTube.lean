module

public import StationaryEnds.RiemannianAppendix.TubeMeasure
public import StationaryEnds.RiemannianAppendix.ProjectedSegments

/-!
# Truncated tubes and projection to a regular face
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X} {d : ℝ}

variable (F : GradientFlow C Φ T)


namespace GradientFlow

def slab (P : Side T.core) (d : ℝ) :=
  (fun z : ℝ × X => F.toFlow.H z.1 z.2) '' (Icc (-d) d ×ˢ frontier P.U)

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem slab_eq : F.slab P (width w) = F.toFlow.tube P := rfl

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem slab_subset (hd : d ≤ width w) : F.slab P d ⊆ F.toFlow.tube P :=
  image_mono (prod_mono_left (Icc_subset_Icc (neg_le_neg hd) hd))

theorem slab_compact [ProperSpace X] (hR : 0 < R) (d : ℝ) : IsCompact (F.slab P d) := by
  have hp := (T.compact hR).of_isClosed_subset isClosed_frontier (P.frontier_mem (T.closed hR))
  exact (isCompact_Icc.prod hp).image F.toFlow.cont

theorem slab_foot (hR : 0 < R) (hw : 0 < w) {x : X} (hx : x ∈ frontier P.U)
    {s : ℝ} (hs : |s| ≤ width w) : F.foot (F.toFlow.H s x) = x := by
  rw [foot,F.toFlow.face_level hw hR (P.frontier_subset (T.closed hR) hx) hs,
    F.toFlow.add,show T.t - (T.t + s) + s = 0 by ring,F.toFlow.zero]

end GradientFlow

namespace FacePatch

variable (B : FacePatch Φ P)

def slab (d : ℝ) (U : Set Plane) :=
  (Φ ∘ B.sweep F) '' (splitL ⁻¹' (Icc (-d) d ×ˢ U))

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem slab_subset (hd : d ≤ width w) (U : Set Plane) : B.slab F d U ⊆ B.swept F U :=
  image_mono (preimage_mono (prod_mono_left (Icc_subset_Icc (neg_le_neg hd) hd)))

variable (hR : 0 < R) (hw : 0 < w)
include hR hw

theorem slab_measurable (hd : d ≤ width w) {U : Set Plane} (hU : U ⊆ B.K) (hm : MeasurableSet U) :
    MeasurableSet (B.slab F d U) := by
  have hi := (B.sweep_inj F hR hw hU).mono
    (preimage_mono (prod_mono_left (Icc_subset_Icc (neg_le_neg hd) hd)))
  refine ((measurableSet_Icc.prod hm).preimage splitL.continuous.measurable).image_of_continuousOn_injOn
    ?_ (Φ.injective.comp_injOn hi)
  exact fun _ hz => (Φ.continuous.continuousAt.comp
    (B.sweep_deriv F (hU hz.2)).continuousAt).continuousWithinAt

theorem slab_retract (hd : d ≤ width w) {z : E3} (hz : splitL z ∈ Icc (-d) d ×ˢ B.K) :
    Φ.symm (F.foot (Φ (B.sweep F z))) = B.B (splitL z).2 := by
  rw [B.sweep_apply F]
  rw [F.slab_foot hR hw (B.face hz.2) ((abs_le.mpr hz.1).trans hd),Φ.symm_apply_apply]

end FacePatch

end Cut

end StationaryEnds.RiemannianAppendix
