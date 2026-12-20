module

public import StationaryEnds.RiemannianAppendix.Truncation
public import StationaryEnds.RiemannianAppendix.RegionDepth

/-!
# The closed bounded side is an oriented compact region

The inward end of the collar is exactly the portion of the side
in the collar, because negative flow times point strictly into
the compact core.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.OrientedFace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable {B : MetricFace C Φ μ P} {c : ℝ}
variable [LocallyConnectedSpace X]
variable (Y : OrientedFace B c)

theorem closure_frontier (B : MetricFace C Φ μ P) :
    frontier (closure P.U) = frontier P.U := by
  refine Subset.antisymm frontier_closure_subset ?_
  intro x hx
  rw [isClosed_closure.frontier_eq]
  refine ⟨hx.1,?_⟩
  intro hi
  let F := B.F.toFlow
  have hl : Tendsto (fun t => F.H t x) (𝓝[<] 0) (𝓝 x) := by
    have he := (F.along x).continuousAt (x := 0)
    rw [ContinuousAt,F.zero] at he
    exact he.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[<] (0:ℝ), F.H t x ∈ closure P.U :=
    hl (mem_interior_iff_mem_nhds.mp hi)
  have ht : ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ico (-width w) 0 :=
    Ico_mem_nhdsLT (neg_lt_zero.mpr (width_pos B.regular))
  obtain ⟨s,hs,hs'⟩ := (hs.and ht).exists
  exact hs'.2.not_ge ((F.signed_side B.regular B.scale hx
    (abs_le.mpr ⟨hs'.1,hs'.2.le.trans (width_pos B.regular).le⟩)).mp hs)

theorem cover :
    range (Y.tube.slice 0) = frontier (Φ ⁻¹' closure P.U) := by
  apply Φ.injective.image_injective
  rw [← Φ.preimage_frontier,image_preimage_eq _ Φ.surjective,← range_comp,
    Y.central_face,closure_frontier B]

theorem inside (hc : c < 0) {x : E3} (hx : x ∈ Y.tube.zone) :
    Φ x ∈ closure P.U ↔ Y.tube.height x ≤ 0 := by
  obtain ⟨ht,he⟩ := Y.tube.properties hx
  conv_lhs => rw [← he,Y.slice_apply]
  rw [B.F.toFlow.signed_side B.regular B.scale (Y.A.mem _) (Y.time_bound ht)]
  exact ⟨fun h => le_of_not_gt (fun hp => h.not_gt (mul_neg_of_neg_of_pos hc hp)),
    mul_nonneg_of_nonpos_of_nonpos hc.le⟩

def region [ProperSpace X] (hc : c < 0) (hb : Bornology.IsBounded P.U) : Stokes.Region 1 where
  K := Φ ⁻¹' closure P.U
  compact := Φ.isCompact_preimage.mpr (isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
  connected := Φ.isConnected_preimage.mpr P.connected.closure
  T _ := Y.tube
  cover := by rw [iUnion_const,Y.cover]
  disjoint _ _ h := False.elim (h (Subsingleton.elim _ _))
  sign _ _ hx := Y.inside hc hx

end Cut.OrientedFace

end StationaryEnds.RiemannianAppendix
