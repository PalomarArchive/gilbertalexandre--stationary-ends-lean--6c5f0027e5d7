module

public import StationaryEnds.RiemannianAppendix.AreaComparison

/-!
# The same area in angular and flow coordinates

The angular immersion covers the entire face once on a half-open
square. The ordinary closed square gives exactly the same integral
since its two extra edges have zero area.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut.Angles

open Stokes.Tube

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

variable (A : Angles Φ P)

def parameters : Parameters Φ P where
  u := A.u
  K := square
  compact := isCompact_Icc
  cell := tile
  measurable := measurableSet_Ico.prod measurableSet_Ico
  subset _ h := ⟨⟨h.1.1,h.2.1⟩,h.1.2.le,h.2.2.le⟩
  inj _ h _ k he := same_tile h k ((A.fibers _ _).mp he)
  regular _ _ := A.smooth.contDiffAt.of_le (by norm_num)
  belongs _ _ := Eventually.of_forall A.mem

theorem parameters_cover : A.parameters.support = FaceAtlas.face Φ P := by
  refine subset_antisymm A.parameters.support_subset ?_
  intro x hx
  obtain ⟨z,hz⟩ := A.image.symm.subset hx
  obtain ⟨v,hv,he⟩ := tile_rep z
  exact ⟨v,hv,((A.fibers v z).mpr he.symm).trans (Φ.injective hz)⟩

theorem element_eq (C : MetricConnection g) :
    A.parameters.element g = A.element g := by
  funext z
  rw [Parameters.element,PlaneMetric.expansion C]
  rfl

variable [BorelSpace X] [LocallyConnectedSpace X]
variable (H : FaceAtlas Φ P) (L : MetricFace C Φ μ P)

include L in
theorem angular_area {U : Set X} (hU : MeasurableSet U) :
    (H.area g).real {x | Φ x.val ∈ U} =
      ∫ z in square ∩ ((Φ ∘ A.u) ⁻¹' U), A.element g z := by
  have h := A.parameters.area_restrict H L (hU.preimage Φ.continuous.measurable)
  rw [A.parameters_cover,A.element_eq C] at h
  have he : (Subtype.val ⁻¹' (FaceAtlas.face Φ P ∩ Φ ⁻¹' U) : Set (FaceAtlas.face Φ P)) =
      {x | Φ x.val ∈ U} := by
    ext x
    exact and_iff_right x.property
  rw [he] at h
  change _ = ∫ z in tile ∩ ((Φ ∘ A.u) ⁻¹' U), A.element g z at h
  have hm := hU.preimage (Φ.continuous.comp A.smooth.continuous).measurable
  rw [h,← setIntegral_indicator hm,← setIntegral_indicator hm,tile_integral]

include L in
theorem angular_total : (H.area g).real univ = ∫ z in square, A.element g z := by
  simpa using A.angular_area H L MeasurableSet.univ

end Cut.Angles

end StationaryEnds.RiemannianAppendix
