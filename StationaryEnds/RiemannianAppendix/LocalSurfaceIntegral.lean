module

public import StationaryEnds.RiemannianAppendix.SurfaceRegularity

/-!
# Weighted integration on a physical coordinate disk

The coordinate disk can be chosen independently of the atlas
defining the area measure, and the local formula works for every
smooth positive bilinear field on the ambient space.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open Blowdown MetricConnection

namespace Cut.Parameters

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : Parameters Φ P) (H : FaceAtlas Φ P) (L : MetricFace C Φ μ P)
variable {m : E3 → Bil3} (M : MetricConnection m) {f : E3 → ℝ}

include L M

theorem overlap_weighted (i : Fin H.n) :
    (∫ z in A.overlap H i, A.element m z * f (A.u z)) =
      ∫ y in H.cell i ∩ (H.patch i).B ⁻¹' A.support,
        (H.patch i).element m y * f ((H.patch i).B y) := by
  have hd : ∀ z ∈ A.overlap H i, HasFDerivWithinAt (A.coords (H.patch i))
      (fderiv ℝ (A.coords (H.patch i)) z) (A.overlap H i) z := by
    intro z hz
    exact ((H.patch i).p.differentiableAt.comp z
      ((A.regular _ (A.subset hz.1)).differentiableAt one_ne_zero)).hasFDerivAt.hasFDerivWithinAt
  rw [← A.overlap_image H i, integral_image_eq_integral_abs_det_fderiv_smul volume
    (A.overlap_measurable H i) hd (A.overlap_inj H i)]
  refine setIntegral_congr_fun (A.overlap_measurable H i) ?_
  intro z hz
  obtain ⟨hy,he⟩ := A.overlap_point H i hz
  dsimp only
  rw [he,smul_eq_mul,← mul_assoc]
  congr 1
  rw [element, A.change_deriv (H.patch i) L hz.1 (H.cell_subset i hy) he, ← he,
    PlaneMetric.area_comp,PlaneMetric.expansion M]
  rfl

variable [ProperSpace X]

theorem integrable_product (hf : ContinuousOn f (FaceAtlas.face Φ P)) :
    IntegrableOn (fun z => A.element m z * f (A.u z)) A.cell := by
  have hu : ContinuousOn A.u A.cell := fun _ hz =>
    (A.regular _ (A.subset hz)).continuousAt.continuousWithinAt
  have hm : MapsTo A.u A.cell (FaceAtlas.face Φ P) := fun _ hz => A.support_subset ⟨_,hz,rfl⟩
  obtain ⟨D,hD⟩ := (FaceAtlas.compact L.scale P Φ).exists_bound_of_continuousOn hf
  exact Integrable.mul_bdd (A.integrable M) ((hf.comp hu hm).aestronglyMeasurable A.measurable)
    ((ae_restrict_mem A.measurable).mono fun z hz => hD _ (hm hz))

theorem weighted (hf : ContinuousOn f (FaceAtlas.face Φ P)) :
    (∫ x : FaceAtlas.face Φ P in Subtype.val ⁻¹' A.support, f x.val ∂H.area m) =
      ∫ z in A.cell, A.element m z * f (A.u z) := by
  have hi := (H.integrable_total M.smooth.continuous L.scale hf).indicator A.support_measurable
  rw [← integral_indicator (A.support_measurable.preimage measurable_subtype_coe)]
  have he := H.integral_formula M.smooth.continuous hi
  refine he.trans ?_
  rw [← A.overlap_cover H,integral_iUnion_fintype (A.overlap_measurable H)
    (A.overlap_disjoint H) (fun _ => (A.integrable_product L M hf).mono_set inter_subset_left)]

  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.overlap_weighted H L M i]
  let S := H.cell i ∩ (H.patch i).B ⁻¹' A.support
  have hs : MeasurableSet S := (H.parameters i).sub_measurable A.support_measurable
  change _ = ∫ z in S, (H.patch i).element m z * f ((H.patch i).B z)
  rw [← show H.cell i ∩ S = S from inter_eq_self_of_subset_right inter_subset_left,
    ← setIntegral_indicator hs]
  refine setIntegral_congr_fun (H.cell_measurable i) ?_
  intro z hz
  by_cases h : (H.patch i).B z ∈ A.support <;> simp [S,indicator,h,hz]

theorem localized (hf : ContinuousOn f (FaceAtlas.face Φ P))
    (hs : ∀ p ∈ FaceAtlas.face Φ P, p ∉ A.support → f p = 0) :
    (∫ x : FaceAtlas.face Φ P, f x.val ∂H.area m) =
      ∫ z in A.cell, A.element m z * f (A.u z) := by
  rw [← A.weighted H L M hf,← integral_indicator
    (A.support_measurable.preimage measurable_subtype_coe)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases ha : x ∈ Subtype.val ⁻¹' A.support
    · rw [indicator_of_mem ha]
    rw [indicator_of_notMem ha]
    exact hs _ x.property ha)

theorem weighted_restrict {V : Set (FaceAtlas.face Φ P)} (hv : MeasurableSet V)
    (hs : V ⊆ Subtype.val ⁻¹' A.support) (hf : ContinuousOn f (FaceAtlas.face Φ P)) :
    (∫ x in V, f x.val ∂H.area m) =
      ∫ z in A.cell ∩ A.u ⁻¹' (Subtype.val '' V), A.element m z * f (A.u z) := by
  let S := Subtype.val '' V
  have hm : MeasurableSet S :=
    (MeasurableEmbedding.subtype_coe (FaceAtlas.face_closed Φ P).measurableSet).measurableSet_image' hv
  have he : Subtype.val ⁻¹' (A.sub S hm).support = V := by
    rw [A.sub_support hm,preimage_inter,show Subtype.val ⁻¹' S = V from
      Set.preimage_image_eq _ Subtype.val_injective]
    exact inter_eq_self_of_subset_right hs
  have hh := (A.sub S hm).weighted H L M hf
  rw [he] at hh
  exact hh

end Cut.Parameters

end StationaryEnds.RiemannianAppendix
