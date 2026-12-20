module

public import StationaryEnds.RiemannianAppendix.ParametricArea

/-!
# Measure of a face parameter by patchwise changes of variables

The angular cells and the graph cells need not coincide. Assign
each point to its unique graph cell. The overlap projection maps
the corresponding part of the parameter cell bijectively onto the
graph cell restricted to the same physical region.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

namespace FaceAtlas

variable (H : FaceAtlas Φ P)

def parameters (i : Fin H.n) : Parameters Φ P where
  u := (H.patch i).B
  K := (H.patch i).K
  compact := (H.patch i).compact
  cell := H.cell i
  measurable := H.cell_measurable i
  subset := H.cell_subset i
  inj := (H.patch i).inj.mono (H.cell_subset i)
  regular _ := (H.patch i).smooth
  belongs _ hz := ((H.patch i).regular _ (H.cell_subset i hz)).mono fun _ h => h.2.1

theorem support_cover : (⋃ i, (H.parameters i).support) = face Φ P := by
  refine subset_antisymm (iUnion_subset fun i => (H.parameters i).support_subset) ?_
  intro x hx
  obtain ⟨i,z,hz,he⟩ := H.cell_cover hx
  exact mem_iUnion.mpr ⟨i,z,hz,Φ.injective he⟩

theorem support_disjoint : Pairwise fun i j =>
    Disjoint (H.parameters i).support (H.parameters j).support := by
  intro i j hij
  refine disjoint_left.mpr ?_
  rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,he⟩
  exact hij (H.cell_unique hz hu (congrArg Φ he.symm))

theorem element_eq (C : MetricConnection g) (i : Fin H.n) :
    (H.parameters i).element g = (H.patch i).element g := by
  funext z
  rw [Parameters.element,PlaneMetric.expansion C]
  rfl

theorem mass (hg : Continuous g) {V : Set E3} (hV : MeasurableSet V) :
    (H.area g).real (Subtype.val ⁻¹' V) =
      ∑ i, ∫ u in H.cell i ∩ (H.patch i).B ⁻¹' V, (H.patch i).element g u := by
  have := H.finite_total hg
  have hi : Integrable (V.indicator (1 : E3 → ℝ)) (H.total g) :=
    (integrable_const (1:ℝ)).indicator hV
  have he : ∀ x : face Φ P, V.indicator (1 : E3 → ℝ) x.val =
      (Subtype.val ⁻¹' V).indicator 1 x := fun _ => (indicator_comp_right Subtype.val).symm
  have hh := H.integral_formula hg hi
  simp_rw [he] at hh
  rw [integral_indicator_one (hV.preimage measurable_subtype_coe)] at hh
  rw [hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  let S := H.cell i ∩ (H.patch i).B ⁻¹' V
  have hs : MeasurableSet S := (H.parameters i).sub_measurable hV
  change _ = ∫ u in S, (H.patch i).element g u
  rw [← show H.cell i ∩ S = S from inter_eq_self_of_subset_right inter_subset_left,
    ← setIntegral_indicator hs]
  refine setIntegral_congr_fun (H.cell_measurable i) ?_
  intro z hz
  by_cases h : (H.patch i).B z ∈ V <;> simp [S,indicator,h,hz]

end FaceAtlas

namespace Parameters

variable (A : Parameters Φ P) (H : FaceAtlas Φ P) (i : Fin H.n)

def overlap := A.cell ∩ A.u ⁻¹' (H.parameters i).support

theorem overlap_measurable : MeasurableSet (A.overlap H i) :=
  A.sub_measurable (H.parameters i).support_measurable

theorem overlap_cover : (⋃ i, A.overlap H i) = A.cell := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hi.1
  intro hz
  have hm : A.u z ∈ ⋃ i, (H.parameters i).support := by
    rw [H.support_cover]
    exact A.support_subset ⟨z,hz,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  exact mem_iUnion.mpr ⟨i,hz,hi⟩

theorem overlap_disjoint : Pairwise fun i j => Disjoint (A.overlap H i) (A.overlap H j) :=
  fun _ _ hij => disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp (H.support_disjoint hij) hx.2 hy.2

theorem overlap_point {z : Plane} (hz : z ∈ A.overlap H i) :
    A.coords (H.patch i) z ∈ H.cell i ∧ (H.patch i).B (A.coords (H.patch i) z) = A.u z := by
  obtain ⟨y,hy,he⟩ := hz.2
  change (H.patch i).B y = A.u z at he
  have hh : A.coords (H.patch i) z = y := by
    rw [coords,Function.comp_apply,← he,(H.patch i).project (H.cell_subset i hy)]
  rw [hh]
  exact ⟨hy,he⟩

theorem overlap_inj : InjOn (A.coords (H.patch i)) (A.overlap H i) := by
  intro u hu v hv he
  exact A.inj hu.1 hv.1 (by
    rw [← (A.overlap_point H i hu).2,← (A.overlap_point H i hv).2,he])

theorem overlap_image : A.coords (H.patch i) '' A.overlap H i =
    H.cell i ∩ (H.patch i).B ⁻¹' A.support := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hh := A.overlap_point H i hz
    exact ⟨hh.1,z,hz.1,hh.2.symm⟩
  rintro ⟨hy,z,hz,he⟩
  refine ⟨z,⟨hz,y,hy,he.symm⟩,?_⟩
  rw [coords,Function.comp_apply,he,(H.patch i).project (H.cell_subset i hy)]

variable [BorelSpace X] [LocallyConnectedSpace X] (L : MetricFace C Φ μ P)

include L in
theorem overlap_integral :
    (∫ z in A.overlap H i, A.element g z) =
      ∫ y in H.cell i ∩ (H.patch i).B ⁻¹' A.support, (H.patch i).element g y := by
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
  exact A.change_area (H.patch i) L hz.1 (H.cell_subset i hy) he

include L in
theorem chart_sum : (∫ z in A.cell, A.element g z) =
    ∑ i, ∫ y in H.cell i ∩ (H.patch i).B ⁻¹' A.support, (H.patch i).element g y := by
  calc
    _ = ∫ z in ⋃ i, A.overlap H i, A.element g z := by rw [A.overlap_cover H]
    _ = ∑ i, ∫ z in A.overlap H i, A.element g z := integral_iUnion_fintype
      (A.overlap_measurable H) (A.overlap_disjoint H)
      (fun _ => (A.integrable C).mono_set inter_subset_left)
    _ = _ := Finset.sum_congr rfl fun i _ => A.overlap_integral H i L

include L in
theorem area_support :
    (H.area g).real (Subtype.val ⁻¹' A.support) = ∫ z in A.cell, A.element g z := by
  rw [H.mass C.smooth.continuous A.support_measurable,A.chart_sum H L]

include L in
theorem area_restrict {V : Set E3} (hV : MeasurableSet V) :
    (H.area g).real (Subtype.val ⁻¹' (A.support ∩ V)) =
      ∫ z in A.cell ∩ A.u ⁻¹' V, A.element g z := by
  rw [← A.sub_support hV]
  exact (A.sub V hV).area_support H L

end Parameters

namespace FaceAtlas

variable [BorelSpace X] [LocallyConnectedSpace X] (H J : FaceAtlas Φ P)
variable (L : MetricFace C Φ μ P)

include L in
theorem area_independent : H.area g = J.area g := by
  have := H.finite_area C.smooth.continuous
  have := J.finite_area C.smooth.continuous
  refine Measure.ext fun U hU => (measureReal_eq_measureReal_iff).mp ?_
  let V := Subtype.val '' U
  have hV : MeasurableSet V :=
    (MeasurableEmbedding.subtype_coe (face_closed Φ P).measurableSet).measurableSet_image' hU
  have he : Subtype.val ⁻¹' V = U := Set.preimage_image_eq _ Subtype.val_injective
  let W (i : Fin H.n) : Set (face Φ P) := Subtype.val ⁻¹' ((H.parameters i).support ∩ V)
  have hw : (⋃ i, W i) = U := by
    unfold W
    rw [← preimage_iUnion,← iUnion_inter,H.support_cover,← he]
    ext x
    exact and_iff_right x.property
  have hm (i : Fin H.n) : MeasurableSet (W i) :=
    ((H.parameters i).support_measurable.inter hV).preimage measurable_subtype_coe
  have hd : Pairwise (Function.onFun Disjoint W) := fun _ _ hij =>
    disjoint_left.mpr fun _ h k => disjoint_left.mp (H.support_disjoint hij) h.1 k.1
  calc
    _ = (H.area g).real (Subtype.val ⁻¹' V) := by rw [he]
    _ = ∑ i, ∫ z in H.cell i ∩ (H.patch i).B ⁻¹' V, (H.patch i).element g z :=
      H.mass C.smooth.continuous hV
    _ = ∑ i, (J.area g).real (W i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := (H.parameters i).area_restrict J L hV
      rw [H.element_eq C] at h
      exact h.symm
    _ = _ := by rw [← measureReal_iUnion_fintype hd hm,hw]

end FaceAtlas

end Cut

end StationaryEnds.RiemannianAppendix
