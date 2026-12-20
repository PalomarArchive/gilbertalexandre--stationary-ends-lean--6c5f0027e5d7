module

public import StationaryEnds.RiemannianAppendix.DegreeLocalization

/-!
# Regular values and signed changes of variables
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Sard's theorem for maps of equal dimensions, directly from the
measure estimate for the image of the critical set. -/
theorem regular_ae {S : Set E} {F : E → E}
    (h : ∀ p ∈ S, DifferentiableAt ℝ F p) :
    ∀ᵐ v : E, ∀ p ∈ S, F p = v → (fderiv ℝ F p).det ≠ 0 := by
  let C := {p ∈ S | (fderiv ℝ F p).det = 0}
  have hC : volume (F '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ F) (fun p hp => (h p hp.1).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hp => hp.2)
  rw [ae_iff]
  apply measure_mono_null _ hC
  intro v hv
  simp only [mem_ofPred_eq,not_forall,exists_prop,ne_eq,not_not] at hv
  obtain ⟨p,hp,hv,hd⟩ := hv
  exact ⟨p,⟨hp,hd⟩,hv⟩

theorem regular_interior_ae {S : Set E} {F : E → E}
    (h : ∀ p ∈ S, DifferentiableAt ℝ F p) (hS : volume (frontier S) = 0) :
    ∀ᵐ v : E, ∀ p ∈ S, F p = v → S ∈ 𝓝 p ∧ (fderiv ℝ F p).det ≠ 0 := by
  have hC : volume (F '' (S \ interior S)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun p hp => (h p hp.1).differentiableWithinAt)
      (measure_mono_null (s := S \ interior S) (t := frontier S) (fun _ hp => ⟨subset_closure hp.1,hp.2⟩) hS)
  have he : ∀ᵐ v, v ∉ F '' (S \ interior S) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hC
  filter_upwards [regular_ae h,he] with v hv he' p hp hpv
  refine ⟨mem_interior_iff_mem_nhds.mp ?_,hv _ hp hpv⟩
  by_contra hh
  exact he' ⟨p,⟨hp,hh⟩,hpv⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem point_of_ae {P : E → Prop} (h : ∀ᵐ v, P v) :
    ∃ v : E, ‖v‖ < 1 ∧ P v := by
  by_contra! hn
  have hm := measure_mono_null (s := ball (0:E) 1) (fun v hv =>
    hn v (by simpa [mem_ball] using hv)) (ae_iff.mp h)
  exact (measure_ball_pos volume (0:E) zero_lt_one).ne' hm

private theorem change {G : E → E} {p : E}
    (h : ContDiffAt ℝ 1 G p) (hd : (fderiv ℝ G p).det ≠ 0) :
    (∀ U ∈ 𝓝 p, G '' U ∈ 𝓝 (G p)) ∧
    ∃ V ∈ 𝓝 p, InjOn G V ∧ ∃ e : ℤ, ∀ L : Set E, IsCompact L → L ⊆ V → ∀ r : ℝ,
      (∫ v in L, (r^2-‖G v‖^2) * (fderiv ℝ G v).det) =
        (e : ℝ) * ∫ w in G '' L, r^2-‖w‖^2 := by
  let A := (fderiv ℝ G p).toContinuousLinearEquivOfDetNeZero hd
  have hd' : HasStrictFDerivAt G (A : E →L[ℝ] E) p :=
    h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  let φ := hd'.toOpenPartialHomeomorph G
  have hp : p ∈ φ.source := hd'.mem_toOpenPartialHomeomorph_source
  have hc : ContinuousAt (fun x => (fderiv ℝ G x).det) p :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (h.continuousAt_fderiv one_ne_zero)
  have hs : ∃ e : ℤ, ∀ᶠ x in 𝓝 p,
      (fderiv ℝ G x).det = (e:ℝ) * |(fderiv ℝ G x).det| := by
    rcases hd.lt_or_gt with hn | hn
    · refine ⟨-1,?_⟩
      filter_upwards [hc.eventually (gt_mem_nhds hn)] with x hx
      simp [abs_of_neg (show (fderiv ℝ G x).det < 0 from hx)]
    refine ⟨1,?_⟩
    filter_upwards [hc.eventually (lt_mem_nhds hn)] with x hx
    simp [abs_of_pos (show 0 < (fderiv ℝ G x).det from hx)]
  obtain ⟨e,he⟩ := hs
  refine ⟨fun _ hu => φ.image_mem_nhds hp hu,_,inter_mem
    (φ.open_source.mem_nhds hp) (inter_mem (h.eventually (by simp)) he),
    φ.injOn.mono inter_subset_left,e,?_⟩
  intro L hL hLV r
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hL.measurableSet
    (f' := fderiv ℝ G) (fun v hv =>
      ((hLV hv).2.1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (φ.injOn.mono (hLV.trans inter_subset_left)),← integral_const_mul]
  apply setIntegral_congr_fun hL.measurableSet
  intro v hv
  change _ * (fderiv ℝ G v).det = _
  dsimp only
  nth_rw 1 [(hLV hv).2.2]
  rw [smul_eq_mul]
  ring

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
  {S : Set Y} {μ : Measure Y} {z J : Y → ℝ} {F : Y → E}

theorem cap_of_chart {p : Y} (hp : S ∈ 𝓝 p) (h₀ : F p = 0)
    (φ : OpenPartialHomeomorph Y E) (hpφ : p ∈ φ.source)
    (h : ContDiffAt ℝ 1 (F ∘ φ.symm) (φ p))
    (hd : (fderiv ℝ (F ∘ φ.symm) (φ p)).det ≠ 0)
    (i : ℤ)
    (hc : ∀ K : Set Y, IsCompact K → K ⊆ S → K ⊆ φ.source → ∀ r : ℝ,
      (∫ y in K, (r^2-‖F y‖^2) * (z y * J y) ∂μ) =
        (i:ℝ) * ∫ v in φ '' K,
          (r^2 - ‖F (φ.symm v)‖^2) * (fderiv ℝ (F ∘ φ.symm) v).det) :
    CapChart S μ z J F p := by
  obtain ⟨ho,V,hV,hi,e,he⟩ := change h hd
  have hs := φ.open_source.mem_nhds hpφ
  have hm (K : Set Y) (hK : K ⊆ φ.source) :
      (F ∘ φ.symm) '' (φ '' K) = F '' K := by
    rw [image_image]
    exact image_congr fun y hy => by simp [φ.left_inv (hK hy)]
  constructor
  · intro W hW
    have hw := ho _ (φ.image_mem_nhds hpφ (inter_mem hs hW))
    rw [hm _ inter_subset_left, Function.comp_apply, φ.left_inv hpφ,h₀] at hw
    exact mem_of_superset hw (image_mono inter_subset_right)
  refine ⟨_,inter_mem hp (inter_mem hs ((φ.continuousAt hpφ).preimage_mem_nhds hV)),
    inter_subset_left,?_,i*e,?_⟩
  · intro x hx y hy hxy
    apply φ.injOn hx.2.1 hy.2.1
    exact hi hx.2.2 hy.2.2 (by simpa [φ.left_inv hx.2.1,φ.left_inv hy.2.1] using hxy)
  intro K hK hKU r
  have hKφ : K ⊆ φ.source := fun _ hy => (hKU hy).2.1
  have hKV : φ '' K ⊆ V := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hKU hy).2.2
  rw [hc K hK (hKU.trans inter_subset_left) hKφ r,Int.cast_mul,mul_assoc,
    ← hm K hKφ, ← he _ (hK.image_of_continuousOn (φ.continuousOn.mono hKφ)) hKV]
  rfl

theorem cap_of_det {T : Set E} {p : E} {g : E → E} {y D : E → ℝ}
    (hp : T ∈ 𝓝 p) (h₀ : g p = 0) (h : ContDiffAt ℝ 1 g p)
    (hd : (fderiv ℝ g p).det ≠ 0)
    (hm : ∀ x ∈ T, y x * D x = (fderiv ℝ g x).det) :
    CapChart T volume y D g p := by
  apply cap_of_chart hp h₀ (OpenPartialHomeomorph.refl E) (mem_univ _) h hd 1
  intro K hK hKT _ r
  have hK' : (OpenPartialHomeomorph.refl E) '' K = K := image_id _
  rw [hK',Int.cast_one,one_mul]
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  dsimp only
  rw [hm x (hKT hx)]
  rfl

end StationaryEnds.RiemannianAppendix.Cut.Degree
