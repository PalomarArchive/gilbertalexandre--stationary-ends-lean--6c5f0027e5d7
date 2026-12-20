module

public import StationaryEnds.RiemannianAppendix.NormalPlane

/-!
# A signed normal chart on every face

The source is precisely the open graph over the disk interior.
The determinant and the induced area use the same coordinates.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace

namespace Cut.Disk

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable (Y : Disk Φ P) (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)
variable (p : FaceAtlas.face Φ P)

def imagePoint (v : Degree.E2) : FaceAtlas.face Φ P := by
  classical
  exact if h : planar v ∈ Y.K then ⟨Y.B (planar v),Y.in_face h⟩ else p

theorem imagePoint_eq {v : Degree.E2} (hv : planar v ∈ Y.K) :
    (Y.imagePoint p v).val = Y.B (planar v) := by
  simp [imagePoint,hv]

def chart : OpenPartialHomeomorph (FaceAtlas.face Φ P) Degree.E2 where
  toFun x := planar.symm (Y.p x.val)
  invFun := Y.imagePoint p
  source := Y.region
  target := planar ⁻¹' interior Y.K
  map_source' x hx := by
    simpa using (Y.mem hx).1
  map_target' v hv := by
    have hv' : planar v ∈ interior Y.K := hv
    exact ⟨planar v,hv',(Y.imagePoint_eq p (interior_subset hv')).symm⟩
  left_inv' x hx := by
    have h := Y.mem hx
    ext1
    rw [Y.imagePoint_eq p (by simpa using interior_subset h.1),ContinuousLinearEquiv.apply_symm_apply]
    exact h.2
  right_inv' v hv := by
    have hv' : planar v ∈ interior Y.K := hv
    rw [Y.imagePoint_eq p (interior_subset hv'),
      Y.toFacePatch.project (interior_subset hv'),ContinuousLinearEquiv.symm_apply_apply]
  open_source := Y.region_open
  open_target := isOpen_interior.preimage planar.continuous
  continuousOn_toFun :=
    (planar.symm.continuous.comp (Y.p.continuous.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    have hh : ContinuousOn (Y.B ∘ planar) (planar ⁻¹' interior Y.K) := by
      intro v hv
      have hv' : planar v ∈ interior Y.K := hv
      exact ((Y.toFacePatch.smooth (interior_subset hv')).continuousAt.comp
        planar.continuous.continuousAt).continuousWithinAt
    exact hh.congr fun v hv => Y.imagePoint_eq p
      (interior_subset (show planar v ∈ interior Y.K from hv))

theorem coordinate_near {v : Degree.E2} (hv : v ∈ (Y.chart p).target) :
    (fun z => ((Y.chart p).symm z).val) =ᶠ[𝓝 v] Y.B ∘ planar := by
  filter_upwards [(Y.chart p).open_target.mem_nhds hv] with z hz
  exact Y.imagePoint_eq p (interior_subset (show planar z ∈ interior Y.K from hz))


theorem planar_image {V : Set (FaceAtlas.face Φ P)} (hs : V ⊆ Y.region) :
    planar '' ((Y.chart p) '' V) = Y.K ∩ Y.B ⁻¹' (Subtype.val '' V) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have h := Y.mem (hs hx)
    change planar (planar.symm (Y.p x.val)) ∈ _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨interior_subset h.1,x,hx,h.2.symm⟩
  rintro ⟨hz,x,hx,h⟩
  refine ⟨(Y.chart p) x,⟨x,hx,rfl⟩,?_⟩
  change planar (planar.symm (Y.p x.val)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,h,Y.toFacePatch.project hz]

variable [BorelSpace X] [LocallyConnectedSpace X] [ProperSpace X] [PreconnectedSpace X]

include B

theorem normal_regularity {v : Degree.E2} (hv : v ∈ (Y.chart p).target) :
    ContDiffAt ℝ 1 (fun z => normal (T.pull Φ) ((Y.chart p).symm z).val) v := by
  have hz : planar v ∈ Y.K := interior_subset (show planar v ∈ interior Y.K from hv)
  have hn := (FaceAtlas.embedded B).smooth (Y.in_face hz)
  exact ((hn.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).comp v
    ((Y.toFacePatch.smooth hz).comp v planar.contDiff.contDiffAt)).congr_of_eventuallyEq
    ((Y.coordinate_near p hv).fun_comp (normal (T.pull Φ)))


variable (Q : E3 ≃ₗᵢ[ℝ] E3)

theorem normal_det {v : Degree.E2} (hv : v ∈ (Y.chart p).target) :
    let N := normal (T.pull Φ)
    (fderiv ℝ (fun z => Degree.plane (Q (N ((Y.chart p).symm z).val))) v).det =
      polarity Q * Y.signed N (planar v) * (Q (N (Y.B (planar v))) 2 * gauss N (Y.B (planar v))) := by
  let N := normal (T.pull Φ)
  have hz : planar v ∈ Y.K := interior_subset (show planar v ∈ interior Y.K from hv)
  have hn := (FaceAtlas.embedded B).smooth (Y.in_face hz)
  have hd := (Q.toContinuousLinearEquiv.hasFDerivAt).comp (planar v)
    (((hn.differentiableAt (by simp)).hasFDerivAt).comp (planar v)
    (((Y.toFacePatch.smooth hz).differentiableAt one_ne_zero).hasFDerivAt))
  have he : (fun z => Degree.plane (Q (N ((Y.chart p).symm z).val))) =ᶠ[𝓝 v]
      fun z => Degree.plane ((Q.toContinuousLinearEquiv ∘ N ∘ Y.B) (planar z)) :=
    (Y.coordinate_near p hv).fun_comp (fun x => Degree.plane (Q (N x)))
  dsimp only
  rw [he.fderiv_eq,projected_deriv hd.differentiableAt,hd.fderiv]
  exact (FaceAtlas.embedded B).projected_jacobian Q (Y.in_face hz)
    (Y.tangent B hz (1,0)) (Y.tangent B hz (0,1))


theorem normal_integral {V : Set (FaceAtlas.face Φ P)} (hV : IsCompact V) (hs : V ⊆ Y.region)
    (h : FaceAtlas.face Φ P → ℝ) (hh : Continuous h)
    {e d : ℤ} (he : ∀ z ∈ Y.K,
      |Y.signed (normal (T.pull Φ)) z| = e * Y.signed (normal (T.pull Φ)) z)
    (hd : (d:ℝ) = polarity Q) :
    let N := normal (T.pull Φ)
    (∫ y in V, h y * (Q (N y.val) 2 * gauss N y.val) ∂A.euclidean) =
      ((e*d:ℤ):ℝ) * ∫ v in (Y.chart p) '' V, h ((Y.chart p).symm v) *
        (fderiv ℝ (fun z => Degree.plane (Q (N ((Y.chart p).symm z).val))) v).det := by
  let N := normal (T.pull Φ)
  let H := Function.extend Subtype.val h (fun _ => h p)
  have hext (x : FaceAtlas.face Φ P) : H x.val = h x :=
    Subtype.val_injective.extend_apply _ _ _
  let f := fun y => H y * (Q (N y) 2 * gauss N y)
  have hf : ContinuousOn f (FaceAtlas.face Φ P) := by
    rw [continuousOn_iff_continuous_domRestrict]
    simp only [domRestrict_def,f,hext]
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hc := FaceAtlas.embedded B
    have hn := (hc.smooth x.property).continuousAt.comp
      (continuous_subtype_val.continuousAt (x := x))

    exact hh.continuousAt.mul (((EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).continuous.continuousAt.comp
      (Q.continuous.continuousAt.comp hn)).mul
      ((hc.gauss_smooth x.property).continuousAt.comp continuous_subtype_val.continuousAt))
  have ht := Y.integral_restrict A B hV.measurableSet hs hf
  rw [← Y.planar_image p hs,planar_volume.setIntegral_image_emb
    planar.toHomeomorph.toMeasurableEquiv.measurableEmbedding] at ht
  have hm : MeasurableSet ((Y.chart p) '' V) :=
    (hV.image_of_continuousOn ((Y.chart p).continuousOn.mono hs)).measurableSet
  dsimp only
  simp_rw [← hext]
  refine ht.trans ?_
  rw [← integral_const_mul,Int.cast_mul,hd]
  refine setIntegral_congr_fun hm ?_
  intro v hv
  have hv' : v ∈ (Y.chart p).target := by
    obtain ⟨x,hx,rfl⟩ := hv
    exact (Y.chart p).map_source (hs hx)
  have hz : planar v ∈ Y.K := interior_subset (show planar v ∈ interior Y.K from hv')
  dsimp only [f,N]
  rw [Y.normal_det B p Q hv',he _ hz]
  have heq : ((Y.chart p).symm v).val = Y.B (planar v) := Y.imagePoint_eq p hz
  rw [heq]
  linear_combination - (e:ℝ) * Y.signed (normal (T.pull Φ)) (planar v) * H (Y.B (planar v)) *
    Q (normal (T.pull Φ) (Y.B (planar v))) 2 * gauss (normal (T.pull Φ)) (Y.B (planar v)) *
    polarity_sq Q

end Cut.Disk



namespace Cut.FaceAtlas

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)
variable [ProperSpace X] [PreconnectedSpace X]

include B

theorem normal_charts : NormalCharts (face Φ P) (normal (T.pull Φ)) A.euclidean := by
  intro p
  obtain ⟨Y,hY⟩ := B.F.disk B.scale B.regular p.property
  refine ⟨Y.chart p,hY,fun _ hv => Y.normal_regularity B p hv,?_⟩
  intro Q
  obtain ⟨e,he⟩ := Y.orientation B
  obtain ⟨d,hd⟩ := integer_polarity Q
  exact ⟨e*d,fun _ hV hs h hh => Y.normal_integral A B p Q hV hs h hh he hd⟩

end Cut.FaceAtlas

end StationaryEnds.RiemannianAppendix
