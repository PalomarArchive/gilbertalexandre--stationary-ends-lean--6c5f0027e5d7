module

public import StationaryEnds.RiemannianAppendix.AngularMeasure

/-!
# The gradient flow of angular coordinates

A nowhere singular angular parametrization remains transverse to
the normalized flow. Reversing the two angular variables gives
the orientation selected by the exterior time direction.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection Cut.FacePatch

namespace Cut.Angles

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

variable (A : Angles Φ P) (B : MetricFace C Φ μ P) (c : ℝ)

def enter (x : E3) := (A.u (splitL x).2,c * (splitL x).1)

def sweep (x : E3) := B.F.Y.map (A.enter c x)

theorem smooth_sweep : ContDiff ℝ 2 (A.sweep B c) := by
  refine (B.F.Y.smooth.of_le (by simp)).comp ?_
  exact (A.smooth.comp splitL.contDiff.snd).prodMk (contDiff_const.mul splitL.contDiff.fst)

theorem enter_deriv (x : E3) :
    HasFDerivAt (A.enter c)
      ((((fderiv ℝ A.u (splitL x).2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).prod
        (c • (ContinuousLinearMap.fst ℝ ℝ Plane))).comp splitL.toContinuousLinearMap) x := by
  have hb := A.smooth.differentiable (by norm_num) (splitL x).2
  exact ((hb.hasFDerivAt.comp (splitL x) (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt).prodMk
    ((ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.const_mul c)).comp x splitL.hasFDerivAt

theorem sweep_deriv (x v : E3) :
    fderiv ℝ (A.sweep B c) x v =
      B.F.Y.spaceD (A.u (splitL x).2) (c * (splitL x).1)
        (fderiv ℝ A.u (splitL x).2 (splitL v).2 + (c * (splitL v).1) • B.F.V (A.u (splitL x).2)) := by
  have hs := B.F.Y.smooth.differentiable (by simp) (A.enter c x)
  rw [show A.sweep B c = B.F.Y.map ∘ A.enter c from rfl,
    (hs.hasFDerivAt.comp x (A.enter_deriv c x)).fderiv]
  change fderiv ℝ B.F.Y.map (A.enter c x)
    (fderiv ℝ A.u (splitL x).2 (splitL v).2,c * (splitL v).1) = _
  rw [enter,B.F.Y.full,map_add,map_smul,B.F.Y.carry B.F.smooth]

variable [BorelSpace X] [LocallyConnectedSpace X]

include B in
theorem in_strip (z : Plane) : A.u z ∈ T.strip Φ := by
  simpa using GradientFlow.face_strip (Φ := Φ) B.scale B.regular
    (P.frontier_subset (T.closed B.scale) (A.mem z))

include B in
theorem tangent (z v : Plane) :
    fderiv ℝ (T.pull Φ) (A.u z) (fderiv ℝ A.u z v) = 0 := by
  have he : T.pull Φ ∘ A.u =ᶠ[𝓝 z] fun _ => T.t :=
    Eventually.of_forall fun u => T.boundary B.scale (P.frontier_subset (T.closed B.scale) (A.mem u))
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((B.F.regular _ (A.in_strip B z)).differentiableAt (by simp))
    (A.smooth.differentiable (by norm_num) z),fderiv_const_apply] at h
  exact DFunLike.congr_fun h v

theorem sweep_ker (hc : c ≠ 0) (x v : E3) (h : fderiv ℝ (A.sweep B c) x v = 0) :
    v = 0 := by
  let z := (splitL x).2
  let t := c * (splitL x).1
  let u := fderiv ℝ A.u z (splitL v).2 + (c * (splitL v).1) • B.F.V (A.u z)
  rw [A.sweep_deriv] at h
  have he : u = 0 := by
    have he := DFunLike.congr_fun (B.F.Y.spaceD_compose B.F.smooth (A.u z) t (-t)) u
    change B.F.Y.spaceD (A.u z) t u = 0 at h
    rw [add_neg_cancel,B.F.Y.spaceD_zero,ContinuousLinearMap.comp_apply,h,map_zero] at he
    exact he
  have hs := A.in_strip B z
  have hp := B.F.positive _ hs
  have ht := congrArg (fderiv ℝ (T.pull Φ) (A.u z)) he
  unfold u at ht he
  rw [map_zero,map_add,A.tangent B,map_smul,(B.F.agree _ hs).self_of_nhds,
    C.normalized_speed hp,smul_eq_mul,mul_one,zero_add] at ht
  rw [ht,zero_smul,add_zero] at he
  apply splitL.injective
  rw [map_zero]
  exact Prod.ext (mul_eq_zero.mp ht |>.resolve_left hc)
    (A.immersion z (he.trans (map_zero _).symm))

theorem sweep_det (hc : c ≠ 0) (x : E3) : (fderiv ℝ (A.sweep B c) x).det ≠ 0 := by
  let L := (fderiv ℝ (A.sweep B c) x).toLinearMap
  exact ((LinearMap.isUnit_iff_isUnit_det L).mp ((LinearMap.isUnit_iff_ker_eq_bot L).mpr
    (LinearMap.ker_eq_bot'.mpr (A.sweep_ker B c hc x)))).ne_zero

theorem sign_constant (hc : c ≠ 0) :
    (∀ x, 0 < (fderiv ℝ (A.sweep B c) x).det) ∨
      ∀ x, (fderiv ℝ (A.sweep B c) x).det < 0 := by
  refine or_iff_not_imp_left.mpr ?_
  intro h
  push Not at h
  obtain ⟨x,hx⟩ := h
  intro y
  by_contra! hy
  have hcont : Continuous fun x => (fderiv ℝ (A.sweep B c) x).det :=
    ContinuousLinearMap.continuous_det.comp
      ((A.smooth_sweep B c).continuous_fderiv (by norm_num))
  obtain ⟨z,hz⟩ := intermediate_value_univ x y hcont (show (0:ℝ) ∈ _ from ⟨hx,hy⟩)
  exact A.sweep_det B c hc z hz

def reverse : Angles Φ P where
  u := A.u ∘ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  smooth := A.smooth.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  immersion z := by
    let E := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    rw [fderiv_comp z (A.smooth.differentiable (by norm_num) _) (E.differentiable _),
      E.hasFDerivAt.fderiv]
    exact (A.immersion _).comp E.injective
  fibers z w := by
    rw [Function.comp_apply,Function.comp_apply,A.fibers]
    exact ⟨fun h => congrArg Prod.swap h,fun h => congrArg Prod.swap h⟩
  image := by
    rw [← Function.comp_assoc,Set.range_comp,Set.range_eq_univ.mpr
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).surjective,image_univ,A.image]

def reflect : E3 ≃L[ℝ] E3 :=
  splitL.trans (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans splitL.symm)

theorem split_reflect (x : E3) : splitL (reflect x) = ((splitL x).1,(splitL x).2.swap) :=
  splitL.apply_symm_apply _

theorem reflect_det : reflect.toContinuousLinearMap.det = -1 := by
  have he₀ : reflect (axes 0) = axes 0 := by
    apply splitL.injective
    rw [split_reflect,split_zero]
    rfl
  have he₁ : reflect (axes 1) = axes 2 := by
    apply splitL.injective
    rw [split_reflect,split_one,split_two]
    rfl
  have he₂ : reflect (axes 2) = axes 1 := by
    apply splitL.injective
    rw [split_reflect,split_one,split_two]
    rfl
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix axes,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,he₀,he₁,he₂,
    Module.Basis.repr_self]

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem reverse_sweep : A.reverse.sweep B c = A.sweep B c ∘ reflect := by
  funext x
  simp only [Function.comp_apply,sweep,enter,split_reflect]
  rfl

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem reverse_det (x : E3) :
    (fderiv ℝ (A.reverse.sweep B c) x).det = -(fderiv ℝ (A.sweep B c) (reflect x)).det := by
  rw [A.reverse_sweep,fderiv_comp x ((A.smooth_sweep B c).differentiable (by norm_num) _)
    (reflect.differentiable x),reflect.hasFDerivAt.fderiv]
  change LinearMap.det (_ ∘ₗ reflect.toContinuousLinearMap.toLinearMap) = _
  rw [LinearMap.det_comp,show LinearMap.det reflect.toContinuousLinearMap.toLinearMap =
    -1 from reflect_det,mul_neg_one]

include A in
theorem orient (hc : c ≠ 0) :
    ∃ Y : Angles Φ P, ∀ x, 0 < (fderiv ℝ (Y.sweep B c) x).det := by
  rcases A.sign_constant B c hc with h|h
  · exact ⟨A,h⟩
  exact ⟨A.reverse,fun x => by rw [A.reverse_det]; exact neg_pos.mpr (h _)⟩

end Cut.Angles

end StationaryEnds.RiemannianAppendix
