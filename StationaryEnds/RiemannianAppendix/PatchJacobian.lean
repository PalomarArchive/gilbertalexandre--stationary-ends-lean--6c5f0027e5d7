module

public import StationaryEnds.RiemannianAppendix.FacePatch

/-!
# The Jacobian in a face patch

Split a Euclidean input into time and the two surface parameters.
Commutation of the autonomous vector field with its flow factors
the full Jacobian into a volume distortion and the three initial
columns. The normal column in the Gram determinant is orthogonal to
the parameter derivatives, giving the induced Riemannian area.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

namespace FacePatch

def splitM : E3 ≃ᵐ ℝ × Plane :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

def splitL : E3 ≃L[ℝ] ℝ × Plane :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := splitM.toEquiv
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem split_volume : MeasurePreserving splitL := by
  change MeasurePreserving splitM
  exact ((MeasurePreserving.id (μ := volume)).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

theorem split_apply (x : E3) : splitL x = (x 0,x 1,x 2) := rfl


theorem split_zero : splitL (axes 0) = (1,0) := by
  simp [split_apply,axes]

theorem split_one : splitL (axes 1) = (0,1,0) := by
  simp [split_apply,axes]

theorem split_two : splitL (axes 2) = (0,0,1) := by
  simp [split_apply,axes]

end FacePatch
end Cut

namespace Evolutions.FullFlow

variable {V : E3 → E3} (Y : FullFlow V)

theorem carry (hV : ContDiff ℝ ∞ V) (x : E3) (s : ℝ) :
    Y.spaceD x s (V x) = V (Y.map (x,s)) := by
  have hd := ((Y.slice_smooth s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (Y.solve x 0)
  have hh := (Y.solve x (0+s)).comp_add_const 0 s
  simp only [Y.zero,Function.comp_def,slice,Y.compose hV,zero_add] at hd hh
  exact hd.unique hh

theorem full (x u : E3) (s t : ℝ) : fderiv ℝ Y.map (x,s) (u,t) =
    Y.spaceD x s u + t • V (Y.map (x,s)) := by
  have ht := (Y.smooth.differentiable (by simp) (x,s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s x).prodMk (hasDerivAt_id' s))
  have he : fderiv ℝ Y.map (x,s) (0,1) = V (Y.map (x,s)) := ht.unique (Y.solve x s)
  rw [show (u,t) = (u,(0:ℝ)) + t • ((0:E3),(1:ℝ)) by ext <;> simp,
    map_add,map_smul,he,Y.spaceD_apply]

end Evolutions.FullFlow


namespace Cut.FacePatch

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} (B : FacePatch Φ P) (F : GradientFlow C Φ T)

def enter (z : E3) := (B.B (splitL z).2,(splitL z).1)

def sweep (z : E3) := F.Y.map (B.enter z)

def column (u : Plane) : E3 →L[ℝ] E3 :=
  ((fderiv ℝ B.B u).comp ((ContinuousLinearMap.snd ℝ ℝ Plane).comp
    splitL.toContinuousLinearMap)) +
    ((ContinuousLinearMap.fst ℝ ℝ Plane).comp splitL.toContinuousLinearMap).smulRight (F.V (B.B u))

theorem column_apply (u : Plane) (v : E3) :
    B.column F u v = fderiv ℝ B.B u (splitL v).2 + (splitL v).1 • F.V (B.B u) := rfl

theorem column_zero (u : Plane) : B.column F u (axes 0) = F.V (B.B u) := by
  rw [column_apply,split_zero]
  simp

theorem column_one (u : Plane) : B.column F u (axes 1) = fderiv ℝ B.B u (1,0) := by
  rw [column_apply,split_one]
  simp


theorem column_two (u : Plane) : B.column F u (axes 2) = fderiv ℝ B.B u (0,1) := by
  rw [column_apply,split_two]
  simp

theorem enter_deriv {z : E3} (hz : (splitL z).2 ∈ B.K) :
    HasFDerivAt B.enter
      ((((fderiv ℝ B.B (splitL z).2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).prod
        (ContinuousLinearMap.fst ℝ ℝ Plane)).comp splitL.toContinuousLinearMap) z := by
  have hb := (B.smooth hz).differentiableAt one_ne_zero
  exact ((hb.hasFDerivAt.comp (splitL z) (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt).prodMk
    (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt).comp z splitL.hasFDerivAt

theorem sweep_deriv {z : E3} (hz : (splitL z).2 ∈ B.K) :
    HasFDerivAt (B.sweep F)
      ((F.Y.spaceD (B.B (splitL z).2) (splitL z).1).comp (B.column F (splitL z).2)) z := by
  have hs := F.Y.smooth.differentiable (by simp) (B.enter z)
  refine (hs.hasFDerivAt.comp z (B.enter_deriv hz)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  change fderiv ℝ F.Y.map (B.enter z)
    (fderiv ℝ B.B (splitL z).2 (splitL v).2,(splitL v).1) = _
  rw [enter,F.Y.full,ContinuousLinearMap.comp_apply,column_apply,map_add,map_smul,F.Y.carry F.smooth]

def du (u : Plane) := fderiv ℝ B.B u (1,0)
def dv (u : Plane) := fderiv ℝ B.B u (0,1)

def gram2 (g : E3 → Bil3) (u : Plane) :=
  g (B.B u) (B.du u) (B.du u) * g (B.B u) (B.dv u) (B.dv u) -
    g (B.B u) (B.du u) (B.dv u) ^ 2

def element (g : E3 → Bil3) (u : Plane) := √(B.gram2 g u) / R^2

theorem element_nonneg (g : E3 → Bil3) (u : Plane) : 0 ≤ B.element g u := by
  unfold element
  positivity

theorem element_continuous (hg : Continuous g) : ContinuousOn (B.element g) B.K := by
  intro u hu
  have hd := (B.smooth hu).continuousAt_fderiv one_ne_zero
  have hc := hg.continuousAt.comp (B.smooth hu).continuousAt
  have ha : ContinuousAt B.du u := hd.clm_apply continuousAt_const
  have hb : ContinuousAt B.dv u := hd.clm_apply continuousAt_const
  exact (((((hc.clm_apply ha).clm_apply ha).mul
    ((hc.clm_apply hb).clm_apply hb)).sub
      (((hc.clm_apply ha).clm_apply hb).pow 2)).sqrt.div_const _).continuousWithinAt

variable [BorelSpace X] [LocallyConnectedSpace X] (hR : 0 < R) (hw : 0 < w)
include hR hw

theorem strip {u : Plane} (hu : u ∈ B.K) : B.B u ∈ T.strip Φ := by
  simpa using GradientFlow.face_strip (Φ := Φ) hR hw
    (P.frontier_subset (T.closed hR) (B.face hu))

include F

theorem tangent {u : Plane} (hu : u ∈ B.K) (v : Plane) :
    fderiv ℝ (T.pull Φ) (B.B u) (fderiv ℝ B.B u v) = 0 := by
  have he : T.pull Φ ∘ B.B =ᶠ[𝓝 u] fun _ => T.t :=
    (B.regular u hu).mono fun _ h => T.boundary hR (P.frontier_subset (T.closed hR) h.2.1)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u ((F.regular _ (B.strip hR hw hu)).differentiableAt (by simp))
    ((B.smooth hu).differentiableAt one_ne_zero),fderiv_const_apply] at h
  exact DFunLike.congr_fun h v

theorem perp {u : Plane} (hu : u ∈ B.K) (v : Plane) :
    g (B.B u) (F.V (B.B u)) (fderiv ℝ B.B u v) = 0 := by
  rw [(F.agree _ (B.strip hR hw hu)).eq_of_nhds,normalized,map_smul,smul_apply,
    C.gradient_pair,B.tangent F hR hw hu,smul_zero]

theorem normal_length {u : Plane} (hu : u ∈ B.K) :
    g (B.B u) (F.V (B.B u)) (F.V (B.B u)) =
      (C.gradientSq (T.pull Φ) (B.B u))⁻¹ := by
  have hp := F.positive _ (B.strip hR hw hu)
  rw [(F.agree _ (B.strip hR hw hu)).eq_of_nhds]
  nth_rw 1 [normalized]
  rw [map_smul,smul_apply,smul_eq_mul,C.gradient_pair,C.normalized_speed hp,mul_one]

theorem gram_det {u : Plane} (hu : u ∈ B.K) :
    (gram ((g (B.B u)).bilinearComp (B.column F u) (B.column F u))).det =
      (C.gradientSq (T.pull Φ) (B.B u))⁻¹ * B.gram2 g u := by
  have h₁ := B.perp F hR hw hu (1,0)
  have h₂ := B.perp F hR hw hu (0,1)
  rw [Matrix.det_fin_three]
  simp only [gram,Matrix.of_apply,ContinuousLinearMap.bilinearComp_apply,
    B.column_zero,B.column_one,B.column_two,h₁,h₂,B.normal_length F hR hw hu,
    gram2,du,dv,C.symm (B.B u) (fderiv ℝ B.B u (0,1)) (fderiv ℝ B.B u (1,0))]
  ring

theorem column_density {u : Plane} (hu : u ∈ B.K) :
    |(B.column F u).det| * density (g (B.B u)) =
      R^3 * B.element g u / T.q (Φ (B.B u)) := by
  have hs := B.strip hR hw hu
  have hp := F.positive _ hs
  have h := density_pull (g (B.B u)) zero_lt_one (B.column F u)
  simp only [one_pow,inv_one,one_smul,one_mul] at h
  rw [← h,density,B.gram_det F hR hw hu,Real.sqrt_mul (inv_nonneg.mpr hp.le),
    Real.sqrt_inv,F.grad _ hs,element]
  have hq := Real.sqrt_pos.mpr hp
  field_simp

theorem sweep_density {z : E3} (hz : (splitL z).2 ∈ B.K) :
    |(fderiv ℝ (B.sweep F) z).det| * density (g (B.sweep F z)) =
      R^3 * (B.element g (splitL z).2 * F.J (Φ (B.B (splitL z).2)) (splitL z).1) := by
  have he := B.column_density F hR hw hz
  have hp := Evolutions.FullFlow.density_pos C (B.B (splitL z).2)
  have hq := F.q_positive _ (B.strip hR hw hz)
  rw [(B.sweep_deriv F hz).fderiv,abs_det_comp,GradientFlow.J,
    Homeomorph.symm_apply_apply,Evolutions.FullFlow.volumeJac]
  unfold sweep enter
  field_simp at he ⊢
  rw [← he]

omit [BorelSpace X] [LocallyConnectedSpace X] hR hw in
theorem sweep_apply (z : E3) :
    Φ (B.sweep F z) = F.toFlow.H (splitL z).1 (Φ (B.B (splitL z).2)) := by
  change Φ (F.Y.map _) = Φ (F.Y.map _)
  rw [Φ.symm_apply_apply]
  rfl

theorem sweep_inj {U : Set Plane} (hU : U ⊆ B.K) :
    InjOn (B.sweep F) (splitL ⁻¹' (Icc (-width w) (width w) ×ˢ U)) := by
  intro z hz v hv he
  have h := congrArg Φ he
  rw [B.sweep_apply F,B.sweep_apply F] at h
  have hi := F.toFlow.injection hw hR
    (P.frontier_subset (T.closed hR) (B.face (hU hz.2)))
    (P.frontier_subset (T.closed hR) (B.face (hU hv.2)))
    (abs_le.mpr hz.1) (abs_le.mpr hv.1) h
  exact splitL.injective (Prod.ext hi.1 (B.inj (hU hz.2) (hU hv.2) (Φ.injective hi.2)))

end Cut.FacePatch

end StationaryEnds.RiemannianAppendix
