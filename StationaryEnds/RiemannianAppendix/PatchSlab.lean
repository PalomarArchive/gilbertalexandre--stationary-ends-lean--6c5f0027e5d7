module

public import StationaryEnds.RiemannianAppendix.TruncatedTube

/-!
# Weighted integration over a truncated patch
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

def GradientFlow.avg (d : ℝ) (x : X) := ∫ t in Icc (-d) d, F.J x t

variable (hR : 0 < R) (hw : 0 < w)
include hR hw

theorem GradientFlow.foot_face {x : X} (hx : x ∈ F.toFlow.tube P) :
    Φ.symm (F.foot x) ∈ FaceAtlas.face Φ P := by
  change Φ (Φ.symm _) ∈ frontier _
  rw [Φ.apply_symm_apply]
  exact ((F.tube_iff hR hw).mp hx).2

theorem GradientFlow.lift_continuous {f : E3 → ℝ} (hf : ContinuousOn f (FaceAtlas.face Φ P)) :
    ContinuousOn (fun x => f (Φ.symm (F.foot x))) (F.toFlow.tube P) :=
  hf.comp (Φ.symm.continuous.comp F.foot_continuous).continuousOn (fun _ => F.foot_face hR hw)

namespace FacePatch

variable (B : FacePatch Φ P) [IsFiniteMeasureOnCompacts μ]

theorem slab_integral (h : Physical μ Φ g) (hd : d ≤ width w) {U : Set Plane}
    (hU : U ⊆ B.K) (hm : MeasurableSet U)
    {f : E3 → ℝ} (hf : ContinuousOn f (FaceAtlas.face Φ P))
    (hn : ∀ x ∈ FaceAtlas.face Φ P, 0 ≤ f x) :
    (∫ x in B.slab F d U, f (Φ.symm (F.foot x)) ∂μ) / R^3 =
      ∫ u in U, B.element g u * (F.avg d (Φ (B.B u)) * f (B.B u)) := by
  let I := Icc (-d) d
  let Z := splitL ⁻¹' (I ×ˢ U)
  let W := fun z : ℝ × Plane => B.weight F z * f (B.B z.2)
  have hz : MeasurableSet Z := (measurableSet_Icc.prod hm).preimage splitL.continuous.measurable
  have hsub : B.slab F d U ⊆ F.toFlow.tube P := by
    rintro _ ⟨z,hh,rfl⟩
    rw [Function.comp_apply,B.sweep_apply F]
    exact F.slab_subset hd ⟨((splitL z).1,Φ (B.B (splitL z).2)),⟨hh.1,B.face (hU hh.2)⟩,rfl⟩
  have hz' := B.slab_measurable F hR hw hd hU hm
  have hpos' : 0 ≤ᵐ[μ.restrict (B.slab F d U)] fun x => f (Φ.symm (F.foot x)) :=
    (ae_restrict_mem hz').mono fun _ hx => hn _ (F.foot_face hR hw (hsub hx))
  have hv := h.lintegral_exp hz ((B.sweep_inj F hR hw hU).mono
    (preimage_mono (prod_mono_left (Icc_subset_Icc (neg_le_neg hd) hd))))
    (fun x => ENNReal.ofReal (f (Φ.symm (F.foot x))))
    (fun _ hh => (B.sweep_deriv F (hU hh.2)).differentiableAt)
  have he : (∫⁻ x in B.slab F d U, ENNReal.ofReal (f (Φ.symm (F.foot x))) ∂μ) =
      ∫⁻ z in Z, ENNReal.ofReal (R^3 * W (splitL z)) := by
    rw [slab,hv]
    refine setLIntegral_congr_fun hz ?_
    intro z hh
    dsimp only [W]
    rw [B.sweep_density F hR hw (hU hh.2),B.slab_retract F hR hw hd ⟨hh.1,hU hh.2⟩,
      ← mul_assoc (R^3) (B.weight F (splitL z)),ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hR.le _)
        (B.weight_nonneg F hR hw (hU hh.2)))]
    rfl
  have hc : ContinuousOn W (I ×ˢ B.K) := by
    refine (B.weight_continuous F hR hw I).mul (hf.comp (f := fun z : ℝ × Plane => B.B z.2) ?_ ?_)
    · exact fun z hz => ((B.smooth hz.2).continuousAt.comp continuousAt_snd).continuousWithinAt
    · exact fun _ h' => B.face h'.2
  have hu : ContinuousOn (W ∘ splitL) Z :=
    hc.comp splitL.continuous.continuousOn (fun _ hh => ⟨hh.1,hU hh.2⟩)
  have hpos : 0 ≤ᵐ[volume.restrict Z] fun z => R^3 * W (splitL z) :=
    (ae_restrict_mem hz).mono fun _ hh => mul_nonneg (pow_nonneg hR.le _)
      (mul_nonneg (B.weight_nonneg F hR hw (hU hh.2)) (hn _ (B.face (hU hh.2))))
  have hi : IntegrableOn W (I ×ˢ U) :=
    (hc.integrableOn_compact (isCompact_Icc.prod B.compact)).mono_set (prod_mono_right hU)
  have hi' : Integrable W ((volume.restrict I).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    exact hi
  rw [integral_eq_lintegral_of_nonneg_ae hpos'
    (((F.lift_continuous hR hw hf).mono hsub).aestronglyMeasurable hz'),he,
    ← integral_eq_lintegral_of_nonneg_ae hpos
    ((continuousOn_const.mul hu).aestronglyMeasurable hz),integral_const_mul,
    split_volume.setIntegral_preimage_emb splitM.measurableEmbedding W (I ×ˢ U)]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hR.ne')]
  change (∫ z in I ×ˢ U, W z ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict, integral_prod_symm _ hi']
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [W,weight,integral_mul_const,integral_const_mul,GradientFlow.avg,I,mul_assoc]

end FacePatch

end Cut

end StationaryEnds.RiemannianAppendix
