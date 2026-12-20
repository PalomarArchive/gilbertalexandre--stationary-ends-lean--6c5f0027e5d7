module

public import StationaryEnds.RiemannianAppendix.PatchJacobian
public import StationaryEnds.RiemannianAppendix.PhysicalIntegration

/-!
# Integration in each collar patch

Use injectivity of the regular flow on the whole band. The Jacobian
factorization and Fubini's theorem give the physical tube volume as
the integral of the time average against induced area, for any
measurable part of a patch.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ENNReal
open Blowdown

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} (B : FacePatch Φ P) (F : GradientFlow C Φ T)

def GradientFlow.thickness (x : X) := ∫ t in Icc (-width w) (width w), F.J x t

namespace FacePatch

def swept (U : Set Plane) :=
  (Φ ∘ B.sweep F) '' (splitL ⁻¹' (Icc (-width w) (width w) ×ˢ U))

def weight (z : ℝ × Plane) :=
  B.element g z.2 * F.J (Φ (B.B z.2)) z.1

variable [BorelSpace X] [LocallyConnectedSpace X] (hR : 0 < R) (hw : 0 < w)
include hR hw


theorem swept_measurable {U : Set Plane} (hU : U ⊆ B.K) (hm : MeasurableSet U) :
    MeasurableSet (B.swept F U) := by
  refine ((measurableSet_Icc.prod hm).preimage splitL.continuous.measurable).image_of_continuousOn_injOn
    ?_ (Φ.injective.comp_injOn (B.sweep_inj F hR hw hU))
  exact fun _ hz => (Φ.continuous.continuousAt.comp
    (B.sweep_deriv F (hU hz.2)).continuousAt).continuousWithinAt

theorem weight_nonneg {z : ℝ × Plane} (hz : z.2 ∈ B.K) : 0 ≤ B.weight F z :=
  mul_nonneg (B.element_nonneg _ _) (F.J_pos hR hw
    (P.frontier_subset (T.closed hR) (B.face hz)) _).le

theorem weight_continuous (I : Set ℝ) : ContinuousOn (B.weight F) (I ×ˢ B.K) := by
  have h₁ : ContinuousOn (fun z : ℝ × Plane => B.element g z.2) (I ×ˢ B.K) :=
    (B.element_continuous C.smooth.continuous).comp continuous_snd.continuousOn (fun _ h => h.2)
  refine h₁.mul ((F.J_continuous hR hw).comp
    (f := fun z : ℝ × Plane => (z.1,Φ (B.B z.2))) ?_ ?_)
  · exact fun z hz => (continuousAt_fst.prodMk (Φ.continuous.continuousAt.comp
      ((B.smooth hz.2).continuousAt.comp continuousAt_snd))).continuousWithinAt
  · exact fun _ hz => ⟨mem_univ _,P.frontier_subset (T.closed hR) (B.face hz.2)⟩

variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem swept_volume (h : Physical μ Φ g) {U : Set Plane}
    (hU : U ⊆ B.K) (hm : MeasurableSet U) :
    μ.real (B.swept F U) / R^3 = ∫ u in U, B.element g u * F.thickness (Φ (B.B u)) := by
  let I := Icc (-width w) (width w)
  let Z := splitL ⁻¹' (I ×ˢ U)
  have hz : MeasurableSet Z := (measurableSet_Icc.prod hm).preimage splitL.continuous.measurable
  have hv := h.lintegral_exp hz (B.sweep_inj F hR hw hU) (fun _ => 1)
    (fun _ h => (B.sweep_deriv F (hU h.2)).differentiableAt)
  rw [setLIntegral_one] at hv
  have he : μ (B.swept F U) =
      ∫⁻ z in Z, ENNReal.ofReal (R^3 * B.weight F (splitL z)) := by
    rw [swept,hv]
    refine setLIntegral_congr_fun hz ?_
    intro z h'
    dsimp only
    rw [mul_one,B.sweep_density F hR hw (hU h'.2)]
    rfl
  have hc := B.weight_continuous F hR hw I
  have hu : ContinuousOn (B.weight F ∘ splitL) Z :=
    hc.comp splitL.continuous.continuousOn (fun z h => ⟨h.1,hU h.2⟩)
  have hpos : 0 ≤ᵐ[volume.restrict Z] fun z => R^3 * B.weight F (splitL z) :=
    (ae_restrict_mem hz).mono fun _ h => mul_nonneg (pow_nonneg hR.le _) (B.weight_nonneg F hR hw (hU h.2))
  have hi : IntegrableOn (B.weight F) (I ×ˢ U) :=
    (hc.integrableOn_compact (isCompact_Icc.prod B.compact)).mono_set (prod_mono_right hU)
  have hi' : Integrable (B.weight F) ((volume.restrict I).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    exact hi
  rw [Measure.real,he,← integral_eq_lintegral_of_nonneg_ae hpos
    ((continuousOn_const.mul hu).aestronglyMeasurable hz),integral_const_mul,
    split_volume.setIntegral_preimage_emb splitM.measurableEmbedding (B.weight F) (I ×ˢ U)]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hR.ne')]
  change (∫ z in I ×ˢ U, B.weight F z ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict, integral_prod_symm _ hi']
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  exact integral_const_mul (μ := volume.restrict I) (B.element g u) (F.J (Φ (B.B u)))

end FacePatch
end Cut

end StationaryEnds.RiemannianAppendix
