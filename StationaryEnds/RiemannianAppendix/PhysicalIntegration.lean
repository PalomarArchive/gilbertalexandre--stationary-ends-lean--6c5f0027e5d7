module

public import StationaryEnds.RiemannianAppendix.BlowdownVolume

/-!
# Polar integration in a geodesic chart

First extend the Riemannian volume formula from compact sets to Borel
sets. The second change of variables needs only injectivity on the set
of directions under consideration. The weights need not be measurable.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ENNReal
namespace Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Φ : E3 ≃ₜ X} {g : E3 → Bil3}

/-- The coordinate expression of physical volume as a measure. -/
theorem Physical.map_volume (h : Physical μ Φ g) :
    μ.map Φ.symm = volume.withDensity (fun y => ENNReal.ofReal (density (g y))) := by
  let ν := (volume : Measure E3).withDensity (fun y => ENNReal.ofReal (density (g y)))
  have hm (K : Set E3) (hK : IsCompact K) : μ.map Φ.symm K = μ (Φ '' K) := by
    rw [Measure.map_apply Φ.symm.continuous.measurable hK.measurableSet, Φ.preimage_symm]
  have he (K : Set E3) (hK : IsCompact K) : μ.map Φ.symm K = ν K := by
    have hfin := (hK.image Φ.continuous).measure_lt_top (μ := μ)
    have hint := (density_continuous.comp h.smooth.continuous).continuousOn.integrableOn_compact
      (μ := volume) hK
    rw [hm K hK, ← ENNReal.ofReal_toReal hfin.ne]
    change ENNReal.ofReal (μ.real (Φ '' K)) = _
    rw [h.vol _ hK]
    unfold ν
    rw [withDensity_apply _ hK.measurableSet]
    exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sqrt_nonneg _)
  have : IsFiniteMeasureOnCompacts (μ.map Φ.symm) := by
    constructor
    intro K hK
    rw [hm K hK]
    exact (hK.image Φ.continuous).measure_lt_top
  have : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    rw [← he K hK]
    exact hK.measure_lt_top
  apply Measure.ext
  intro U hU
  exact (Measure.InnerRegular.innerRegular (μ := μ.map Φ.symm)).eq_of_innerRegularWRT_of_forall_eq
    (Measure.InnerRegular.innerRegular (μ := ν)) he hU

theorem Physical.lintegral_chart (h : Physical μ Φ g) {K : Set E3}
    (hK : MeasurableSet K) (w : X → ℝ≥0∞) :
    ∫⁻ y in Φ '' K, w y ∂μ = ∫⁻ v in K, ENNReal.ofReal (density (g v)) * w (Φ v) := by
  have he := setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
    (density_continuous.comp h.smooth.continuous).measurable.ennreal_ofReal
    (fun z => w (Φ z)) hK (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
  have hΦ : MeasurableEmbedding Φ.symm := Φ.symm.toMeasurableEquiv.measurableEmbedding
  simp only [Function.comp_apply] at he
  rw [← h.map_volume, hΦ.restrict_map, hΦ.lintegral_map, Φ.preimage_symm] at he
  simpa only [Homeomorph.apply_symm_apply, Pi.mul_apply] using he

theorem Physical.lintegral_exp (h : Physical μ Φ g) {K : Set E3} (hK : MeasurableSet K)
    {F : E3 → E3} (hi : InjOn F K) (w : X → ℝ≥0∞)
    (hfull : ∀ v ∈ K, DifferentiableAt ℝ F v) :
    ∫⁻ y in (Φ ∘ F) '' K, w y ∂μ =
      ∫⁻ v in K, ENNReal.ofReal (|(fderiv ℝ F v).det| * density (g (F v))) * w (Φ (F v)) := by
  have hd : DifferentiableOn ℝ F K := fun v hv => (hfull v hv).differentiableWithinAt
  rw [image_comp,h.lintegral_chart (hK.image_of_continuousOn_injOn hd.continuousOn hi),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK
      (f' := fderiv ℝ F) (fun v hv => (hfull v hv).hasFDerivAt.hasFDerivWithinAt) hi]
  simp only [ENNReal.ofReal_mul (abs_nonneg _),mul_assoc]

theorem Physical.null_exp (h : Physical μ Φ g) {K : Set E3} (hK : volume K = 0)
    {F : E3 → E3} (hd : DifferentiableOn ℝ F K) : μ ((Φ ∘ F) '' K) = 0 := by
  have hz := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hK
  rw [image_comp, Φ.image_eq_preimage_symm]
  have hΦ : MeasurableEmbedding Φ.symm := Φ.symm.toMeasurableEquiv.measurableEmbedding
  rw [← hΦ.map_apply, h.map_volume]
  exact withDensity_absolutelyContinuous _ _ hz

end Blowdown
end StationaryEnds.RiemannianAppendix
