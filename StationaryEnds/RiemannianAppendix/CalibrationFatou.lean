module

public import StationaryEnds.RiemannianAppendix.CalibrationNormalBounds

/-!
# Removing the speed regularization

Take the lower limit in the extended reals. It is finite wherever
a pointwise lower test is needed.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open scoped ENNReal

namespace LowerCost

variable {E : Type*} (f : ℕ → E → ℝ)

def value (x : E) := (liminf (fun n => ENNReal.ofReal (f n x)) atTop).toReal

theorem nonneg (x : E) : 0 ≤ value f x := ENNReal.toReal_nonneg

theorem lower {x : E} {a : ℝ} {φ : ℕ → ℝ} (ht : Tendsto φ atTop (𝓝 a))
    (h : ∀ n, φ n ≤ f n x) (hf : ∃ B, ∀ n, f n x ≤ B) : a ≤ value f x := by
  obtain ⟨B,hB⟩ := hf
  have hv : liminf (fun n => ENNReal.ofReal (f n x)) atTop ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le
      (Eventually.frequently (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hB n)))
  refine (ENNReal.ofReal_le_iff_le_toReal (hv.trans_lt ENNReal.ofReal_lt_top).ne).mp ?_
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [←he.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (h n))

theorem integral [MeasurableSpace E] {μ : Measure E} {B : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hp : ∀ n, 0 ≤ᵐ[μ] f n)
    (hb : ∀ n, (∫ x, f n x ∂μ) ≤ B) :
    Integrable (value f) μ ∧ (∫ x, value f x ∂μ) ≤ B := by
  let F := fun n x => ENNReal.ofReal (f n x)
  have hm : ∀ n, AEMeasurable (F n) μ := fun n => (hi n).aemeasurable.ennreal_ofReal
  have hh : ∀ n, (∫⁻ x, F n x ∂μ) ≤ ENNReal.ofReal B := by
    intro n
    exact (ofReal_integral_eq_lintegral_ofReal (hi n) (hp n)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hb n))
  have hf := (lintegral_liminf_le' (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hh).frequently)
  have hn := (hf.trans_lt ENNReal.ofReal_lt_top).ne
  have hB := (integral_nonneg_of_ae (hp 0)).trans (hb 0)
  have hmeas := AEMeasurable.liminf hm
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas hn,?_⟩
  exact (integral_toReal hmeas (ae_lt_top' hmeas hn)).le.trans
    (ENNReal.toReal_le_of_le_ofReal hB hf)

end LowerCost

end StationaryEnds.RiemannianAppendix.Cut.Calibration
