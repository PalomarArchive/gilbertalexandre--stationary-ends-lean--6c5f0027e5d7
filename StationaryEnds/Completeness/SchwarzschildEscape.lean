module

public import StationaryEnds.Completeness.SchwarzschildPullback

/-!
# Finite orbit length at the inner Schwarzschild end

The radius r = 1/t escapes the smooth filling as t tends to zero
through positive values. The physical orbit speed is one for both
signs of the mass.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Sharpness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open Completion Completion.Coupled.Ernst
open scoped Matrix ENNReal


def inward (e : E3) (t : ℝ) := t⁻¹ • e

def tangent (e : E3) (t : ℝ) := (-1 / t^2) • e

variable {e : E3} {a t : ℝ}

lemma tangent_at (e : E3) (ht : 0 < t) :
    HasDerivAt (inward e) (tangent e t) t :=
  ((hasDerivAt_id' t).inv ht.ne').smul_const e

lemma inward_escapes (he : ‖e‖ = 1) :
    Tendsto (inward e) (𝓝[>] 0) (cocompact E3) := by
  rw [← Metric.cobounded_eq_cocompact,← comap_norm_atTop,tendsto_comap_iff]
  refine tendsto_inv_nhdsGT_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [Function.comp_apply,inward,norm_smul,he,mul_one,Real.norm_of_nonneg (by positivity)]

lemma inward_admissible (e : E3) (ha : 0 < a) :
    IndexForm.Admissible a 1 (inward e) (tangent e) := by
  refine ⟨fun _ ht => tangent_at _ (ha.trans_le ht.1),?_⟩
  have hf : ContinuousOn (fun t : ℝ => -1/t^2) (Icc a 1) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun _ ht => (sq_pos_of_pos (ha.trans_le ht.1)).ne')
  exact hf.smul continuousOn_const

lemma inward_speed (he : ‖e‖ = 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    speed filled (inward e) (tangent e) t = 1 := by
  have hr : 1 ≤ t⁻¹ := one_le_inv₀ ht.1 |>.mpr ht.2
  rw [speed,inward,tangent,filled_radial he hr]
  have hp := ht.1.ne'
  rw [show (t⁻¹ ^ 4)⁻¹ * (-1 / t ^ 2)^2 = 1 by field_simp]
  exact Real.sqrt_one

lemma inward_finite (he : ‖e‖ = 1) : curveLength filled (inward e) 1 < ⊤ := by
  refine finite_length (M := 1) (fun _ h => inward_admissible e h.1)
    (fun _ h => speed_integrable filled_smooth.continuous h.2 (inward_admissible e h.1)) ?_
  intro a ha
  have he' : EqOn (speed filled (inward e) (tangent e)) (fun _ => (1:ℝ)) (uIcc a 1) := by
    rw [uIcc_of_le ha.2]
    exact fun _ h => inward_speed he ⟨ha.1.trans_le h.1,h.2⟩
  rw [intervalIntegral.integral_congr he',intervalIntegral.integral_const,smul_eq_mul,mul_one]
  linarith [ha.1]

theorem incomplete : ¬ Complete filled := by
  let e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hc : ContinuousOn (inward e) (Ioc (0:ℝ) 1) :=
    fun _ h => (tangent_at _ h.1).continuousAt.continuousWithinAt
  exact fun h => (inward_finite he).ne (h.2 _ zero_lt_one _ hc (inward_escapes he))

theorem exterior_incomplete : ¬ ADM.CompleteTowardInfinity (chartMetric filled) :=
  fun h => incomplete ((complete_iff_exterior connection).mpr h)

end StationaryEnds.Completeness.Sharpness
