module

public import StationaryEnds.RiemannianAppendix.SegmentPoincare

/-!
# Poincaré inequality relative to the ball average

Average in one variable in the segment estimate. This gives the
mean-subtracted estimate with the same numerical constant.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.SegmentPoincare

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open Blowdown MetricConnection
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {x y z : X} {r t : ℝ}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g} {f G : X → ℝ}
  {v : E3}


open RadialMap
variable {o : X} {r₀ : ℝ} {F : RadialMap y}


variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]


variable [ProperSpace X]

lemma mean_deviation (hr : 0 < r) (hf : ContinuousOn f (ball x (4*r))) :
    μ.real (ball x r) *
      (∫ y in ball x r, |f y - (⨍ z in ball x r, f z ∂μ)| ∂μ) ≤
        ∫ y in ball x r, ∫ z in ball x r, |f y - f z| ∂μ ∂μ := by
  have h₀ := measureReal_nonneg (μ := μ) (s := ball x r)
  rcases h₀.eq_or_lt with he|hv
  · rw [← he, zero_mul]
    exact integral_nonneg (fun _ => integral_nonneg (fun _ => abs_nonneg _))
  have hc := hf.mono (closedBall_subset_ball (by linarith : r < 4*r))
  have hi : IntegrableOn f (ball x r) μ :=
    (hc.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hj : IntegrableOn (fun y => ∫ z in ball x r, |f y - f z| ∂μ) (ball x r) μ :=
    (pair_integrable (μ := μ) hr hf).integral_prod_left
  have : IsFiniteMeasure (μ.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  rw [← integral_const_mul]
  refine integral_mono (((hi.sub (integrable_const _)).abs).const_mul _) hj ?_
  intro y
  change μ.real (ball x r) * |f y - (⨍ z in ball x r, f z ∂μ)| ≤ _
  rw [setAverage_eq,smul_eq_mul,← abs_of_pos hv,← abs_mul,abs_of_pos hv,
    mul_sub,mul_inv_cancel_left₀ hv.ne']
  have hh : |∫ z in ball x r, f y - f z ∂μ| ≤ ∫ z in ball x r, |f y - f z| ∂μ :=
    abs_integral_le_integral_abs
  rw [integral_sub (integrable_const _) hi,setIntegral_const,smul_eq_mul] at hh
  exact hh

theorem mean_estimate (C : MetricConnection g) (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hric : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ C.ricci y u)
    (hr₀ : 0 ≤ r₀) (hr : 0 < r) (he : ∀ y ∈ ball x (4*r), r₀ < dist y o)
    (hf : ContinuousOn f (ball x (4*r))) (hG : ContinuousOn G (ball x (4*r)))
    (hn : ∀ y ∈ ball x (4*r), 0 ≤ G y) (hu : UpperGradient C Φ x r f G) :
    (∫ y in ball x r, |f y - (⨍ z in ball x r, f z ∂μ)| ∂μ) ≤
      16*r*(∫ z in ball x (3*r), G z ∂μ) := by
  by_cases hμ : μ (ball x r) = 0
  · rw [Measure.restrict_eq_zero.mpr hμ,integral_zero_measure]
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball (fun _ hz =>
      hn _ (ball_subset_ball (by linarith : 3*r ≤ 4*r) hz)))
  have hv : 0 < μ.real (ball x r) :=
    ENNReal.toReal_pos hμ measure_ball_lt_top.ne
  apply le_of_mul_le_mul_left _ hv
  rw [← mul_assoc,mul_comm _ (16*r)]
  exact (mean_deviation hr hf).trans (estimate C h ha hric hr₀ hr he hf hG hn hu)
end StationaryEnds.RiemannianAppendix.SegmentPoincare
