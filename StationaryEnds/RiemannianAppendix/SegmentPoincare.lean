module

public import StationaryEnds.RiemannianAppendix.SegmentPoincareIntegral

/-!
# A local segment Poincaré inequality

Integrate the absolute oscillation over ordered pairs in the ball.
Both endpoints contribute one half-ray bound. Compact containment
in the larger ball supplies all required real integrability.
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

lemma pair_integrable (hr : 0 < r) (hf : ContinuousOn f (ball x (4*r))) :
    Integrable (fun p : X × X => |f p.1 - f p.2|)
      ((μ.restrict (ball x r)).prod (μ.restrict (ball x r))) := by
  rw [Measure.prod_restrict]
  have hK := isCompact_closedBall x r
  have hc := hf.mono (closedBall_subset_ball (by linarith : r < 4*r))
  have h₁ : ContinuousOn (fun p : X × X => f p.1) (closedBall x r ×ˢ closedBall x r) :=
    hc.comp continuous_fst.continuousOn (fun _ h => h.1)
  have h₂ : ContinuousOn (fun p : X × X => f p.2) (closedBall x r ×ˢ closedBall x r) :=
    hc.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hs := (h₁.sub h₂).abs
  exact (hs.integrableOn_compact (hK.prod hK)).mono_set
    (prod_mono ball_subset_closedBall ball_subset_closedBall)

lemma inner_integrable (hr : 0 < r) (hf : ContinuousOn f (ball x (4*r))) (y : X) :
    IntegrableOn (fun z => |f y - f z|) (ball x r) μ := by
  have hc := hf.mono (closedBall_subset_ball (by linarith : r < 4*r))
  exact ((continuousOn_const.sub hc).abs.integrableOn_compact (isCompact_closedBall x r)).mono_set
    ball_subset_closedBall

lemma gradient_integrable (hr : 0 < r) (hG : ContinuousOn G (ball x (4*r))) :
    IntegrableOn G (ball x (3*r)) μ :=
  ((hG.mono (closedBall_subset_ball (by linarith : 3*r < 4*r))).integrableOn_compact
    (isCompact_closedBall x (3*r))).mono_set ball_subset_closedBall

lemma major_eq (hr : 0 < r) (hG : ContinuousOn G (ball x (4*r)))
    (hn : ∀ z ∈ ball x (4*r), 0 ≤ G z) :
    (∫⁻ z, major x r G z ∂μ) = ENNReal.ofReal (∫ z in ball x (3*r), G z ∂μ) := by
  rw [major,lintegral_indicator measurableSet_ball]
  symm
  refine ofReal_integral_eq_lintegral_ofReal (gradient_integrable hr hG) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact hn z (ball_subset_ball (by linarith : 3*r ≤ 4*r) hz)

lemma oscillation_eq (hr : 0 < r) (hf : ContinuousOn f (ball x (4*r))) :
    ENNReal.ofReal (∫ y in ball x r, ∫ z in ball x r, |f y - f z| ∂μ ∂μ) =
      ∫⁻ y in ball x r, ∫⁻ z in ball x r, ENNReal.ofReal |f y - f z| ∂μ ∂μ := by
  have h₁ (y : X) : ENNReal.ofReal (∫ z in ball x r, |f y - f z| ∂μ) =
      ∫⁻ z in ball x r, ENNReal.ofReal |f y - f z| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (inner_integrable hr hf y)
      (Eventually.of_forall fun _ => abs_nonneg _)
  have hi : IntegrableOn (fun y => ∫ z in ball x r, |f y - f z| ∂μ) (ball x r) μ :=
    (pair_integrable (μ := μ) hr hf).integral_prod_left
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun y => integral_nonneg (fun _ => abs_nonneg _))]
  simp_rw [h₁]

/-- The segment inequality on an exterior ball. The right side uses
the integral over the triple ball and the volume of the original ball.
The outer factor of four in the assumptions allows compact containment. -/
theorem estimate (C : MetricConnection g) (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hric : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ C.ricci y u)
    (_hr₀ : 0 ≤ r₀) (hr : 0 < r) (he : ∀ y ∈ ball x (4*r), r₀ < dist y o)
    (hf : ContinuousOn f (ball x (4*r))) (hG : ContinuousOn G (ball x (4*r)))
    (hn : ∀ y ∈ ball x (4*r), 0 ≤ G y) (hu : UpperGradient C Φ x r f G) :
    (∫ y in ball x r, ∫ z in ball x r, |f y - f z| ∂μ ∂μ) ≤
      16*r*μ.real (ball x r)*(∫ z in ball x (3*r), G z ∂μ) := by
  have h₀ : 0 ≤ ∫ z in ball x (3*r), G z ∂μ :=
    setIntegral_nonneg measurableSet_ball (fun _ hz =>
      hn _ (ball_subset_ball (by linarith : 3*r ≤ 4*r) hz))
  have hm : 0 ≤ μ.real (ball x r) := measureReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),oscillation_eq hr hf,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne,← major_eq hr hG hn]
  exact pairs C h ha hric hr he hf hG hn hu

theorem estimate_of_deriv (C : MetricConnection g) (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hric : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ C.ricci y u)
    (hr₀ : 0 ≤ r₀) (hr : 0 < r) (he : ∀ y ∈ ball x (4*r), r₀ < dist y o)
    (hf : ContinuousOn f (ball x (4*r))) (hG : ContinuousOn G (ball x (4*r)))
    (hn : ∀ y ∈ ball x (4*r), 0 ≤ G y)
    (hd : ∀ z, Φ z ∈ ball x (3*r) → DifferentiableAt ℝ (f ∘ Φ) z ∧
      ∀ v, |fderiv ℝ (f ∘ Φ) z v| ≤ G (Φ z) * √(g z v v)) :
    (∫ y in ball x r, ∫ z in ball x r, |f y - f z| ∂μ ∂μ) ≤
      16*r*μ.real (ball x r)*(∫ z in ball x (3*r), G z ∂μ) :=
  estimate C h ha hric hr₀ hr he hf hG hn (upperGradient_of_deriv C hG hd)

end StationaryEnds.RiemannianAppendix.SegmentPoincare
