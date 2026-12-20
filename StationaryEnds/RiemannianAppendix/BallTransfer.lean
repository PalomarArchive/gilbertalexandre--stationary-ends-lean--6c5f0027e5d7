module

public import StationaryEnds.RiemannianAppendix.BallPropagation

/-!
# Comparison of mean deviations in neighboring balls
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.Oscillation

variable {X : Type*} [MetricSpace X] {S V : Set X} {r D : ℝ} {B : Finset X}

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} {x y : X} {c m : ℝ}

omit [BorelSpace X] in
theorem deviation (h : IntegrableOn f (ball x r) μ) (a : ℝ) :
    IntegrableOn (fun z => |f z - a|) (ball x r) μ :=
  (h.sub (integrableOn_const measure_ball_lt_top.ne)).abs

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem half_subset (h : dist x y < r/2) : ball y (r/2) ⊆ ball x r := by
  intro z hz
  apply mem_ball.mpr
  linarith [dist_triangle z y x,dist_comm y x,mem_ball.mp hz]

omit [BorelSpace X] in
theorem transfer {D' : ℝ} (h : dist x y < r/2)
    (hd : μ.real (ball y r) ≤ 8 * μ.real (ball y (r/2)))
    (hx : IntegrableOn f (ball x r) μ) (hy : IntegrableOn f (ball y r) μ)
    (ha : (∫ z in ball x r, |f z - c| ∂μ) ≤ D')
    (hb : (∫ z in ball y r, |f z - m| ∂μ) ≤ D) :
    (∫ z in ball y r, |f z - c| ∂μ) ≤ 9*D + 8*D' := by
  let B := ball y (r/2)
  have hr := dist_nonneg.trans_lt h
  have h₁ : B ⊆ ball x r := half_subset h
  have h₂ : B ⊆ ball y r := ball_subset_ball (by linarith)
  have ha' : (∫ z in B, |f z - c| ∂μ) ≤ D' :=
    (setIntegral_mono_set (deviation hx c) (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall h₁)).trans ha
  have hb' : (∫ z in B, |f z - m| ∂μ) ≤ D :=
    (setIntegral_mono_set (deviation hy m) (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall h₂)).trans hb
  have hi : IntegrableOn (fun _ => |m-c|) B μ := integrableOn_const measure_ball_lt_top.ne
  have hs : μ.real B * |m-c| ≤ D + D' := by
    have h₃ := (deviation hy m).mono_set h₂
    have h₄ := (deviation hx c).mono_set h₁
    rw [← smul_eq_mul,← setIntegral_const]
    refine (integral_mono hi (h₃.fun_add h₄) (fun z => ?_)).trans ?_
    · change |m-c| ≤ |f z-m| + |f z-c|
      rw [abs_sub_comm (f z) m]
      exact abs_sub_le _ _ _
    rw [integral_add h₃ h₄]
    exact add_le_add hb' ha'
  have hk : IntegrableOn (fun _ => |m-c|) (ball y r) μ := integrableOn_const measure_ball_lt_top.ne
  refine (integral_mono (deviation hy c) ((deviation hy m).fun_add hk) (fun z => ?_)).trans ?_
  · exact abs_sub_le (f z) m c
  rw [integral_add (deviation hy m) hk,setIntegral_const,smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_right hd (abs_nonneg (m-c))
  change _ ≤ 8 * μ.real B * _ at hh
  linarith

end Cut.Oscillation

end StationaryEnds.RiemannianAppendix
