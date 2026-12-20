module

public import StationaryEnds.RiemannianAppendix.MinimizingJoin

/-!
# Squared distance by comparison energies

For every continuously differentiable path on the unit interval,
the integral of squared speed bounds the squared distance. This form
of Cauchy–Schwarz remains sharp for constant speed, including zero.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


lemma energy_distance (h : Physical μ Φ g) (hq : IndexForm.Admissible 0 1 q u) :
    dist (Φ (q 1)) (Φ (q 0)) ^ 2 ≤ 2 * ∫ t in (0:ℝ)..1, energy g (q t) (u t) := by
  let D := dist (Φ (q 1)) (Φ (q 0))
  let v := fun t => g (q t) (u t) (u t)
  have hc : ContinuousOn q (Icc 0 1) := fun t ht =>
    (hq.1 t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc 0 1) :=
    ((h.smooth.continuous.comp_continuousOn hc).clm_apply hq.2).clm_apply hq.2
  have hi : IntervalIntegrable v volume 0 1 := hv.intervalIntegrable_of_Icc zero_le_one
  have hj : IntervalIntegrable (fun t => √(v t)) volume 0 1 :=
    hv.sqrt.intervalIntegrable_of_Icc zero_le_one
  have hlen : D ≤ ∫ t in (0:ℝ)..1, √(v t) := h.segment_length zero_le_one hq
  have hD : 0 ≤ D := dist_nonneg
  have hn : 0 ≤ ∫ t in (0:ℝ)..1, v t - 2*D*√(v t) + D^2 := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
    have hp : 0 ≤ v t := by
      by_cases he : u t = 0
      · simp [v,he]
      exact (h.pos _ _ he).le
    nlinarith [Real.sq_sqrt hp,sq_nonneg (√(v t) - D)]
  rw [intervalIntegral.integral_add (hi.sub (hj.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hi (hj.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at hn
  change D^2 ≤ 2 * ∫ t in (0:ℝ)..1, v t / 2
  rw [intervalIntegral.integral_div]
  linarith only [hn,mul_le_mul_of_nonneg_left hlen hD]

end StationaryEnds.Completeness
