module

public import StationaryEnds.RiemannianAppendix.BlowdownVolume
public import StationaryEnds.RiemannianAppendix.EnergyDensity

/-!
# Metric distance and the energy of a segment

A cosine change of variable makes a C¹ test field on the closed interval
into an everywhere C¹ test curve, even when its prescribed derivatives
outside the interval are unrelated. The length bound then yields the
comparison with the unit-speed action.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace

namespace Blowdown.Physical

open MetricConnection
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3}
  {a b : ℝ} {q u : ℝ → E3} (h : Physical μ Φ g)

theorem speed_cont (hg : Continuous g) (hq : IndexForm.Admissible a b q u) :
    ContinuousOn (fun t => √(g (q t) (u t) (u t))) (Icc a b) := by
  have hc : ContinuousOn q (Icc a b) := fun t ht =>
    (hq.1 t ht).continuousAt.continuousWithinAt
  exact (((hg.comp_continuousOn hc).clm_apply hq.2).clm_apply hq.2).sqrt

include h

theorem segment_length (hab : a ≤ b) (hq : IndexForm.Admissible a b q u) :
    dist (Φ (q b)) (Φ (q a)) ≤ ∫ t in a..b, √(g (q t) (u t) (u t)) := by
  let φ (t : ℝ) := a + (b-a)*(1 - cos (π*t))/2
  let D (t : ℝ) := (b-a)*sin (π*t)*π/2
  have hφ (t : ℝ) : φ t ∈ Icc a b := by
    dsimp [φ]
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (cos_le_one (π*t)))]
    · linarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 + cos (π*t) by linarith [neg_one_le_cos (π*t)])]
  have h0 : φ 0 = a := by simp [φ]
  have h1 : φ 1 = b := by simp [φ]; ring
  have hp (t : ℝ) : HasDerivAt φ (D t) t := by
    unfold D
    refine ((((((hasDerivAt_id' t).const_mul π).cos).const_sub 1).const_mul (b-a)).div_const
      2 |>.const_add a).congr_deriv ?_
    ring
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hd : Continuous D := by unfold D; fun_prop
  have hu (t : ℝ) : HasDerivAt (q ∘ φ) (D t • u (φ t)) t :=
    (hq.1 _ (hφ t)).scomp _ (hp t)
  have hder : deriv (q ∘ φ) = fun t => D t • u (φ t) := funext fun t => (hu t).deriv
  have hs : ContDiff ℝ 1 (q ∘ φ) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hu t).differentiableAt,?_⟩
    rw [hder]
    exact hd.smul (hq.2.comp_continuous hc hφ)
  have ht := h.length _ (fun _ _ => hs.contDiffAt)
  rw [Function.comp_apply,Function.comp_apply,h1,h0,hder] at ht
  apply ht.trans_eq
  have he := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (fun t _ => hp t) hd.continuousOn
    ((speed_cont h.smooth.continuous hq).mono (image_subset_iff.mpr (fun t _ => hφ t)))
  rw [h0,h1] at he
  rw [← he]
  refine intervalIntegral.integral_congr ?_
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hn : 0 ≤ D t := by
    have hsin := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht.1)
      (by simpa using mul_le_mul_of_nonneg_left ht.2 pi_pos.le)
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hsin) pi_pos.le)
      (by norm_num)
  simp only [Function.comp_apply,map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,abs_of_nonneg hn,mul_comm]

theorem segment_energy (hab : a ≤ b) (hq : IndexForm.Admissible a b q u) :
    dist (Φ (q b)) (Φ (q a)) ≤ (∫ t in a..b, energy g (q t) (u t)) + (b-a)/2 := by
  have hc : ContinuousOn q (Icc a b) := fun t ht =>
    (hq.1 t ht).continuousAt.continuousWithinAt
  have hu := ((h.smooth.continuous.comp_continuousOn hc).clm_apply hq.2).clm_apply hq.2
  have hi : IntervalIntegrable (fun t => energy g (q t) (u t)) volume a b :=
    (hu.div_const _).intervalIntegrable_of_Icc hab
  have hk : IntervalIntegrable (fun _ => (1:ℝ)/2) volume a b := intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on hab
    ((speed_cont h.smooth.continuous hq).intervalIntegrable_of_Icc hab) (hi.add hk)
  rw [intervalIntegral.integral_add hi hk,intervalIntegral.integral_const,smul_eq_mul] at hm
  refine (h.segment_length hab hq).trans ?_
  rw [div_eq_mul_one_div (b-a)]
  apply hm
  intro t _
  have hpos : 0 ≤ g (q t) (u t) (u t) := by
    by_cases hz : u t = 0
    · simp [hz]
    · exact (h.pos _ _ hz).le
  unfold energy
  nlinarith [sq_sqrt hpos,sq_nonneg (√(g (q t) (u t) (u t)) - 1)]

end Blowdown.Physical
end StationaryEnds.RiemannianAppendix
