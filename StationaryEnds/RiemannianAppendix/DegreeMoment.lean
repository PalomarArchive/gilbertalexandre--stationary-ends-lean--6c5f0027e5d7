module

public import StationaryEnds.RiemannianAppendix.DegreeCutoff

/-!
# Cap moments and the degree constants
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

theorem continuous_weight (a : ℝ) : Continuous (weight a) := by
  have h : weight a = fun z => if z ≤ a then 0 else z * (z^2 - a^2) := by
    funext z
    simp [weight, ← not_le]
  rw [h]
  exact Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
    (by intro z hz; subst a; simp)

def moment (E : Type) [NormedAddCommGroup E] [MeasureSpace E]
    (r : ℝ) : ℝ := ∫ x in closedBall (0:E) r, r^2 - ‖x‖^2

private theorem radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (n : ℕ) (hn : Module.finrank ℝ E = n) {r : ℝ} (hr : 0 < r) :
    moment E r = (n:ℝ) * (volume.real (ball (0:E) 1) *
      ∫ t in (0:ℝ)..r, t^(n-1) * (r^2 - t^2)) := by
  let f : ℝ → ℝ := fun t => r^2 - t^2
  have he : (closedBall (0:E) r).indicator (fun x => r^2 - ‖x‖^2) =
      fun x : E => (Iic r).indicator f ‖x‖ := by
    funext x
    simp [Set.indicator,mem_closedBall,f]
  unfold moment
  rw [← integral_indicator measurableSet_closedBall, he, integral_fun_norm_addHaar,
    hn,nsmul_eq_mul,smul_eq_mul,intervalIntegral.integral_of_le hr.le]
  congr 2
  have hh : (fun t : ℝ => t^(n-1) • (Iic r).indicator f t) =
      (Iic r).indicator (fun t => t^(n-1) * (r^2-t^2)) := by
    funext t
    simp [Set.indicator, f, mul_ite]
  rw [hh,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]

theorem moment_two {r : ℝ} (hr : 0 < r) : moment E2 r = π*r^4/2 := by
  rw [radial 2 (by simp [E2]) hr, measureReal_def,
    EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pi_pos.le]
  have he : (fun t : ℝ => t^(2-1:ℕ)*(r^2-t^2)) =
      fun t => t^1*r^2 - t^3 := by funext t; ring
  rw [he, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_mul_const,
    integral_pow,integral_pow]
  norm_num
  ring

theorem moment_three {r : ℝ} (hr : 0 < r) : moment E3 r = 8*π*r^5/15 := by
  rw [radial 3 (by simp [E3]) hr, measureReal_def,
    EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  have he : (fun t : ℝ => t^(3-1:ℕ)*(r^2-t^2)) =
      fun t => t^2*r^2 - t^4 := by funext t; ring
  rw [he, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_mul_const,
    integral_pow,integral_pow]
  norm_num
  ring

/-- A signed integration functional pushed to the height coordinate. -/
def AddWeight (I : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ a c : ℝ, I (fun z => 1 + c*weight a z) = I (fun _ => 1) + c*I (weight a)

theorem quantized_two {I : (ℝ → ℝ) → ℝ} (hi : AddWeight I)
    (hs : ∀ B : ℝ → ℝ, ContDiff ℝ 1 B → I (multiplier 2 B) = 0)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) {m : ℤ}
    (hm : I (weight a) = (m:ℝ) * moment E2 (√(1-a^2))) :
    I (fun _ => 1) = (m:ℝ) * (4*π) := by
  obtain ⟨b,hb,hb₀⟩ := southern_two
  obtain ⟨B,c,hB,hc,h⟩ := hb.cutoff (by decide) ha ha'
  have he := hs _ hB
  rw [funext h, hi, hm, moment_two (Real.sqrt_pos.mpr (by nlinarith))] at he
  rw [hb₀] at hc
  norm_num at he hc
  linear_combination he - 2 * (m:ℝ) * π * hc

theorem quantized_three {I : (ℝ → ℝ) → ℝ} (hi : AddWeight I)
    (hs : ∀ B : ℝ → ℝ, ContDiff ℝ 1 B → I (multiplier 3 B) = 0)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) {m : ℤ}
    (hm : I (weight a) = (m:ℝ) * moment E3 (√(1-a^2))) :
    I (fun _ => 1) = (m:ℝ) * (2*π^2) := by
  obtain ⟨b,hb,hb₀⟩ := southern_three
  obtain ⟨B,c,hB,hc,h⟩ := hb.cutoff (by decide) ha ha'
  have he := hs _ hB
  rw [funext h, hi, hm, moment_three (Real.sqrt_pos.mpr (by nlinarith))] at he
  rw [hb₀] at hc
  norm_num at he hc
  linear_combination he - (8/3) * (m:ℝ) * π * hc

end StationaryEnds.RiemannianAppendix.Cut.Degree
