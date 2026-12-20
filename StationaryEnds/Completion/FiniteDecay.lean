module

public import StationaryEnds.Completion.VacuumNormalization
public import StationaryEnds.AsymptoticChart
public import StationaryEnds.Completion.AngularDecay

/-!
# Finite-order decay under local changes of variables

Smooth functions near a limit preserve bounded derivative estimates.
When the change fixes zero it also preserves negative rates. A
gradient of order two at infinity determines a unique normalization
of its primitive with one order of decay.
-/

@[expose] public section

namespace StationaryEnds.Completion

open MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff

set_option maxSynthPendingDepth 6



open StationaryEnds.Elliptic

namespace Estimate

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Scale X} {n : ℕ} {p q : ℝ} {u v : X → ℝ} {f : X → Y} {g : Y → Z}

theorem mul (hu : Estimate S n p u) (hv : Estimate S n q v) :
    Estimate S n (p+q) (fun x => u x * v x) := hu.smul hv

theorem zero_mul (hu : Estimate S n 0 u) (hv : Estimate S n p v) :
    Estimate S n p (fun x => u x * v x) := by simpa only [zero_add] using hu.mul hv

theorem mul_zero (hu : Estimate S n p u) (hv : Estimate S n 0 v) :
    Estimate S n p (fun x => u x * v x) := by simpa only [add_zero] using hu.mul hv

theorem const_mul (hu : Estimate S n p u) (c : ℝ) :
    Estimate S n p (fun x => c * u x) := (Estimate.const _ _ c).zero_mul hu

theorem comp_limit {c : Y} (hf : Estimate S n 0 f) (ht : Tendsto f S.tail (𝓝 c))
    (hg : ContDiffAt ℝ n g c) : Estimate S n 0 (g ∘ f) := by
  induction n generalizing Z
  all_goals
    have he := ht.eventually (hg.eventually (by simp))
    have hs := (hf.smooth.and he).mono fun x hx => hx.2.comp x hx.1
    have hb : Growth S 0 (g ∘ f) := by
      refine ⟨‖g c‖ + 1,by positivity,?_⟩
      filter_upwards [((hg.continuousAt.tendsto.comp ht).norm).eventually
        (gt_mem_nhds (show ‖g c‖ < ‖g c‖ + 1 by linarith))] with x hx
      rw [Real.rpow_zero,mul_one]
      exact hx.le
  case zero => exact Estimate.zero hs hb
  case succ n ih _ _ =>
    have hd := (ih hf.lower (hg.fderiv_right (m:=n) (by simp))).clm_comp hf.derivative
    rw [zero_add] at hd
    apply Estimate.succ (hs.mono fun _ hx => hx.differentiableAt (by simp)) hb
    apply hd.congr
    filter_upwards [hf.smooth,he] with x hx hy
    exact (fderiv_comp x (hy.differentiableAt (by simp)) (hx.differentiableAt (by simp))).symm

/-- A smooth local change fixing the origin preserves every negative
finite-order rate, with no global bounds on the change. -/
theorem comp_vanishing (hf : Estimate S n p f) (hp : p < 0)
    (hg : ContDiffAt ℝ ∞ g 0) (hz : g 0 = 0) : Estimate S n p (g ∘ f) := by
  have ht := hf.tendsToZero hp
  have hb : Growth S p (g ∘ f) := by
    obtain ⟨C,hC,hf⟩ := hf.growth
    obtain ⟨L,U,hU,hL⟩ := (hg.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    refine ⟨L * C,by positivity,?_⟩
    filter_upwards [ht.eventually hU,hf] with x hx hy
    have hd := hL.dist_le_mul _ hx _ (mem_of_mem_nhds hU)
    rw [hz,dist_zero_right,dist_zero_right] at hd
    rw [mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have he := ht.eventually ((hg.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  have hs := (hf.smooth.and he).mono fun x hx => hx.2.comp x hx.1
  cases n with
  | zero => exact Estimate.zero hs hb
  | succ n =>
    have hd := ((hf.lower.weaken hp.le).comp_limit ht
      (hg.fderiv_right (m:=n) (by simp))).clm_comp hf.derivative
    rw [zero_add] at hd
    apply Estimate.succ (hs.mono fun _ hx => hx.differentiableAt (by simp)) hb
    apply hd.congr
    filter_upwards [hf.smooth,he] with x hx hy
    exact (fderiv_comp x (hy.differentiableAt (by simp)) (hx.differentiableAt (by simp))).symm

theorem limit_of_difference {c : Y} (hf : Estimate S n p (fun x => f x - c)) (hp : p < 0) :
    Tendsto f S.tail (𝓝 c) := by
  simpa using (hf.tendsToZero hp).add_const c

theorem normalized {a : R3 → Y} [CompleteSpace Y]
    (ha : ∀ᶠ x in infinity, DifferentiableAt ℝ a x)
    (hd : Estimate cartesian n (-2) (fderiv ℝ a)) :
    ∃ c, Estimate cartesian (n+1) (-1) (fun x => a x - c) := by
  obtain ⟨K,hK,hb⟩ := hd.growth
  obtain ⟨R,hR,h⟩ := ADM.eventually_iff.mp (ha.and hb)
  have hh (x : R3) (hx : R+1 ≤ ‖x‖) :
      DifferentiableAt ℝ a x ∧ ‖fderiv ℝ a x‖ ≤ K / ‖x‖ ^ (0+2:ℕ) := by
    obtain ⟨he,hi⟩ := h x (by linarith)
    refine ⟨he,?_⟩
    simpa only [cartesian,Real.rpow_neg (norm_nonneg _),Real.rpow_two,div_eq_mul_inv] using hi
  obtain ⟨c,hc⟩ := exists_limit_of_deriv_decay (norm_ev 0) (norm_ev 1)
    inner_single_e3_01 0 (by positivity : 0 < R+1)
    (fun x hx => (hh x hx).1) (fun x hx => (hh x hx).2)
  refine ⟨c,Estimate.succ (ha.mono fun _ hx => hx.sub_const c) ?_ ?_⟩
  · refine ⟨2^(0+4) * K + K,by positivity,?_⟩
    filter_upwards [ADM.eventually_gt (2 * (R+1))] with y hy
    simpa only [cartesian,Real.rpow_neg (norm_nonneg _),Real.rpow_one,Nat.zero_add,pow_one,div_eq_mul_inv]
      using hc y hy.le
  · rw [show (-1:ℝ)-1 = -2 by norm_num]
    exact hd.congr (Eventually.of_forall fun _ => (fderiv_sub_const c).symm)

end Estimate

end StationaryEnds.Completion
