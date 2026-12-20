module

public import StationaryEnds.VacuumEnd.SchoutenSystem

/-!
# Smooth extension of a conformal transition at a puncture

A C¹ conformal transition and C¹ conformal multiplier between smooth
three-metrics improve jointly by one derivative at a time. The equations
are used only away from the puncture. At the puncture the radial mean
value theorem supplies each new derivative.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix Set
open scoped ContDiff

set_option maxSynthPendingDepth 6

variable {q qi q' qi' : Coefficients} {F : Coord → Coord} {c : Coord → ℝ} {n : ℕ}

theorem regular_confPhi (hc : ContDiffAt ℝ (↑n + 1) c 0) (hn : c 0 ≠ 0) (j : Fin 3) :
    ContDiffAt ℝ n (confPhi c j) 0 :=
  (contDiffAt_pd' hc le_rfl j).div (contDiffAt_const.mul
    (hc.of_le (by simp))) (mul_ne_zero two_ne_zero hn)

private theorem regular_raised (hq : SmoothMetric q qi) (hc : ContDiffAt ℝ (↑n + 1) c 0)
    (hn : c 0 ≠ 0) (k : Fin 3) :
    ContDiffAt ℝ n (fun x => (qi x *ᵥ fun l => confPhi c l x) k) 0 :=
  ContDiffAt.sum (s := Finset.univ) fun l _ => (contDiffAt_infty.mp (hq.smoothInv k l) n).mul
    (regular_confPhi hc hn l)

private theorem regular_connection_change (hq : SmoothMetric q qi)
    (hc : ContDiffAt ℝ (↑n + 1) c 0) (hn : c 0 ≠ 0) (k i j : Fin 3) :
    ContDiffAt ℝ n (fun x => confB (q x) (qi x) (fun l => confPhi c l x) k i j) 0 := by
  have hδ (a b : Fin 3) : ContDiffAt ℝ n (fun x => if k = a then confPhi c b x else 0) 0 := by
    by_cases h : k = a
    · simpa [h] using regular_confPhi hc hn b
    · simp only [ite_eq_right h]
      exact contDiffAt_const
  exact ((hδ i j).add (hδ j i)).sub ((contDiffAt_infty.mp (hq.smooth i j) n).mul
    (regular_raised hq hc hn k))

theorem regular_transitionRHS (hq : SmoothMetric q qi) (hq' : SmoothMetric q' qi')
    (h0 : F 0 = 0) (hF : ContDiffAt ℝ (↑n + 1) F 0) (hc : ContDiffAt ℝ (↑n + 1) c 0)
    (hn : c 0 ≠ 0) (a j i : Fin 3) :
    ContDiffAt ℝ n (transitionRHS q qi q' qi' F c a j i) 0 := by
  have hJ := contDiffAt_jacMat (m := n) hF le_rfl
  have hG (m p : Fin 3) : ContDiffAt ℝ n (christoffel q' qi' a m p) (F 0) := by
    rw [h0]
    exact contDiffAt_infty.mp (hq'.connection a m p) n
  exact (ContDiffAt.sum fun k _ => (hJ a k).mul
    ((contDiffAt_infty.mp (hq.connection k i j) n).add
      (regular_connection_change hq hc hn k i j))).sub
    (ContDiffAt.sum fun m _ => ContDiffAt.sum fun p _ =>
      (((hG m p).comp 0 (hF.of_le (by simp))).mul (hJ m i)).mul (hJ p j))

theorem regular_scaleTensor (hq : SmoothMetric q qi) (hq' : SmoothMetric q' qi')
    (h0 : F 0 = 0) (hF : ContDiffAt ℝ (↑n + 1) F 0) (hc : ContDiffAt ℝ (↑n + 1) c 0)
    (hn : c 0 ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ n (scaleTensor q qi q' qi' F c i j) 0 := by
  have hJ := contDiffAt_jacMat (m := n) hF le_rfl
  have hR (a b : Fin 3) : ContDiffAt ℝ n (ricci q' qi' a b) (F 0) := by
    rw [h0]
    exact contDiffAt_infty.mp (hq'.curvature a b) n
  have hP := regular_confPhi hc hn
  exact (((contDiffAt_infty.mp (hq.curvature j i) n).sub
    (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ((hJ a j).mul (hJ b i)).mul
      ((hR a b).comp 0 (hF.of_le (by simp))))).add ((hP i).mul (hP j))).sub
    ((ContDiffAt.sum fun m _ => (hP m).mul (regular_raised hq hc hn m)).mul
      (contDiffAt_infty.mp (hq.smooth i j) n))

theorem regular_scaleRHS (hq : SmoothMetric q qi) (hq' : SmoothMetric q' qi')
    (h0 : F 0 = 0) (hF : ContDiffAt ℝ (↑n + 1) F 0) (hc : ContDiffAt ℝ (↑n + 1) c 0)
    (hn : c 0 ≠ 0) (j i : Fin 3) :
    ContDiffAt ℝ n (scaleRHS q qi q' qi' F c j i) 0 := by
  have hA := regular_scaleTensor hq hq' h0 hF hc hn
  exact ((ContDiffAt.sum fun m _ => (contDiffAt_infty.mp (hq.connection m i j) n).mul
    (regular_confPhi hc hn m)).add (hA i j)).sub
      (((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
        (contDiffAt_infty.mp (hq.smoothInv a b) n).mul (hA a b)).div_const _).mul
          (contDiffAt_infty.mp (hq.smooth i j) n))

/-- A punctured germ equality is locally an ordinary germ equality off the point. -/
theorem punctured_local_eq {X Y : Type*} [TopologicalSpace X] [T1Space X] {o : X}
    {f g : X → Y} (h : f =ᶠ[𝓝[≠] o] g) :
    ∀ᶠ x in 𝓝[≠] o, f =ᶠ[𝓝 x] g := by
  filter_upwards [((eventually_nhdsWithin_iff.mp h).eventually_nhds).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxo
  filter_upwards [hx, isOpen_compl_singleton.mem_nhds hxo] with y hy hyo
  exact hy hyo

private theorem local_data (hq : SmoothMetric q qi) (hq' : SmoothMetric q' qi')
    (h0 : F 0 = 0) (hF : ContinuousAt F 0) (hc : ContinuousAt c 0) (hn : c 0 ≠ 0)
    (hp : pullMetric F q' =ᶠ[𝓝[≠] 0] confMetric c q) :
    ∀ᶠ x in 𝓝[≠] 0, MetricC3 q qi x ∧ MetricC3 q' qi' (F x) ∧ c x ≠ 0 ∧
      pullMetric F q' =ᶠ[𝓝 x] confMetric c q := by
  have hT : Tendsto F (𝓝 0) (𝓝 0) := by simpa [h0] using hF.tendsto
  exact (hq.metricC3.eventually.filter_mono nhdsWithin_le_nhds).and
    (((hT.eventually hq'.metricC3.eventually).filter_mono nhdsWithin_le_nhds).and
      (((hc.eventually_ne hn).filter_mono nhdsWithin_le_nhds).and (punctured_local_eq hp)))

private theorem gain_derivative (hq : SmoothMetric q qi) (hq' : SmoothMetric q' qi')
    (h0 : F 0 = 0) (hn : c 0 ≠ 0)
    (h : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 3 F x ∧ ContDiffAt ℝ 3 c x ∧
      pullMetric F q' x = confMetric c q x)
    (hF : ContDiffAt ℝ (↑n + 1) F 0) (hc : ContDiffAt ℝ (↑n + 1) c 0) :
    ContDiffAt ℝ (↑(n + 1 : ℕ) + 1) F 0 ∧ ContDiffAt ℝ (↑(n + 1 : ℕ) + 1) c 0 := by
  have hd := local_data hq hq' h0 hF.continuousAt hc.continuousAt hn
    (h.mono fun _ hx => hx.2.2)
  have hJ (a j : Fin 3) : ContDiffAt ℝ (↑n + 1) (fun x => jacMat F x a j) 0 := by
    refine regularize_partials (contDiffAt_jacMat hF (m := n) le_rfl a j).continuousAt
      ?_ ?_ (regular_transitionRHS hq hq' h0 hF hc hn a j)
    · filter_upwards [h] with x hx
      exact (contDiffAt_jacMat hx.1 (m := 2) (by norm_num) a j).differentiableAt (by norm_num)
    · intro i
      filter_upwards [h, hd] with x hx hx'
      exact transition_equation hx'.1.metricNear hx'.2.1.metricNear (hx.1.of_le (by norm_num))
        (hx.2.1.differentiableAt (by norm_num)) hx'.2.2.1 hx'.2.2.2 a j i
  have hP (j : Fin 3) : ContDiffAt ℝ (↑n + 1) (confPhi c j) 0 := by
    refine regularize_partials (regular_confPhi hc hn j).continuousAt
      ?_ ?_ (regular_scaleRHS hq hq' h0 hF hc hn j)
    · filter_upwards [h, hd] with x hx hx'
      exact (contDiffAt_confPhi hx.2.1 hx'.2.2.1 j).differentiableAt (by norm_num)
    · intro i
      filter_upwards [h, hd] with x hx hx'
      exact scale_equation hx'.1 hx'.2.1 hx.1 hx.2.1 hx'.2.2.1 hx'.2.2.2 j i
  constructor
  · refine contDiffAt_pi.mpr fun a =>
      regularize_partials (contDiffAt_pi.mp hF a).continuousAt ?_ ?_
        (a := fun j x => jacMat F x a j) ?_
    · filter_upwards [h] with x hx
      exact (contDiffAt_pi.mp hx.1 a).differentiableAt (by norm_num)
    · exact fun _ => Eventually.of_forall fun _ => rfl
    · simpa only [Nat.cast_succ] using hJ a
  · refine regularize_partials hc.continuousAt ?_ ?_
      (a := fun i x => 2 * c x * confPhi c i x) ?_
    · filter_upwards [h] with x hx
      exact hx.2.1.differentiableAt (by norm_num)
    · intro i
      filter_upwards [hd] with x hx
      exact (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hx.2.2.1)).symm
    · intro i
      rw [Nat.cast_succ]
      exact (contDiffAt_const.mul hc).mul (hP i)

/-- Smooth removal for a C¹ transition and C¹ multiplier at the point at infinity. -/
theorem smooth_conformal_extension (hq : SmoothMetric q qi) (hq' : SmoothMetric q' qi')
    (h0 : F 0 = 0) (hn : c 0 ≠ 0)
    (hF : ContDiffAt ℝ 1 F 0) (hc : ContDiffAt ℝ 1 c 0)
    (h : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 3 F x ∧ ContDiffAt ℝ 3 c x ∧
      pullMetric F q' x = confMetric c q x) :
    ContDiffAt ℝ ∞ F 0 ∧ ContDiffAt ℝ ∞ c 0 := by
  have hstep (m : ℕ) : ContDiffAt ℝ (↑m + 1) F 0 ∧ ContDiffAt ℝ (↑m + 1) c 0 := by
    induction m with
    | zero => simpa using And.intro hF hc
    | succ m ih => exact gain_derivative hq hq' h0 hn h ih.1 ih.2
  exact ⟨contDiffAt_infty.mpr fun n => (hstep n).1.of_le (by simp),
    contDiffAt_infty.mpr fun n => (hstep n).2.of_le (by simp)⟩

/-- A punctured C⁴ transition suffices, without assuming differentiability
of the multiplier beyond C¹ at the center. -/
theorem smooth_extension_of_pullback (hq : SmoothMetric q qi) (hq' : SmoothMetric q' qi')
    (h0 : F 0 = 0) (hn : c 0 ≠ 0)
    (hF : ContDiffAt ℝ 1 F 0) (hc : ContDiffAt ℝ 1 c 0)
    (h : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 4 F x ∧ pullMetric F q' x = confMetric c q x) :
    ContDiffAt ℝ ∞ F 0 ∧ ContDiffAt ℝ ∞ c 0 := by
  refine smooth_conformal_extension hq hq' h0 hn hF hc ?_
  have hd := local_data hq hq' h0 hF.continuousAt hc.continuousAt hn (h.mono fun _ hx => hx.2)
  filter_upwards [h, hd] with x hx hx'
  exact ⟨hx.1.of_le (by norm_num),
    regular_multiplier hx'.1 hx'.2.1 hx.1 hx'.2.2.2, hx.2⟩

end StationaryEnds.ADM
