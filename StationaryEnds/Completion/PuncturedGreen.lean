module

public import StationaryEnds.Completion.PuncturedMaximum

/-!
# Lipschitz gain from a mildly singular Poisson source

For |f(y)| ≤ M |y|⁻¹ᐟ² the product of the differentiated Green kernel
with the forcing is controlled by two translates of |z|⁻⁵ᐟ². Their finite
mass gives a Lipschitz bound independent of an inner truncation radius.
Annular comparison transfers this bound to a punctured solution.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Punctured

open Green

/-- The singularity |z|⁻⁵ᐟ² remains locally integrable in dimension three. -/
noncomputable def weight52 (z : R3) : ℝ :=
  (closedBall (0:R3) 2).indicator (fun y => ‖y‖ ^ (-(5/2):ℝ)) z

theorem weight52_nonneg (z : R3) : 0 ≤ weight52 z :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem int_weight52 : Integrable weight52 := by
  have h : LocallyIntegrable (fun y : R3 => ‖y‖ ^ (-(5/2):ℝ)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (by rw [finrank_R3]; norm_num)
      (α := 5/2) (C := 1) (by rw [finrank_R3]; norm_num) ?_
      (measurable_norm.pow_const _).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (h.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
    measurableSet_closedBall

noncomputable def mass52 : ℝ := ∫ z : R3, weight52 z

theorem mass52_nonneg : 0 ≤ mass52 := integral_nonneg weight52_nonneg

variable {x y : R3}

theorem weight_product (hx : x ∈ closedBall (0:R3) 1) (hy : y ∈ shell)
    (hne : x ≠ y) :
    ‖y‖^(-(1/2):ℝ) * weight (x-y) ≤ weight52 y + weight52 (x-y) := by
  have ht := mem_closedBall_zero_iff.mp hx
  have hu := mem_closedBall_zero_iff.mp hy.1
  have hsub : x - y ∈ closedBall (0:R3) 2 :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_sub_le x y])
  have hy' : y ∈ closedBall (0:R3) 2 := mem_closedBall_zero_iff.mpr (by linarith)
  have hp := norm_pos_iff.mpr (nonzero hy)
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rcases le_total ‖x-y‖ ‖y‖ with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (weight52_nonneg _))
    rw [weight, weight52, indicator_of_mem hsub, indicator_of_mem hsub]
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hq h (by norm_num : (-(1/2):ℝ) ≤ 0))
      (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
    rw [← Real.rpow_add hq]
    norm_num
  · refine le_trans ?_ (le_add_of_nonneg_right (weight52_nonneg _))
    rw [weight, weight52, indicator_of_mem hsub, indicator_of_mem hy']
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp h (by norm_num : (-2:ℝ) ≤ 0))
      (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
    rw [← Real.rpow_add hp]
    norm_num

variable {f : Scalar} {M C : ℝ}

theorem weighted_integral {g : Scalar} (hC : 0 ≤ C)
    (hg : ∀ y ∈ punct 1, x ≠ y → |g y| ≤ C * (weight52 y + weight52 (x-y))) :
    |∫ y in ball (0:R3) 1, g y| ≤ C * (mass52 + mass52) := by
  have hi := (int_weight52.add (int_weight52.comp_sub_left x)).const_mul C
  have hn : 0 ≤ᵐ[volume] (fun y => C * (weight52 y + weight52 (x-y))) :=
    Eventually.of_forall fun y => mul_nonneg hC
      (add_nonneg (weight52_nonneg _) (weight52_nonneg _))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.restrict ?_).trans
    ((setIntegral_le_integral hi hn).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball, ae_off_point x, ae_off_point 0]
      with y hy hxy hy0
    rw [Real.norm_eq_abs]
    exact hg y ⟨hy,ne_comm.mp hy0⟩ hxy
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add int_weight52 (int_weight52.comp_sub_left x),
      integral_sub_left_eq_self weight52 volume x]
    rfl

/-- A derivative estimate using the weighted source bound, independent of
the much larger unweighted bound at a cutoff scale. -/
theorem singular_gradient (hf : IntegrableOn f B) (hM : 0 ≤ M)
    (hs : ∀ y ∈ punct 1, |f y| ≤ M * ‖y‖^(-(1/2):ℝ))
    (hx : x ∈ closedBall (0:R3) 1) {ε : ℝ} (he : ε ≠ 0) (v : R3) :
    |dir v (potential f ε) x| ≤ 4 * M * mass52 * ‖v‖ := by
  rw [dir_potential hf he, show 4 * M * mass52 * ‖v‖ =
    M * (2*‖v‖) * (mass52 + mass52) by ring]
  refine weighted_integral (x := x) (by positivity) ?_
  intro y hy hxy
  rw [abs_mul]
  refine (mul_le_mul (hs y hy) (abs_K1_weight he hx (ball_subset_closedBall hy.1) hxy v)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm M]
  exact mul_le_mul_of_nonneg_left (weight_product hx (closed_of_punct hy) hxy) (by positivity)

theorem singular_lipschitz {A : ℝ}
    (hf : IntegrableOn f B) (hb : ∀ y ∈ B, |f y| ≤ A) (hM : 0 ≤ M)
    (hs : ∀ y ∈ punct 1, |f y| ≤ M * ‖y‖^(-(1/2):ℝ))
    (hx : x ∈ closedBall (0:R3) 1) (hy : y ∈ closedBall (0:R3) 1) :
    |potential f 0 x - potential f 0 y| ≤ 4 * M * mass52 * dist x y := by
  refine le_of_tendsto (((potential_limit hf hb hx).2.sub
    (potential_limit hf hb hy).2).abs) ?_
  refine Eventually.of_forall fun n => ?_
  rw [← Real.norm_eq_abs, dist_eq_norm]
  refine (convex_closedBall (0:R3) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => differentiable_smooth (smooth_potential hf (step_pos n).ne') z)
    (fun z hz => ?_) hy hx
  exact ContinuousLinearMap.opNorm_le_bound _ (by have := mass52_nonneg; positivity)
    (fun v => by
      rw [Real.norm_eq_abs]
      exact singular_gradient hf hM hs hz (step_pos n).ne' v)

noncomputable def trim (r : ℝ) (f : Scalar) : Scalar := fun x => (1 - cut 0 r x) * f x

theorem trim_off {r : ℝ} (hr : 0 < r) (hx : x ∈ openAnnulus r) : trim r f x = f x := by
  have h : x ∉ ball (0:R3) (3/4*r) :=
    fun h => hx.2 (ball_subset_closedBall (ball_subset_ball (by linarith) h))
  rw [trim, cut_eq_zero hr h, sub_zero, one_mul]

theorem trim_le (r : ℝ) (f : Scalar) (x : R3) : |trim r f x| ≤ |f x| := by
  rw [trim,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cut_le_one _ _ _))]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (cut_nonneg _ _ _))

theorem trim_regular {R r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ 1 f (punct R)) : ContDiffOn ℝ 1 (trim r f) (ball 0 R) := by
  intro x hx
  by_cases h0 : x = 0
  · subst x
    refine (ContDiffAt.congr_of_eventuallyEq
      (contDiffAt_const (c := (0:ℝ))) ?_).contDiffWithinAt
    filter_upwards [ball_mem_nhds (0:R3) (show 0 < r/2 by positivity)] with y hy
    rw [trim, cut_eq_one hr (ball_subset_closedBall hy), sub_self, zero_mul]
  have hd := (hf.contDiffAt ((isOpen_punct _).mem_nhds ⟨hx,h0⟩))
  exact (((contDiffAt_const.sub ((contDiff_cut 0 r).of_le
    (by simp : (1:WithTop ℕ∞) ≤ (⊤:ℕ∞))).contDiffAt).mul hd)).contDiffWithinAt

theorem source_on_larger_ball {R : ℝ} (hR : 1 < R) (hf : ContDiffOn ℝ 1 f (ball 0 R)) :
    ∃ A : ℝ, Source (1/2) A f := by
  have hs : closedBall (0:R3) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have ht : B ⊆ ball (0:R3) R := ball_subset_ball hR.le
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hf.continuousOn.mono hs)
  obtain ⟨L,hL⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hs)
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA _ (mem_closedBall_self zero_le_one))
  have hl : 0 ≤ L := (norm_nonneg _).trans (hL _ (mem_closedBall_self zero_le_one))
  let C := L * 2 ^ (1-(1/2:ℝ))
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨A+C,by norm_num,by norm_num,add_nonneg ha hc,?_,?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hA _ (ball_subset_closedBall hx)).trans (le_add_of_nonneg_right hc)
  have h1 : HolderOn (1/2) C B f := by
    refine holderOn_of_lipschitz hl (by norm_num : (1/2:ℝ) ≤ 1) ?_ ?_
    · intro x hx y hy
      rw [dist_eq_norm]
      linarith [norm_sub_le x y, mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy]
    intro x hx y hy
    rw [← Real.norm_eq_abs, dist_eq_norm]
    exact (convex_ball (0:R3) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun _ hz => (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (ht hz)))
      (fun _ hz => hL _ (ball_subset_closedBall hz)) hy hx
  exact fun x hx y hy => (h1 x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (by positivity))

noncomputable def sourceCost (M : ℝ) : ℝ :=
  4 * (|(-3 * I0)⁻¹| * M) * mass52

theorem sourceCost_nonneg (hM : 0 ≤ M) : 0 ≤ sourceCost M := by
  unfold sourceCost
  have := mass52_nonneg
  positivity

theorem singular_solution {A : ℝ} (hf : Source (1/2) A f) (hM : 0 ≤ M)
    (hs : ∀ y ∈ punct 1, |f y| ≤ M * ‖y‖^(-(1/2):ℝ))
    (hx : x ∈ closedBall (0:R3) 1) (hy : y ∈ closedBall (0:R3) 1) :
    |zeroSolution f x - zeroSolution f y| ≤ sourceCost M * dist x y := by
  have h := hf.const_mul (-3 * I0)⁻¹
  refine singular_lipschitz h.int h.sup (mul_nonneg (abs_nonneg _) hM) ?_ hx hy
  intro z hz
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs _ hz) (abs_nonneg _)

/-- The first regularity gain needs only the weaker |x|⁻¹ᐟ² source bound.
This avoids using pre-existing improved decay of the differentiated metric. -/
theorem zero_trace_lipschitz {u : Scalar} {R N : ℝ}
    (hR : 1 < R) (hu : ContDiffOn ℝ 2 u (punct 1)) (hc : ContinuousOn u shell)
    (ho : EqOn u (fun _ => 0) (sphere (0:R3) 1))
    (hb : ∀ y ∈ shell, |u y| ≤ N)
    (hf : ContDiffOn ℝ 1 (lapl u) (punct R)) (hM : 0 ≤ M)
    (hs : ∀ y ∈ punct 1, |lapl u y| ≤ M * ‖y‖^(-(1/2):ℝ))
    (hx : x ∈ shell) (hy : y ∈ shell) :
    |u x - u y| ≤ sourceCost M * dist x y := by
  let v : ℝ → Scalar := fun r => zeroSolution (trim r (lapl u))
  have hsrc (r : ℝ) (hr : 0 < r) := source_on_larger_ball hR (trim_regular hr hf)
  have hsol (r : ℝ) (hr : 0 < r) :
      SolvesDirichlet (v r) (trim r (lapl u)) (fun _ => 0) := by
    obtain ⟨A,hA⟩ := hsrc r hr
    exact hA.zero_solves
  have hl (r : ℝ) (hr : 0 < r) (x : R3) (hx : x ∈ closedBall (0:R3) 1)
      (y : R3) (hy : y ∈ closedBall (0:R3) 1) :
      |v r x - v r y| ≤ sourceCost M * dist x y := by
    obtain ⟨A,hA⟩ := hsrc r hr
    exact singular_solution hA hM (fun z hz => (trim_le _ _ _).trans (hs z hz)) hx hy
  have ht (x : R3) (hx : x ∈ shell) : Tendsto (fun r => v r x) (𝓝[>] 0) (𝓝 (u x)) := by
    refine approximation (M := N + sourceCost M*2) hu hc
      (fun r hr _ => (hsol r hr).regular) (fun r hr _ => (hsol r hr).continuous)
      (fun r hr _ z hz => (trim_off hr hz).symm.trans ((hsol r hr).lapl_eq hz.1).symm)
      (fun r hr _ => ho.trans (hsol r hr).trace.symm) ?_ hx
    intro r hr hr1 y hy
    have he := mem_sphere_zero_iff_norm.mp hy
    have hy' : y ∈ shell :=
      ⟨mem_closedBall_zero_iff.mpr (he.le.trans hr1.le),norm_pos_iff.mp (hr.trans_eq he.symm)⟩
    have hv := hl r hr y hy'.1 (ev 0) (mem_closedBall_zero_iff.mpr (norm_ev _).le)
    rw [(hsol r hr).trace (mem_sphere_zero_iff_norm.mpr (norm_ev _)), sub_zero] at hv
    refine (abs_sub _ _).trans (add_le_add (hb _ hy') (hv.trans
      (mul_le_mul_of_nonneg_left ?_ (sourceCost_nonneg hM))))
    rw [dist_eq_norm]
    linarith [norm_sub_le y (ev 0),norm_ev 0]
  refine le_of_tendsto (((ht x hx).sub (ht y hy)).abs) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hl r hr _ hx.1 _ hy.1

end Punctured

end StationaryEnds.Completion.Coupled
