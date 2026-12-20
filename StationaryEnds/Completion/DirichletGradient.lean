module

public import StationaryEnds.Completion.DirichletHessian

/-!
# The Green potential and its first derivatives on the closed ball

A single integrable weight on the difference ball dominates both the kernel
and its directional derivative, away from a null singleton. This proves
integrability at zero scale, convergence there and continuity of the potential
all the way to the prescribed zero trace, even for bounded densities.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


section Domination

/-- The Riesz kernel of order one restricted to the difference ball. -/
noncomputable def weight (z : R3) : ℝ :=
  (closedBall (0:R3) 2).indicator (fun y => ‖y‖ ^ (-2:ℝ)) z

theorem weight_nonneg (z : R3) : 0 ≤ weight z :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem int_weight : Integrable weight := by
  have h : LocallyIntegrable (fun y : R3 => ‖y‖ ^ (-2:ℝ)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (by rw [finrank_R3]; norm_num)
      (α := 2) (C := 1) (by rw [finrank_R3]; norm_num) ?_
      (measurable_norm.pow_const _).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (h.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
    measurableSet_closedBall

noncomputable def weightMass : ℝ := ∫ z : R3, weight z

theorem weightMass_nonneg : 0 ≤ weightMass := integral_nonneg weight_nonneg

theorem ae_off_point (x : R3) :
    ∀ᵐ y ∂volume.restrict (ball (0:R3) 1), x ≠ y := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

variable {x y : R3} {ε : ℝ}

theorem weight_eq (hx : x ∈ closedBall (0:R3) 1) (hy : y ∈ closedBall (0:R3) 1) :
    weight (x-y) = (‖x-y‖ ^ 2)⁻¹ := by
  have h : ‖x-y‖ ≤ 2 := by
    have := norm_sub_le x y
    linarith [mem_closedBall_zero_iff.1 hx, mem_closedBall_zero_iff.1 hy]
  rw [weight, indicator_of_mem (mem_closedBall_zero_iff.2 h), Real.rpow_neg (norm_nonneg _),
    Real.rpow_two]

theorem mirror_ne (hx : x ∈ closedBall (0:R3) 1) (hy : y ∈ closedBall (0:R3) 1)
    (hxy : x ≠ y) : mirror x y ≠ 0 := by
  have h := qs_mirror_ge hx hy 0
  intro hm
  rw [hm] at h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  unfold qs at h
  rw [norm_zero] at h
  nlinarith

theorem abs_g1_qs (hε : ε ≠ 0) (v z : R3) :
    |g1 v ε z| ≤ qs ε z ^ (-(1:ℝ)) * ‖v‖ := by
  have hq := qs_pos hε z
  rw [g1, abs_neg, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq.le _)]
  refine (mul_le_mul_of_nonneg_left (abs_inner_le_qs ε z v) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add hq]
  norm_num

theorem abs_kernel_weight (hε : ε ≠ 0) (hx : x ∈ closedBall (0:R3) 1)
    (hy : y ∈ closedBall (0:R3) 1) (hxy : x ≠ y) :
    |kernel ε x y| ≤ 4 * weight (x-y) := by
  have hq : 0 < ‖x-y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hb (z : R3) (hz : ‖x-y‖ ^ 2 ≤ qs ε z) : |gam ε z| ≤ ‖x-y‖⁻¹ := by
    rw [gam, abs_of_nonneg (Real.rpow_nonneg (qs_pos hε z).le _)]
    refine (Real.rpow_le_rpow_of_nonpos hq hz (by norm_num)).trans_eq ?_
    rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have hd : ‖x-y‖ ≤ 2 := by
    linarith [norm_sub_le x y, mem_closedBall_zero_iff.1 hx, mem_closedBall_zero_iff.1 hy]
  rw [kernel, weight_eq hx hy]
  refine ((abs_sub _ _).trans (add_le_add (hb _ (norm_sq_le_qs ε _))
    (hb _ ((norm_sq_le_qs ε _).trans (qs_mirror_ge hx hy ε))))).trans ?_
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  field_simp
  linarith

theorem abs_K1_weight (hε : ε ≠ 0) (hx : x ∈ closedBall (0:R3) 1)
    (hy : y ∈ closedBall (0:R3) 1) (hxy : x ≠ y) (v : R3) :
    |K1 v ε x y| ≤ 2 * ‖v‖ * weight (x-y) := by
  have hq : 0 < ‖x-y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hb (z : R3) (hz : ‖x-y‖ ^ 2 ≤ qs ε z) : |g1 v ε z| ≤ ‖v‖ * weight (x-y) := by
    refine (abs_g1_qs hε v z).trans ?_
    rw [weight_eq hx hy, mul_comm ‖v‖, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hq hz (by norm_num))
      (norm_nonneg _)
  rw [mul_assoc]
  exact abs_sc_diff (norm_nonneg _) (mem_closedBall_zero_iff.1 hy)
    (hb _ (norm_sq_le_qs ε _)) (hb _ ((norm_sq_le_qs ε _).trans (qs_mirror_ge hx hy ε)))

theorem qs_pow_limit {z : R3} (hz : z ≠ 0) (p : ℝ) :
    Tendsto (fun ε => qs ε z ^ p) (𝓝[>] 0) (𝓝 (qs 0 z ^ p)) := by
  have hc : Continuous (fun e => qs e z) := continuous_const.add (continuous_id.pow 2)
  exact (hc.continuousAt.rpow_const (Or.inl (by simp [qs, hz]))).continuousWithinAt

theorem kernel_limit (hx : x ∈ closedBall (0:R3) 1) (hy : y ∈ closedBall (0:R3) 1)
    (hxy : x ≠ y) :
    Tendsto (fun ε => kernel ε x y) (𝓝[>] 0) (𝓝 (kernel 0 x y)) :=
  (qs_pow_limit (sub_ne_zero.mpr hxy) _).sub (qs_pow_limit (mirror_ne hx hy hxy) _)

theorem K1_limit (hx : x ∈ closedBall (0:R3) 1) (hy : y ∈ closedBall (0:R3) 1)
    (hxy : x ≠ y) (v : R3) :
    Tendsto (fun ε => K1 v ε x y) (𝓝[>] 0) (𝓝 (K1 v 0 x y)) := by
  have hg (z : R3) (hz : z ≠ 0) :
      Tendsto (fun ε => g1 v ε z) (𝓝[>] 0) (𝓝 (g1 v 0 z)) :=
    ((qs_pow_limit hz _).mul_const _).neg
  exact (hg _ (sub_ne_zero.mpr hxy)).sub ((hg _ (mirror_ne hx hy hxy)).const_mul _)

end Domination

/-- A sequence of scales, all in (0,1]. -/
noncomputable def step (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1 := by
  unfold step
  rw [div_le_iff₀ (by positivity)]
  simp

theorem step_limit : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall step_pos⟩

section Integration

variable {f : R3 → ℝ} {M : ℝ} {x : R3}

theorem weight_bound {C : ℝ} (hC : 0 ≤ C) {g : R3 → ℝ}
    (hg : ∀ y ∈ ball (0:R3) 1, x ≠ y → |g y| ≤ C * weight (x-y)) :
    |∫ y in ball (0:R3) 1, g y| ≤ C * weightMass := by
  have hi := (int_weight.comp_sub_left x).const_mul C
  have hn : 0 ≤ᵐ[volume] (fun y => C * weight (x-y)) :=
    Eventually.of_forall fun y => mul_nonneg hC (weight_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.restrict ?_).trans
    ((setIntegral_le_integral hi hn).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball, ae_off_point x] with y hy hxy
    rw [Real.norm_eq_abs]
    exact hg y hy hxy
  · rw [integral_const_mul, integral_sub_left_eq_self weight volume x]
    rfl

theorem weighted_limit {C : ℝ} {K : ℝ → R3 → ℝ}
    (hf : IntegrableOn f (ball 0 1)) (hs : ∀ y ∈ ball (0:R3) 1, |f y| ≤ M)
    (hc : ∀ ε, 0 < ε → ContinuousOn (K ε) (closedBall 0 1))
    (hb : ∀ ε, 0 < ε → ∀ y ∈ ball (0:R3) 1, x ≠ y → |K ε y| ≤ C * weight (x-y))
    (hl : ∀ y ∈ ball (0:R3) 1, x ≠ y → Tendsto (fun ε => K ε y) (𝓝[>] 0) (𝓝 (K 0 y))) :
    IntegrableOn (fun y => f y * K 0 y) (ball 0 1) ∧
    Tendsto (fun n => ∫ y in ball (0:R3) 1, f y * K (step n) y) atTop
      (𝓝 (∫ y in ball (0:R3) 1, f y * K 0 y)) := by
  let ν := volume.restrict (ball (0:R3) 1)
  let b := fun y => M * (C * weight (x-y))
  have hi : Integrable b ν := (((int_weight.comp_sub_left x).const_mul C).const_mul M).restrict
  have hm : ∀ n, AEStronglyMeasurable (fun y => f y * K (step n) y) ν :=
    fun n => (int_mul hf (hc _ (step_pos n))).aestronglyMeasurable
  have he : ∀ᵐ y ∂ν, Tendsto (fun n => f y * K (step n) y) atTop (𝓝 (f y * K 0 y)) ∧
      ∀ n, ‖f y * K (step n) y‖ ≤ b y := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_off_point x] with y hy hxy
    refine ⟨((hl y hy hxy).comp step_limit).const_mul _, fun n => ?_⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hs y hy) (hb _ (step_pos n) y hy hxy)
      (abs_nonneg _) ((abs_nonneg _).trans (hs y hy))
  have ha := he.mono (fun _ h => h.1)
  exact ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ha)
    (he.mono (fun _ h => le_of_tendsto h.1.norm (Eventually.of_forall h.2))),
    tendsto_integral_of_dominated_convergence b hm hi
      (fun n => he.mono (fun _ h => h.2 n)) ha⟩

/-- The integral of the first derivative of the Green kernel. -/
noncomputable def gradient (f : R3 → ℝ) (v x : R3) : ℝ :=
  ∫ y in ball (0:R3) 1, f y * K1 v 0 x y

theorem potential_limit (hf : IntegrableOn f (ball 0 1)) (hs : ∀ y ∈ ball (0:R3) 1, |f y| ≤ M)
    (hx : x ∈ closedBall (0:R3) 1) :
    IntegrableOn (fun y => f y * kernel 0 x y) (ball 0 1) ∧
    Tendsto (fun n => potential f (step n) x) atTop (𝓝 (potential f 0 x)) :=
  weighted_limit (K := fun ε => kernel ε x) hf hs
    (fun _ he => joint_fixed (smooth_kernel he.ne') x)
    (fun _ he _ hy => abs_kernel_weight he.ne' hx (ball_subset_closedBall hy))
    (fun _ hy => kernel_limit hx (ball_subset_closedBall hy))

theorem gradient_limit (hf : IntegrableOn f (ball 0 1)) (hs : ∀ y ∈ ball (0:R3) 1, |f y| ≤ M)
    (hx : x ∈ closedBall (0:R3) 1) (v : R3) :
    IntegrableOn (fun y => f y * K1 v 0 x y) (ball 0 1) ∧
    Tendsto (fun n => dir v (potential f (step n)) x) atTop (𝓝 (gradient f v x)) := by
  have h := weighted_limit (K := fun ε => K1 v ε x) (C := 2 * ‖v‖) (x := x) hf hs
    (fun _ he => joint_fixed (smooth_K1 he.ne' v) x)
    (fun _ he _ hy hxy => abs_K1_weight he.ne' hx (ball_subset_closedBall hy) hxy v)
    (fun _ hy hxy => K1_limit hx (ball_subset_closedBall hy) hxy v)
  exact ⟨h.1, h.2.congr (fun n => (congrFun (dir_potential hf (step_pos n).ne' v) x).symm)⟩

theorem potential_bound (hM : 0 ≤ M) (hs : ∀ y ∈ ball (0:R3) 1, |f y| ≤ M)
    (hx : x ∈ closedBall (0:R3) 1) {ε : ℝ} (hε : ε ≠ 0) :
    |potential f ε x| ≤ M * 4 * weightMass := by
  refine weight_bound (x := x) (by positivity) ?_
  intro y hy hxy
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hs _ hy) (abs_kernel_weight hε hx (ball_subset_closedBall hy) hxy)
    (abs_nonneg _) hM

theorem gradient_bound (hf : IntegrableOn f (ball 0 1)) (hM : 0 ≤ M)
    (hs : ∀ y ∈ ball (0:R3) 1, |f y| ≤ M) (hx : x ∈ closedBall (0:R3) 1)
    {ε : ℝ} (hε : ε ≠ 0) (v : R3) :
    |dir v (potential f ε) x| ≤ 2 * weightMass * M * ‖v‖ := by
  rw [dir_potential hf hε, show 2 * weightMass * M * ‖v‖ = M * (2 * ‖v‖) * weightMass by ring]
  refine weight_bound (x := x) (by positivity) ?_
  intro y hy hxy
  rw [abs_mul, mul_assoc M]
  exact mul_le_mul (hs _ hy) (abs_K1_weight hε hx (ball_subset_closedBall hy) hxy v)
    (abs_nonneg _) hM

theorem potential_lip (hf : IntegrableOn f (ball 0 1)) (hM : 0 ≤ M)
    (hs : ∀ y ∈ ball (0:R3) 1, |f y| ≤ M)
    (x : R3) (hx : x ∈ closedBall (0:R3) 1) (y : R3) (hy : y ∈ closedBall (0:R3) 1) :
    |potential f 0 x - potential f 0 y| ≤ 2 * weightMass * M * dist x y := by
  refine le_of_tendsto (((potential_limit hf hs hx).2.sub
    (potential_limit hf hs hy).2).abs) ?_
  refine Eventually.of_forall fun n => ?_
  rw [← Real.norm_eq_abs, dist_eq_norm]
  refine (convex_closedBall (0:R3) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => differentiable_smooth (smooth_potential hf (step_pos n).ne') z)
    (fun z hz => ?_) hy hx
  exact ContinuousLinearMap.opNorm_le_bound _ (by have := weightMass_nonneg; positivity)
    (fun v => by
      rw [Real.norm_eq_abs]
      exact gradient_bound hf hM hs hz (step_pos n).ne' v)

theorem potential_cont (hf : IntegrableOn f (ball 0 1)) (hM : 0 ≤ M)
    (hs : ∀ y ∈ ball (0:R3) 1, |f y| ≤ M) :
    ContinuousOn (potential f 0) (closedBall 0 1) := by
  refine (LipschitzOnWith.of_dist_le_mul
    (K := ⟨2 * weightMass * M, by have := weightMass_nonneg; positivity⟩) ?_).continuousOn
  intro x hx y hy
  rw [Real.dist_eq]
  exact potential_lip hf hM hs x hx y hy

end Integration

end StationaryEnds.Completion.Green
