module

public import StationaryEnds.Completion.DirichletPeak

/-!
# Quantitative cancellation of the Green Hessian

Subtract the density at the evaluation point. The Hölder power in the
resulting integrand offsets the singularity of the differentiated kernels.
We compare scales by differentiating in ε and base points at the scale
of their separation by a spatial mean value estimate.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


section Bounds

variable {ε : ℝ} {x y : R3}

theorem mirror_pow_le (hε : ε ≠ 0) (hx : x ∈ ball (0:R3) 1)
    (hy : y ∈ ball (0:R3) 1) {q : ℝ} (hq : q ≤ 0) :
    qs ε (mirror x y) ^ q ≤ qs ε (x - y) ^ q :=
  Real.rpow_le_rpow_of_nonpos (qs_pos hε _)
    (qs_mirror_ge (ball_subset_closedBall hx) (ball_subset_closedBall hy) ε) hq

theorem abs_sc_diff {a b A t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |a| ≤ A) (hb : |b| ≤ A) : |a - t * b| ≤ 2 * A := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ht, two_mul]
  exact add_le_add ha ((mul_le_of_le_one_left (abs_nonneg _) ht1).trans hb)

theorem abs_K2 (hε : ε ≠ 0) (hx : x ∈ ball (0:R3) 1)
    (hy : y ∈ ball (0:R3) 1) (v : R3) :
    |K2 v ε x y| ≤ 8 * qs ε (x-y) ^ (-(3/2 : ℝ)) * ‖v‖ ^ 2 := by
  rw [show (8:ℝ) = 2 * 4 by norm_num, mul_assoc 2, mul_assoc 2]
  apply abs_sc_diff (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hy).le)
    (abs_k2_le hε v _)
  exact (abs_k2_le hε v _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mirror_pow_le hε hx hy (by norm_num)) (by norm_num)) (sq_nonneg _))

/-- Derivative of the directional Hessian in the smoothing scale. -/
noncomputable def Kscale (v : R3) (ε : ℝ) (x y : R3) : ℝ :=
  kε v ε (x - y) - ‖y‖ ^ 2 * kε v ε (mirror x y)

theorem hasDerivAt_K2 (hε : ε ≠ 0) (v x y : R3) :
    HasDerivAt (fun e => K2 v e x y) (Kscale v ε x y) ε :=
  (hasDerivAt_k2_eps v _ hε).sub ((hasDerivAt_k2_eps v _ hε).const_mul _)

theorem measurable_Kscale (hε : ε ≠ 0) (v x : R3) : Measurable (Kscale v ε x) := by
  have hr : Measurable ray :=
    Measurable.ite (measurableSet_singleton (0:R3)) measurable_const
      (measurable_norm.inv.smul measurable_id)
  have hm : Measurable (mirror x) := (measurable_norm.smul measurable_const).sub hr
  have hk := (continuous_kε hε v).measurable
  exact (hk.comp (measurable_const.sub measurable_id)).sub
    ((measurable_norm.pow_const 2).mul (hk.comp hm))

theorem abs_Kscale (hε : 0 < ε) (hx : x ∈ ball (0:R3) 1)
    (hy : y ∈ ball (0:R3) 1) (v : R3) :
    |Kscale v ε x y| ≤ 36 * ε * qs ε (x-y) ^ (-(5/2 : ℝ)) * ‖v‖ ^ 2 := by
  have h (z : R3) := abs_kε_le hε.ne' v z
  simp only [abs_of_pos hε] at h
  rw [show (36:ℝ) = 2 * 18 by norm_num, mul_assoc 2, mul_assoc 2, mul_assoc 2]
  apply abs_sc_diff (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hy).le)
    (h _)
  exact (h _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mirror_pow_le hε.ne' hx hy (by norm_num)) (by positivity))
      (sq_nonneg _))

noncomputable def DK (v : R3) (ε : ℝ) (x y : R3) : R3 →L[ℝ] ℝ :=
  k3 v ε (x - y) - ‖y‖ ^ 3 • k3 v ε (mirror x y)

theorem hasFDerivAt_K2 (hε : ε ≠ 0) (v x y : R3) :
    HasFDerivAt (fun z => K2 v ε z y) (DK v ε x y) x := by
  have h := ((hasFDerivAt_k2 hε v _).comp x ((hasFDerivAt_id x).sub_const y)).sub
    (((hasFDerivAt_k2 hε v _).comp x (hasFDerivAt_mirror x y)).const_mul (‖y‖^2))
  refine h.congr_fderiv ?_
  ext u
  simp [DK]
  ring

theorem norm_DK (hε : ε ≠ 0) (hx : x ∈ ball (0:R3) 1)
    (hy : y ∈ ball (0:R3) 1) (v : R3) :
    ‖DK v ε x y‖ ≤ 48 * qs ε (x-y) ^ (-(2 : ℝ)) * ‖v‖ ^ 2 := by
  unfold DK
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), show (48:ℝ) = 2 * 24 by norm_num,
    mul_assoc 2, mul_assoc 2, two_mul]
  exact add_le_add (norm_k3_le hε v _)
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (mem_ball_zero_iff.1 hy).le)).trans ((norm_k3_le hε v _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mirror_pow_le hε hx hy (by norm_num)) (by norm_num)) (sq_nonneg _))))

theorem qs_nearby {z : R3} (hε : 0 < ε) (hz : z ∈ closedBall x ε) (y : R3) :
    qs ε (z-y) ^ (-(2 : ℝ)) ≤ 9 * qs ε (x-y) ^ (-(2 : ℝ)) := by
  have h := norm_add_le (x-z) (z-y)
  rw [sub_add_sub_cancel] at h
  have hxz : ‖x-z‖ ≤ ε := by rw [← dist_eq_norm, dist_comm]; exact hz
  have hs : qs ε (x-y) ≤ 3 * qs ε (z-y) := by
    unfold qs
    have hu := pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add_left hxz _)) 2
    nlinarith [sq_nonneg (ε - ‖z - y‖)]
  have hp := qs_pos hε.ne' (z-y)
  have hq := qs_pos hε.ne' (x-y)
  rw [Real.rpow_neg hp.le, Real.rpow_neg hq.le, Real.rpow_two, Real.rpow_two]
  field_simp
  nlinarith [pow_le_pow_left₀ hq.le hs 2]

/-- At spatial scale ε, compare the Hessians at points at distance ε. -/
theorem K2_diff {w : R3} (hx : x ∈ ball (0:R3) 1) (hw : w ∈ ball (0:R3) 1)
    (hy : y ∈ ball (0:R3) 1) (hε : 0 < ε) (he : dist w x = ε) (v : R3) :
    |K2 v ε w y - K2 v ε x y| ≤ 432 * qs ε (x-y) ^ (-(2 : ℝ)) * ‖v‖ ^ 2 * ε := by
  let s := ball (0:R3) 1 ∩ closedBall x ε
  have hs : Convex ℝ s := (convex_ball _ _).inter (convex_closedBall _ _)
  have hxs : x ∈ s := ⟨hx, mem_closedBall_self hε.le⟩
  have hws : w ∈ s := ⟨hw, mem_closedBall.2 he.le⟩
  rw [← Real.norm_eq_abs]
  conv_rhs => arg 2; rw [← he, dist_eq_norm]
  refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := fun z => K2 v ε z y) (f' := fun z => DK v ε z y)
    (fun z _ => (hasFDerivAt_K2 hε.ne' v z y).hasFDerivWithinAt) (fun z hz => ?_) hxs hws
  refine (norm_DK hε.ne' hz.1 hy v).trans ?_
  conv_rhs => rw [show (432:ℝ) = 48 * 9 by norm_num, mul_assoc 48]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (qs_nearby hε hz.2 y) (by norm_num : (0:ℝ) ≤ 48)) (sq_nonneg _)

end Bounds

section Hessian

variable {ε μ H : ℝ} {x : R3} {f : R3 → ℝ}

/-- Freeze the source at x. Zero at x gives an additional positive power
of the distance, enough to integrate the singularity of the Hessian. -/
noncomputable def centered (f : R3 → ℝ) (x : R3) (y : R3) : ℝ := f y - f x

theorem int_centered (hf : IntegrableOn f (ball 0 1)) (x : R3) :
    IntegrableOn (centered f x) (ball 0 1) :=
  hf.sub (integrableOn_const (C := f x) measure_ball_ne_top)

theorem abs_centered (hH : HolderOn μ H (ball 0 1) f) (hx : x ∈ ball (0:R3) 1)
    {y : R3} (hy : y ∈ ball (0:R3) 1) : |centered f x y| ≤ H * ‖x-y‖ ^ μ := by
  simpa only [centered, dist_comm y x, dist_eq_norm] using hH y hy x hx

theorem d2_centered (hf : IntegrableOn f (ball 0 1)) (hε : ε ≠ 0) (x w v : R3) :
    d2 v (potential (centered f x) ε) w =
      d2 v (potential f ε) w - f x * d2 v (potential (fun _ => 1) ε) w := by
  rw [d2_potential (int_centered hf x) hε, d2_potential hf hε, d2_potential int_one hε]
  simp only [centered, sub_mul, one_mul]
  rw [integral_sub (int_mul hf (joint_fixed (smooth_K2 hε v) w))
    (int_mul (integrableOn_const (C := f x) measure_ball_ne_top)
      (joint_fixed (smooth_K2 hε v) w)), integral_const_mul]

theorem int_K2 (hf : IntegrableOn f (ball 0 1)) (hε : ε ≠ 0) (v x : R3) :
    IntegrableOn (fun y => f y * K2 v ε x y) (ball 0 1) :=
  int_mul hf (joint_fixed (smooth_K2 hε v) x)

theorem deriv_d2 (hf : IntegrableOn f (ball 0 1)) (hε : 0 < ε)
    (hx : x ∈ ball (0:R3) 1) (v : R3) :
    HasDerivAt (fun e => d2 v (potential f e) x)
      (∫ y in ball (0:R3) 1, f y * Kscale v ε x y) ε := by
  have hs : Ioo (ε / 2) (2 * ε) ∈ 𝓝 ε := Ioo_mem_nhds (by linarith) (by linarith)
  let C := 36 * (2 * ε) * ((ε / 2) ^ 2) ^ (-(5/2 : ℝ)) * ‖v‖ ^ 2
  have hb : ∀ e ∈ Ioo (ε / 2) (2 * ε), ∀ y ∈ ball (0:R3) 1, |Kscale v e x y| ≤ C := by
    intro e he y hy
    have he0 : 0 < e := by linarith [he.1]
    refine (abs_Kscale he0 hx hy v).trans ?_
    have h1 := qs_rpow_le_of_le (by positivity : 0 < (ε / 2)^2)
      (by nlinarith [he.1] : (ε / 2)^2 ≤ e^2) (by norm_num : (0:ℝ) ≤ 5/2) (x-y)
    have h2 : 0 ≤ qs e (x-y) ^ (-(5/2 : ℝ)) := (directQ_nonneg _ _ _)
    unfold C
    gcongr
    exact he.2.le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (ball (0:R3) 1))
    (F := fun e y => f y * K2 v e x y) (F' := fun e y => f y * Kscale v e x y)
    (bound := fun y => |f y| * C) hs ?_ (int_K2 hf hε.ne' v x)
    ((hf.aemeasurable.mul (measurable_Kscale hε.ne' v x).aemeasurable).aestronglyMeasurable)
    ?_ (hf.abs.mul_const C) ?_
  · refine h.2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hε.ne'] with e he using congrFun (d2_potential hf he v) x
  · filter_upwards [hs] with e he
    exact (int_K2 hf (show 0 < e by linarith [he.1]).ne' v x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    intro e he
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ he _ hy) (abs_nonneg _)
  · refine Eventually.of_forall fun y e he => ?_
    exact (hasDerivAt_K2 (show 0 < e by linarith [he.1]).ne' v x y).const_mul _

theorem weighted_qs {q C : ℝ} (hμ : 0 ≤ μ) (hq : 3/2 < q - μ/2)
    (hε : 0 < ε) (hC : 0 ≤ C) {g : R3 → ℝ}
    (hb : ∀ y ∈ ball (0:R3) 1,
      |g y| ≤ C * (qs ε (x-y) ^ (-q) * ‖x-y‖ ^ μ)) :
    |∫ y in ball (0:R3) 1, g y| ≤
      C * (ε ^ (3 - 2*q + μ) * ∫ z : R3, qs 1 z ^ (-q) * ‖z‖ ^ μ) := by
  let w := fun y : R3 => C * (qs ε (x-y) ^ (-q) * ‖x-y‖ ^ μ)
  have hw : Integrable w := ((integrable_qs_rpow_neg_mul hε.ne' hμ hq).comp_sub_left x).const_mul C
  have hn : 0 ≤ᵐ[volume] w := Eventually.of_forall fun y => mul_nonneg hC
    (mul_nonneg (Real.rpow_nonneg (qs_pos hε.ne' _).le _) (Real.rpow_nonneg (norm_nonneg _) _))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hw.restrict ?_).trans
    ((setIntegral_le_integral hw hn).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs]
    exact hb y hy
  · unfold w
    rw [integral_const_mul,
      integral_sub_left_eq_self (fun z => qs ε z ^ (-q) * ‖z‖ ^ μ) volume x,
      integral_qs_scale hε]

theorem centered_scale_bound (hμ : 0 ≤ μ) (hμ1 : μ < 1) (h0 : 0 ≤ H)
    (hH : HolderOn μ H (ball 0 1) f) (hε : 0 < ε) (hx : x ∈ ball (0:R3) 1) (v : R3) :
    |∫ y in ball (0:R3) 1, centered f x y * Kscale v ε x y| ≤
      36 * ‖v‖ ^ 2 * H * J1 μ * ε ^ (μ - 1) := by
  refine (weighted_qs (x := x) (q := 5/2) (C := 36 * ε * ‖v‖^2 * H)
    hμ (by linarith) hε (by positivity) ?_).trans_eq ?_
  · intro y hy
    rw [abs_mul]
    refine (mul_le_mul (abs_centered hH hx hy) (abs_Kscale hε hx hy v)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · have he : ε ^ (3 - 2 * (5/2 : ℝ) + μ) * ε = ε ^ (μ - 1) := by
      rw [← Real.rpow_add_one hε.ne']
      ring_nf
    rw [← he, J1]
    ring

theorem centered_space_bound {w : R3} (hf : IntegrableOn f (ball 0 1))
    (hμ : 0 ≤ μ) (hμ1 : μ < 1) (h0 : 0 ≤ H) (hH : HolderOn μ H (ball 0 1) f)
    (hx : x ∈ ball (0:R3) 1) (hw : w ∈ ball (0:R3) 1) (hε : 0 < ε)
    (he : dist w x = ε) (v : R3) :
    |d2 v (potential (centered f x) ε) w - d2 v (potential (centered f x) ε) x| ≤
      432 * ‖v‖ ^ 2 * H * J2 μ * ε ^ μ := by
  rw [d2_potential (int_centered hf x) hε.ne', ← integral_sub
    (int_K2 (int_centered hf x) hε.ne' v w) (int_K2 (int_centered hf x) hε.ne' v x)]
  refine (weighted_qs (x := x) (q := 2) (C := 432 * ε * ‖v‖^2 * H)
    hμ (by linarith) hε (by positivity) ?_).trans_eq ?_
  · intro y hy
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul (abs_centered hH hx hy) (K2_diff hx hw hy hε he v)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · have hd : ε ^ (3 - 2 * (2:ℝ) + μ) * ε = ε ^ μ := by
      rw [← Real.rpow_add_one hε.ne']
      ring_nf
    rw [← hd, J2]
    ring

noncomputable def scaleError (μ H : ℝ) (v : R3) : ℝ := 36 * ‖v‖ ^ 2 * H * J1 μ / μ

theorem scaleError_nonneg (hμ : 0 < μ) (h0 : 0 ≤ H) (v : R3) :
    0 ≤ scaleError μ H v := by
  unfold scaleError
  have := J1_nonneg μ
  positivity

theorem centered_scales {a b : ℝ} (hf : IntegrableOn f (ball 0 1))
    (hμ : 0 < μ) (hμ1 : μ < 1) (h0 : 0 ≤ H) (hH : HolderOn μ H (ball 0 1) f)
    (hx : x ∈ ball (0:R3) 1) (ha : 0 < a) (hab : a ≤ b) (v : R3) :
    |d2 v (potential (centered f x) b) x - d2 v (potential (centered f x) a) x| ≤
      scaleError μ H v * b ^ μ :=
  (abs_sub_le_of_deriv_rpow (g := fun e => d2 v (potential (centered f x) e) x)
    ha hab hμ (fun _ ht => deriv_d2 (int_centered hf x) (ha.trans_le ht.1) hx v)
    (fun _ ht => centered_scale_bound hμ.le hμ1 h0 hH (ha.trans_le ht.1) hx v)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg ha.le _))
        (scaleError_nonneg hμ h0 v))

end Hessian

end StationaryEnds.Completion.Green
