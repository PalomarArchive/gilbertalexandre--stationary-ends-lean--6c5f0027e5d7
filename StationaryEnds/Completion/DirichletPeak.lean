module

public import StationaryEnds.Completion.DirichletKernel

/-!
# Green potentials and the regularized Poisson equation

The image kernel contributes no mass inside the ball. For the constant source,
the radial equation further gives a uniform second derivative bound up to the
boundary and identifies its limit on each strictly interior ball.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


section Peaks

variable {f : R3 → ℝ} {ε : ℝ} {x y : R3}

noncomputable def directQ (ε : ℝ) (x y : R3) : ℝ := qs ε (x - y) ^ (-(5/2 : ℝ))

noncomputable def imageQ (ε : ℝ) (x y : R3) : ℝ :=
  ‖y‖ ^ 2 * qs ε (mirror x y) ^ (-(5/2 : ℝ))

theorem directQ_nonneg (ε : ℝ) (x y : R3) : 0 ≤ directQ ε x y :=
  Real.rpow_nonneg ((sq_nonneg _).trans (sq_le_qs _ _)) _

theorem imageQ_nonneg (ε : ℝ) (x y : R3) : 0 ≤ imageQ ε x y :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ((sq_nonneg _).trans (sq_le_qs _ _)) _)

theorem imageQ_le (hε : ε ≠ 0) (hx : x ∈ closedBall (0:R3) 1)
    (hy : y ∈ closedBall (0:R3) 1) : imageQ ε x y ≤ directQ ε x y :=
  (mul_le_of_le_one_left (Real.rpow_nonneg (qs_pos hε _).le _)
    (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy))).trans
      (Real.rpow_le_rpow_of_nonpos (qs_pos hε _) (qs_mirror_ge hx hy ε) (by norm_num))

theorem imageQ_margin (ε : ℝ) {r : ℝ} (hr : r < 1) (hx : x ∈ closedBall (0:R3) r)
    (hy : y ∈ closedBall (0:R3) 1) :
    imageQ ε x y ≤ ((1-r)^2) ^ (-(5/2 : ℝ)) := by
  have h0 : 0 < (1-r)^2 := pow_pos (sub_pos.mpr hr) _
  have h1 := qs_mirror_margin hr.le hx hy ε
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (h0.le.trans h1) _)
    (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy))).trans
      (Real.rpow_le_rpow_of_nonpos h0 h1 (by norm_num))

theorem continuous_directQ (hε : ε ≠ 0) (x : R3) : Continuous (directQ ε x) :=
  (continuous_qs_rpow hε _).comp (continuous_const.sub continuous_id)

theorem continuous_imageQ (hε : ε ≠ 0) (x : R3) : Continuous (imageQ ε x) :=
  (continuous_norm.pow 2).mul
    (((smooth_qs_mirror ε).continuous.comp (continuous_const.prodMk continuous_id)).rpow_const
      (fun _ => Or.inl (qs_pos hε _).ne'))

theorem integrable_directQ (hε : ε ≠ 0) (x : R3) : Integrable (directQ ε x) :=
  (integrable_qs52 hε).comp_sub_left x

theorem mass_directQ (hε : 0 < ε) (x : R3) : ε^2 * (∫ y, directQ ε x y) = I0 := by
  have h := integral_qs_scale hε (5/2) 0
  rw [show (3 - 2 * (5/2) + 0 : ℝ) = -2 by norm_num, Real.rpow_neg hε.le,
    Real.rpow_two] at h
  simp only [Real.rpow_zero, mul_one] at h
  unfold directQ
  rw [integral_sub_left_eq_self (fun z => qs ε z ^ (-(5/2 : ℝ))) volume x, h,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem lap_split (hf : IntegrableOn f (ball 0 1)) (hε : ε ≠ 0) (x : R3) :
    Δ (potential f ε) x = -3 * (ε ^ 2 * (∫ y in ball (0:R3) 1, f y * directQ ε x y)
      - ε ^ 2 * (∫ y in ball (0:R3) 1, f y * imageQ ε x y)) := by
  rw [lap_potential hf hε]
  change -3 * ε ^ 2 * (∫ y in ball (0:R3) 1, f y * (directQ ε x y - imageQ ε x y)) = _
  simp only [mul_sub]
  rw [integral_sub (int_mul hf (continuous_directQ hε x).continuousOn)
    (int_mul hf (continuous_imageQ hε x).continuousOn)]
  ring

theorem image_integral_le (hf : IntegrableOn f (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hx : x ∈ closedBall (0:R3) r) (ε : ℝ) :
    |∫ y in ball (0:R3) 1, f y * imageQ ε x y| ≤
      ((1-r)^2) ^ (-(5/2 : ℝ)) * ∫ y in ball (0:R3) 1, |f y| := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.abs.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (imageQ_nonneg _ _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (imageQ_margin ε hr hx (ball_subset_closedBall hy)) (abs_nonneg _)

theorem direct_limit (hf : IntegrableOn f (ball 0 1)) (hx : x ∈ ball (0:R3) 1)
    (hc : ContinuousAt f x) :
    Tendsto (fun ε : ℝ => ε^2 * ∫ y in ball (0:R3) 1, f y * directQ ε x y)
      (𝓝[>] 0) (𝓝 (I0 * f x)) := by
  let g := (ball (0:R3) 1).indicator f
  have hgc : ContinuousAt g x := hc.congr
    ((isOpen_ball.eventually_mem hx).mono fun _ h => (indicator_of_mem h f).symm)
  have h := (tendsto_peak (hf.integrable_indicator measurableSet_ball) hgc).const_mul I0
  rw [show (ball (0:R3) 1).indicator f x = f x from indicator_of_mem hx f] at h
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  dsimp only
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ I0_pos.ne', one_mul,
    ← integral_indicator measurableSet_ball]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ ball (0:R3) 1
  · rw [indicator_of_mem h, indicator_of_mem h, mul_comm]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem image_limit (hf : IntegrableOn f (ball 0 1)) (hx : x ∈ ball (0:R3) 1) :
    Tendsto (fun ε : ℝ => ε^2 * ∫ y in ball (0:R3) 1, f y * imageQ ε x y)
      (𝓝[>] 0) (𝓝 0) := by
  have h := image_integral_le hf (mem_ball_zero_iff.1 hx)
    (mem_closedBall_zero_iff.2 (le_refl ‖x‖))
  refine squeeze_zero_norm (a := fun ε : ℝ => ε^2 * (((1-‖x‖)^2) ^ (-(5/2 : ℝ)) *
    ∫ y in ball (0:R3) 1, |f y|)) (fun ε => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h ε) (sq_nonneg _)
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h0.pow 2).mul_const
      (((1-‖x‖)^2) ^ (-(5/2 : ℝ)) * ∫ y in ball (0:R3) 1, |f y|)

theorem lap_limit (hf : IntegrableOn f (ball 0 1)) (hx : x ∈ ball (0:R3) 1)
    (hc : ContinuousAt f x) :
    Tendsto (fun ε => Δ (potential f ε) x) (𝓝[>] 0) (𝓝 (-3 * I0 * f x)) := by
  have h := ((direct_limit hf hx hc).sub (image_limit hf hx)).const_mul (-3)
  rw [sub_zero, ← mul_assoc] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using
    (lap_split hf (show 0 < ε from hε).ne' x).symm

end Peaks

section Constant

variable {ε r : ℝ} {x : R3}

theorem int_one : IntegrableOn (fun _ => (1:ℝ)) (ball (0:R3) 1) :=
  integrableOn_const measure_ball_ne_top

theorem lap_one (hε : ε ≠ 0) (x : R3) :
    Δ (potential (fun _ => 1) ε) x = -3 * (ε ^ 2 * (∫ y in ball (0:R3) 1, directQ ε x y)
      - ε ^ 2 * (∫ y in ball (0:R3) 1, imageQ ε x y)) := by
  simpa only [one_mul] using lap_split int_one hε x

theorem lap_one_abs (hε : 0 < ε) (hx : x ∈ ball (0:R3) 1) :
    |Δ (potential (fun _ => 1) ε) x| ≤ 3 * I0 := by
  have hi := integrable_directQ hε.ne' x
  have hL : 0 ≤ ∫ y in ball (0:R3) 1, imageQ ε x y :=
    integral_nonneg (imageQ_nonneg _ _)
  have hM : (∫ y in ball (0:R3) 1, imageQ ε x y) ≤ ∫ y in ball (0:R3) 1, directQ ε x y :=
    setIntegral_mono_on (((continuous_imageQ hε.ne' x).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall) hi.restrict measurableSet_ball
      (fun _ hy => imageQ_le hε.ne' (ball_subset_closedBall hx) (ball_subset_closedBall hy))
  have hU := setIntegral_le_integral (s := ball (0:R3) 1) hi
    (Eventually.of_forall (directQ_nonneg ε x))
  rw [lap_one hε.ne', abs_mul, abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left hM (sq_nonneg ε))), abs_neg, abs_of_pos (by norm_num : (0:ℝ)<3)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hL)).trans
    ((mul_le_mul_of_nonneg_left hU (sq_nonneg ε)).trans_eq (mass_directQ hε x))

/-- Uniform control of the constant-source Hessian, including arbitrarily close
to the boundary where a whole-space cancellation is unavailable. -/
theorem d2_one_abs (hε : 0 < ε) (hx : x ∈ ball (0:R3) 1) (v : R3) :
    |d2 v (potential (fun _ => 1) ε) x| ≤ 9 * I0 * ‖v‖ ^ 2 := by
  have h := radial_d2_bound (smooth_potential int_one hε.ne') (potential_radial ε)
    (k := 0) (M := 3 * I0) (fun _ hz => by simpa using lap_one_abs hε hz) hx v
  simpa only [zero_mul, sub_zero, ← mul_assoc, show (3:ℝ) * 3 = 9 by norm_num] using h

theorem peak_tail (hε : 0 < ε) (hr : r < 1) (hx : x ∈ ball (0:R3) r) :
    ε^2 * (∫ y in (ball (0:R3) 1)ᶜ, directQ ε x y) ≤ ε * J1 1 / (1 - r) := by
  let g := fun y : R3 => qs ε (x - y) ^ (-(5/2 : ℝ)) * ‖x - y‖ ^ (1:ℝ)
  have hg : Integrable g :=
    (integrable_qs_rpow_neg_mul hε.ne' (by norm_num : (0:ℝ) ≤ 1)
      (q := 5/2) (by norm_num)).comp_sub_left x
  have hm : (∫ y in (ball (0:R3) 1)ᶜ, directQ ε x y * (1 - r)) ≤
      ∫ y in (ball (0:R3) 1)ᶜ, g y := by
    refine setIntegral_mono_on ((integrable_directQ hε.ne' x).mul_const _).restrict
      hg.restrict measurableSet_ball.compl ?_
    intro y hy
    unfold g
    rw [Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ (directQ_nonneg _ _ _)
    rw [norm_sub_rev]
    exact (sub_le_sub (not_lt.mp (mt mem_ball_zero_iff.2 hy))
      (mem_ball_zero_iff.1 hx).le).trans (norm_sub_norm_le _ _)
  have hnn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun y =>
    mul_nonneg (directQ_nonneg ε x y) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [integral_mul_const] at hm
  rw [le_div_iff₀ (sub_pos.2 hr), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hm.trans (setIntegral_le_integral hg hnn)) (sq_nonneg _)).trans_eq ?_
  unfold g J1
  rw [integral_sub_left_eq_self (fun z : R3 => qs ε z ^ (-(5/2 : ℝ)) * ‖z‖ ^ (1:ℝ)) volume x,
    integral_qs_scale hε, show (3 - 2 * (5/2) + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp

noncomputable def interiorError (r ε : ℝ) : ℝ :=
  3 * (ε * J1 1 / (1 - r) + ε^2 * (((1-r)^2) ^ (-(5/2 : ℝ)) * V1))

theorem interiorError_limit (r : ℝ) :
    Tendsto (interiorError r) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold interiorError
  simpa using (((h0.mul_const (J1 1)).div_const (1-r)).add
    ((h0.pow 2).mul_const (((1-r)^2) ^ (-(5/2 : ℝ)) * V1))).const_mul 3

theorem lap_one_interior (hε : 0 < ε) (hr : r < 1) (hx : x ∈ ball (0:R3) r) :
    |Δ (potential (fun _ => 1) ε) x - 3 * (-I0)| ≤ interiorError r ε := by
  have ht := peak_tail hε hr hx
  have hi := image_integral_le int_one hr (ball_subset_closedBall hx) ε
  simp only [one_mul, abs_one, setIntegral_const, smul_eq_mul, mul_one] at hi
  have hm := integral_add_compl measurableSet_ball (integrable_directQ hε.ne' x)
    (s := ball (0:R3) 1)
  have he : Δ (potential (fun _ => 1) ε) x - 3 * (-I0) =
      3 * (ε^2 * (∫ y in (ball (0:R3) 1)ᶜ, directQ ε x y) +
        ε^2 * (∫ y in ball (0:R3) 1, imageQ ε x y)) := by
    rw [lap_one hε.ne', ← mass_directQ hε x, ← hm]
    ring
  rw [he, abs_of_nonneg (by exact mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (sq_nonneg _) (integral_nonneg (directQ_nonneg _ _)))
    (mul_nonneg (sq_nonneg _) (integral_nonneg (imageQ_nonneg _ _)))))]
  exact mul_le_mul_of_nonneg_left (add_le_add ht
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) (sq_nonneg _))) (by norm_num)

/-- Locally uniform convergence of the constant-source Hessian. The free
kernel loses only the exterior tail and the image kernel remains bounded
on each interior ball. -/
theorem d2_one_limit (v : R3) :
    TendstoLocallyUniformlyOn (fun ε => d2 v (potential (fun _ => 1) ε))
      (fun _ => -I0 * ‖v‖ ^ 2) (𝓝[>] 0) (ball (0:R3) 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro δ hδ x hx
  obtain ⟨r, hxr, hr⟩ := exists_between (mem_ball_zero_iff.1 hx)
  refine ⟨ball (0:R3) r, mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxr)), ?_⟩
  have h := ((interiorError_limit r).const_mul 3).mul_const (‖v‖ ^ 2)
  rw [mul_zero, zero_mul] at h
  filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const hδ] with ε hε hsmall
  intro y hy
  have hp : 0 < ε := hε
  rw [dist_comm, Real.dist_eq]
  exact (radial_d2_bound (smooth_potential int_one hp.ne') (potential_radial ε)
    (fun _ hz => lap_one_interior hp hr hz) hy v).trans_lt hsmall

end Constant

end StationaryEnds.Completion.Green
