module

public import StationaryEnds.Completion.DirichletRadial

/-!
# A boundary-preserving regularization of the Green kernel on the ball

Using the same squared regularization parameter for the free and Kelvin terms
preserves the zero boundary value while allowing differentiation under the integral.
The density need only be integrable on the open ball.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


section Weighted

variable {f : R3 → ℝ} {K : R3 → R3 → ℝ}

/-- Multiplying an integrable density on the open ball by a kernel continuous
on the closure preserves integrability. -/
theorem int_mul (hf : IntegrableOn f (ball 0 1)) {g : R3 → ℝ}
    (hg : ContinuousOn g (closedBall 0 1)) :
    IntegrableOn (fun y => f y * g y) (ball 0 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:R3) 1).exists_bound_of_continuousOn hg
  simp only [mul_comm (f _)]
  exact hf.bdd_mul ((hg.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy => hC y (ball_subset_closedBall hy))

/-- The positive mass of a source. -/
noncomputable def posMass (f : R3 → ℝ) : Measure R3 :=
  volume.withDensity (fun y => ENNReal.ofReal (f y))

theorem posMass_finite (hf : IntegrableOn f (ball 0 1)) : posMass f (ball 0 1) ≠ ⊤ := by
  rw [posMass, withDensity_apply _ measurableSet_ball]
  exact (lt_of_le_of_lt (lintegral_mono (fun y => show ENNReal.ofReal (f y) ≤ ‖f y‖ₑ by
      rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)))
    hf.hasFiniteIntegral).ne

theorem signed_weight (hf : IntegrableOn f (ball 0 1)) {g : R3 → ℝ}
    (hg : ContinuousOn g (closedBall 0 1)) :
    ∫ y in ball (0:R3) 1, f y * g y =
      (∫ y in ball (0:R3) 1, g y ∂posMass f) - ∫ y in ball (0:R3) 1, g y ∂posMass (-f) := by
  rw [posMass, posMass, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hf.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    _ measurableSet_ball, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hf.neg.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    _ measurableSet_ball]
  simp only [ENNReal.toReal_ofReal', Pi.neg_apply, smul_eq_mul]
  rw [← integral_sub (int_mul hf.pos_part hg) (int_mul hf.neg_part hg)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← sub_mul, show max (f y) 0 - max (-f y) 0 = f y from posPart_sub_negPart _]

theorem joint_fixed (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) (x : R3) :
    ContinuousOn (K x) (closedBall 0 1) :=
  (hK.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn

theorem smooth_weighted (hf : IntegrableOn f (ball 0 1))
    (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ y in ball (0:R3) 1, f y * K x y) := by
  simp_rw [fun x => signed_weight hf (joint_fixed hK x)]
  exact (hK.parametric_integral (isCompact_closedBall _ _) ball_subset_closedBall
    (posMass_finite hf)).sub (hK.parametric_integral (isCompact_closedBall _ _)
      ball_subset_closedBall (posMass_finite hf.neg))

theorem joint_dir (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) (v : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun x y => dir v (fun z => K z y) x)) := by
  rw [← contDiffOn_univ, ← univ_prod_univ]
  exact (ContDiffOn.fderiv_left (f := K) (n := (⊤ : ℕ∞)) isOpen_univ
    (hK.of_le (by simp)).contDiffOn).clm_apply contDiffOn_const

theorem dir_integral {ν : Measure R3} (hν : ν (ball 0 1) ≠ ⊤)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) (x v : R3) :
    dir v (fun z => ∫ y in ball (0:R3) 1, K z y ∂ν) x =
      ∫ y in ball (0:R3) 1, dir v (fun z => K z y) x ∂ν := by
  have h := hasFDerivAt_integral_of_contDiffOn (f := K) (𝕜 := ℝ)
    (x₀ := x) univ_mem (isCompact_closedBall _ _) hν ball_subset_closedBall
    (hK.of_le (by simp)).contDiffOn
  rw [dir, h.fderiv, ContinuousLinearMap.integral_apply]
  · rfl
  have hc : ContinuousOn (fun y => fderiv ℝ (fun z => K z y) x) (closedBall (0:R3) 1) := by
    have h' := (ContDiffOn.fderiv_left (f := K) (n := 0) (s := closedBall 0 1) isOpen_univ
      (hK.of_le (by simp)).contDiffOn).continuousOn
    exact h'.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨mem_univ _, hy⟩)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:R3) 1).exists_bound_of_continuousOn hc
  exact (integrableOn_const hν (C := C)).mono'
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy => hC y (ball_subset_closedBall hy))

theorem dir_weighted (hf : IntegrableOn f (ball 0 1))
    (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) (x v : R3) :
    dir v (fun z => ∫ y in ball (0:R3) 1, f y * K z y) x =
      ∫ y in ball (0:R3) 1, f y * dir v (fun z => K z y) x := by
  simp_rw [fun x => signed_weight hf (joint_fixed hK x)]
  rw [signed_weight hf (joint_fixed (joint_dir hK v) x),
    ← dir_integral (posMass_finite hf) hK x v, ← dir_integral (posMass_finite hf.neg) hK x v]
  have h (ν : Measure R3) (hν : ν (ball 0 1) ≠ ⊤) :=
    differentiable_smooth (hK.parametric_integral (isCompact_closedBall _ _)
      ball_subset_closedBall hν) x
  unfold dir
  rw [fderiv_fun_sub (h _ (posMass_finite hf)) (h _ (posMass_finite hf.neg))]
  rfl

end Weighted

section Image

/-- A unit vector in the radial direction. At the centre any choice gives
the same image term, since it is multiplied by the radius in the cross term. -/
noncomputable def ray (y : R3) : R3 := by
  classical
  exact if y = 0 then ev 0 else ‖y‖⁻¹ • y

theorem norm_ray (y : R3) : ‖ray y‖ = 1 := by
  by_cases h : y = 0
  · simp [ray, h, norm_ev]
  rw [ray, ite_eq_right h, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

theorem smul_ray (y : R3) : ‖y‖ • ray y = y := by
  by_cases h : y = 0
  · simp [h]
  rw [ray, ite_eq_right h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-- The affine displacement for the Kelvin image. -/
noncomputable def mirror (x y : R3) : R3 := ‖y‖ • x - ray y

theorem qs_mirror (ε : ℝ) (x y : R3) :
    qs ε (mirror x y) = qs ε (x - y) + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  unfold qs mirror
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
    norm_ray, real_inner_smul_left, ← real_inner_smul_right, smul_ray]
  ring

theorem qs_mirror_ge {x y : R3} (hx : x ∈ closedBall (0:R3) 1) (hy : y ∈ closedBall (0:R3) 1)
    (ε : ℝ) : qs ε (x - y) ≤ qs ε (mirror x y) := by
  rw [qs_mirror]
  exact le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hx)))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy))))

theorem qs_mirror_margin {x y : R3} {r : ℝ} (hr : r ≤ 1) (hx : x ∈ closedBall (0:R3) r)
    (hy : y ∈ closedBall (0:R3) 1) (ε : ℝ) : (1 - r) ^ 2 ≤ qs ε (mirror x y) := by
  apply le_trans _ (norm_sq_le_qs _ _)
  apply pow_le_pow_left₀ (sub_nonneg.2 hr)
  rw [mirror, norm_sub_rev]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_ray, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact sub_le_sub_left ((mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 hy)).trans
    (mem_closedBall_zero_iff.1 hx)) _

theorem smooth_qs_mirror (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : R3 × R3 => qs ε (mirror p.1 p.2)) := by
  simp_rw [qs_mirror]
  exact ((contDiff_qs ε).comp (contDiff_fst.sub contDiff_snd)).add
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)).mul
      (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)))

/-- A smooth regularization of the ball Green kernel vanishing exactly
on the sphere, at every positive regularization scale. -/
noncomputable def kernel (ε : ℝ) (x y : R3) : ℝ :=
  gam ε (x - y) - gam ε (mirror x y)

theorem smooth_kernel {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (kernel ε)) :=
  ((contDiff_gam hε).comp (contDiff_fst.sub contDiff_snd)).sub
    ((smooth_qs_mirror ε).rpow_const_of_ne (fun _ => (qs_pos hε _).ne'))

theorem kernel_trace (ε : ℝ) {x : R3} (hx : x ∈ sphere (0:R3) 1) (y : R3) :
    kernel ε x y = 0 := by
  simp [kernel, gam, qs_mirror, mem_sphere_zero_iff_norm.1 hx]

theorem kernel_invariant (R : R3 ≃ₗᵢ[ℝ] R3) (ε : ℝ) (x y : R3) :
    kernel ε (R x) (R y) = kernel ε x y := by
  simp only [kernel, gam, qs_mirror]
  simp [qs, ← map_sub]

end Image

section Differentiation

/-- The two spatial derivatives of the ball kernel include factors of the
radius of the pole from the affine displacement in the image term. -/
noncomputable def K1 (v : R3) (ε : ℝ) (x y : R3) : ℝ :=
  g1 v ε (x - y) - ‖y‖ * g1 v ε (mirror x y)

noncomputable def K2 (v : R3) (ε : ℝ) (x y : R3) : ℝ :=
  k2 v ε (x - y) - ‖y‖ ^ 2 * k2 v ε (mirror x y)

theorem hasFDerivAt_mirror (x y : R3) :
    HasFDerivAt (fun z => mirror z y) (‖y‖ • ContinuousLinearMap.id ℝ R3) x :=
  ((hasFDerivAt_id x).const_smul ‖y‖).sub_const _

theorem dir_kernel {ε : ℝ} (hε : ε ≠ 0) (v x y : R3) :
    dir v (fun z => kernel ε z y) x = K1 v ε x y := by
  have h : HasFDerivAt (fun z => kernel ε z y) _ x :=
    ((hasFDerivAt_gam hε _).comp x ((hasFDerivAt_id x).sub_const y)).sub
    ((hasFDerivAt_gam hε _).comp x (hasFDerivAt_mirror x y))
  rw [dir, h.fderiv]
  simp [K1, g1, inner_sub_left]

theorem dir_K1 {ε : ℝ} (hε : ε ≠ 0) (v x y : R3) :
    dir v (fun z => K1 v ε z y) x = K2 v ε x y := by
  have h : HasFDerivAt (fun z => K1 v ε z y) _ x :=
    ((hasFDerivAt_g1 hε v _).comp x ((hasFDerivAt_id x).sub_const y)).sub
    (((hasFDerivAt_g1 hε v _).comp x (hasFDerivAt_mirror x y)).const_mul ‖y‖)
  rw [dir, h.fderiv]
  simp [K2, k2, inner_sub_left]
  ring

theorem smooth_K1 {ε : ℝ} (hε : ε ≠ 0) (v : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (K1 v ε)) := by
  simpa only [dir_kernel hε] using joint_dir (smooth_kernel hε) v

theorem smooth_K2 {ε : ℝ} (hε : ε ≠ 0) (v : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (K2 v ε)) := by
  simpa only [dir_K1 hε] using joint_dir (smooth_K1 hε v) v

theorem sum_K2 {ε : ℝ} (hε : ε ≠ 0) (x y : R3) :
    ∑ i, K2 (bON i) ε x y = -3 * ε ^ 2 *
      (qs ε (x - y) ^ (-(5/2 : ℝ)) - ‖y‖ ^ 2 * qs ε (mirror x y) ^ (-(5/2 : ℝ))) := by
  have h (z : R3) := congrFun ((lap_eq_sum_d2 (contDiff_gam hε)).symm.trans (laplacian_gam hε)) z
  simp only [d2_gam hε] at h
  simp only [K2, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

end Differentiation

section Potential

/-- Unnormalised potential obtained by integrating the regularized Green kernel. -/
noncomputable def potential (f : R3 → ℝ) (ε : ℝ) (x : R3) : ℝ :=
  ∫ y in ball (0:R3) 1, f y * kernel ε x y

variable {f : R3 → ℝ} {ε : ℝ}

theorem smooth_potential (hf : IntegrableOn f (ball 0 1)) (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (potential f ε) :=
  smooth_weighted hf (smooth_kernel hε)

theorem potential_trace (f : R3 → ℝ) (ε : ℝ) {x : R3} (hx : x ∈ sphere (0:R3) 1) :
    potential f ε x = 0 := by
  simp [potential, kernel_trace _ hx]

theorem potential_radial (ε : ℝ) : Radial (potential (fun _ => 1) ε) := by
  apply radial_of_invariance
  intro R x
  have h := R.measurePreserving.restrict_preimage (measurableSet_ball (x := (0:R3)) (ε := 1))
  rw [show R ⁻¹' ball 0 1 = ball 0 1 by ext; simp] at h
  simp only [potential, one_mul]
  rw [← h.integral_comp R.toHomeomorph.measurableEmbedding (kernel ε (R x))]
  simp only [kernel_invariant]

theorem dir_potential (hf : IntegrableOn f (ball 0 1)) (hε : ε ≠ 0) (v : R3) :
    dir v (potential f ε) = fun x => ∫ y in ball (0:R3) 1, f y * K1 v ε x y := by
  funext x
  exact (dir_weighted hf (smooth_kernel hε) x v).trans (by simp only [dir_kernel hε])

theorem d2_potential (hf : IntegrableOn f (ball 0 1)) (hε : ε ≠ 0) (v : R3) :
    d2 v (potential f ε) = fun x => ∫ y in ball (0:R3) 1, f y * K2 v ε x y := by
  simp only [d2, dir_potential hf hε]
  funext x
  simp only [dir_weighted hf (smooth_K1 hε v), dir_K1 hε]

theorem lap_potential (hf : IntegrableOn f (ball 0 1)) (hε : ε ≠ 0) (x : R3) :
    Δ (potential f ε) x = -3 * ε ^ 2 * ∫ y in ball (0:R3) 1, f y *
      (qs ε (x - y) ^ (-(5/2 : ℝ)) - ‖y‖ ^ 2 * qs ε (mirror x y) ^ (-(5/2 : ℝ))) := by
  rw [lap_eq_sum_d2 (smooth_potential hf hε)]
  simp only [d2_potential hf hε]
  rw [← integral_finsetSum _ (fun i _ => int_mul hf (joint_fixed (smooth_K2 hε (bON i)) x)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Finset.mul_sum, sum_K2 hε]
  ring

end Potential

end StationaryEnds.Completion.Green
