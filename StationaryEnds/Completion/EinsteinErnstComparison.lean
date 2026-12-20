module

public import StationaryEnds.Completion.EinsteinErnstRays

/-!
# Weighted uniqueness for the physical Einstein metric

A direct entrywise estimate on the full curvature projection and the
quadratic term gives a contraction on differences measured with weight
r². This compares the integral fixed point with a physical Euler solution
of finite regularity, including the dependence on the inverse metric.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix

section Comparison

variable {a N : ℝ} {D G I Z G' I' Z' : Mat3} {P : ℝ} {y : R3}

theorem inverse_variation (hg : G * I = 1) (hg' : G' * I' = 1)
    (hi : Entries I 2) (hi' : Entries I' 2) (hd : Entries (G-G') (N/2)) :
    Entries (I-I') (18*N) := by
  have he : I-I' = I' * (G'-G) * I := by
    rw [mul_sub, sub_mul, mul_eq_one_comm.mp hg', Matrix.mul_assoc, hg, mul_one, one_mul]
  rw [he]
  have hf : Entries (G'-G) (N/2) := by
    refine ⟨hd.nn, fun i j => ?_⟩
    rw [Matrix.sub_apply, abs_sub_comm]
    exact hd.le i j
  exact ((hi'.mul hf).mul hi).mono (le_of_eq (by ring))

theorem K_variation (hd : Entries D a) (hg : Entries G 2) (hi' : Entries I' 2)
    (hG : Entries (G-G') (N/2)) (hI : Entries (I-I') (18*N)) (hy : y ∈ B) :
    Entries (KopR (‖y‖^2) (vec y) G I D - KopR (‖y‖^2) (vec y) G' I' D) (252*a*N) := by
  have ha := hd.nn
  have hn : 0 ≤ N := by linarith [hG.nn]
  have he :
      KopR (‖y‖^2) (vec y) G I D - KopR (‖y‖^2) (vec y) G' I' D =
        (vec y ⬝ᵥ D *ᵥ vec y) • (G-G') -
        ((1/2:ℝ) • ((I-I') * D).trace) • (‖y‖^2 • G - vecMulVec (vec y) (vec y)) -
        ((1/2:ℝ) • (I' * D).trace) • (‖y‖^2 • (G-G')) := by
    rw [sub_mul, Matrix.trace_sub]
    simp only [KopR, smul_sub, sub_smul]
    abel
  rw [he]
  have ht : |(1/2:ℝ) • ((I-I')*D).trace| ≤ 81*N*a := by
    rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [(hI.mul hd).trace]
  have ht' : |(1/2:ℝ) • (I'*D).trace| ≤ 9*a := by
    rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [(hi'.mul hd).trace]
  refine (((hG.smul (hd.on_vec_twice y)).sub ((projection_le hg y).smul ht)).sub
    ((hG.smul (abs_of_nonneg (sq_nonneg ‖y‖)).le).smul ht')).mono ?_
  linarith [mul_le_of_le_one_right (show 0 ≤ a*N by positivity) (radius_le hy)]

theorem quad_variation (hz : Entries Z a) (hz' : Entries Z' a)
    (hi : Entries I 2) (hi' : Entries I' 2) (ha : a ≤ 1)
    (hZ : Entries (Z-Z') N) (hI : Entries (I-I') (18*N)) :
    Entries (Z*I*Z - Z'*I'*Z') (198*a*N) := by
  have he : Z*I*Z - Z'*I'*Z' = (Z-Z')*I*Z + Z'*(I-I')*Z + Z'*I'*(Z-Z') := by
    noncomm_ring
  rw [he]
  refine ((((hZ.mul hi).mul hz).add ((hz'.mul hI).mul hz)).add
    ((hz'.mul hi').mul hZ)).mono ?_
  linarith [mul_le_of_le_one_right (mul_nonneg hz.nn hZ.nn) ha]

theorem drive_variation (hd : Entries D a) (hp : |P| ≤ a) (ha : a ≤ 1/4096)
    (hg : Entries G 2) (hi : Entries I 2) (hi' : Entries I' 2)
    (hz : Entries Z a) (hz' : Entries Z' a) (hy : y ∈ B)
    (hG : Entries (G-G') (N/2)) (hI : Entries (I-I') (18*N)) (hZ : Entries (Z-Z') N) :
    Entries (rhsW (‖y‖^2) P (vec y) G I D Z - rhsW (‖y‖^2) P (vec y) G' I' D Z') (N/2) := by
  have he :
      rhsW (‖y‖^2) P (vec y) G I D Z - rhsW (‖y‖^2) P (vec y) G' I' D Z' =
        -(2 : ℝ) • (P • (‖y‖^2 • (G-G')) +
          (2 : ℝ) • (‖y‖^2 • (KopR (‖y‖^2) (vec y) G I D - KopR (‖y‖^2) (vec y) G' I' D))) +
        (1/2 : ℝ) • (Z*I*Z - Z'*I'*Z') := by
    simp only [rhsW, smul_sub, smul_add]
    abel
  rw [he]
  have hs := (abs_of_nonneg (sq_nonneg ‖y‖)).le.trans (radius_le hy)
  have hk := K_variation hd hg hi' hG hI hy
  have hq := quad_variation hz hz' hi hi' (by linarith) hZ hI
  refine (((((hG.smul hs).smul hp).add ((hk.smul hs).smul
    (show |(2:ℝ)| ≤ 2 by norm_num))).smul (show |(-2:ℝ)| ≤ 2 by norm_num)).add
      (hq.smul (show |(1/2:ℝ)| ≤ 1/2 by norm_num))).mono ?_
  linarith [mul_le_mul_of_nonneg_right ha hZ.nn, hZ.nn]

end Comparison

variable {P : Scalar} {D G I Z G' I' Z' : MetricField} {N a : ℝ}

theorem RaySolution.metric_sub (h : RaySolution P D G I Z) (h' : RaySolution P D G' I' Z')
    (hn : 0 ≤ N) (hd : ∀ y ∈ punct 1, Entries (Z y - Z' y) (N*‖y‖^2))
    (y : R3) (hy : y ∈ punct 1) :
    Entries (G y - G' y) (N*‖y‖^2/2) := by
  refine ⟨by positivity, fun i j => ?_⟩
  have he : G y - G' y = (G y - 1) - (G' y - 1) := by abel
  rw [he, Matrix.sub_apply, h.metric.value y hy i j, h'.metric.value y hy i j,
    ← intervalIntegral.integral_sub (h.metric.integrable y hy i j)
      (h'.metric.integrable y hy i j), ← Real.norm_eq_abs, show N*‖y‖^2/2 = N/2*‖y‖^2 by ring]
  simp_rw [← mul_sub]
  refine norm_integral_ray_inv_le (D := fun x => Z x i j - Z' x i j) ?_ hy
  intro x hx
  rw [Real.norm_eq_abs]
  exact (hd x hx).le i j

theorem RaySolution.radial_sub (h : RaySolution P D G I Z) (h' : RaySolution P D G' I' Z')
    (hn : 0 ≤ N)
    (hd : ∀ y ∈ punct 1, Entries (drive P D G I Z y - drive P D G' I' Z' y) (N*‖y‖^2))
    (y : R3) (hy : y ∈ punct 1) :
    Entries (Z y - Z' y) (N*‖y‖^2) := by
  refine ⟨by positivity, fun i j => ?_⟩
  rw [Matrix.sub_apply, h.radial.value y hy i j, h'.radial.value y hy i j,
    ← intervalIntegral.integral_sub (h.radial.integrable y hy i j)
      (h'.radial.integrable y hy i j), ← Real.norm_eq_abs]
  simp_rw [← mul_sub]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := N*‖y‖^2) ?_)
    (by norm_num)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have hx := smul_mem_punct hy ht.1 ht.2
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((hd _ hx).le i j) (by positivity)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ht.1.le]
  have := ht.1
  field_simp
  exact le_rfl

/-- Physical uniqueness with only a quadratic pointwise bound on Z. The
difference estimate includes the dependence of the curvature projection
on both G and G⁻¹. The full weighted comparison is iterated on a punctured
ball, with the value at zero recovered from the initial metric. -/
theorem RaySolution.compare (h : RaySolution P D G I Z) (h' : RaySolution P D G' I' Z')
    (ha : 0 < a) (hle : a ≤ 1/4096)
    (hp : ∀ y ∈ punct 1, |P y| ≤ a) (hd : ∀ y ∈ punct 1, Entries (D y) a)
    (hg : ∀ y ∈ punct 1, Entries (G y) 2)
    (hi : ∀ y ∈ punct 1, Entries (I y) 2) (hi' : ∀ y ∈ punct 1, Entries (I' y) 2)
    (hz : ∀ y ∈ punct 1, Entries (Z y) (a*‖y‖^2))
    (hz' : ∀ y ∈ punct 1, Entries (Z' y) (a*‖y‖^2)) :
    EqOn G G' B ∧ EqOn I I' B ∧ EqOn Z Z' (punct 1) := by
  have hstep (N : ℝ) (hn : 0 ≤ N)
      (he : ∀ y ∈ punct 1, Entries (Z y - Z' y) (N*‖y‖^2)) :
      ∀ y ∈ punct 1, Entries (Z y - Z' y) (N/2*‖y‖^2) := by
    refine h.radial_sub h' (by positivity) ?_
    intro y hy
    have hg0 := h.metric_sub h' hn he y hy
    have hi0 := inverse_variation (h.inverse y hy.1) (h'.inverse y hy.1)
      (hi y hy) (hi' y hy) hg0
    rw [show N/2*‖y‖^2 = N*‖y‖^2/2 by ring]
    exact drive_variation (hd y hy) (hp y hy) hle (hg y hy) (hi y hy) (hi' y hy)
      ((hz y hy).mono (mul_le_of_le_one_right ha.le (radius_le hy.1)))
      ((hz' y hy).mono (mul_le_of_le_one_right ha.le (radius_le hy.1)))
      hy.1 hg0 hi0 (he y hy)
  have hall : ∀ n : ℕ, ∀ y ∈ punct 1, Entries (Z y - Z' y) ((a+a)*(1/2)^n*‖y‖^2) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simpa only [pow_zero, mul_one, add_mul] using (hz y hy).sub (hz' y hy)
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact hstep _ (by positivity) ih
  have hZ : EqOn Z Z' (punct 1) := by
    intro y hy
    apply sub_eq_zero.mp
    have ht := (geometric_decay (a+a)).mul_const (‖y‖^2)
    rw [zero_mul] at ht
    exact Entries.zero_limit ht (fun n => hall n y hy)
  have hG : EqOn G G' B := by
    intro y hy
    by_cases h0 : y = 0
    · rw [h0,h.origin,h'.origin]
    have hu : ∀ x ∈ punct 1, Entries (Z x - Z' x) (0*‖x‖^2) := by
      intro x hx
      rw [hZ hx, sub_self, zero_mul]
      exact ⟨le_rfl, fun _ _ => by simp⟩
    have he := h.metric_sub h' le_rfl hu y ⟨hy,h0⟩
    apply sub_eq_zero.mp
    ext i j
    exact abs_nonpos_iff.mp (by simpa using he.le i j)
  refine ⟨hG, ?_, hZ⟩
  intro y hy
  rw [← Matrix.inv_eq_right_inv (h.inverse y hy), hG hy]
  exact Matrix.inv_eq_right_inv (h'.inverse y hy)

end Ernst

end StationaryEnds.Completion.Coupled
