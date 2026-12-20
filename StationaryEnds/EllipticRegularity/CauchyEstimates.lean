module

public import Mathlib

/-!
# Cauchy estimates and real-analyticity

A smooth map between real normed spaces whose iterated Fréchet derivatives obey uniform Cauchy
estimates `‖Dⁿf(z)‖ ≤ C Lⁿ n!` on a ball is real-analytic on that ball, and conversely every
analytic map obeys such estimates at each point.

* `taylorSeriesAt f x`: the Taylor series `Σₙ (n!)⁻¹ Dⁿf(x)`.
* `norm_sub_taylor_le`: the Taylor remainder after `n + 1` terms is at most
  `C (n + 1) (L ‖y‖)ⁿ⁺¹`, from Mathlib's integral form of Taylor's theorem.
* `hasFPowerSeriesOnBall_of_iteratedFDeriv_bound`: the Taylor series converges to `f` on the
  ball of radius `r` whenever `r L < 1`.
* `analyticOnNhd_of_iteratedFDeriv_bound`: uniform Cauchy estimates on an open ball give
  `AnalyticOnNhd ℝ f (ball x₀ R)`.
* `AnalyticAt.exists_iteratedFDeriv_bound`: the converse Cauchy estimate at a point.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open Filter Topology Nat Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Taylor series `Σₙ (n!)⁻¹ Dⁿf(x)` of `f` at `x`. -/
noncomputable def taylorSeriesAt (f : E → F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun n => ((n ! : ℝ))⁻¹ • iteratedFDeriv ℝ n f x

theorem taylorSeriesAt_apply (f : E → F) (x y : E) (n : ℕ) :
    taylorSeriesAt f x n (fun _ => y) = ((n ! : ℝ))⁻¹ • iteratedFDeriv ℝ n f x (fun _ => y) :=
  rfl

theorem norm_taylorSeriesAt_le {f : E → F} {x : E} {C L : ℝ} {n : ℕ}
    (h : ‖iteratedFDeriv ℝ n f x‖ ≤ C * L ^ n * n !) : ‖taylorSeriesAt f x n‖ ≤ C * L ^ n := by
  have hn : (0 : ℝ) < n ! := by positivity
  rw [taylorSeriesAt, norm_smul, norm_inv, Real.norm_natCast]
  calc ((n ! : ℝ))⁻¹ * ‖iteratedFDeriv ℝ n f x‖ ≤ ((n ! : ℝ))⁻¹ * (C * L ^ n * n !) := by gcongr
    _ = C * L ^ n := by field_simp

theorem norm_iteratedFDeriv_apply_const_le (f : E → F) (x y : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x (fun _ => y)‖ ≤ ‖iteratedFDeriv ℝ n f x‖ * ‖y‖ ^ n := by
  refine ((iteratedFDeriv ℝ n f x).le_opNorm _).trans_eq ?_
  simp

/-- **Taylor remainder from Cauchy estimates on the segment.** -/
theorem norm_sub_taylor_le [CompleteSpace F] {f : E → F} {x y : E} {C L : ℝ} (n : ℕ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) f (x + t • y))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (n + 1) f (x + t • y)‖ ≤ C * L ^ (n + 1) * (n + 1) !) :
    ‖f (x + y) - ∑ k ∈ Finset.range (n + 1), taylorSeriesAt f x k (fun _ => y)‖ ≤
      C * (n + 1) * (L * ‖y‖) ^ (n + 1) := by
  rw [map_add_eq_sum_add_integral_iteratedFDeriv hf]
  simp only [taylorSeriesAt_apply, add_sub_cancel_left]
  set K : ℝ := C * L ^ (n + 1) * (n + 1) ! * ‖y‖ ^ (n + 1) with hK
  have hint : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ => y)‖ ≤ K * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    have h1 : |1 - t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (by
      rw [abs_of_nonneg (by linarith [ht'.2])]; linarith [ht'.1])
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have h2 := norm_iteratedFDeriv_apply_const_le f (x + t • y) y (n + 1)
    have h3 : ‖iteratedFDeriv ℝ (n + 1) f (x + t • y)‖ * ‖y‖ ^ (n + 1) ≤ K := by
      rw [hK]; gcongr; exact hb t ht'
    calc |1 - t| ^ n * ‖iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ => y)‖
        ≤ 1 * ‖iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ => y)‖ := by gcongr
      _ ≤ K := by rw [one_mul]; exact h2.trans h3
  rw [norm_smul, norm_inv, Real.norm_natCast]
  have hn : (0 : ℝ) < n ! := by positivity
  calc ((n ! : ℝ))⁻¹ * ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ => y)‖
      ≤ ((n ! : ℝ))⁻¹ * (K * |1 - 0|) := by gcongr
    _ = C * (n + 1) * (L * ‖y‖) ^ (n + 1) := by
      rw [hK, Nat.factorial_succ]
      push_cast
      field_simp
      ring

theorem contDiffAt_of_smooth {f : E → F} {z : E} (h : ContDiffAt ℝ (⊤ : ℕ∞) f z) (n : ℕ) :
    ContDiffAt ℝ n f z :=
  h.of_le (mod_cast le_top)

/-- **Cauchy estimates give a convergent Taylor series.** If `f` is smooth on the ball `B(x, r)`
with `‖Dⁿf‖ ≤ C Lⁿ n!` there and `r L < 1`, the Taylor series of `f` at `x` converges to `f` on
the ball. -/
theorem hasFPowerSeriesOnBall_of_iteratedFDeriv_bound [CompleteSpace F] {f : E → F} {x : E}
    {r C L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hrL : r * L < 1)
    (hf : ∀ z ∈ ball x r, ContDiffAt ℝ (⊤ : ℕ∞) f z)
    (hb : ∀ z ∈ ball x r, ∀ n : ℕ, ‖iteratedFDeriv ℝ n f z‖ ≤ C * L ^ n * n !) :
    HasFPowerSeriesOnBall f (taylorSeriesAt f x) x (r.toNNReal : ENNReal) := by
  have hC : 0 ≤ C := by
    have h0 := hb x (mem_ball_self hr) 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] at h0
    exact (norm_nonneg _).trans h0
  refine
    { r_le := ?_
      r_pos := by simpa using hr
      hasSum := fun {y} hy => ?_ }
  · refine (taylorSeriesAt f x).le_radius_of_bound C fun n => ?_
    have h1 := norm_taylorSeriesAt_le (hb x (mem_ball_self hr) n)
    have hrL' : (r * L) ^ n ≤ 1 := pow_le_one₀ (by positivity) hrL.le
    rw [Real.coe_toNNReal _ hr.le]
    calc ‖taylorSeriesAt f x n‖ * r ^ n
        ≤ C * L ^ n * r ^ n := by gcongr
      _ = C * (r * L) ^ n := by ring
      _ ≤ C * 1 := by gcongr
      _ = C := mul_one C
  · have hy' : ‖y‖ < r := by
      have := Metric.mem_eball.mp hy
      rw [edist_zero_right] at this
      have h2 : ‖y‖₊ < r.toNNReal := by
        rwa [eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at this
      have h3 := (Real.lt_toNNReal_iff_coe_lt).mp h2
      simpa using h3
    set q : ℝ := L * ‖y‖ with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      calc q = ‖y‖ * L := by rw [hq, mul_comm]
        _ ≤ r * L := by gcongr
        _ < 1 := hrL
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • y ∈ ball x r := fun t ht => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc t * ‖y‖ ≤ 1 * ‖y‖ := by gcongr; exact ht.2
        _ < r := by rw [one_mul]; exact hy'
    have hterm : ∀ k, ‖taylorSeriesAt f x k (fun _ => y)‖ ≤ C * q ^ k := fun k => by
      refine ((taylorSeriesAt f x k).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc ‖taylorSeriesAt f x k‖ * ‖y‖ ^ k ≤ C * L ^ k * ‖y‖ ^ k := by
            gcongr; exact norm_taylorSeriesAt_le (hb x (mem_ball_self hr) k)
        _ = C * q ^ k := by rw [hq, mul_pow]; ring
    have hsum : Summable fun k => taylorSeriesAt f x k (fun _ => y) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left C) hterm
    rw [hsum.hasSum_iff_tendsto_nat]
    have hlim : Tendsto (fun n : ℕ => C * (n * q ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul C
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := norm_sub_taylor_le (C := C) (L := L) (x := x) (y := y) m
      (fun t ht => contDiffAt_of_smooth (hf _ (hseg t ht)) _)
      (fun t ht => by exact_mod_cast hb _ (hseg t ht) (m + 1))
    rw [norm_norm, norm_sub_rev]
    calc ‖f (x + y) - ∑ k ∈ Finset.range (m + 1), taylorSeriesAt f x k (fun _ => y)‖
        ≤ C * (m + 1) * (L * ‖y‖) ^ (m + 1) := h
      _ = C * (((m + 1 : ℕ) : ℝ) * q ^ (m + 1)) := by rw [hq]; push_cast; ring

/-- **Analyticity from uniform Cauchy estimates.** A function that is smooth on an open ball and
satisfies `‖Dⁿf(z)‖ ≤ C Lⁿ n!` at every point of the ball is real-analytic on the ball. -/
theorem analyticOnNhd_of_iteratedFDeriv_bound [CompleteSpace F] {f : E → F} {x₀ : E}
    {R C L : ℝ} (hf : ∀ z ∈ ball x₀ R, ContDiffAt ℝ (⊤ : ℕ∞) f z)
    (hb : ∀ z ∈ ball x₀ R, ∀ n : ℕ, ‖iteratedFDeriv ℝ n f z‖ ≤ C * L ^ n * n !) :
    AnalyticOnNhd ℝ f (ball x₀ R) := by
  intro z hz
  set L' : ℝ := |L| + 1 with hL'
  have hL'0 : 0 < L' := by positivity
  have hb' : ∀ w ∈ ball x₀ R, ∀ n : ℕ, ‖iteratedFDeriv ℝ n f w‖ ≤ |C| * L' ^ n * n ! :=
    fun w hw n => by
      refine (hb w hw n).trans ?_
      have h1 : C * L ^ n ≤ |C| * L' ^ n :=
        calc C * L ^ n ≤ |C * L ^ n| := le_abs_self _
          _ = |C| * |L| ^ n := by rw [abs_mul, abs_pow]
          _ ≤ |C| * L' ^ n := by gcongr; rw [hL']; linarith
      gcongr
  set r : ℝ := min (R - dist z x₀) (1 / (2 * L')) with hr
  have hd : 0 < R - dist z x₀ := by rw [mem_ball] at hz; linarith
  have hr0 : 0 < r := lt_min hd (by positivity)
  have hrL : r * L' < 1 :=
    calc r * L' ≤ 1 / (2 * L') * L' := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hsub : ball z r ⊆ ball x₀ R := fun w hw => by
    rw [mem_ball] at hw ⊢
    have := min_le_left (R - dist z x₀) (1 / (2 * L'))
    linarith [dist_triangle w z x₀]
  exact (hasFPowerSeriesOnBall_of_iteratedFDeriv_bound hr0 hL'0.le hrL
    (fun w hw => hf w (hsub hw)) (fun w hw => hb' w (hsub hw))).analyticAt

/-- **Cauchy estimates at a point of analyticity.** -/
theorem _root_.AnalyticAt.exists_iteratedFDeriv_bound [CompleteSpace F] {f : E → F} {x : E}
    (h : AnalyticAt ℝ f x) : ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n f x‖ ≤ C * L ^ n * n ! := by
  obtain ⟨p, r, hp⟩ := h
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρrad : (ρ : ENNReal) < p.radius := hρr.trans_le hp.r_le
  obtain ⟨C, hC, hpC⟩ := p.norm_le_div_pow_of_pos_of_lt_radius (by exact_mod_cast hρ0) hρrad
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  refine ⟨C, (ρ : ℝ)⁻¹, hC.le, by positivity, fun n => ?_⟩
  have hsum := fun v => hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) v
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [hsum v]
  calc ‖∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i))‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        refine ((p n).le_opNorm _).trans_eq ?_
        congr 1
        exact Equiv.prod_comp σ (fun i => ‖v i‖)
    _ = n ! * (‖p n‖ * ∏ i, ‖v i‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ n ! * (C / (ρ : ℝ) ^ n * ∏ i, ‖v i‖) := by gcongr; exact hpC n
    _ = C * (ρ : ℝ)⁻¹ ^ n * n ! * ∏ i, ‖v i‖ := by rw [inv_pow]; ring

end StationaryEnds.Elliptic
