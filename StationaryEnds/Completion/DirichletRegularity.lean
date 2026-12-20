module

public import StationaryEnds.Completion.DirichletProblem

/-!
# Interior regularity and reduction to the Green operator

We obtain Green's representation for compactly supported classical solutions
by the regularized fundamental solution. Splitting the Laplacian into a smooth
part near the point of evaluation and a distant source yields interior smoothness
for smooth forcing. Subtraction of an extension of the boundary trace reduces
the general estimate to the zero-boundary problem.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

/-! ### Interior regularity for classical Poisson solutions -/

theorem gam_zero_eq (z : R3) : gam 0 z = ‖z‖⁻¹ := by
  have h : (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖z‖⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  simpa [gam, qs] using h

theorem gam_zero_local : LocallyIntegrable (gam 0) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by rw [finrank_R3]; decide)
    (by rw [finrank_R3]; norm_num) (Eventually.of_forall fun z => ?_) ?_
  · rw [gam_zero_eq, Real.rpow_neg_one, one_mul, Real.norm_of_nonneg (by positivity)]
  · simp_rw [show gam 0 = fun z : R3 => ‖z‖⁻¹ by funext z; exact gam_zero_eq z]
    exact continuous_norm.measurable.inv.aestronglyMeasurable

/-- The unnormalized Newtonian potential of a compactly supported source. -/
noncomputable def newton (f : R3 → ℝ) (x : R3) : ℝ := ∫ y, f y * gam 0 (x - y)

theorem newton_integrable {f : R3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (x : R3) :
    Integrable (fun y => f y * gam 0 (x - y)) :=
  hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf gam_zero_local x

theorem tendsto_newton {f : R3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (x : R3) :
    Tendsto (fun ε => ∫ y, f y * gam ε (x - y)) (𝓝[>] 0) (𝓝 (newton f x)) := by
  have hne : ∀ᵐ y : R3, x - y ≠ 0 := by rw [ae_iff]; simp [sub_eq_zero]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y * gam 0 (x - y)‖)
    ?_ ?_ (newton_integrable hf hc x).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hf.mul ((contDiff_gam hε.ne').continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [hne] with y hy
    rw [norm_mul, norm_mul, gam, gam,
      Real.norm_of_nonneg (Real.rpow_nonneg (qs_pos hε.ne' _).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by unfold qs; positivity) _)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ?_ ?_ (by norm_num)) (norm_nonneg _)
    · unfold qs; positivity
    · simpa [qs] using norm_sq_le_qs ε (x - y)
  · filter_upwards [hne] with y hy
    apply tendsto_const_nhds.mul
    have hq : ContinuousAt (fun ε => qs ε (x - y)) 0 := by unfold qs; fun_prop
    exact (hq.rpow_const (Or.inl (by unfold qs; positivity))).continuousWithinAt

/-- A compactly supported classical solution is recovered from its Laplacian.
This is the regularized Green identity followed by the approximate identity limit. -/
theorem newton_laplacian {w : R3 → ℝ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (x : R3) :
    newton (Δ w) x = -3 * I0 * w x := by
  refine tendsto_nhds_unique (tendsto_newton (continuous_laplacian hw)
    (hasCompactSupport_lap hc) x) ?_
  have h := (tendsto_peak (hw.continuous.integrable_of_hasCompactSupport hc)
    (hw.continuous.continuousAt (x := x))).const_mul (-3 * I0)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hG := contDiff_gam hε.ne'
  have hU : ContDiff ℝ (⊤ : ℕ∞) (fun y => gam ε (x - y)) := hG.comp (contDiff_const.sub contDiff_id)
  have hg := integral_laplacian_smul_eq isOpen_univ hw hc (subset_univ _)
    (hU.contDiffOn.of_le (by simp)) (μ := volume)
  rw [lap_reflect hG x, laplacian_gam hε.ne'] at hg
  simp only [smul_eq_mul] at hg
  rw [hg, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hI := I0_pos
  field_simp

/-- Away from the support of the source the Newtonian potential is smooth.
Cut off both the singularity and infinity without changing the integral locally. -/
theorem newton_smooth_away {f : R3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {x : R3} (hz : f =ᶠ[𝓝 x] 0) : ContDiffAt ℝ (⊤ : ℕ∞) (newton f) x := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hz
  obtain ⟨K, hK, hfK⟩ := exists_compact_iff_hasCompactSupport.2 hc
  obtain ⟨M, hM, hn⟩ := hK.isBounded.exists_pos_norm_lt
  let R := M + r + ‖x‖
  have hR : 0 < 2 * R := by unfold R; positivity
  let G := fun z => cut 0 (2 * R) z * ((1 - cut 0 (r / 2) z) * gam 0 z)
  have hGc : HasCompactSupport G := hasCompactSupport_cut_mul hR _
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases h : z = 0
    · subst z
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [cut_eventually_one (by positivity : 0 < r / 2)
        (mem_ball_self (x := (0:R3)) (by positivity))] with y hy
      simp [G, hy]
    · have hg : ContDiffAt ℝ (⊤ : ℕ∞) (gam 0) z :=
        (contDiff_qs 0).contDiffAt.rpow_const_of_ne (by unfold qs; positivity)
      exact (contDiff_cut _ _).contDiffAt.mul
        ((contDiffAt_const.sub (contDiff_cut _ _).contDiffAt).mul hg)
  have hs := hGc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hf.locallyIntegrable (μ := volume)) hGs
  refine hs.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x (by positivity : 0 < r / 2)] with z hz'
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change f y * gam 0 (z - y) = f y * G (z - y)
  by_cases hfy : f y = 0
  · simp [hfy]
  have hy : y ∈ K := by_contradiction fun h => hfy (hfK y h)
  have hfar : r ≤ dist y x := le_of_not_gt fun h => hfy (hb h)
  have hz : dist z x < r / 2 := hz'
  have h1 : z - y ∈ closedBall (0:R3) (2 * R / 2) := by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    have h1 := dist_triangle z x y
    have h2 := dist_triangle x 0 y
    rw [dist_zero_right, dist_zero_left] at h2
    unfold R
    linarith [hn y hy]
  have h2 : z - y ∉ ball (0:R3) (3 / 4 * (r / 2)) := by
    rw [mem_ball_zero_iff, ← dist_eq_norm, not_lt]
    have h1 := dist_triangle y z x
    rw [dist_comm y z] at h1
    linarith
  simp [G, cut_eq_one hR h1, cut_eq_zero (by positivity : 0 < r/2) h2]

/-- A compactly supported source that is smooth on an open set has smooth
Newtonian potential there. The near-source derivatives land on the cutoff source. -/
theorem newton_smoothOn {f : R3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {U : Set R3} (hU : IsOpen U) (hs : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (newton f) U := by
  intro x hx
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx)
  let g := fun y => cut x r y * f y
  have hgc : HasCompactSupport g := hasCompactSupport_cut_mul hr _
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_cut_mul hr (hs.mono hb)
  have hkg : ContDiff ℝ (⊤ : ℕ∞) (newton g) :=
    hgc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hgs gam_zero_local
  have hfg : f - g =ᶠ[𝓝 x] 0 := by
    filter_upwards [cut_eventually_one hr (mem_ball_self (x := x) (by positivity))] with y hy
    simp [g, hy]
  have hkd := newton_smooth_away (hf.sub hgs.continuous) (hc.sub hgc) hfg
  refine (hkd.add hkg.contDiffAt).contDiffWithinAt.congr (fun z _ => ?_) ?_
  all_goals
    simp only [newton, Pi.sub_apply, sub_mul]
    rw [integral_sub (newton_integrable hf hc _) (newton_integrable hgs.continuous hgc _)]
    ring

theorem cut_mul_two {x : R3} {r : ℝ} (hr : 0 < r) {u : R3 → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball x r)) : ContDiff ℝ 2 (fun y => cut x r y * u y) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ ball x r
  · exact ((contDiff_cut x r).of_le (by simp)).contDiffAt.mul
      (hu.contDiffAt (isOpen_ball.mem_nhds hy))
  · have hy' : y ∉ tsupport (cut x r) := fun h' => hy (tsupport_cut_subset_ball hr x h')
    have he : cut x r =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy'
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    simp [hz]

/-- Interior smoothness follows from the equation and two derivatives of the solution.
The boundary trace need not be smooth. -/
theorem smooth_of_lapl {u f : R3 → ℝ} {U : Set R3} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (he : EqOn (lapl u) f U) : ContDiffOn ℝ (⊤ : ℕ∞) u U := by
  intro x hx
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx)
  let w := fun y => cut x r y * u y
  have hw : ContDiff ℝ 2 w := cut_mul_two hr (hu.mono hb)
  have hc : HasCompactSupport w := hasCompactSupport_cut_mul hr _
  have hb' := (ball_subset_ball (x := x) (by linarith : r / 2 ≤ r)).trans hb
  have hw' : EqOn w u (ball x (r / 2)) := fun y hy => by
    simp [w, cut_eq_one hr (ball_subset_closedBall hy)]
  have hΔw : EqOn (Δ w) f (ball x (r / 2)) := by
    intro y hy
    rw [laplacian_eq_lapl hw.contDiffAt, ← he (hb' hy), lapl_eq_three, lapl_eq_three]
    have h : ∀ i, dd i (dd i w) y = dd i (dd i u) y :=
      fun i => dd_eqOn isOpen_ball (dd_eqOn isOpen_ball hw' i) i hy
    rw [h, h, h]
  have hnew := newton_smoothOn (continuous_laplacian hw) (hasCompactSupport_lap hc)
    isOpen_ball ((hf.mono hb').congr (fun _ hy => hΔw hy))
  have hne : -3 * I0 ≠ 0 := mul_ne_zero (by norm_num) I0_pos.ne'
  have hsm := (hnew.div_const (-3 * I0)).contDiffAt
    (ball_mem_nhds x (by positivity : 0 < r/2))
  refine (hsm.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ball_mem_nhds x (by positivity : 0 < r/2)] with y hy
  rw [newton_laplacian hw hc y, hw' hy]
  exact (mul_div_cancel_left₀ _ hne).symm

end StationaryEnds.Completion.Green

namespace StationaryEnds.Completion

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open scoped ENNReal

theorem cjNorm_lapl_le (μ : ℝ) (S : Set R3) (v : R3 → ℝ) :
    cjNorm μ 0 S (lapl v) ≤ 3 * cjNorm μ 2 S v := by
  have h : ∀ i, c0N μ S (dd i (dd i v)) ≤ cjNorm μ 2 S v :=
    fun i => c0N_le_cjNorm (l := [i,i]) le_rfl
  rw [cjNorm_zero_order_eq, show lapl v = fun x =>
    dd 0 (dd 0 v) x + dd 1 (dd 1 v) x + dd 2 (dd 2 v) x by funext x; exact lapl_eq_three _ _]
  refine c0N_add_le.trans ((add_le_add (c0N_add_le.trans (add_le_add (h 0) (h 1)))
    (h 2)).trans ?_)
  exact le_of_eq (by ring)

/-- The zero-trace problem controls all boundary data in the trace space. -/
def ZeroDirichletBound (μ C : ℝ) : Prop :=
  ∀ f : R3 → ℝ, cjNorm μ 0 (ball 0 1) f ≠ ⊤ →
    ∃ u, SolvesDirichlet u f (fun _ => 0) ∧
      cjNorm μ 2 (ball 0 1) u ≤ ENNReal.ofReal C * cjNorm μ 0 (ball 0 1) f

namespace ZeroDirichletBound

variable {μ C : ℝ} (h : ZeroDirichletBound μ C) {f b : R3 → ℝ}

include h

theorem from_extension (hf : cjNorm μ 0 (ball 0 1) f ≠ ⊤) {v : R3 → ℝ}
    (hv : ContDiffOn ℝ 2 v (ball 0 1)) (hc : ContinuousOn v (closedBall 0 1))
    (hb : EqOn v b (sphere 0 1)) (hfin : cjNorm μ 2 (ball 0 1) v ≠ ⊤) :
    ∃ u, SolvesDirichlet u f b ∧ cjNorm μ 2 (ball 0 1) u ≤
      (1 + 3 * ENNReal.ofReal C) * (cjNorm μ 2 (ball 0 1) v + cjNorm μ 0 (ball 0 1) f) := by
  have hΔ := cjNorm_lapl_le μ (ball 0 1) v
  have hle := (cjNorm_sub_zero_order (v := f)).trans (add_le_add hΔ le_rfl)
  have hfin' := (hle.trans_lt (ENNReal.add_lt_top.2
    ⟨(ENNReal.mul_ne_top (by norm_num) hfin).lt_top, hf.lt_top⟩)).ne
  obtain ⟨z, hz, hzb⟩ := h _ hfin'
  refine ⟨fun x => v x - z x, ⟨hv.sub hz.regular, hc.sub hz.continuous, ?_, ?_⟩, ?_⟩
  · refine (lapl_sub_two isOpen_ball hv hz.regular).trans ?_
    intro x hx
    change lapl v x - lapl z x = f x
    rw [hz.lapl_eq hx]; ring
  · intro x hx
    change v x - z x = b x
    rw [hz.trace hx, sub_zero, hb hx]
  · refine (cjNorm_sub_two isOpen_ball hv hz.regular).trans
      ((add_le_add le_rfl (hzb.trans (mul_le_mul' le_rfl hle))).trans ?_)
    generalize cjNorm μ 2 (ball 0 1) v = A
    generalize cjNorm μ 0 (ball 0 1) f = B
    generalize ENNReal.ofReal C = D
    suffices A + D * (3 * A + B) ≤ A + D * (3 * A + B) + (B + 2 * D * B) by
      convert this using 1
      ring
    exact le_self_add

theorem exists_solution (hf : cjNorm μ 0 (ball 0 1) f ≠ ⊤) (hb : traceNorm μ b ≠ ⊤) :
    ∃ u, SolvesDirichlet u f b ∧ cjNorm μ 2 (ball 0 1) u ≤
      ENNReal.ofReal (1 + 3 * |C|) * (traceNorm μ b + cjNorm μ 0 (ball 0 1) f) := by
  unfold traceNorm at hb ⊢
  obtain ⟨v, hv⟩ := iInf_lt_iff.1 hb.lt_top
  obtain ⟨u, hu, -⟩ := h.from_extension hf v.2.1 v.2.2.1 v.2.2.2 hv.ne
  refine ⟨u, hu, ?_⟩
  have : Nonempty {v : R3 → ℝ // ContDiffOn ℝ 2 v (ball 0 1) ∧
      ContinuousOn v (closedBall 0 1) ∧ EqOn v b (sphere 0 1)} := ⟨v⟩
  rw [ENNReal.iInf_add, ENNReal.mul_iInf (fun he => (ENNReal.ofReal_ne_top he).elim)]
  refine le_iInf fun w => ?_
  by_cases hw : cjNorm μ 2 (ball 0 1) w.1 = ⊤
  · rw [hw, top_add, ENNReal.mul_top (by positivity)]
    exact le_top
  obtain ⟨z, hz, hzb⟩ := h.from_extension hf w.2.1 w.2.2.1 w.2.2.2 hw
  rw [cjNorm_congr isOpen_ball subset_rfl ((hu.unique hz).mono ball_subset_closedBall)]
  refine hzb.trans (mul_le_mul' ?_ le_rfl)
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (by norm_num)]
  norm_num
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_abs_self _))

/-- The full Dirichlet solution operator follows from the zero-boundary estimate.
Interior smoothness is a consequence of the Newtonian potential identity. -/
noncomputable def solver : DirichletSchauderB1 μ := by
  classical
  let sol := fun f b => if hd : cjNorm μ 0 (ball 0 1) f ≠ ⊤ ∧ traceNorm μ b ≠ ⊤
    then (h.exists_solution hd.1 hd.2).choose else fun _ => (0 : ℝ)
  have hs : ∀ f b, cjNorm μ 0 (ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
      SolvesDirichlet (sol f b) f b ∧ cjNorm μ 2 (ball 0 1) (sol f b) ≤
        ENNReal.ofReal (1 + 3 * |C|) * (traceNorm μ b + cjNorm μ 0 (ball 0 1) f) := by
    intro f b hf hb
    simp only [sol, dite_eq_left (And.intro hf hb)]
    exact (h.exists_solution hf hb).choose_spec
  exact ⟨sol, 1 + 3 * |C|, le_add_of_nonneg_right (by positivity),
    fun f b hf hb => (hs f b hf hb).1,
    fun f b hf hb hsf => Green.smooth_of_lapl isOpen_ball
      (hs f b hf hb).1.regular hsf (hs f b hf hb).1.lapl_eq,
    fun f b hf hb => (hs f b hf hb).2⟩

end ZeroDirichletBound

end StationaryEnds.Completion
