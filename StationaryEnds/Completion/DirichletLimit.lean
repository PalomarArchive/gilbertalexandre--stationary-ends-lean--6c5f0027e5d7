module

public import StationaryEnds.Completion.DirichletGradient

/-!
# Passing the Green integral to the Poisson equation

Polarization and local uniform convergence identify the two derivatives
of the zero-scale integral. Thus the PDE is classical on the ball.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


/-- Polarization transfers directional estimates to a mixed partial. -/
theorem polar_bound {g : R3 → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ v, |g v| ≤ A * ‖v‖^2) (i j : Fin 3) :
    |(g (ev i + ev j) - g (ev i - ev j))/4| ≤ 2 * A := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  refine (abs_sub _ _).trans ?_
  have ha := (hg _).trans (mul_le_mul_of_nonneg_left (norm_ev_add_sq_le i j) hA)
  have hb := (hg _).trans (mul_le_mul_of_nonneg_left (norm_ev_sub_sq_le i j) hA)
  linarith

/-- The limit of the (i,j) entry of the Hessian. -/
noncomputable def entry (f : R3 → ℝ) (i j : Fin 3) (x : R3) : ℝ :=
  (hess f (ev i + ev j) x - hess f (ev i - ev j) x) / 4

variable {f : R3 → ℝ} {μ M : ℝ} {x : R3}

theorem Source.entry_bound (hf : Source μ M f) (hx : x ∈ ball (0:R3) 1) (i j : Fin 3) :
    |entry f i j x| ≤ 2 * (hessSup μ * M) :=
  polar_bound (mul_nonneg (hessSup_nonneg hf.pos) hf.nonneg)
    (g := fun v => hess f v x) (hf.hess_bound hx) i j

theorem Source.entry_holder (hf : Source μ M f) (i j : Fin 3) :
    HolderOn μ (2 * (hessHolder μ * M)) (ball 0 1) (entry f i j) := by
  intro x hx y hy
  let g := fun v => hess f v x - hess f v y
  have h : ∀ v, |g v| ≤ (hessHolder μ * M * dist x y ^ μ) * ‖v‖^2 := by
    intro v
    exact (hf.hess_holder v x hx y hy).trans_eq (by ring)
  have e : entry f i j x - entry f i j y = (g (ev i + ev j) - g (ev i - ev j)) / 4 := by
    unfold entry g
    ring
  rw [e]
  exact (polar_bound (mul_nonneg (mul_nonneg (hessHolder_nonneg hf.pos) hf.nonneg)
    (Real.rpow_nonneg dist_nonneg _)) h i j).trans_eq (by ring)

theorem Source.step_smooth (hf : Source μ M f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (potential f (step n)) :=
  smooth_potential hf.int (step_pos n).ne'

theorem Source.step_entry_bound (hf : Source μ M f) (hx : x ∈ ball (0:R3) 1)
    (n : ℕ) (i j : Fin 3) :
    |dd i (dd j (potential f (step n))) x| ≤ 2 * (hessSup μ * M) := by
  rw [dd_dd_polar ((hf.step_smooth n).contDiffAt.of_le (by simp))]
  exact polar_bound (mul_nonneg (hessSup_nonneg hf.pos) hf.nonneg)
    (g := fun v => d2 v (potential f (step n)) x)
    (hf.d2_bound hx (step_pos n) (step_le n)) i j

theorem Source.entry_limit (hf : Source μ M f) (i j : Fin 3) :
    TendstoLocallyUniformlyOn (fun n => dd i (dd j (potential f (step n))))
      (entry f i j) atTop (ball 0 1) := by
  have h := (hf.d2_limit (ev i + ev j)).sub (hf.d2_limit (ev i - ev j))
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro δ hδ x hx
  obtain ⟨t, ht, h'⟩ := h (δ * 4) (by positivity) x hx
  refine ⟨t, ht, ?_⟩
  filter_upwards [step_limit.eventually h'] with n hn y hy
  have h1 := hn y hy
  simp only [Pi.sub_apply, Real.dist_eq] at h1
  rw [entry, dd_dd_polar ((hf.step_smooth n).contDiffAt.of_le (by simp)), Real.dist_eq,
    ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4), div_lt_iff₀ (by norm_num : (0:ℝ)<4)]
  exact h1

theorem Source.step_gradient_lip (hf : Source μ M f) (j : Fin 3) (n : ℕ)
    (x : R3) (hx : x ∈ ball (0:R3) 1) (y : R3) (hy : y ∈ ball (0:R3) 1) :
    |dd j (potential f (step n)) x - dd j (potential f (step n)) y| ≤
      3 * (2 * (hessSup μ * M)) * dist x y :=
  lip_of_dd_bound isOpen_ball (convex_ball _ _)
    (u := dd j (potential f (step n))) (contDiff_dir (hf.step_smooth n) (ev j)).contDiffOn
    (fun _ hz i => hf.step_entry_bound hz n i j) x hx y hy

theorem Source.gradient_lip (hf : Source μ M f) (j : Fin 3)
    (x : R3) (hx : x ∈ ball (0:R3) 1) (y : R3) (hy : y ∈ ball (0:R3) 1) :
    |gradient f (ev j) x - gradient f (ev j) y| ≤ 3 * (2 * (hessSup μ * M)) * dist x y :=
  le_of_tendsto (((gradient_limit hf.int hf.sup (ball_subset_closedBall hx) (ev j)).2.sub
    (gradient_limit hf.int hf.sup (ball_subset_closedBall hy) (ev j)).2).abs)
    (Eventually.of_forall fun n => hf.step_gradient_lip j n x hx y hy)

theorem Source.gradient_uniform (hf : Source μ M f) (j : Fin 3) :
    TendstoLocallyUniformlyOn (fun n => dd j (potential f (step n)))
      (gradient f (ev j)) atTop (ball 0 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro δ hδ x hx
  let L := 3 * (2 * (hessSup μ * M))
  have h0 : 0 ≤ L := by
    unfold L
    have := hessSup_nonneg hf.pos; have := hf.nonneg
    positivity
  have hh : 0 < δ / 3 / (L + 1) := by positivity
  refine ⟨ball x (δ / 3 / (L + 1)) ∩ ball (0:R3) 1,
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hh)) self_mem_nhdsWithin, ?_⟩
  have hp := (gradient_limit hf.int hf.sup (ball_subset_closedBall hx) (ev j)).2
  filter_upwards [Metric.tendsto_nhds.1 hp (δ/3) (by positivity)] with n hn
  rintro y ⟨hy, hy'⟩
  have hl : L * dist y x < δ / 3 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hy)
  have h1 := (hf.gradient_lip j y hy' x hx).trans_lt hl
  have h2 := (hf.step_gradient_lip j n y hy' x hx).trans_lt hl
  rw [dist_comm, Real.dist_eq] at hn
  rw [Real.dist_eq]
  refine (abs_sub_le _ (gradient f (ev j) x) _).trans_lt ?_
  have h3 := abs_sub_le (gradient f (ev j) x) (dd j (potential f (step n)) x)
    (dd j (potential f (step n)) y)
  change |gradient f (ev j) x - dd j (potential f (step n)) x| < δ/3 at hn
  rw [abs_sub_comm] at h2
  linarith

section Coordinates

variable {u : ℕ → R3 → ℝ} {g : R3 → ℝ} {a : Fin 3 → R3 → ℝ}

/-- Recover a derivative from local uniform convergence of its components. -/
theorem coord_limit (hu : ∀ n, Differentiable ℝ (u n))
    (hg : ∀ y ∈ ball (0:R3) 1, Tendsto (fun n => u n y) atTop (𝓝 (g y)))
    (ha : ∀ i, TendstoLocallyUniformlyOn (fun n => dd i (u n)) (a i) atTop (ball 0 1))
    (hx : x ∈ ball (0:R3) 1) : HasFDerivAt g (∑ i, a i x • cproj i) x :=
  hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) isOpen_ball
    (f := u) (f' := fun n y => ∑ i, dd i (u n) y • cproj i)
    (tendstoLocallyUniformlyOn_sum_cproj isOpen_ball ha)
    (fun n y _ => hasFDerivAt_dd_expand (hu n y)) hg hx

theorem coord_eq (hg : HasFDerivAt g (∑ i, a i x • cproj i) x) (j : Fin 3) :
    dd j g x = a j x := by
  simp only [dd, hg.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, cproj_ev]
  simp

theorem coord_regular {n : ℕ}
    (hg : ∀ y ∈ ball (0:R3) 1, HasFDerivAt g (∑ i, a i y • cproj i) y)
    (ha : ∀ i, ContDiffOn ℝ n (a i) (ball 0 1)) :
    ContDiffOn ℝ (n + 1) g (ball 0 1) := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun y hy => (hg y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have h : ContDiffOn ℝ n (fun y => ∑ i, a i y • cproj i) (ball 0 1) :=
    ContDiffOn.sum fun i _ => (ha i).smul contDiffOn_const
  exact h.congr fun y hy => (hg y hy).fderiv

end Coordinates

theorem Source.deriv_potential (hf : Source μ M f) (hx : x ∈ ball (0:R3) 1) :
    HasFDerivAt (potential f 0) (∑ i, gradient f (ev i) x • cproj i) x :=
  coord_limit (u := fun n => potential f (step n)) (a := fun i => gradient f (ev i))
    (fun n => differentiable_smooth (hf.step_smooth n))
    (fun _ hy => (potential_limit hf.int hf.sup (ball_subset_closedBall hy)).2)
    hf.gradient_uniform hx

theorem Source.deriv_gradient (hf : Source μ M f) (j : Fin 3) (hx : x ∈ ball (0:R3) 1) :
    HasFDerivAt (gradient f (ev j)) (∑ i, entry f i j x • cproj i) x :=
  coord_limit (u := fun n => dd j (potential f (step n))) (a := fun i => entry f i j)
    (fun n => differentiable_smooth (contDiff_dir (hf.step_smooth n) (ev j)))
    (fun _ hy => (gradient_limit hf.int hf.sup (ball_subset_closedBall hy) (ev j)).2)
    (fun i => hf.entry_limit i j) hx

theorem Source.dd_eq (hf : Source μ M f) (j : Fin 3) :
    EqOn (dd j (potential f 0)) (gradient f (ev j)) (ball 0 1) :=
  fun _ hx => coord_eq (a := fun i => gradient f (ev i)) (hf.deriv_potential hx) j

theorem Source.dd_dd_eq (hf : Source μ M f) (i j : Fin 3) :
    EqOn (dd i (dd j (potential f 0))) (entry f i j) (ball 0 1) := by
  intro y hy
  rw [dd_eqOn isOpen_ball (hf.dd_eq j) i hy]
  exact coord_eq (a := fun k => entry f k j) (hf.deriv_gradient j hy) i

theorem Source.entry_cont (hf : Source μ M f) (i j : Fin 3) :
    ContinuousOn (entry f i j) (ball 0 1) :=
  (hf.entry_limit i j).continuousOn (Eventually.frequently
    (Eventually.of_forall fun n =>
      (contDiff_dir (contDiff_dir (hf.step_smooth n) (ev j)) (ev i)).continuous.continuousOn))

theorem Source.potential_C2 (hf : Source μ M f) :
    ContDiffOn ℝ 2 (potential f 0) (ball 0 1) := by
  refine coord_regular (a := fun i => gradient f (ev i)) (n := 1)
    (fun _ hy => hf.deriv_potential hy) ?_
  intro j
  simpa only [Nat.cast_zero, Nat.cast_one, zero_add] using
    coord_regular (a := fun i => entry f i j) (n := 0)
      (fun _ hy => hf.deriv_gradient j hy)
      (fun i => by simpa only [Nat.cast_zero] using (contDiffOn_zero (𝕜 := ℝ)).2 (hf.entry_cont i j))

/-- The unregularized Green integral solves Poisson's equation. -/
theorem Source.poisson (hf : Source μ M f) (hx : x ∈ ball (0:R3) 1) :
    lapl (potential f 0) x = -3 * I0 * f x := by
  have h := (lap_limit hf.int hx (hf.cont.continuousAt (isOpen_ball.mem_nhds hx))).comp step_limit
  refine tendsto_nhds_unique ?_ h
  have hd (i : Fin 3) := (hf.entry_limit i i).tendsto_at hx
  rw [lapl_eq_three, hf.dd_dd_eq _ _ hx, hf.dd_dd_eq _ _ hx, hf.dd_dd_eq _ _ hx]
  refine (((hd 0).add (hd 1)).add (hd 2)).congr ?_
  intro n
  rw [Function.comp_apply, laplacian_eq_lapl ((hf.step_smooth n).contDiffAt.of_le (by simp)),
    lapl_eq_three]

end StationaryEnds.Completion.Green
