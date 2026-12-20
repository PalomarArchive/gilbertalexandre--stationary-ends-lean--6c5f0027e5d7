module

public import StationaryEnds.Completion.DirichletLimit
public import StationaryEnds.Completion.DirichletRegularity

/-!
# The Dirichlet Schauder solver on the unit ball

The explicit Green integral solves the zero-trace problem with a uniform
C²,μ estimate. The extension and uniqueness argument gives the general
solver with the quotient norm on boundary values.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


variable {μ M : ℝ} {f : R3 → ℝ}

theorem Source.const_mul (hf : Source μ M f) (c : ℝ) :
    Source μ (|c| * M) (fun x => c * f x) := by
  refine ⟨hf.pos, hf.lt, mul_nonneg (abs_nonneg _) hf.nonneg, fun x hx => ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.sup x hx) (abs_nonneg _)
  · intro x hx y hy
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.holder x hx y hy) (abs_nonneg _)

theorem c0_of_bounds {u : R3 → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : ∀ y ∈ ball (0:R3) 1, |u y| ≤ A)
    (hh : HolderOn μ B (ball 0 1) u) :
    c0N μ (ball 0 1) u ≤ ENNReal.ofReal (A + B) := by
  rw [ENNReal.ofReal_add hA hB]
  exact add_le_add (supN_le_ofReal hs) (holN_le_of_holder hh)

theorem c0_of_lip {u : R3 → ℝ} (hμ : μ ≤ 1) {A L : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hs : ∀ y ∈ ball (0:R3) 1, |u y| ≤ A)
    (hl : ∀ x ∈ ball (0:R3) 1, ∀ y ∈ ball (0:R3) 1, |u x - u y| ≤ L * dist x y) :
    c0N μ (ball 0 1) u ≤ ENNReal.ofReal (A + L * 2 ^ (1-μ)) := by
  refine c0_of_bounds hA (by positivity) hs (holderOn_of_lipschitz hL hμ ?_ hl)
  intro x hx y hy
  rw [dist_eq_norm]
  linarith [mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hy, norm_sub_le x y]

noncomputable def valueCost (μ : ℝ) : ℝ := 4 * weightMass + 2 * weightMass * 2 ^ (1-μ)
noncomputable def gradientCost (μ : ℝ) : ℝ :=
  2 * weightMass + 3 * (2 * hessSup μ) * 2 ^ (1-μ)
noncomputable def hessianCost (μ : ℝ) : ℝ := 2 * hessSup μ + 2 * hessHolder μ

/-- Explicit cost for the unnormalised kernel. -/
noncomputable def kernelCost (μ : ℝ) : ℝ :=
  max (valueCost μ) (max (gradientCost μ) (hessianCost μ))

theorem kernelCost_nonneg (μ : ℝ) : 0 ≤ kernelCost μ := by
  refine le_trans ?_ (le_max_left _ _)
  unfold valueCost
  have := weightMass_nonneg
  positivity

theorem Source.c0_value (hf : Source μ M f) :
    c0N μ (ball 0 1) (potential f 0) ≤ ENNReal.ofReal (valueCost μ * M) := by
  have := hf.nonneg; have := weightMass_nonneg
  have hs : ∀ x ∈ ball (0:R3) 1, |potential f 0 x| ≤ M * 4 * weightMass := by
    intro x hx
    refine le_of_tendsto (potential_limit hf.int hf.sup (ball_subset_closedBall hx)).2.abs ?_
    exact Eventually.of_forall fun n => potential_bound hf.nonneg hf.sup
      (ball_subset_closedBall hx) (step_pos n).ne'
  refine (c0_of_lip hf.lt.le (by positivity) (L := 2 * weightMass * M)
    (by positivity) hs (fun x hx y hy => potential_lip hf.int hf.nonneg hf.sup
      x (ball_subset_closedBall hx) y (ball_subset_closedBall hy))).trans_eq ?_
  unfold valueCost
  congr 1
  ring

theorem Source.c0_first (hf : Source μ M f) (j : Fin 3) :
    c0N μ (ball 0 1) (dd j (potential f 0)) ≤ ENNReal.ofReal (gradientCost μ * M) := by
  have := hf.nonneg; have := weightMass_nonneg; have := hessSup_nonneg hf.pos
  have hs : ∀ x ∈ ball (0:R3) 1, |gradient f (ev j) x| ≤ 2 * weightMass * M := by
    intro x hx
    refine le_of_tendsto (gradient_limit hf.int hf.sup (ball_subset_closedBall hx) (ev j)).2.abs ?_
    refine Eventually.of_forall fun n => ?_
    simpa only [norm_ev, mul_one] using gradient_bound hf.int hf.nonneg hf.sup
      (ball_subset_closedBall hx) (step_pos n).ne' (ev j)
  rw [c0N_congr (hf.dd_eq j)]
  refine (c0_of_lip hf.lt.le (by positivity) (by positivity) hs (hf.gradient_lip j)).trans_eq ?_
  unfold gradientCost
  congr 1
  ring

theorem Source.c0_second (hf : Source μ M f) (i j : Fin 3) :
    c0N μ (ball 0 1) (dd i (dd j (potential f 0))) ≤ ENNReal.ofReal (hessianCost μ * M) := by
  have := hf.nonneg; have := hessSup_nonneg hf.pos; have := hessHolder_nonneg hf.pos
  rw [c0N_congr (hf.dd_dd_eq i j)]
  refine (c0_of_bounds (by positivity) (by positivity) (fun _ hx => hf.entry_bound hx i j)
    (hf.entry_holder i j)).trans_eq ?_
  unfold hessianCost
  congr 1
  ring

theorem Source.schauder (hf : Source μ M f) :
    cjNorm μ 2 (ball 0 1) (potential f 0) ≤ ENNReal.ofReal (kernelCost μ * M) := by
  refine cjNorm_le fun l hl => ?_
  cases l with
  | nil =>
    exact hf.c0_value.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.nonneg))
  | cons i l =>
    cases l with
    | nil =>
      exact (hf.c0_first i).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf.nonneg))
    | cons j l =>
      cases l with
      | nil =>
        exact (hf.c0_second i j).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf.nonneg))
      | cons _ _ => simp at hl

/-- The normalized Green solution with homogeneous boundary data. -/
noncomputable def zeroSolution (f : R3 → ℝ) : R3 → ℝ :=
  potential (fun x => (-3 * I0)⁻¹ * f x) 0

noncomputable def zeroCost (μ : ℝ) : ℝ := kernelCost μ * |(-3 * I0)⁻¹|

theorem Source.zero_solves (hf : Source μ M f) :
    SolvesDirichlet (zeroSolution f) f (fun _ => 0) := by
  have h := hf.const_mul (-3 * I0)⁻¹
  refine ⟨h.potential_C2, potential_cont h.int h.nonneg h.sup, ?_, fun _ hx => potential_trace _ _ hx⟩
  intro x hx
  exact (h.poisson hx).trans (mul_inv_cancel_left₀ (mul_ne_zero (by norm_num) I0_pos.ne') _)

theorem zero_estimate (hμ : 0 < μ) (hμ1 : μ < 1) (hf : cjNorm μ 0 (ball 0 1) f ≠ ⊤) :
    cjNorm μ 2 (ball 0 1) (zeroSolution f) ≤
      ENNReal.ofReal (zeroCost μ) * cjNorm μ 0 (ball 0 1) f := by
  refine ((source_of_cjNorm hμ hμ1 hf).const_mul (-3 * I0)⁻¹).schauder.trans_eq ?_
  rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (kernelCost_nonneg μ) (abs_nonneg _)),
    ENNReal.ofReal_toReal hf]
  rfl

theorem zero_bound (hμ : 0 < μ) (hμ1 : μ < 1) :
    ZeroDirichletBound μ (zeroCost μ) := fun _ hf =>
  ⟨_, (source_of_cjNorm hμ hμ1 hf).zero_solves, zero_estimate hμ hμ1 hf⟩

end StationaryEnds.Completion.Green

namespace StationaryEnds.Completion

open StationaryEnds.Elliptic Metric Set
open scoped ENNReal

variable {μ : ℝ}

/-- A Dirichlet solver on the three-dimensional unit ball, for each
0 < μ < 1. The construction uses the Kelvin image. -/
noncomputable def greenSolver (hμ : 0 < μ) (hμ1 : μ < 1) : DirichletSchauderB1 μ :=
  (Green.zero_bound hμ hμ1).solver

theorem greenSolver_eq_zeroSolution (hμ : 0 < μ) (hμ1 : μ < 1) {f : R3 → ℝ}
    (hf : cjNorm μ 0 (ball 0 1) f ≠ ⊤) :
    EqOn ((greenSolver hμ hμ1).sol f (fun _ => 0)) (Green.zeroSolution f) (closedBall 0 1) :=
  ((greenSolver hμ hμ1).solves _ _ hf (by rw [traceNorm_const]; finiteness)).unique
    (Green.source_of_cjNorm hμ hμ1 hf).zero_solves

/-- A manufactured solution with nonzero forcing identifies the normalization
and sign of the kernel independently of the integral formula. -/
theorem greenSolver_quadratic (hμ : 0 < μ) (hμ1 : μ < 1) :
    EqOn ((greenSolver hμ hμ1).sol (fun _ => -6) (fun _ => 0))
      (fun x => 1 - ‖x‖^2) (closedBall 0 1) := by
  have hf : cjNorm μ 0 (ball 0 1) (fun _ => -6) ≠ ⊤ := by
    rw [cjNorm_zero_order_eq]
    exact ((Green.c0_of_lip (μ := μ) (u := fun _ => -6) (A := 6) (L := 0)
      hμ1.le (by norm_num) le_rfl (fun _ _ => by norm_num)
      (fun _ _ _ _ => by norm_num)).trans_lt ENNReal.ofReal_lt_top).ne
  have h : ContDiff ℝ 2 (fun x : R3 => 1 - ‖x‖^2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  refine ((greenSolver hμ hμ1).solves _ _ hf (by rw [traceNorm_zero]; simp)).unique
    ⟨h.contDiffOn, h.continuous.continuousOn, fun x _ => lapl_one_sub_normsq x, ?_⟩
  intro x hx
  simp [mem_sphere_zero_iff_norm.1 hx]

end StationaryEnds.Completion
