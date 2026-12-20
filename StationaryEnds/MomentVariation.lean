module

public import StationaryEnds.MomentCurvature

/-!
# First variation at all ranks

The derivative of the full contracted recursion is computed before
setting the base point to zero. All discarded terms are exhibited as
products of the metric quadratic form and analytic functions.
-/

@[expose] public section

namespace StationaryEnds.Hansen

open Filter Topology Eikonal CoordinateHansen Full4D Matrix
open scoped ContDiff

noncomputable section

open Unrestricted

variable {g : Point → Eikonal.Mat} {Ω κ φ : Point → ℝ} {t : ℝ} {z : Phase} {b : Base}

variable {n : ℕ} {R S : Phase → ℝ}

def Variation (g : Point → Eikonal.Mat) (κ φ : Point → ℝ) (n : ℕ) (R : Phase → ℝ) : Prop :=
  ∀ z : Phase, Good g κ φ z.1 → AnalyticAt ℝ R z ∧
    dt (path g κ φ n) z = -(1 / 2) * u κ z * path g κ φ n z -
      ghCoef n * a κ z * path g κ φ (n - 1) z + Q g κ z * R z

theorem path_zero (g : Point → Eikonal.Mat) (κ φ : Point → ℝ) :
    path g κ φ 0 = fun z => potential φ κ z.1.1 z.1.2 := by
  funext z
  simp [path, P, symbol, symF, ghTensor]

theorem variation_zero (g : Point → Eikonal.Mat) (κ φ : Point → ℝ) :
    Variation g κ φ 0 (fun _ => 0) := by
  intro z A
  refine ⟨analyticAt_const, ?_⟩
  have hd := derivative_time (A.path_an 0).differentiableAt
  rw [path_zero] at hd
  have he := hd.unique (((((hasDerivAt_id z.1.1).mul_const (κ z.1.2)).neg.div_const 2).exp).mul_const (φ z.1.2))
  rw [dt, path_zero, he]
  simp [ghCoef, potential, u]
  ring

theorem Good.step (A : Good g κ φ z.1) (n : ℕ) :
    path g κ φ (n + 1) z = geo g κ (path g κ φ n) z -
      ghCoef n * rho g κ z * path g κ φ (n - 1) z := P_step A.data A.pot n

theorem Good.commute_path (A : Good g κ φ z.1) (n : ℕ) :
    dt (geo g κ (path g κ φ n)) z = geo g κ (dt (path g κ φ n)) z -
      2 * a κ z * (n * path g κ φ n z) + Q g κ z * vertical g κ (path g κ φ n) z := by
  have he : fderiv ℝ (path g κ φ n) z ((0, 0), z.2) = n * path g κ φ n z :=
    symbol_euler (A.data.moment A.pot n)
  rw [A.commute (A.path_an n), he]

theorem Good.time_step (A : Good g κ φ z.1) (n : ℕ) :
    dt (path g κ φ (n + 1)) z = dt (geo g κ (path g κ φ n)) z -
      ghCoef n * (dt (rho g κ) z * path g κ φ (n - 1) z +
        rho g κ z * dt (path g κ φ (n - 1)) z) := by
  have he : path g κ φ (n + 1) =ᶠ[𝓝 z] fun y => geo g κ (path g κ φ n) y -
      ghCoef n * rho g κ y * path g κ φ (n - 1) y := A.phase.mono fun _ h => h.step n
  have hr : DifferentiableAt ℝ (rho g κ) z := A.data.curvature_an.differentiableAt
  have hp := (A.path_an (n - 1)).differentiableAt
  have hD : DifferentiableAt ℝ (geo g κ (path g κ φ n)) z :=
    (d_an A.data (A.path_an n)).differentiableAt
  unfold dt
  rw [he.fderiv_eq, fderiv_fun_sub hD ((hr.const_mul _).fun_mul hp),
    fderiv_fun_mul (hr.const_mul _) hp,
    fderiv_fun_mul (differentiableAt_const _) hr, fderiv_const_apply]
  simp only [add_apply, sub_apply, _root_.smul_apply, smul_eq_mul, zero_apply]
  ring

theorem Variation.spatial (H : Variation g κ φ n R) (A : Good g κ φ z.1) :
    geo g κ (dt (path g κ φ n)) z =
      -(1 / 2) * (a κ z * path g κ φ n z + u κ z * geo g κ (path g κ φ n) z) -
      ghCoef n * (geo g κ (a κ) z * path g κ φ (n - 1) z +
        a κ z * geo g κ (path g κ φ (n - 1)) z) + Q g κ z * geo g κ R z := by
  have he : dt (path g κ φ n) =ᶠ[𝓝 z] fun y =>
      -(1 / 2) * u κ y * path g κ φ n y -
      ghCoef n * a κ y * path g κ φ (n - 1) y + Q g κ y * R y :=
    A.phase.mono fun y h => (H y h).2
  have hq : DifferentiableAt ℝ (Q g κ) z := A.data.normSq_an.differentiableAt
  have hr := (H z A).1.differentiableAt
  have hu := A.u_an.differentiableAt
  have ha := A.a_an.differentiableAt
  have hp := (A.path_an n).differentiableAt
  have hm := (A.path_an (n - 1)).differentiableAt
  have h1 := A.geo_u
  have h2 := A.norm_zero
  unfold geo D at h1 h2 ⊢
  rw [he.fderiv_eq, fderiv_fun_add (((hu.const_mul _).fun_mul hp).fun_sub
    ((ha.const_mul _).fun_mul hm)) (hq.fun_mul hr),
    fderiv_fun_sub ((hu.const_mul _).fun_mul hp) ((ha.const_mul _).fun_mul hm),
    fderiv_fun_mul (hu.const_mul _) hp, fderiv_fun_mul (ha.const_mul _) hm,
    fderiv_fun_mul hq hr, fderiv_fun_mul (differentiableAt_const _) hu,
    fderiv_fun_mul (differentiableAt_const _) ha]
  simp only [add_apply, sub_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_const_apply, zero_apply, h1, h2]
  ring

theorem Good.prev (A : Good g κ φ z.1) (n : ℕ) :
    ghCoef n * (path g κ φ n z - geo g κ (path g κ φ (n - 1)) z +
      ghCoef (n - 1) * rho g κ z * path g κ φ (n - 1 - 1) z) = 0 := by
  cases n with
  | zero => simp [ghCoef]
  | succ m =>
    rw [A.step m, Nat.succ_sub_one]
    ring

theorem coef_step (n : ℕ) : ghCoef (n + 1) = ghCoef n + 2 * n + 1 / 2 := by
  simp [ghCoef]
  ring

theorem Variation.succ (H : Variation g κ φ n R) (H' : Variation g κ φ (n - 1) S) :
    Variation g κ φ (n + 1) (fun z => geo g κ R z + vertical g κ (path g κ φ n) z -
      ghCoef n * (correctionR g κ z * path g κ φ (n - 1) z + rho g κ z * S z)) := by
  intro z A
  constructor
  · exact ((d_an A.data (H z A).1).add (A.vertical_an (A.path_an n))).sub
      (analyticAt_const.mul ((A.correctionR_an.mul (A.path_an (n - 1))).add
        (A.data.curvature_an.mul (H' z A).1)))
  · rw [A.time_step, A.commute_path, H.spatial A, A.dt_rho, (H' z A).2,
      A.step, coef_step, Nat.add_sub_cancel]
    linear_combination a κ z * A.prev n

theorem first_variation (g : Point → Eikonal.Mat) (κ φ : Point → ℝ) (n : ℕ) :
    ∃ R, Variation g κ φ n R := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨_, variation_zero g κ φ⟩
    | succ m =>
      obtain ⟨R, hR⟩ := ih m (by omega)
      obtain ⟨S, hS⟩ := ih (m - 1) (by omega)
      exact ⟨_, hR.succ hS⟩

end

end StationaryEnds.Hansen
