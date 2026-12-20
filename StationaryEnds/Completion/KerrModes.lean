module

public import StationaryEnds.Completion.KerrRecursion

/-!
# Real mass and current components at every degree

The Euler equations for the two component functions give a two-term
rotation law. Substitution verifies the curvature recurrence at every
degree, including zero and the nonrotating parameter value.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

def oscillation (a p q : ℝ) (x : Point) : ℝ :=
  p * cosine a x + q * sine a x

def mode (a : ℝ) (n : ℕ) (p q : ℝ) (x : Point) : ℝ :=
  (axial a x)^n * oscillation a p q x

def massMode (μ a : ℝ) (n : ℕ) := mode a n (μ * kerrMs a n) (-(μ*kerrJs a n))

def spinMode (μ a : ℝ) (n : ℕ) := mode a n (μ * kerrJs a n) (μ * kerrMs a n)

variable (μ a : ℝ) (n : ℕ) (p q : ℝ) (x : Point)

theorem oscillation_an : AnalyticAt ℝ (oscillation a p q) x :=
  (analyticAt_const.mul (analytic_cosine a x)).add
    (analyticAt_const.mul (analytic_sine a x))

theorem oscillation_deriv :
    eulerF (oscillation a p q) x = frequency a x * oscillation a q (-p) x := by
  unfold oscillation
  rw [radial_add (analyticAt_const.fun_mul (analytic_cosine a x))
    (analyticAt_const.fun_mul (analytic_sine a x)),
    radial_mul analyticAt_const (analytic_cosine a x),
    radial_mul analyticAt_const (analytic_sine a x),radial_const,radial_const,
    cosine_deriv,sine_deriv]
  ring

theorem axial_power_deriv :
    eulerF (fun y => (axial a y)^n) x =
      (n * (1 + 2 * rate a x)) * (axial a x)^n := by
  rw [radial_pow (analytic_axial _ _),axial_deriv]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring

theorem mode_deriv :
    eulerF (mode a n p q) x - (n * (1 + 2 * rate a x)) * mode a n p q x =
      frequency a x * mode a n q (-p) x := by
  unfold mode
  rw [radial_mul ((analytic_axial a x).fun_pow n) (oscillation_an _ _ _ _),
    axial_power_deriv,oscillation_deriv]
  ring

theorem coefficient_re : kerrRe (n+1) = -kerrIm n := by
  have h : (n+1) % 4 = 0 ↔ n % 4 = 3 := by omega
  have h' : (n+1) % 4 = 2 ↔ n % 4 = 1 := by omega
  simp only [kerrRe,kerrIm,h,h']
  split_ifs <;> first | omega | norm_num

theorem coefficient_im : kerrIm (n+1) = kerrRe n := by
  have h : (n+1) % 4 = 1 ↔ n % 4 = 0 := by omega
  have h' : (n+1) % 4 = 3 ↔ n % 4 = 2 := by omega
  simp only [kerrIm,kerrRe,h,h']

theorem mass_coefficient :
    kerrMs a (n+1) = -(2*n+1) * a * kerrJs a n := by
  unfold kerrMs kerrJs
  rw [coefficient_re,doubleFactorial_odd_succ,pow_succ]
  push_cast
  ring

theorem spin_coefficient :
    kerrJs a (n+1) = (2*n+1) * a * kerrMs a n := by
  unfold kerrMs kerrJs
  rw [coefficient_im,doubleFactorial_odd_succ,pow_succ]
  push_cast
  ring

theorem mass_next :
    massMode μ a (n+1) x = -(2*(n:ℝ)+1) * frequency a x * spinMode μ a n x := by
  unfold massMode spinMode mode oscillation
  rw [mass_coefficient,spin_coefficient,pow_succ,frequency_axial]
  ring

theorem spin_next :
    spinMode μ a (n+1) x = (2*(n:ℝ)+1) * frequency a x * massMode μ a n x := by
  unfold massMode spinMode mode oscillation
  rw [mass_coefficient,spin_coefficient,pow_succ,frequency_axial]
  ring

theorem mass_deriv :
    eulerF (massMode μ a n) x - n * (1 + 2 * rate a x) * massMode μ a n x =
      -frequency a x * spinMode μ a n x := by
  unfold massMode
  rw [mode_deriv]
  unfold spinMode mode oscillation
  ring

theorem spin_deriv_mode :
    eulerF (spinMode μ a n) x - n * (1 + 2 * rate a x) * spinMode μ a n x =
      frequency a x * massMode μ a n x :=
  mode_deriv _ _ _ _ _

theorem mass_step :
    step a n (massMode μ a n) (massMode μ a (n-1)) = massMode μ a (n+1) := by
  funext y
  rw [step,mass_deriv,mass_next,ghCoef]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,spin_next,Nat.cast_succ]
    ring

theorem spin_step :
    step a n (spinMode μ a n) (spinMode μ a (n-1)) = spinMode μ a (n+1) := by
  funext y
  rw [step,spin_deriv_mode,spin_next,ghCoef]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,mass_next,Nat.cast_succ]
    ring

theorem sequence_trace {f : Profile} {X : ℕ → Profile}
    (h0 : TraceEq f (X 0))
    (hs : ∀ m, step a m (X m) (X (m-1)) = X (m+1)) :
    TraceEq (contracted μ a f n) (X n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rwa [initial]
    | succ m =>
      rw [← hs m]
      exact step_trace m h0.left (ih m (by omega)) (ih (m-1) (by omega))

theorem mass_mode_trace :
    TraceEq (contracted μ a (mass μ a) n) (massMode μ a n) := by
  apply sequence_trace μ a n _ (mass_step μ a)
  convert! mass_trace μ a using 1
  funext y
  simp [massMode,mode,oscillation,kerrMs,kerrJs,kerrRe,kerrIm]

theorem spin_mode_trace :
    TraceEq (contracted μ a (current μ a) n) (spinMode μ a n) := by
  apply sequence_trace μ a n _ (spin_step μ a)
  convert! current_trace μ a using 1
  funext y
  simp [spinMode,mode,oscillation,kerrMs,kerrJs,kerrRe,kerrIm]

end

end StationaryEnds.Kerr
