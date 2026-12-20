module

public import StationaryEnds.Completion.KerrTrace

/-!
# Canonical Kerr potentials

The analytic mass and spin potentials have regular Cartesian formulas.
Their classes modulo traces and the Euler derivatives of the conformal
logarithm are elementary functions of the height.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

def kappa (μ a : ℝ) := (μ^2 - a^2) / 4

/-- Cylindrical radius squared in the regular Cartesian coordinates. -/
def cylinder (x : Point) := (x 0)^2 + (x 1)^2

def B (μ a : ℝ) (x : Point) := 1 - kappa μ a * sqR x

def delta (μ a : ℝ) (x : Point) := B μ a x ^ 2 - a^2 * cylinder x

def mass (μ a : ℝ) (x : Point) := μ * ((1 + kappa μ a * sqR x) / Real.sqrt (delta μ a x))

def current (μ a : ℝ) (x : Point) := μ * (a * x 2 / Real.sqrt (delta μ a x))

def defining (μ a : ℝ) (x : Point) := sqR x / delta μ a x

/-- The conformal logarithm from the radial auxiliary metric to the
canonical one. -/
def logarithm (μ a : ℝ) (x : Point) := -(1/2:ℝ) * Real.log (delta μ a x)

def spin (a : ℝ) (x : Point) := a * x 2

def denom (a : ℝ) (x : Point) := 1 + (spin a x)^2

def axial (a : ℝ) (x : Point) := x 2 / denom a x

def frequency (a : ℝ) (x : Point) := spin a x / denom a x

def rate (a : ℝ) (x : Point) := -(spin a x)^2 / denom a x

def cosine (a : ℝ) (x : Point) := 1 / Real.sqrt (denom a x)

def sine (a : ℝ) (x : Point) := spin a x / Real.sqrt (denom a x)

variable (μ a : ℝ) (x : Point)

theorem cylinder_eq : cylinder x = sqR x - (x 2)^2 := by
  simp [cylinder,sqR,Fin.sum_univ_three]

@[simp] theorem B_zero : B μ a 0 = 1 := by simp [B,sqR]
@[simp] theorem delta_zero : delta μ a 0 = 1 := by simp [delta,cylinder]
@[simp] theorem spin_zero : spin a 0 = 0 := by simp [spin]
@[simp] theorem denom_zero : denom a 0 = 1 := by simp [denom]
@[simp] theorem cosine_zero : cosine a 0 = 1 := by simp [cosine]
@[simp] theorem sine_zero : sine a 0 = 0 := by simp [sine]

theorem denom_pos : 0 < denom a x := by unfold denom; positivity

theorem analytic_cylinder : AnalyticAt ℝ cylinder x :=
  ((analyticAt_coord 0 x).pow 2).add ((analyticAt_coord 1 x).pow 2)

theorem analytic_B : AnalyticAt ℝ (B μ a) x :=
  analyticAt_const.sub (analyticAt_const.mul (analyticAt_sqR _))

theorem analytic_delta : AnalyticAt ℝ (delta μ a) x :=
  ((analytic_B μ a x).pow 2).sub (analyticAt_const.mul (analytic_cylinder _))

theorem analytic_spin : AnalyticAt ℝ (spin a) x :=
  analyticAt_const.mul (analyticAt_coord _ _)

theorem analytic_denom : AnalyticAt ℝ (denom a) x :=
  analyticAt_const.add ((analytic_spin a x).pow 2)

theorem analytic_axial : AnalyticAt ℝ (axial a) x :=
  (analyticAt_coord _ _).div (analytic_denom a x) (denom_pos a x).ne'

theorem analytic_frequency : AnalyticAt ℝ (frequency a) x :=
  (analytic_spin _ _).div (analytic_denom a x) (denom_pos a x).ne'

theorem analytic_rate : AnalyticAt ℝ (rate a) x :=
  ((analytic_spin _ _).pow 2).neg.div (analytic_denom a x) (denom_pos a x).ne'

theorem analytic_root : AnalyticAt ℝ (fun y => Real.sqrt (denom a y)) x :=
  ((analytic_denom a x).contDiffAt.sqrt (denom_pos a x).ne').analyticAt

theorem analytic_cosine : AnalyticAt ℝ (cosine a) x :=
  analyticAt_const.div (analytic_root a x) (Real.sqrt_pos.mpr (denom_pos a x)).ne'

theorem analytic_sine : AnalyticAt ℝ (sine a) x :=
  (analytic_spin _ _).div (analytic_root a x) (Real.sqrt_pos.mpr (denom_pos a x)).ne'

theorem analytic_logarithm : AnalyticAt ℝ (logarithm μ a) 0 := by
  have h : AnalyticAt ℝ (fun x => Real.log (delta μ a x)) 0 :=
    ((analytic_delta μ a 0).contDiffAt.log (by simp)).analyticAt
  exact analyticAt_const.mul h

theorem delta_near : ∀ᶠ y in 𝓝 (0 : Point), 0 < delta μ a y :=
  (analytic_delta μ a 0).continuousAt.eventually (lt_mem_nhds (by simp))

theorem cylinder_trace : TraceEq cylinder (fun x => -(x 2)^2) := by
  refine TraceEq.of_remainder ((analyticAt_coord 2 0).pow 2).neg (analyticAt_const (v:= (1:ℝ))) ?_
  filter_upwards with y
  rw [cylinder_eq]
  ring

theorem B_trace : TraceEq (B μ a) (fun _ => 1) := by
  refine TraceEq.of_remainder analyticAt_const (analyticAt_const (v:= -kappa μ a)) ?_
  filter_upwards with y
  unfold B
  ring

theorem delta_trace : TraceEq (delta μ a) (denom a) := by
  refine ((B_trace μ a).sq.sub ((TraceEq.const (a^2)).mul cylinder_trace)).congr
    EventuallyEq.rfl ?_
  filter_upwards with y
  unfold denom spin
  ring

theorem root_trace : TraceEq (fun x => Real.sqrt (delta μ a x))
    (fun x => Real.sqrt (denom a x)) :=
  (delta_trace μ a).sqrt (denom_pos _ _)

theorem mass_trace : TraceEq (mass μ a) (fun y => μ * cosine a y) := by
  apply (TraceEq.const μ).mul
  apply TraceEq.div _ (root_trace μ a) (Real.sqrt_pos.mpr (denom_pos _ _)).ne'
  refine TraceEq.of_remainder analyticAt_const (analyticAt_const (v:= kappa μ a)) ?_
  filter_upwards with y
  ring

theorem current_trace : TraceEq (current μ a) (fun y => μ * sine a y) :=
  (TraceEq.const μ).mul ((TraceEq.refl (analytic_spin a 0)).div
    (root_trace μ a) (Real.sqrt_pos.mpr (denom_pos _ _)).ne')

theorem frequency_axial : frequency a x = a * axial a x := by
  rw [frequency,spin,axial,mul_div_assoc]

theorem spin_deriv : eulerF (spin a) x = spin a x := by
  unfold spin
  rw [radial_mul analyticAt_const (analyticAt_coord _ _),radial_coord,radial_const]
  simp

theorem denom_deriv : eulerF (denom a) x = 2 * (spin a x)^2 := by
  unfold denom
  rw [radial_add analyticAt_const ((analytic_spin a x).fun_pow 2),
    radial_pow (analytic_spin a x),radial_const,spin_deriv]
  norm_num
  ring

theorem axial_deriv : eulerF (axial a) x = (1 + 2 * rate a x) * axial a x := by
  have h := denom_pos a x
  unfold axial
  rw [radial_div (analyticAt_coord _ _) (analytic_denom a x) h.ne',radial_coord,
    denom_deriv,rate]
  field_simp
  ring

theorem cosine_deriv : eulerF (cosine a) x = - frequency a x * sine a x := by
  have h := denom_pos a x
  have hh := Real.sqrt_pos.mpr h
  unfold cosine
  rw [radial_div analyticAt_const (analytic_root a x) hh.ne',radial_const,
    radial_sqrt (analytic_denom a x) h,denom_deriv,frequency,sine]
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

theorem sine_deriv : eulerF (sine a) x = frequency a x * cosine a x := by
  have h := denom_pos a x
  have hh := Real.sqrt_pos.mpr h
  unfold sine
  rw [radial_div (analytic_spin _ _) (analytic_root a x) hh.ne',spin_deriv,
    radial_sqrt (analytic_denom a x) h,denom_deriv,frequency,cosine]
  field_simp
  rw [Real.sq_sqrt h.le]
  unfold denom
  ring

theorem rate_deriv : eulerF (rate a) x = -2 * (frequency a x)^2 := by
  have h := denom_pos a x
  have he : rate a = fun y => (1 : ℝ) / denom a y - 1 := by
    funext y
    have hp := denom_pos a y
    unfold rate
    field_simp
    unfold denom
    ring
  rw [he,radial_sub (analyticAt_const.fun_div (analytic_denom a x) h.ne') analyticAt_const,
    radial_div analyticAt_const (analytic_denom a x) h.ne',radial_const,denom_deriv,frequency]
  field_simp
  ring

theorem log_rate : TraceEq (eulerF (logarithm μ a)) (rate a) := by
  refine ((TraceEq.const (-(1/2:ℝ))).mul
    ((delta_trace μ a).euler.div (delta_trace μ a) (denom_pos _ _).ne')).congr ?_ ?_
  · filter_upwards [delta_near μ a] with y hy
    have hh := ((analytic_delta μ a y).contDiffAt.log hy.ne').analyticAt
    unfold logarithm
    rw [radial_mul analyticAt_const hh, radial_const, radial_log (analytic_delta _ _ _) hy]
    ring
  · filter_upwards with y
    rw [denom_deriv,rate]
    ring

theorem log_rate_prime :
    TraceEq (eulerF (eulerF (logarithm μ a))) (fun x => -2 * (frequency a x)^2) :=
  (log_rate μ a).euler.congr EventuallyEq.rfl (Eventually.of_forall (rate_deriv a))

end

end StationaryEnds.Kerr
