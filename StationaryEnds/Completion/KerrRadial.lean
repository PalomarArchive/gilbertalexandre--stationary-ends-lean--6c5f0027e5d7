module

public import StationaryEnds.Completion.KerrMetric

/-!
# Radial curvature calculation

The Jacobi identity for the radial gauge computes the contraction
of the Ricci tensor from two Euler derivatives of a rank-one field.
Taking its class modulo the radius square gives the radial curvature
term required before the canonical conformal change.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

def pulse (μ a : ℝ) (x : Point) := eulerF (shape μ a) x + 2 * shape μ a x

def wave (a : ℝ) (x : Point) := 2 * a^2 / (denom a x)^2

variable (μ a : ℝ) (x : Point)

theorem pulse_an (hd : delta μ a x ≠ 0) : AnalyticAt ℝ (pulse μ a) x :=
  (analyticAt_eulerF (shape_an x μ a hd)).add (analyticAt_const.mul (shape_an x μ a hd))

theorem pulse_matrix (hd : delta μ a x ≠ 0) :
    eulerMat (radial μ a) x = pulse μ a x • axialMatrix x := by
  ext i j
  rw [eulerMat_apply,← eulerF,Matrix.smul_apply,smul_eq_mul]
  simp only [radial,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [radial_add analyticAt_const ((shape_an x μ a hd).fun_mul (matrix_analytic x i j)),
    radial_const,radial_mul (shape_an x μ a hd) (matrix_analytic x i j),matrix_deriv,pulse]
  ring

theorem acceleration_matrix (hd : delta μ a x ≠ 0) :
    eulerMat (eulerMat (radial μ a)) x = (eulerF (pulse μ a) x + 2 * pulse μ a x) • axialMatrix x := by
  ext i j
  rw [eulerMat_apply,← eulerF,Matrix.smul_apply,smul_eq_mul]
  have he : (fun y => eulerMat (radial μ a) y i j) =ᶠ[𝓝 x]
      fun y => pulse μ a y * axialMatrix y i j := by
    filter_upwards [(analytic_delta μ a x).continuousAt.eventually_ne hd] with y hy
    rw [pulse_matrix _ _ _ hy,Matrix.smul_apply,smul_eq_mul]
  rw [eulerF_eq_fderiv,he.fderiv_eq,← eulerF_eq_fderiv,radial_mul (pulse_an _ _ _ hd)
    (matrix_analytic x i j),matrix_deriv]
  ring

theorem pulse_trace : TraceEq (pulse μ a) (wave a) := by
  have hh := (TraceEq.const (a^2)).div (delta_trace μ a) (denom_pos a 0).ne'
  refine (hh.euler.add ((TraceEq.const 2).mul hh)).congr EventuallyEq.rfl ?_
  filter_upwards with y
  have hp := denom_pos a y
  rw [radial_div analyticAt_const (analytic_denom a y) hp.ne',radial_const,denom_deriv,wave]
  field_simp
  unfold denom
  ring

theorem wave_deriv :
    eulerF (wave a) x = -8 * a^2 * (spin a x)^2 / (denom a x)^3 := by
  have hp := denom_pos a x
  unfold wave
  rw [radial_div analyticAt_const ((analytic_denom a x).fun_pow 2) (pow_ne_zero _ hp.ne'),
    radial_const,radial_pow (analytic_denom _ _),denom_deriv]
  norm_num
  field_simp
  ring

def radialRicci (μ a : ℝ) (x : Point) :=
  ∑ i, ∑ j, ricci (radial μ a) (inverse (radial μ a)) i j x * x i * x j

theorem radial_ricci (h : MetricC3 (radial μ a) (inverse (radial μ a)) x)
    (hd : delta μ a x ≠ 0) (hb : B μ a x ≠ 0) :
    radialRicci μ a x =
      -(1/2:ℝ) * (3 * pulse μ a x + eulerF (pulse μ a) x) * (eigenvalue μ a x * cylinder x) +
      (1/4:ℝ) * (pulse μ a x * (eigenvalue μ a x * cylinder x)) ^ 2 := by
  let D := Matrix.of fun i j => ricci (radial μ a) (inverse (radial μ a)) i j x
  have he : radialRicci μ a x = x ⬝ᵥ (D *ᵥ x) := by
    simp only [radialRicci, D, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi := inv_gauge h (gauge _ _ _)
  have hg : ∀ᶠ y in 𝓝 x, radial μ a y *ᵥ y = y := Eventually.of_forall fun y => gauge _ _ _
  have hm := trace_KopR D rfl hi.1 hi.2 h.metricNear.inv_mul
  change (inverse (radial μ a) x * KopR _ _ _ (inverse (radial μ a) x) D).trace = _ at hm
  rw [he,← hm,h.KopR_ricci_radial hg]
  rw [show (∑ i, x i • dMat (eulerMat (radial μ a)) i x) =
    eulerMat (eulerMat (radial μ a)) x from rfl,pulse_matrix _ _ _ hd,acceleration_matrix _ _ _ hd]
  have hs := radial_inv_axis x μ a hd hb
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
    hs,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul]
  rw [← Matrix.mul_assoc,hs,Matrix.smul_mul,matrix_square]
  simp only [Matrix.trace_smul,smul_eq_mul,matrix_trace]
  ring

/-- The trace-free part of every Taylor coefficient of the radial
Ricci contraction is determined by this rational function of height. -/
theorem radial_ricci_trace :
    TraceEq (radialRicci μ a) (fun x => 3 * (frequency a x)^2) := by
  have h := pulse_trace μ a
  have e := (eigenvalue_trace μ a).mul cylinder_trace
  refine ((((TraceEq.const (-(1/2:ℝ))).mul (((TraceEq.const 3).mul h).add
    h.euler)).mul e).add ((TraceEq.const (1/4:ℝ)).mul (h.mul e).sq)).congr ?_ ?_
  · filter_upwards [(radial_chart μ a).c3.eventually,delta_near μ a,B_near μ a] with y hg hd hb
    exact (radial_ricci μ a y hg hd.ne' hb.ne').symm
  · filter_upwards with y
    have hp := denom_pos a y
    rw [wave_deriv,wave,frequency]
    field_simp
    unfold denom spin
    ring

open Full4D

theorem radial_square : gqM (radial μ a x) x = sqR x := by
  rw [sqR_eq_dot]
  have he : gqM (radial μ a x) x = x ⬝ᵥ (radial μ a x *ᵥ x) := by
    simp only [gqM,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he,gauge]

theorem radial_spray (h : MetricC3 (radial μ a) (inverse (radial μ a)) x) :
    chrV (radial μ a) (inverse (radial μ a)) x x = 0 := by
  have hg : ∀ᶠ y in 𝓝 x, radial μ a y *ᵥ y = y := Eventually.of_forall fun _ => gauge _ _ _
  ext k
  have h0 := congrFun (h.radialGaugeNear hg).rayConn_mulVec_eventually.self_of_nhds k
  simp only [Matrix.mulVec,dotProduct,rayConn,Matrix.of_apply,Pi.zero_apply] at h0
  rw [chrV,Pi.zero_apply,← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end

end StationaryEnds.Kerr
