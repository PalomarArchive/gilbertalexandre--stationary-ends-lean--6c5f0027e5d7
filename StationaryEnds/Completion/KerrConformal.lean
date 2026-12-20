module

public import StationaryEnds.Completion.KerrRadial
public import StationaryEnds.Completion.RadialSymbols

/-!
# Curvature and geodesic differentiation of the canonical metric

The conformal change from radial gauge is applied to both the connection
and the trace-free Ricci tensor. Radial contraction and division modulo
traces yield the curvature coefficient in the moment recursion.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Hansen Full4D

open CanonicalJets

variable {x : Point} {μ a : ℝ}

def Regular (μ a : ℝ) (x : Point) :=
  Good (radial μ a) (logarithm μ a) (fun _ => 1) (phasePoint x).1

theorem regular (μ a : ℝ) : Regular μ a 0 :=
  good (radial_chart μ a) (analytic_logarithm μ a) analyticAt_const 1

theorem regular_near (μ a : ℝ) : ∀ᶠ y in 𝓝 (0:Point), Regular μ a y :=
  regular_diagonal (regular μ a)

def curvatureTerm (μ a : ℝ) : Profile :=
  atDiagonal (rho (radial μ a) (logarithm μ a))

theorem transformed_ricci (h : Regular μ a x) :
    curvatureTerm μ a x = radialRicci μ a x -
      (eulerF (eulerF (logarithm μ a)) x - eulerF (logarithm μ a) x) +
      (eulerF (logarithm μ a) x)^2 + sqR x * theta (radial μ a) (logarithm μ a) 1 x :=
  radial_conformal_ricci h (radial_spray μ a x (Good.invertible h)) (radial_square μ a x)

theorem curvature_trace (μ a : ℝ) :
    TraceEq (curvatureTerm μ a) (fun x => 4 * (frequency a x)^2) := by
  have h := ((radial_ricci_trace μ a).sub ((log_rate_prime μ a).sub (log_rate μ a))).add
    (log_rate μ a).sq
  refine (TraceEq.of_remainder h.left
    (Hansen.Regular.slice (Good.theta_an (regular μ a))) ?_).trans
    (h.congr EventuallyEq.rfl ?_)
  · exact (regular_near μ a).mono fun _ hx => transformed_ricci hx
  · filter_upwards with y
    have hp := denom_pos a y
    unfold rate frequency
    field_simp
    unfold denom
    ring

theorem metric_germ (μ a : ℝ) :
    canonical μ a =ᶠ[𝓝 0] G (radial μ a) (logarithm μ a) 1 := by
  filter_upwards [delta_near μ a] with x hx
  rw [canonical,G,confMetric,Hansen.c,scale,logarithm,
    show 2 * (1 * (-(1/2:ℝ) * Real.log (delta μ a x))) = -Real.log (delta μ a x) by ring,
    Real.exp_neg,Real.exp_log hx]

theorem inverse_germ (μ a : ℝ) :
    inverse (canonical μ a) =ᶠ[𝓝 0] I (radial μ a) (logarithm μ a) 1 := by
  filter_upwards [metric_germ μ a,(radial_chart μ a).c3.inv] with x hx hi
  rw [inverse,hx]
  apply Matrix.inv_eq_right_inv
  rw [G,I,confMetric,confInv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hi,
    mul_inv_cancel₀ (c_ne _ _ _),one_smul]

end

end StationaryEnds.Kerr
