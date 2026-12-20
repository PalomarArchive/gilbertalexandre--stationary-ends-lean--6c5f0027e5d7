module

public import StationaryEnds.Completion.KerrBL

/-!
# The physical Kerr fields in compact Cartesian coordinates

The defining function gives the conformal metric and both Hansen scalars
used in the all-rank moment computation. The physical fields are smooth
on a full punctured neighborhood including the rotation axis.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Punctured SectionChange Marked

namespace Cartesian

def ρ (x : Point) := Real.sqrt (sqR x)
def p (μ a : ℝ) (x : Point) := 1 + kappa μ a * sqR x + μ * ρ x
def sigma (μ a : ℝ) (x : Point) := p μ a x^2 + a^2*x 2^2
def v (μ a : ℝ) (x : Point) := delta μ a x / sigma μ a x
def w (μ a : ℝ) (x : Point) := 2*μ*a*ρ x*x 2 / sigma μ a x
def orbit (μ a : ℝ) := confMetric (factor (defining μ a)) (canonical μ a)
def shift (μ a : ℝ) (x : Point) := (2*μ*a*p μ a x/(ρ x*delta μ a x)) • axisForm x
def fields (μ a : ℝ) : Fields := ⟨orbit μ a,inverse (orbit μ a),v μ a,w μ a⟩

theorem rho_sq (x : Point) : ρ x ^ 2 = sqR x := Real.sq_sqrt
  (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem delta_alt (μ a : ℝ) (x : Point) :
    delta μ a x = (1+kappa μ a*sqR x)^2 + a^2*x 2^2 - μ^2*sqR x := by
  rw [delta,cylinder_eq]
  unfold B kappa
  ring

theorem sigma_eq (μ a : ℝ) (x : Point) :
    sigma μ a x = delta μ a x + 2 * μ * ρ x * p μ a x := by
  rw [sigma,delta_alt,p]
  linear_combination -μ^2 * rho_sq x

structure Region (μ a : ℝ) (x : Point) : Prop where
  r : 0 < ρ x
  b : 0 < B μ a x
  d : 0 < delta μ a x
  s : 0 < sigma μ a x

variable {μ a : ℝ} {x : Point}

theorem eventually_region (μ a : ℝ) : ∀ᶠ x in puncture, Region μ a x := by
  have hc : Continuous (sigma μ a) := by
    unfold sigma p ρ sqR
    fun_prop
  have h0 : 0 < sigma μ a 0 := by norm_num [sigma,p,ρ,sqR]
  filter_upwards [(B_near μ a).filter_mono nhdsWithin_le_nhds,
    (delta_near μ a).filter_mono nhdsWithin_le_nhds,
    (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hb hd hs hx
  exact ⟨Real.sqrt_pos.2 (sqR_pos hx),hb,hd,hs⟩

theorem Region.sq (H : Region μ a x) : 0 < sqR x :=
  (rho_sq x) ▸ pow_pos H.r 2

theorem Region.lapse (H : Region μ a x) : 0 < v μ a x := div_pos H.d H.s

theorem Region.mass (H : Region μ a x) :
    √(defining μ a x) * Kerr.mass μ a x =
      (1-v μ a x ^ 2-w μ a x ^ 2)/(4*v μ a x) := by
  rw [defining,Real.sqrt_div H.sq.le,Kerr.mass,v,w]
  change ρ x / √(delta μ a x) * _ = _
  have he : delta μ a x = sigma μ a x - 2*μ*ρ x*p μ a x := by rw [sigma_eq]; ring
  have hs := (Real.sqrt_pos.mpr H.d).ne'
  field_simp [H.d.ne',H.s.ne']
  rw [Real.sq_sqrt H.d.le]
  rw [he]
  unfold sigma p
  ring

theorem Region.current (H : Region μ a x) :
    √(defining μ a x) * Kerr.current μ a x = w μ a x/(2*v μ a x) := by
  rw [defining,Real.sqrt_div H.sq.le,Kerr.current,v,w]
  change ρ x / √(delta μ a x) * _ = _
  have hs := (Real.sqrt_pos.mpr H.d).ne'
  field_simp [H.d.ne',H.s.ne']
  rw [Real.sq_sqrt H.d.le]
  ring

theorem Region.smooth_rho (H : Region μ a x) : ContDiffAt ℝ ∞ ρ x :=
  (analyticAt_sqR x).contDiffAt.sqrt H.sq.ne'

theorem Region.smooth_p (H : Region μ a x) : ContDiffAt ℝ ∞ (p μ a) x :=
  (contDiffAt_const.add (contDiffAt_const.mul (analyticAt_sqR x).contDiffAt)).add
    (contDiffAt_const.mul H.smooth_rho)

theorem Region.smooth_sigma (H : Region μ a x) : ContDiffAt ℝ ∞ (sigma μ a) x :=
  (H.smooth_p.pow 2).add (contDiffAt_const.mul ((analyticAt_coord 2 x).contDiffAt.pow 2))

theorem Region.smooth_v (H : Region μ a x) : ContDiffAt ℝ ∞ (v μ a) x :=
  (analytic_delta μ a x).contDiffAt.div H.smooth_sigma H.s.ne'

theorem Region.smooth_w (H : Region μ a x) : ContDiffAt ℝ ∞ (w μ a) x :=
  ((contDiffAt_const.mul H.smooth_rho).mul (analyticAt_coord 2 x).contDiffAt).div
    H.smooth_sigma H.s.ne'

theorem Region.smooth_shift (H : Region μ a x) : ContDiffAt ℝ ∞ (shift μ a) x := by
  have hA : ContDiffAt ℝ ∞ axisForm x := contDiffAt_pi.mpr fun i =>
    (axis_analytic x i).contDiffAt
  exact (((contDiffAt_const.mul H.smooth_p).div
    (H.smooth_rho.mul (analytic_delta μ a x).contDiffAt) (mul_pos H.r H.d).ne').smul hA)

theorem Region.extension (H : Region μ a x) : canonical μ a x = defining μ a x ^ 2 • orbit μ a x :=
  (smul_inv_smul₀ (pow_ne_zero 2 (div_pos H.sq H.d).ne') (canonical μ a x)).symm

theorem Region.metric (H : Region μ a x) (i j : Fin 3) :
    orbit μ a x i j = (delta μ a x*(1:Eikonal.Mat) i j +
      a^2*axisForm x i*axisForm x j) / sqR x^2 := by
  simp [orbit,confMetric,factor,defining,canonical,radial,shape,axialMatrix,vecMulVec]
  field_simp [H.d.ne',H.sq.ne']

theorem orbit_regular (μ a : ℝ) :
    ∀ᶠ x in puncture, MetricC3 (orbit μ a) (inverse (orbit μ a)) x :=
  (canonical_chart μ a).physical_c3.mono fun _ h => metricC3_literal h

theorem spacetime_regular (μ a : ℝ) :
    let g := (fields μ a).metric (shift μ a)
    ∀ᶠ x in puncture, MetricC3 g (fun y => (g y)⁻¹) (slice x) := by
  filter_upwards [eventually_region μ a,orbit_regular μ a] with x h hg
  apply Fields.metricC3
  · rw [spat_slice]
    exact hg
  · rw [spat_slice]
    exact h.smooth_shift
  · rw [spat_slice]
    exact h.smooth_v.of_le (by simp)
  · rw [spat_slice]
    exact h.lapse

end Cartesian

end

end StationaryEnds.Kerr
