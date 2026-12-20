module

public import StationaryEnds.Completion.SurfaceChord
public import StationaryEnds.Completion.SurfaceRadial

/-!
# Intrinsic Laplacian of a regularized metric potential

The Laplacian splits into a symmetric approximate identity and a bounded
residual, without differentiating a discontinuously chosen tangent frame.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f u : E3 → ℝ} {V φ : ℝ → ℝ} {x y : E3} {t : ℝ}

theorem surface_chain (C : MetricConnection g) (f : E3 → ℝ)
    (hu : ContDiff ℝ ∞ u) (h : ContDiffAt ℝ 2 φ (u x)) (v : E3) :
    surfaceHessian C f (fun z => φ (u z)) x v v =
      deriv (deriv φ) (u x) * (fderiv ℝ u x v)^2 +
      deriv φ (u x) * surfaceHessian C f u x v v := by
  have he : fderiv ℝ (fun z => φ (u z)) =ᶠ[𝓝 x]
      fun z => deriv φ (u z) • fderiv ℝ u z := by
    filter_upwards [hu.continuous.continuousAt.eventually
      (h.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z
      (hu.differentiable (by simp) z).hasFDerivAt).fderiv
  have hd : ContDiffAt ℝ 1 (deriv φ) (u x) :=
    (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))
  have ha := (hd.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt x
    (hu.differentiable (by simp) x).hasFDerivAt
  have hb := ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  simp only [Function.comp_def] at ha
  rw [surfaceHessian,he.fderiv_eq,(ha.fun_smul hb).fderiv,he.self_of_nhds,surfaceHessian]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.smulRight_apply]
  ring

def metricPotential (g : E3 → Bil3) (V : ℝ → ℝ) (t : ℝ) (x y : E3) :=
  profile V t (spanSq g x y)

def metricSource (g : E3 → Bil3) (t : ℝ) (x y : E3) :=
  2*t/(spanSq g x y+t)^2

def metricDefect (C : MetricConnection g) (f : E3 → ℝ) (V : ℝ → ℝ) (t : ℝ) (x y : E3) :=
  radialTrace C f x y / (spanSq g x y+t) - 2 * (radialSquare C f x y / (spanSq g x y+t)^2) -
    (4 * deriv (deriv V) (spanSq g x y) * (spanSq g x y-radialSquare C f x y) +
      2 * deriv V (spanSq g x y) * (2-radialTrace C f x y))

theorem MetricLevel.radial (G : MetricLevel C f S) (hx : x ∈ S) (hy : y ∈ S)
    (h : ContDiffAt ℝ 2 φ (spanSq g x y)) :
    metricLaplace C f (fun z => φ (spanSq g z y)) x =
      4 * deriv (deriv φ) (spanSq g x y) * (spanSq g x y-radialSquare C f x y) +
      2 * deriv φ (spanSq g x y) * (2-radialTrace C f x y) := by
  have ht := G.trace_eq C f hx hy
  unfold metricLaplace at ht ⊢
  rw [surface_chain C f (spanSq_smooth C y) h,surface_chain C f (spanSq_smooth C y) h]
  linear_combination deriv φ (spanSq g x y) * ht +
    deriv (deriv φ) (spanSq g x y) * (G.square_eq C f hx hy)

theorem MetricLevel.profile (G : MetricLevel C f S) (hx : x ∈ S) (hy : y ∈ S)
    (hV : ContDiff ℝ ∞ V) (ht : 0 < t) :
    metricLaplace C f (fun z => metricPotential g V t z y) x =
      metricSource g t x y - metricDefect C f V t x y := by
  have h := add_pos_of_nonneg_of_pos (spanSq_nn C x y) ht
  unfold metricPotential metricSource metricDefect
  rw [G.radial hx hy ((profile_smooth hV h).of_le (by simp)),profile_second hV h,
    (profile_deriv hV h).deriv]
  field_simp
  ring

include C in
theorem metricPotential_smooth (hV : ContDiff ℝ ∞ V) (ht : 0 < t) (y : E3) :
    ContDiff ℝ ∞ (fun x => metricPotential g V t x y) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (profile_smooth hV (add_pos_of_nonneg_of_pos (spanSq_nn C x y) ht)).comp
      (f := fun z => spanSq g z y) x (spanSq_smooth C y).contDiffAt

theorem metricPotential_swap (g : E3 → Bil3) (V : ℝ → ℝ) (t : ℝ) (x y : E3) :
    metricPotential g V t x y = metricPotential g V t y x := by
  rw [metricPotential,metricPotential,spanSq_swap]

include C in
theorem metricPotential_deriv (hV : ContDiff ℝ ∞ V) (ht : 0 < t) (x y v : E3) :
    fderiv ℝ (fun z => metricPotential g V t z y) x v =
      ((spanSq g x y+t)⁻¹ / 2+deriv V (spanSq g x y)) *
      fderiv ℝ (fun z => spanSq g z y) x v := by
  have h := add_pos_of_nonneg_of_pos (spanSq_nn C x y) ht
  exact DFunLike.congr_fun ((profile_deriv hV h).comp_hasFDerivAt x
    ((spanSq_smooth C y).differentiable (by simp) x).hasFDerivAt).fderiv v

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
