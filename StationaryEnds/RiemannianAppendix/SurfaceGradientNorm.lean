module

public import StationaryEnds.RiemannianAppendix.MetricBalance
public import StationaryEnds.Completion.SurfaceSymbol

/-!
# The tangential gradient norm and the Laplacian of a square

The adapted frame is chosen only pointwise. Its tangential square
is continuous by the frame-independent inverse metric formula.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff

namespace Cut.Surface

variable {g : E3 → Bil3} (C : MetricConnection g) (f : E3 → ℝ) {S : Set E3}
variable {u : E3 → ℝ} {x : E3}

def gradNorm (u : E3 → ℝ) (x : E3) : ℝ :=
  Real.sqrt ((fderiv ℝ u x (C.axis f x 0))^2 + (fderiv ℝ u x (C.axis f x 1))^2)

theorem gradNorm_nonneg (u : E3 → ℝ) (x : E3) : 0 ≤ gradNorm C f u x :=
  Real.sqrt_nonneg _

theorem gradNorm_sq (u : E3 → ℝ) (x : E3) :
    gradNorm C f u x ^ 2 =
      (fderiv ℝ u x (C.axis f x 0))^2 + (fderiv ℝ u x (C.axis f x 1))^2 :=
  Real.sq_sqrt (by positivity)

theorem gradNorm_formula (hp : 0 < C.gradientSq f x) (u : E3 → ℝ) :
    gradNorm C f u x = Real.sqrt
      ((∑ i, fderiv ℝ u x (ev i) * fderiv ℝ u x (dualAxis C i x)) -
        C.gradientSq f x * (fderiv ℝ u x (C.normalized f x))^2) := by
  unfold gradNorm
  congr 1
  simpa using square_split C f hp 0 (fderiv ℝ u x) (fderiv ℝ u x) (fun _ => by simp)

theorem MetricLevel.gradNorm_continuous (h : MetricLevel C f S)
    (hu : ∀ x ∈ S, ContDiffAt ℝ 1 u x) : ContinuousOn (gradNorm C f u) S := by
  have hd : ContinuousOn (fderiv ℝ u) S := fun y hy =>
    ((hu y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hn : ContinuousOn (C.normalized f) S := fun y hy =>
    (C.normalized_smooth (h.smoothLevel _ hy) (h.positive y hy)).continuousAt.continuousWithinAt
  have hg : ContinuousOn (C.gradientSq f) S := fun y hy =>
    (C.gradientSq_smooth (h.smoothLevel _ hy)).continuousAt.continuousWithinAt
  refine ContinuousOn.congr (ContinuousOn.sqrt (ContinuousOn.sub
    (continuousOn_finsetSum Finset.univ fun i _ => (hd.clm_apply (continuousOn_const (c := ev i))).mul
      (hd.clm_apply (dualAxis_smooth C i).continuous.continuousOn))
    (hg.mul ((hd.clm_apply hn).pow 2)))) ?_
  intro y hy
  exact gradNorm_formula C f (h.positive y hy) _

theorem shifted_differential {x : E3} {u : E3 → ℝ} (hu : DifferentiableAt ℝ u x)
    (m : ℝ) :
    fderiv ℝ (fun y => (u y - m)^2) x = (2 * (u x - m)) • fderiv ℝ u x := by
  rw [fderiv_fun_pow _ (hu.sub_const _),fderiv_sub_const]
  norm_num

theorem shifted_hessian (hu : ContDiffAt ℝ 2 u x) (m : ℝ) (v : E3) :
    surfaceHessian C f (fun y => (u y - m)^2) x v v =
      2 * ((u x - m) * surfaceHessian C f u x v v + (fderiv ℝ u x v)^2) := by
  have hd := hu.differentiableAt (by simp)
  have hh : fderiv ℝ (fun y => (u y - m)^2) =ᶠ[𝓝 x]
      fun y => (2 * (u y - m)) • fderiv ℝ u y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact shifted_differential (hy.differentiableAt (by simp)) _
  have hg : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have he := (hd.sub_const m).const_mul (2:ℝ)
  unfold surfaceHessian
  rw [hh.fderiv_eq,shifted_differential hd,fderiv_fun_smul he hg,
    fderiv_fun_mul (differentiableAt_const _) (hd.sub_const m),fderiv_sub_const,
    fderiv_const_apply,smul_zero,add_zero]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem shifted_laplace (hu : ContDiffAt ℝ 2 u x) (m : ℝ) :
    metricLaplace C f (fun y => (u y - m)^2) x =
      2 * ((u x - m) * metricLaplace C f u x + gradNorm C f u x ^ 2) := by
  rw [metricLaplace,shifted_hessian C f hu,shifted_hessian C f hu,gradNorm_sq,metricLaplace]
  ring

end Cut.Surface

end StationaryEnds.RiemannianAppendix
