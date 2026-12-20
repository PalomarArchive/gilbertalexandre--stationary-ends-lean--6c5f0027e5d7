module

public import StationaryEnds.Completion.SurfaceDerivative
public import StationaryEnds.Completion.SurfaceSymbol

/-!
# The metric Laplacian in projected Cartesian derivatives

The first-order bias is tangent by differentiating the equation for
the level itself. This permits differentiating both terms of the
operator by the same integration-by-parts argument.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {N : E3 → E3} {f u : E3 → ℝ} {x a : E3}

def movingForm (N : E3 → E3) (u : E3 → ℝ) (x : E3) :=
  (fderiv ℝ u x).comp (tangent N x)

def movingTensor (N : E3 → E3) (u : E3 → ℝ) (x : E3) : Bil3 :=
  (fderiv ℝ (movingForm N u) x).comp (tangent N x)

theorem movingForm_apply (N : E3 → E3) (u : E3 → ℝ) (x a : E3) :
    movingForm N u x a = fderiv ℝ u x (project N x a) := by
  rw [movingForm,ContinuousLinearMap.comp_apply,tangent_apply]

theorem Embedded.tensor_apply (G : Embedded S N) (hx : x ∈ S)
    (hu : ContDiffAt ℝ 2 u x) (a b : E3) :
    movingTensor N u x a b = fderiv ℝ (fun z => fderiv ℝ u z (project N z b)) x
      (project N x a) := by
  have hm : ContDiffAt ℝ 1 (movingForm N u) x :=
    (hu.fderiv_right (by norm_num)).clm_comp ((G.tangent_smooth hx).of_le (by simp))
  have hh := ((hm.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const b x)).fderiv
  simp only [movingForm_apply] at hh
  rw [movingTensor,ContinuousLinearMap.comp_apply,tangent_apply,hh]
  simp

theorem Embedded.tensor_axes (G : Embedded S N) (hx : x ∈ S)
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin 3) :
    movingTensor N u x (ev i) (ev j) = D N i (D N j u) x :=
  G.tensor_apply hx hu _ _

theorem Embedded.tensor_second (G : Embedded S N) (hx : x ∈ S)
    (hu : ContDiffAt ℝ 2 u x) (a b : E3) :
    movingTensor N u x a b =
      fderiv ℝ (fderiv ℝ u) x (project N x a) (project N x b) +
      fderiv ℝ u x (fderiv ℝ (fun y => project N y b) x (project N x a)) := by
  have hg := ((hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hp := ((G.project_smooth hx b).differentiableAt (by simp)).hasFDerivAt
  rw [G.tensor_apply hx hu,(hg.clm_apply hp).fderiv]
  simp [add_comm]

theorem project_eq_tangent (h : fderiv ℝ f x a = 0) :
    project (normal f) x a = a := by
  rw [project,real_inner_comm (normal f x),normal_dot,h,mul_zero,zero_smul,sub_zero]

theorem movingForm_level (f : E3 → ℝ) : movingForm (normal f) f = 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rw [movingForm_apply,Pi.zero_apply,zero_apply]
  by_cases he : fderiv ℝ f x = 0
  · rw [he,zero_apply]
  have hz := project_normal (normal_unit he) v
  rw [real_inner_comm (normal f x),normal_dot] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr he))

def bias (C : MetricConnection g) (f : E3 → ℝ) (x a : E3) :=
  adjustment C f x a a + fderiv ℝ (fun y => project (normal f) y a) x a

theorem MetricLevel.bias_tangent (G : MetricLevel C f S) (hx : x ∈ S)
    (ha : fderiv ℝ f x a = 0) : fderiv ℝ f x (bias C f x a) = 0 := by
  have he := G.tensor_second hx ((G.smoothLevel x hx).of_le (by simp)) a a
  rw [movingTensor,movingForm_level,project_eq_tangent ha] at he
  have h₀ : fderiv ℝ (0 : E3 → E3 →L[ℝ] ℝ) x = 0 := by simp
  rw [h₀,ContinuousLinearMap.zero_comp,zero_apply,zero_apply] at he
  rw [bias,map_add,← adjustmentL_apply C f (G.smoothLevel x hx),
    adjustmentL_normal C f (G.smoothLevel x hx) (G.positive x hx)]
  exact he.symm

theorem MetricLevel.hessian_moving (G : MetricLevel C f S) (hx : x ∈ S)
    (hu : ContDiffAt ℝ 2 u x) (ha : fderiv ℝ f x a = 0) :
    surfaceHessian C f u x a a = movingTensor (normal f) u x a a -
      movingForm (normal f) u x (bias C f x a) := by
  rw [G.tensor_second hx hu,movingForm_apply,project_eq_tangent ha,
    project_eq_tangent (G.bias_tangent hx ha),bias,map_add,surfaceHessian]
  ring

def metricBias (C : MetricConnection g) (f : E3 → ℝ) (x : E3) :=
  bias C f x (C.axis f x 0) + bias C f x (C.axis f x 1)

theorem MetricLevel.laplace_moving (G : MetricLevel C f S) (hx : x ∈ S)
    (hu : ContDiffAt ℝ 2 u x) :
    metricLaplace C f u x =
      (∑ i, ∑ j, symbol C f x i j * D (normal f) i (D (normal f) j u) x) -
      ∑ i, metricBias C f x i * D (normal f) i u x := by
  have hd (i) : D (normal f) i u x = movingForm (normal f) u x (ev i) :=
    (movingForm_apply _ _ _ _).symm
  have hb := congrArg (movingForm (normal f) u x) (ev_sum (metricBias C f x))
  simp only [map_sum,map_smul,smul_eq_mul] at hb
  simp only [← G.tensor_axes hx hu,hd,hb,contract_symbol C f (G.positive x hx)]
  rw [metricLaplace,G.hessian_moving hx hu (C.axis_tangent _ _ (by decide : (0:Fin 3) ≠ 2)),
    G.hessian_moving hx hu (C.axis_tangent _ _ (by decide : (1:Fin 3) ≠ 2)),metricBias,map_add]
  ring

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
