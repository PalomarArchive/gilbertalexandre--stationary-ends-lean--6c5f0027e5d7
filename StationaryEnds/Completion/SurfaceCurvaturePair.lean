module

public import StationaryEnds.Completion.SurfaceConnection
public import StationaryEnds.Completion.SurfaceFlags

/-!
# The intrinsic curvature on tangent flags

The projected commutator on either axis is the signed quarter turn scaled by
the Gaussian curvature. The trace equation uses the same orthonormal pair.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

open MetricConnection

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f u : E3 → ℝ} {x : E3} {q : Basis2}

theorem MetricLevel.curvature_pair (M : MetricLevel C f S) (hx : x ∈ S)
    (h : TangentPair g f x q) :
    g x (commutator (adjustmentL C f) x q.1 q.2 q.2) q.1 = metricGauss C f x := by
  have hf := M.smoothLevel x hx
  have hp := M.positive x hx
  have he := C.level_formula hf hp h.left h.right
  rw [h.determinant,mul_one] at he
  rw [M.commutator_eq hx h.right,C.gauss hf hp h.left h.right,metricGauss,
    C.intrinsic_level hf hp,he]
  simp only [determinant2,HessianForm,hessian,ContinuousLinearMap.comp_apply]
  have hs := C.hessian_symm hf q.2 q.1
  unfold hessian at hs
  rw [hs]
  ring

theorem MetricLevel.curvature_right (M : MetricLevel C f S) (hx : x ∈ S)
    (h : TangentPair g f x q) :
    commutator (adjustmentL C f) x q.1 q.2 q.2 = metricGauss C f x • q.1 := by
  have he := h.toOrtho.expand (h.expansion C (M.unit hx) _
    (M.commutator_tangent hx h.right q.1 q.2))
  have hz : g x (commutator (adjustmentL C f) x q.1 q.2 q.2) q.2 = 0 := by
    rw [M.commutator_eq hx h.right,C.gauss (M.smoothLevel _ hx) (M.positive _ hx) h.right h.right,
      C.orthogonal]
    ring
  rw [C.symm x q.1,C.symm x q.2,M.curvature_pair hx h,hz,zero_smul,add_zero] at he
  exact he

theorem MetricLevel.curvature_left (M : MetricLevel C f S) (hx : x ∈ S)
    (h : TangentPair g f x q) :
    commutator (adjustmentL C f) x q.1 q.2 q.1 = -(metricGauss C f x • q.2) := by
  have hh := M.curvature_right hx (q := q.swap) h.swap
  simp only [Prod.fst_swap,Prod.snd_swap] at hh
  rw [← hh]
  unfold commutator
  abel

theorem commutator_scale (A : ChristoffelField) (x a b v : E3) (t : ℝ) :
    commutator A x (t • a) (t • b) v = (t^2) • commutator A x a b v := by
  simp only [commutator,map_smul,smul_apply,smul_add,smul_sub,smul_smul,sq]

theorem FlatPotential.trace (H : FlatPotential C f S u) (hx : x ∈ S)
    (h : TangentPair g f x q) :
    surfaceHessian C f u x q.1 q.1 + surfaceHessian C f u x q.2 q.2 = metricGauss C f x :=
  (operator_trace C u (H.positive _ hx) h.toOrtho h.left h.right
    (h.expansion C (H.unit hx))).symm.trans (H.equation x hx)

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
