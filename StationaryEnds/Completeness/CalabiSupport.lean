module

public import StationaryEnds.Completeness.SupportPotential

/-!
# A Calabi support including cut and center points

The energy upper support is smooth on the entire model space.
Tracing its second variations in the endpoint frame gives six minus
the integrated radial Ricci term. The construction also applies when
the geodesic is constant or a minimizing geodesic is not unique.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {g : E3 → Bil3} {C : MetricConnection g}

namespace ComparisonArc

variable (A : ComparisonArc C)


def tested (i : Fin 3) (t : ℝ) :=
  C.indexDensity (A.q t) (A.u t) (A.field (axes i) t) (A.velocity (axes i) t)

lemma tested_integrable (i : Fin 3) : IntervalIntegrable (A.tested i) volume 0 1 :=
  C.index_regular.integrable zero_le_one A.geodesic.admissible (A.field_admissible _)

lemma tested_eq (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    A.tested i t = 1 - t^2 * g (A.q t)
      (C.curvature (A.q t) (A.W t (axes i)) (A.u t) (A.u t)) (A.W t (axes i)) := by
  have hs (x y z : E3) (c : ℝ) : C.curvature x (c • z) y y = c • C.curvature x z y y :=
    (C.tidalMap x y).map_smul c z
  rw [tested,indexDensity,velocity,sub_add_cancel,field,hs]
  simp only [map_smul,smul_apply,smul_eq_mul,frame_pairing (A.ortho t ht),axes_inner,ite_true]
  ring

lemma trace_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∑ i : Fin 3, A.tested i t = 3 - t^2 * C.ricci (A.q t) (A.u t) := by
  rw [C.ricci_frame _ _ (A.ortho t ht),Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [A.tested_eq _ ht]
  ring

lemma frame_hessian (i : Fin 3) :
    C.hessian A.potential (A.q 1) (A.W 1 (axes i)) (A.W 1 (axes i)) =
      2 * ∫ t in (0:ℝ)..1, A.tested i t := by
  rw [A.hessian,response,A.invertible.inverse_apply_self,action_zero]
  rfl

lemma laplace_le (hr : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ C.ricci (A.q t) (A.u t)) :
    C.laplace A.potential (A.q 1) ≤ 6 := by
  have hi := A.tested_integrable
  have hm : (∫ t in (0:ℝ)..1, A.tested 0 t + A.tested 1 t + A.tested 2 t) ≤
      ∫ _t in (0:ℝ)..1, (3:ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one (((hi 0).add (hi 1)).add (hi 2))
      intervalIntegrable_const fun t ht => ?_
    have he := A.trace_eq ht
    rw [Fin.sum_univ_three] at he
    linarith only [he,mul_nonneg (sq_nonneg t) (hr t ht)]
  rw [intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
    intervalIntegral.integral_add (hi 0) (hi 1),intervalIntegral.integral_const,smul_eq_mul] at hm
  rw [C.laplace_frame _ _ (A.ortho _ (right_mem_Icc.mpr zero_le_one)),Fin.sum_univ_three,
    A.frame_hessian,A.frame_hessian,A.frame_hessian]
  linarith

end ComparisonArc

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}

/-- Smooth global upper support for the square of intrinsic distance
from x, with exact contact at y and Laplacian comparison there. -/
theorem calabi [ProperSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) (x y : E3)
    (hr : ∀ z, dist (Φ z) (Φ x) ≤ dist (Φ y) (Φ x) → ∀ v, 0 ≤ C.ricci z v) :
    ∃ F : E3 → ℝ, ContDiff ℝ ∞ F ∧ (∀ z, dist (Φ z) (Φ x)^2 ≤ F z) ∧
      F y = dist (Φ y) (Φ x)^2 ∧ C.gradientSq F y = 4 * dist (Φ y) (Φ x)^2 ∧
      C.laplace F y ≤ 6 := by
  obtain ⟨A,hx,hy,hs,hd⟩ := ComparisonArc.exists_minimizer h ha C x y
  refine ⟨A.potential,A.smooth_potential,?_,?_,?_,?_⟩
  · intro z
    simpa only [hx] using A.majorizes h z
  · exact (congrArg A.potential hy.symm).trans (A.value.trans (hs 1))
  · exact (congrArg (C.gradientSq A.potential) hy.symm).trans
      (A.gradient_sq.trans (congrArg (4 * ·) (hs 1)))
  simpa only [hy] using A.laplace_le (fun t ht => hr _ (hd t ht) _)

end StationaryEnds.Completeness
