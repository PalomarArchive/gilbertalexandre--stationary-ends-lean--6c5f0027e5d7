module

public import StationaryEnds.RiemannianAppendix.BlowdownCurvature

/-!
# A frame adapted to the limiting radial coordinate

Coordinates are extracted from the fixed orthogonal splitting of the
radial and transverse spaces. The trace identity below applies to the
image of this frame by any invertible chart derivative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection
open scoped Matrix

namespace Chart

def base : Fin 3 → E3 :=
  ![split.symm (1,0),split.symm (0,EuclideanSpace.single 0 1),
    split.symm (0,EuclideanSpace.single 1 1)]

def dual : Fin 3 → E3 →L[ℝ] ℝ :=
  ![(ContinuousLinearMap.fst ℝ ℝ Plane).comp split.toContinuousLinearMap,
    (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.snd ℝ ℝ Plane).comp
      split.toContinuousLinearMap),
    (EuclideanSpace.proj 1).comp ((ContinuousLinearMap.snd ℝ ℝ Plane).comp
      split.toContinuousLinearMap)]

lemma dual_zero (x : E3) : dual 0 x = (split x).1 := rfl
lemma dual_one (x : E3) : dual 1 x = (split x).2 0 := rfl
lemma dual_two (x : E3) : dual 2 x = (split x).2 1 := rfl

@[simp] lemma split_base₀ : split (base 0) = (1,0) := split.apply_symm_apply _
@[simp] lemma split_base₁ : split (base 1) = (0,EuclideanSpace.single 0 1) :=
  split.apply_symm_apply _
@[simp] lemma split_base₂ : split (base 2) = (0,EuclideanSpace.single 1 1) :=
  split.apply_symm_apply _

lemma expand (x : E3) : ∑ i, dual i x • base i = x := by
  apply split.injective
  rw [Fin.sum_univ_three,dual_zero,dual_one,dual_two]
  simp only [map_add,map_smul,split_base₀,split_base₁,split_base₂]
  ext i
  · simp
  · fin_cases i <;> simp

@[simp] lemma dual_eval (i j : Fin 3) : dual i (base j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [dual_zero,dual_one,dual_two]

lemma base_ne_zero (i : Fin 3) : base i ≠ 0 := fun h => by
  have he := dual_eval i i
  simp [h] at he

lemma norm_coords (x : E3) : ‖x‖^2 = ∑ i, (dual i x)^2 := by
  rw [split_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_three,
    dual_zero,dual_one,dual_two]
  simp only [Real.norm_eq_abs,sq_abs,add_assoc]

lemma flat_dual (i : Fin 3) (x : E3) : flatMetric (base i) x = dual i x := by
  have h := norm_add_sq_real (base i) x
  rw [norm_coords,norm_coords,norm_coords,← flatMetric_apply] at h
  have hh : ∑ j, (dual j (base i + x))^2 =
      ∑ j, (dual j (base i))^2 + 2 * dual i x + ∑ j, (dual j x)^2 := by
    simp only [map_add,add_sq,Finset.sum_add_distrib,dual_eval]
    simp
  linarith

lemma trace_dual (A : E3 →ₗ[ℝ] E3) (u : Fin 3 → E3) (a : Fin 3 → E3 →L[ℝ] ℝ)
    (he : ∀ x, ∑ i, a i x • u i = x) :
    LinearMap.trace ℝ E3 A = ∑ i, a i (A (u i)) := by
  have h (j : Fin 3) :
      axes.repr (A (axes j)) j = ∑ i, a i (axes j) * axes.repr (A (u i)) j := by
    conv_lhs => rw [← he (axes j),map_sum]
    simp only [axes_repr,map_smul]
    change EuclideanSpace.proj j (∑ i, a i (axes j) • A (u i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    rfl
  rw [LinearMap.trace_eq_matrix_trace ℝ axes,Matrix.trace]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← axes.sum_repr (A (u i)),map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma expand_linear (A : E3 →L[ℝ] E3) (ha : A.IsInvertible) (x : E3) :
    ∑ i, ((dual i).comp A.inverse) x • A (base i) = x := by
  have hh := congrArg A (expand (A.inverse x))
  simpa only [ContinuousLinearMap.comp_apply,map_sum,map_smul,ha.self_apply_inverse] using hh

lemma deriv_inverse {F : E3 → E3} {x : E3} (hr : RegularAt F x) :
    (fderiv ℝ F x).IsInvertible := by
  have hs := LinearMap.injective_iff_surjective.mp
    (show Function.Injective (fderiv ℝ F x).toLinearMap from hr.2)
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ F x) (LinearMap.ker_eq_bot.mpr hr.2)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

end Chart

end StationaryEnds.RiemannianAppendix.Blowdown
