module

public import StationaryEnds.RiemannianAppendix.MetricHessian
public import StationaryEnds.RiemannianAppendix.TangentFrame

/-!
# An adapted orthonormal frame

The last axis is the outward unit normal on the regular set. The
other two axes are tangent to the level. The trace of the covariant
derivative of the normalized gradient in this frame has the two
tangential Hessian entries with positive sign and the normal entry
with negative sign.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff RealInnerProductSpace
open Blowdown

namespace MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {f : E3 → ℝ} {x : E3}

theorem exists_adapted (f : E3 → ℝ) (x : E3) :
    ∃ W : Frame, OrthonormalAt (g x) W ∧
      C.gradient f x = √(C.gradientSq f x) • W (axes 2) := by
  obtain ⟨U,hU⟩ := C.exists_orthonormal x
  obtain ⟨v,hv⟩ := frame_onto hU (C.gradient f x)
  have hnorm : √(C.gradientSq f x) = ‖v‖ := by
    rw [gradientSq,← hv,frame_pairing hU,real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg v)]
  by_cases hz : v = 0
  · exact ⟨U,hU,by rw [hnorm,← hv,hz,norm_zero,zero_smul,map_zero]⟩


  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let Q := (Submodule.span ℝ {axes 2 - w})ᗮ.reflection
  have he : Q (axes 2) = w := by
    have hu : ‖axes 2‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one _
    exact Submodule.reflection_sub (hu.trans hw.symm)
  refine ⟨U.comp Q.toContinuousLinearEquiv.toContinuousLinearMap,?_,?_⟩
  · refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    exact (frame_pairing hU (Q a) (Q b)).trans (Q.inner_map_map a b)
  · change C.gradient f x = _ • U (Q (axes 2))
    rw [he,hnorm,← map_smul,show w = ‖v‖⁻¹ • v from rfl,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hz),hv]

def adapted (f : E3 → ℝ) (x : E3) := (C.exists_adapted f x).choose

theorem adapted_ortho (f : E3 → ℝ) (x : E3) :
    OrthonormalAt (g x) (C.adapted f x) :=
  (C.exists_adapted f x).choose_spec.1


def axis (f : E3 → ℝ) (x : E3) (i : Fin 3) := C.adapted f x (axes i)

theorem normal (f : E3 → ℝ) (x : E3) :
    C.gradient f x = √(C.gradientSq f x) • C.axis f x 2 :=
  (C.exists_adapted f x).choose_spec.2

theorem axis_pair (f : E3 → ℝ) (x : E3) (i j : Fin 3) :
    g x (C.axis f x i) (C.axis f x j) = if i = j then 1 else 0 := by
  rw [axis,axis,frame_pairing (C.adapted_ortho f x)]
  exact OrthonormalBasis.inner_eq_ite (EuclideanSpace.basisFun (Fin 3) ℝ) i j

theorem normal_pair (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    g x (C.gradient f x) (C.axis f x i) = if i = 2 then √(C.gradientSq f x) else 0 := by
  rw [C.normal,map_smul,smul_apply,smul_eq_mul,C.axis_pair]
  split_ifs <;> simp_all

theorem axis_tangent (f : E3 → ℝ) (x : E3) {i : Fin 3} (hi : i ≠ 2) :
    fderiv ℝ f x (C.axis f x i) = 0 := by
  rw [← C.gradient_pair,C.normal_pair,ite_eq_right hi]

def components (f : E3 → ℝ) (x : E3) (i j : Fin 3) :=
  C.hessian f x (C.axis f x i) (C.axis f x j)

theorem tangent_stretch (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    {i : Fin 3} (hi : i ≠ 2) :
    g x (C.covD (C.normalized f) x (C.axis f x i)) (C.axis f x i) =
      C.components f x i i / C.gradientSq f x := by
  rw [C.normalized_pair hf hp,C.normal_pair,ite_eq_right hi,mul_zero,zero_div,sub_zero]
  rfl

theorem normal_stretch (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x) :
    g x (C.covD (C.normalized f) x (C.axis f x 2)) (C.axis f x 2) =
      -C.components f x 2 2 / C.gradientSq f x := by
  rw [C.normalized_pair hf hp,C.normal_pair,ite_eq_left rfl,C.normal,hessian,hessian,
    map_smul,smul_eq_mul,components,hessian]
  have hh := Real.sq_sqrt hp.le
  field_simp
  ring_nf
  linear_combination -2 * g x (C.covD (C.gradient f) x (C.axis f x 2)) (C.axis f x 2) * hh

theorem stretch_sum (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x) :
    (∑ i, g x (C.covD (C.normalized f) x (C.axis f x i)) (C.axis f x i)) =
      (C.components f x 0 0 + C.components f x 1 1 - C.components f x 2 2) /
      C.gradientSq f x := by
  rw [Fin.sum_univ_three,C.tangent_stretch hf hp (by decide : (0:Fin 3) ≠ 2),
    C.tangent_stretch hf hp (by decide : (1:Fin 3) ≠ 2),C.normal_stretch hf hp]
  ring

def sectionCurvature (f : E3 → ℝ) (x : E3) :=
  g x (C.curvature x (C.axis f x 0) (C.axis f x 1) (C.axis f x 1)) (C.axis f x 0)

def levelCurvature (f : E3 → ℝ) (x : E3) :=
  C.sectionCurvature f x +
    (C.components f x 0 0 * C.components f x 1 1 - C.components f x 0 1 ^ 2) /
      C.gradientSq f x

end MetricConnection

end StationaryEnds.RiemannianAppendix
