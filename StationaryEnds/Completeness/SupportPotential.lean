module

public import StationaryEnds.Completeness.ComparisonArc
public import StationaryEnds.Completeness.DistanceEnergy
public import StationaryEnds.RiemannianAppendix.MetricLaplacian

/-!
# A smooth upper support for squared distance

The support is the energy of the endpoint variation. Equality along
lines identifies its first and second derivatives with the first and
second variations of the kinetic action. The boundary correction is
exactly the connection term of the covariant Hessian.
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


def potential (y : E3) :=
  2 * ∫ t in (0:ℝ)..1, energy g (A.trial y t) (A.tangent y t)

lemma smooth_potential : ContDiff ℝ ∞ A.potential := by
  refine contDiff_const.mul (contDiffOn_univ.mp ?_)
  let F := fun y t => energy g (A.trial y t) (A.tangent y t)
  refine ContDiffOn.parametric_intervalIntegral (f := F) isOpen_univ ?_
  rw [uIcc_of_le zero_le_one]
  exact (((C.smooth.comp_contDiffOn A.smooth_trial).clm_apply
    A.smooth_tangent).clm_apply A.smooth_tangent).div_const _

lemma majorizes {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {Φ : E3 ≃ₜ X} (h : Physical μ Φ g) (y : E3) :
    dist (Φ y) (Φ (A.q 0)) ^ 2 ≤ A.potential y := by
  have he := energy_distance h (A.admissible y)
  rw [A.initial,A.terminal] at he
  exact he

lemma value : A.potential (A.q 1) = g (A.q 1) (A.u 1) (A.u 1) := by
  have he : EqOn (fun t => energy g (A.trial (A.q 1) t) (A.tangent (A.q 1) t))
      (fun _ => g (A.q 1) (A.u 1) (A.u 1) / 2) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp [trial,tangent,velocity,field,energy,A.geodesic.speed ht (right_mem_Icc.mpr zero_le_one)]
  rw [potential, intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul]
  ring

def response (f : Integrand) (d : E3) (r : ℝ) :=
  2 * action f 0 1 A.q A.u (A.field ((A.W 1).inverse d))
    (A.velocity ((A.W 1).inverse d)) r

lemma line (d : E3) :
    (fun r : ℝ => A.potential (A.q 1 + r • d)) = A.response (kinetic g) d := by
  funext r
  rw [potential,response,action]
  apply congrArg (2 * ·)
  apply intervalIntegral.integral_congr
  intro t _
  simp only [(A.variation_line d r t).1,(A.variation_line d r t).2,varied,kinetic]

lemma differential (d : E3) :
    fderiv ℝ A.potential (A.q 1) d = 2 * g (A.q 1) (A.u 1) d := by
  have hd := along_at (A.smooth_potential.differentiable (by simp) (A.q 1)) d
  rw [A.line d] at hd
  have he := A.geodesic.first_deriv
    (A.field_admissible ((A.W 1).inverse d)) zero_le_one 0
  have h₁ := hd.unique (he.const_mul 2)
  rw [A.geodesic.first_boundary (A.field_admissible _) zero_le_one] at h₁
  simpa [field,A.invertible.self_apply_inverse] using h₁

lemma gradient : C.gradient A.potential (A.q 1) = (2 : ℝ) • A.u 1 := by
  apply C.ext_vec
  intro d
  rw [C.gradient_pair,A.differential,map_smul,smul_apply,smul_eq_mul]

lemma gradient_sq : C.gradientSq A.potential (A.q 1) =
    4 * g (A.q 1) (A.u 1) (A.u 1) := by
  rw [gradientSq,A.gradient]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

lemma line_derivative (d : E3) :
    (fun r : ℝ => fderiv ℝ A.potential (A.q 1 + r • d) d) = A.response C.first d := by
  funext r
  have he : HasDerivAt (fun t : ℝ => A.q 1 + t • d) d r := by
    simpa using ((hasDerivAt_id' r).smul_const d).const_add (A.q 1)
  have hd := (A.smooth_potential.differentiable (by simp)
    (A.q 1 + r • d)).hasFDerivAt.comp_hasDerivAt r he
  rw [Function.comp_def,A.line] at hd
  exact hd.unique ((A.geodesic.first_deriv
    (A.field_admissible ((A.W 1).inverse d)) zero_le_one r).const_mul 2)

lemma second_differential (d : E3) :
    fderiv ℝ (fderiv ℝ A.potential) (A.q 1) d d = A.response C.second d 0 := by
  have hf := (A.smooth_potential.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) (A.q 1)
  have hd := (along_at hf d).clm_apply (hasDerivAt_const (0:ℝ) d)
  simp only [zero_smul,add_zero,map_zero,A.line_derivative] at hd
  exact hd.unique ((A.geodesic.second_deriv
    (A.field_admissible ((A.W 1).inverse d)) zero_le_one 0).const_mul 2)

lemma hessian (d : E3) :
    C.hessian A.potential (A.q 1) d d = A.response C.indexDensity d 0 := by
  rw [C.hessian_eq A.smooth_potential.contDiffAt,A.second_differential,A.differential,
    response,response]
  have he := A.geodesic.second_boundary
    (A.field_admissible ((A.W 1).inverse d)) zero_le_one
  simp only [correction,field,A.invertible.self_apply_inverse,one_smul,zero_smul,
    map_zero,sub_zero] at he
  linarith

end ComparisonArc

end StationaryEnds.Completeness
