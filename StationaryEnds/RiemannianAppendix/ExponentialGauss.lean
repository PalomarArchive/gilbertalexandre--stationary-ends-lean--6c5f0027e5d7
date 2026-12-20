module

public import StationaryEnds.RiemannianAppendix.GeodesicDeviation
public import StationaryEnds.RiemannianAppendix.ParallelFrame

/-!
# The radial Gauss lemma

Differentiate the pairing of the radial velocity with a Jacobi field.
The curvature term is orthogonal to the velocity. No minimization is used.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} {C : MetricConnection g}

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {x : X}
namespace Exponential
variable (A : C.Exponential Φ x)

theorem angular_radial (u v : E3) (t : ℝ) :
    g (A.ray u t) (A.angularD u v t) (A.vel u t) = ⟪v,u⟫ := by
  let f (r : ℝ) := g (A.ray u r) (A.angularD u v r) (A.vel u r)
  have hf (r : ℝ) : HasDerivAt f 0 r := by
    have hr : HasDerivAt (A.vel u) (-(C.Γ (A.ray u r) (A.vel u r) (A.vel u r))) r :=
      A.equation u r
    refine (C.product_rule (A.tangent u r) ((A.jacobi u v).second r) hr).congr_deriv ?_
    rw [sub_add_cancel,neg_add_cancel,map_neg,neg_apply,C.orthogonal,map_zero,neg_zero,add_zero]
  change f t = _
  rw [is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt) (fun r => (hf r).deriv) t 0]
  simpa only [f,A.angularD_zero,ray,vel,zero_smul] using frame_pairing A.ortho v u

theorem gauss (u v : E3) :
    g (A.F u) (fderiv ℝ A.F u v) (fderiv ℝ A.F u u) = ⟪v,u⟫ := by
  let f (r : ℝ) := g (A.ray u r) (A.angular u v r) (A.vel u r) - r * ⟪v,u⟫
  have hf (r : ℝ) : HasDerivAt f 0 r := by
    have hr : HasDerivAt (A.vel u) (-(C.Γ (A.ray u r) (A.vel u r) (A.vel u r))) r :=
      A.equation u r
    have he := C.product_rule (A.tangent u r) ((A.jacobi u v).first r) hr
    refine (he.sub ((hasDerivAt_id' r).mul_const ⟪v,u⟫)).congr_deriv ?_
    rw [sub_add_cancel,neg_add_cancel,A.angular_radial,map_zero,add_zero,one_mul,sub_self]
  have he := is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt)
    (fun r => (hf r).deriv) 1 0
  simpa [f,ray,angular,vel,sub_eq_zero] using he

end Exponential

end MetricConnection
end StationaryEnds.RiemannianAppendix
