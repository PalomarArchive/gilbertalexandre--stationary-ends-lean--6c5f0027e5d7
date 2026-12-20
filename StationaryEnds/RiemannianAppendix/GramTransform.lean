module

public import StationaryEnds.RiemannianAppendix.AngularArea

/-!
# Area density under a change of two parameters

Use the same physical metric on the tangent plane in both systems
of coordinates. The square root of the Gram determinant acquires
the absolute Jacobian of the parameter change.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut.PlaneMetric

abbrev Tangent := Plane →L[ℝ] E3

def basis := Module.Basis.finTwoProd ℝ

def gram (G : Bil3) (L : Tangent) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => G (L (basis i)) (L (basis j))

def area (G : Bil3) (L : Tangent) (R : ℝ) : ℝ := √(gram G L).det / R^2

theorem area_nonneg (G : Bil3) (L : Tangent) (R : ℝ) : 0 ≤ area G L R := by
  unfold area
  positivity

theorem gram_comp (G : Bil3) (L : Tangent) (A : Plane →L[ℝ] Plane) :
    let M := LinearMap.toMatrix basis basis A.toLinearMap
    gram G (L.comp A) = M.transpose * gram G L * M := by
  intro M
  ext i j
  simp only [M,gram,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    ContinuousLinearMap.comp_apply,LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
  conv_lhs =>
    rw [← basis.sum_repr (A (basis i)), ← basis.sum_repr (A (basis j))]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem area_comp (G : Bil3) (L : Tangent) (A : Plane →L[ℝ] Plane) (R : ℝ) :
    area G (L.comp A) R = |A.det| * area G L R := by
  have he : (gram G (L.comp A)).det = A.det ^ 2 * (gram G L).det := by
    rw [gram_comp,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix]
    change A.det * _ * A.det = _
    ring
  rw [area,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,area,mul_div_assoc]

variable {g : E3 → Bil3}

theorem expansion (C : MetricConnection g) (x : E3) (L : Tangent) (R : ℝ) :
    area (g x) L R = √(g x (L (1,0)) (L (1,0)) * g x (L (0,1)) (L (0,1)) -
      g x (L (1,0)) (L (0,1)) ^ 2) / R^2 := by
  simp only [area,gram,Matrix.det_fin_two,Matrix.of_apply,basis,Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one,C.symm x (L (0,1)) (L (1,0)),sq]

theorem area_continuous {Z : Type*} [TopologicalSpace Z] {z : Z}
    {G : Z → Bil3} {L : Z → Tangent} (hG : ContinuousAt G z) (hL : ContinuousAt L z)
    (R : ℝ) : ContinuousAt (fun t => area (G t) (L t) R) z := by
  unfold area gram
  simp only [Matrix.det_fin_two,Matrix.of_apply]
  fun_prop

end Cut.PlaneMetric

end StationaryEnds.RiemannianAppendix
