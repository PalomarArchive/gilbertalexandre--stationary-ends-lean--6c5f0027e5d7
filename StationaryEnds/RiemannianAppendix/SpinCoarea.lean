module

public import StationaryEnds.RiemannianAppendix.SpinEstimate

/-!
# Coarea in Euclidean coordinates and the physical metric
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


open Blowdown

private def columns (v a b : E3) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj 0).smulRight v + (EuclideanSpace.proj 1).smulRight a +
    (EuclideanSpace.proj 2).smulRight b

private theorem columns_det (v a b : E3) :
    (columns v a b).det = ⟪cross a b,v⟫ := by
  rw [Degree.det3,cross_dot,triple_cycle]
  simp [columns]

private theorem columns_gram {g : E3 → Bil3} (C : MetricConnection g)
    (x v a b : E3) (ha : g x v a = 0) (hb : g x v b = 0) :
    (gram ((g x).bilinearComp (columns v a b) (columns v a b))).det =
      g x v v * (g x a a * g x b b - g x a b ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [gram,columns,axes,ha,hb,C.symm x b a]
  ring

variable {g : E3 → Bil3}

theorem coarea_density_reference (C : MetricConnection g) {u : E3 → ℝ} {x : E3}
    (hd : fderiv ℝ u x ≠ 0) {q : Surface.Basis2} (hq : Surface.Reference (Surface.normal u x) q) :
    ‖fderiv ℝ u x‖ * Surface.areaRatio (g x) q =
      density (g x) * √(C.gradientSq u x) := by
  have hn := norm_ne_zero_iff.mpr hd
  have hp : 0 < C.gradientSq u x :=
    C.pos x _ (fun h => hd (by ext v; rw [← C.gradient_pair,h,map_zero]))
  have ha : g x (C.gradient u x) q.1 = 0 := by
    rw [C.gradient_pair]
    exact (mul_eq_zero.mp ((Surface.normal_dot _).symm.trans hq.first)).resolve_left
      (inv_ne_zero hn)
  have hb : g x (C.gradient u x) q.2 = 0 := by
    rw [C.gradient_pair]
    exact (mul_eq_zero.mp ((Surface.normal_dot _).symm.trans hq.second)).resolve_left
      (inv_ne_zero hn)
  have he := density_pull (g x) zero_lt_one (columns (C.gradient u x) q.1 q.2)
  simp only [one_pow,inv_one,one_smul,one_mul,columns_det,hq.cross_eq,Surface.normal_dot,
    C.gradientPair_self,abs_of_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hd)) hp)] at he
  rw [density,columns_gram C _ _ _ _ ha hb,← hq.area_sq C x,← MetricConnection.gradientSq,
    sqrt_mul hp.le,sqrt_sq (hq.area_pos C x).le] at he
  have hs := Real.sqrt_pos.mpr hp
  apply mul_left_cancel₀ hs.ne'
  rw [← mul_assoc _ (density (g x)),mul_comm _ (density (g x)),mul_assoc,Real.mul_self_sqrt hp.le,
    mul_left_comm _ ‖fderiv ℝ u x‖,he]
  field_simp

theorem coarea_density (C : MetricConnection g) {u : E3 → ℝ} {x : E3}
    (hd : fderiv ℝ u x ≠ 0) :
    ‖fderiv ℝ u x‖ * Surface.density (g x) (Surface.normal u) x =
      density (g x) * √(C.gradientSq u x) :=
  coarea_density_reference C hd
    (Surface.reference_basis (Surface.normal_unit hd) (Surface.seed_ne _ _))

end StationaryEnds.RiemannianAppendix.Cut.Spin
