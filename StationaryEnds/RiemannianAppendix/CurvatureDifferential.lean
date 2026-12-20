module

public import StationaryEnds.RiemannianAppendix.CurvatureConstruction

/-!
# Curvature differentiation along a parametrized family

In moving frames each input contributes its covariant variation.
The output correction is moved to the left side of the identity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology Metric
open scoped ContDiff

variable {g : E3 → Bil3} {C : MetricConnection g}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem Tensor.fderiv_apply {n : ℕ} {T : E → Tensor n} {v : Fin n → E → E3}
    (ht : DifferentiableAt ℝ T x) (hv : ∀ i, DifferentiableAt ℝ (v i) x) (a : E) :
    fderiv ℝ (fun y => T y (fun i => v i y)) x a =
      fderiv ℝ T x a (fun i => v i x) +
        ∑ i, T x (Function.update (fun j => v j x) i (fderiv ℝ (v i) x a)) := by
  have hh := ht.hasFDerivAt.continuousMultilinearMap_apply
    (g := v) (fun i => (hv i).hasFDerivAt)
  rw [hh.fderiv,add_apply,sum_apply]
  rfl

theorem CurvatureTower.directional (J : CurvatureTower C)
    {q : E → E3} {k : ℕ} {v : Fin (k+3) → E → E3}
    (hq : DifferentiableAt ℝ q x) (hv : ∀ i, DifferentiableAt ℝ (v i) x) (a : E) :
    fderiv ℝ (fun y => J.D k (q y) (fun i => v i y)) x a +
        C.Γ (q x) (fderiv ℝ q x a) (J.D k (q x) (fun i => v i x)) =
      J.D (k+1) (q x) (Fin.cons (fderiv ℝ q x a) (fun i => v i x)) +
        ∑ i, J.D k (q x) (Function.update (fun j => v j x) i
          (fderiv ℝ (v i) x a + C.Γ (q x) (fderiv ℝ q x a) (v i x))) := by
  have hd := (J.smooth k).differentiable (by simp) (q x)
  have he := Tensor.fderiv_apply (hd.comp x hq) hv a
  rw [fderiv_comp x hd hq] at he
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply] at he
  rw [he,J.deriv]
  simp only [ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib]
  abel

theorem Tensor.finite (n : ℕ) : FiniteDimensional ℝ (Tensor n) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E3 E3).symm.toLinearEquiv.finiteDimensional
  | succ n ih =>
    have : FiniteDimensional ℝ (E3 →L[ℝ] Tensor n) := ContinuousLinearMap.finiteDimensional
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E3) E3).symm.toLinearEquiv.finiteDimensional

end StationaryEnds.RiemannianAppendix.MetricConnection
