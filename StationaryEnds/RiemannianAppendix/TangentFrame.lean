module

public import StationaryEnds.RiemannianAppendix.ParallelFrame
public import StationaryEnds.FourDRicci

/-!
# Orthonormal tangent coordinates

Apply the frame construction for positive matrices to the Gram matrix
of the metric in the fixed coordinate basis.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)

open scoped Matrix

lemma gram_eval (G : Bil3) (u v : Fin 3 → ℝ) :
    G (axes.equivFun.symm u) (axes.equivFun.symm v) = u ⬝ᵥ (gram G *ᵥ v) := by
  rw [axes.equivFun_symm_apply,map_sum,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_apply,smul_eq_mul,axes.equivFun_symm_apply,map_sum]
  simp only [Matrix.mulVec,dotProduct,gram,Matrix.of_apply,map_smul,smul_eq_mul]
  exact congrArg (u i * ·) (Finset.sum_congr rfl (fun j _ => mul_comm _ _))

lemma gram_injective : Function.Injective gram := by
  intro G H h
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨a,rfl⟩ := axes.equivFun.symm.surjective u
  obtain ⟨b,rfl⟩ := axes.equivFun.symm.surjective v
  rw [gram_eval,gram_eval,h]

include C in
theorem gram_positive (x : E3) : (gram (g x)).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.IsHermitian.ext (fun i j => ?_), ?_⟩
  · rw [star_trivial]
    exact C.symm _ _ _
  · intro a ha
    rw [star_trivial,← gram_eval]
    exact C.pos _ _ ((map_ne_zero_iff _ axes.equivFun.symm.injective).mpr ha)

include C in
theorem exists_orthonormal (x : E3) : ∃ W : Frame, OrthonormalAt (g x) W := by
  let M := frameMat (gram (g x))
  let W : Frame := LinearMap.toContinuousLinearMap (Matrix.toLin axes axes M)
  have h : LinearMap.toMatrix axes axes W.toLinearMap = M := LinearMap.toMatrix_toLin _ _ _
  have he := gram_pull (g x) 1 W
  simp only [h,one_smul, M,(frameMat_spec (C.gram_positive x)).1] at he
  exact ⟨W,gram_injective (he.trans gram_flat.symm)⟩

end MetricConnection
end StationaryEnds.RiemannianAppendix
