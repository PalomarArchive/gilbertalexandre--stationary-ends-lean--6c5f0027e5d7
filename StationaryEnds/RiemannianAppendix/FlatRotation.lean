module

public import StationaryEnds.RiemannianAppendix.FlatDevelopment

/-!
# Rotations and local developments

A proper orthogonal transformation in dimension three fixes a unit
vector. The determinant of its displacement vanishes because the
adjoint displacement has the same determinant and the opposite sign
after composition with the rotation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas

open Set Filter Topology Metric
open scoped RealInnerProductSpace

private theorem det_adjoint (L : E3 →ₗ[ℝ] E3) :
    LinearMap.det (LinearMap.adjoint L) = LinearMap.det L := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [←LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,star_trivial,LinearMap.det_toMatrix]

theorem positive_inverse {Q : Ortho3} (hQ : 0 < (asCLM Q).det) :
    0 < (asCLM Q.symm).det := by
  change 0 < LinearMap.det Q.symm.toLinearMap
  rw [← Q.adjoint_toLinearMap_eq_symm,det_adjoint]
  exact hQ

theorem positive_comp {P Q : Ortho3} (hP : 0 < (asCLM P).det) (hQ : 0 < (asCLM Q).det) :
    0 < (asCLM (P.trans Q)).det := by
  change 0 < LinearMap.det (Q.toLinearMap.comp P.toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos hQ hP

theorem positive_id : 0 < (asCLM (LinearIsometryEquiv.refl ℝ E3)).det := by
  change 0 < LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
  simp

theorem fixed_vector {Q : Ortho3} (hQ : 0 < (asCLM Q).det) :
    ∃ x : E3, ‖x‖ = 1 ∧ Q x = x := by
  let L := Q.toLinearMap - LinearMap.id
  have he : (LinearMap.adjoint L).comp Q.toLinearMap = (-1:ℝ) • L := by
    unfold L
    rw [map_sub,Q.adjoint_toLinearMap_eq_symm,LinearMap.adjoint_id,neg_one_smul]
    ext x : 1
    simp
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_comp,det_adjoint,LinearMap.det_smul,finrank_euclideanSpace,
    Fintype.card_fin] at h
  have hd : LinearMap.det L = 0 := by
    apply (mul_eq_zero.mp (show LinearMap.det L * (LinearMap.det Q.toLinearMap + 1) = 0
      by linarith)).resolve_right
    exact (add_pos (show 0 < LinearMap.det Q.toLinearMap from hQ) one_pos).ne'
  obtain ⟨v,hv,hv'⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
  have he' : Q v = v := sub_eq_zero.mp hv
  refine ⟨‖v‖⁻¹ • v,?_,by rw [map_smul,he']⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]

theorem rotation_unique {P Q : Ortho3} {x : E3} (h : P =ᶠ[𝓝 x] Q) : P = Q := by
  have he : asCLM P = asCLM Q := (asCLM P).hasFDerivAt.unique
    ((asCLM Q).hasFDerivAt.congr_of_eventuallyEq h)
  exact LinearIsometryEquiv.ext fun y => DFunLike.congr_fun he y

end StationaryEnds.RiemannianAppendix.Blowdown.FlatAtlas
