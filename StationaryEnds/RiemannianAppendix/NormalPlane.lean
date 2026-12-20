module

public import StationaryEnds.RiemannianAppendix.NormalJacobian

/-!
# Planar coordinates for the projected normal

The Euclidean coordinate area in the signed change of variables
equals the product area on the two graph parameters.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



namespace Cut.Surface

open Degree

def planarM : Degree.E2 ≃ᵐ Plane :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

def planar : Degree.E2 ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := planarM.toEquiv
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem planar_volume : MeasurePreserving planar := by
  change MeasurePreserving planarM
  exact (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

theorem planar_apply (x : Degree.E2) : planar x = (x 0,x 1) := rfl

theorem planar_zero : planar (EuclideanSpace.single 0 1) = (1,0) := by
  simp [planar_apply]

theorem planar_one : planar (EuclideanSpace.single 1 1) = (0,1) := by
  simp [planar_apply]

def orthogonalProjection : E3 →L[ℝ] Degree.E2 :=
  planar.symm.toContinuousLinearMap.comp ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1))

theorem projection_eq (x : E3) : orthogonalProjection x = plane x := by
  apply planar.injective
  rw [orthogonalProjection,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem det_plane (L : Degree.E2 →L[ℝ] Degree.E2) :
    L.det = L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]


theorem projected_deriv {F : Plane → E3} {z : Degree.E2} (hf : DifferentiableAt ℝ F (planar z)) :
    (fderiv ℝ (fun u => plane (F (planar u))) z).det =
      cross (fderiv ℝ F (planar z) (1,0)) (fderiv ℝ F (planar z) (0,1)) 2 := by
  have h := orthogonalProjection.hasFDerivAt.comp z (hf.hasFDerivAt.comp z planar.hasFDerivAt)
  simp_rw [← projection_eq]
  change (fderiv ℝ (orthogonalProjection ∘ F ∘ planar) z).det = _
  rw [h.fderiv,det_plane]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    planar_zero,planar_one,projection_eq]
  simp [cross,plane]
  ring

end Cut.Surface

end StationaryEnds.RiemannianAppendix
