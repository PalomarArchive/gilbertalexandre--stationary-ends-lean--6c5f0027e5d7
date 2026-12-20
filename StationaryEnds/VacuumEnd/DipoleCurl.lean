module

public import StationaryEnds.VacuumEnd.HansenFalloff

/-!
# The current dipole and the orientation of the shift

In the paper orientation the Euclidean shift of a current vector J
is 2(J × y)·dy / |y|³. Its curl is the negative gradient of the
leading twist potential. Contraction with y recovers the same form
from the inverse-radius profile of the geometric two-form.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000

open Set MeasureTheory

variable {z : Coord} {U : Pot2}

noncomputable def spinVector (D : Tensor 1) : E3 := toLpL fun i => D (fun _ => i)

noncomputable def dipoleShift (D : Tensor 1) (y : E3) : E3 →L[ℝ] ℝ :=
  (2 / ‖y‖ ^ 3) • tripleL (spinVector D) y

noncomputable def dipoleTwist (D : Tensor 1) (x : Coord) : ℝ :=
  2 * dipoleValue D x / eucR x ^ 3

theorem dipoleShift_radial (D : Tensor 1) (y : E3) : dipoleShift D y y = 0 := by
  simp only [dipoleShift,_root_.smul_apply,smul_eq_mul,tripleL_apply,triple]
  ring

theorem dipoleShift_scale (D : Tensor 1) (y : E3) {μ : ℝ} (hμ : 0 < μ) :
    dipoleShift D (μ⁻¹ • y) = μ^2 • dipoleShift D y := by
  unfold dipoleShift
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hμ,smul_smul,smul_smul,
    mul_pow,inv_pow,div_mul_eq_div_div,div_inv_eq_mul]
  congr 1
  simp only [div_eq_mul_inv]
  field_simp

theorem dipoleShift_smul (D : Tensor 1) (y : E3) (a : ℝ) :
    dipoleShift (a • D) y = a • dipoleShift D y := by
  have h : spinVector (a • D) = a • spinVector D := rfl
  ext v
  simp only [dipoleShift,h,_root_.smul_apply,smul_eq_mul,tripleL_apply,triple_smul]
  ring

theorem pd_dipole (L : Coord →L[ℝ] ℝ) (hz : z ≠ 0) (i : Fin 3) :
    pd i (fun y => 2 * L y / eucR y ^ 3) z =
      2 * L (Pi.single i 1) / eucR z ^ 3 - 6 * L z * z i / eucR z ^ 5 := by
  have hd : DifferentiableAt ℝ eucR z := by
    rw [eucR_eq_sqrt]
    exact (contDiffAt_rad hz (k := 1)).differentiableAt one_ne_zero
  have hr := (eucR_pos_iff.mpr hz).ne'
  have hi : DifferentiableAt ℝ (fun y => (eucR y)⁻¹) z := hd.inv hr
  have he := (hi.hasFDerivAt.pow 3)
  have hp := pd_of_hasFDerivAt he i
  have hp' := pd_inv_eucR hz i
  unfold pd at hp'
  simp only [_root_.smul_apply,smul_eq_mul,hp'] at hp
  simp only [div_eq_mul_inv,← inv_pow]
  rw [pd_mul (L.differentiableAt.const_mul 2) he.differentiableAt,
    pd_const_mul L.differentiableAt,pd_of_hasFDerivAt L.hasFDerivAt,hp]
  norm_num
  field_simp
  ring

noncomputable def dipoleForm (D : Tensor 1) : Coord →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := dipoleValue D
      map_add' := by intro x y; simp [dipoleValue,add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a x; simp [dipoleValue,Finset.mul_sum,mul_assoc] }

theorem pd_dipoleTwist (D : Tensor 1) (hz : z ≠ 0) (i : Fin 3) :
    pd i (dipoleTwist D) z =
      2 * D (fun _ => i) / eucR z ^ 3 - 6 * dipoleValue D z * z i / eucR z ^ 5 := by
  have he := pd_dipole (dipoleForm D) hz i
  have ha : dipoleForm D (Pi.single i 1) = D (fun _ => i) := by
    change dipoleValue D _ = _
    simp [dipoleValue,Pi.single_apply]
  rw [ha] at he
  exact he

noncomputable def spinLinear (D : Tensor 1) (j : Fin 3) : Coord →L[ℝ] ℝ :=
  ((tripleL (spinVector D)).flip (EuclideanSpace.single j 1)).comp toLpL

theorem pd_dipoleShift (D : Tensor 1) (hz : z ≠ 0) (i j : Fin 3) :
    pd i (fun y => shiftComp (dipoleShift D) y j) z =
      2 * spinLinear D j (Pi.single i 1) / eucR z ^ 3 -
        6 * spinLinear D j z * z i / eucR z ^ 5 := by
  have he : (fun y => shiftComp (dipoleShift D) y j) =
      (fun y => 2 * spinLinear D j y / eucR y ^ 3) := by
    funext y
    simp only [shiftComp,dipoleShift,_root_.smul_apply,smul_eq_mul,norm_toLp_eq_eucR,
      spinLinear,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,toLpL_apply]
    ring
  rw [he,pd_dipole _ hz]

/-- This is the negative Euclidean Hodge dual of the twist derivative.
The identity fixes the relative sign of the current and shift. -/
theorem dipoleShift_curl (D : Tensor 1) (hz : z ≠ 0) (i j : Fin 3) :
    shiftCurl (shiftComp (dipoleShift D)) z i j =
      -∑ k, levi i j k * pd k (dipoleTwist D) z := by
  have hr := (eucR_pos_iff.mpr hz).ne'
  simp only [shiftCurl,pd_dipoleShift D hz,pd_dipoleTwist D hz]
  have hR : eucR z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [eucR_sq]
    simp [radS,dotProduct,Fin.sum_univ_three,sq]
  fin_cases i <;> fin_cases j <;>
    simp [spinLinear,spinVector,dipoleValue,toLpL_apply,triple,levi_eq,Fin.sum_univ_three] <;>
    field_simp <;> rw [hR] <;> ring

theorem w2Sc_leading (U : Pot2) :
    (fun z => w2Sc (evalX U.1) (evalX U.2) (0,z)) =
      dipoleTwist (stfProj 1 (taylorTensor 1 (evalX U.2))) := by
  have h : divQuot (evalX U.2) 0 = fderiv ℝ (evalX U.2) 0 := by simp [divQuot]
  funext z
  rw [dipoleTwist,dipole_of_exact rfl,w2Sc,vSc_zero,sqrt_sqR_kelvin,kq_zero,h]
  simp only [kelvin,map_smul,smul_eq_mul,← eucR_sq,div_eq_mul_inv]
  ring

theorem twist_contraction_leading (U : Pot2) (hz : z ≠ 0) :
    matBil (twMatSc U (w2Sc (evalX U.1) (evalX U.2)) (0,z)) (toLpL z) =
      dipoleShift (stfProj 1 (taylorTensor 1 (evalX U.2))) (toLpL z) := by
  have hg := gamSc_zero (gEv_zero (U := U)) hz
  have hgi := gamSc_zero (g := fun x => (gEv U x)⁻¹) (by simp [gEv_zero (U := U)]) hz
  ext v
  simp only [matBil_apply,twMatSc,Matrix.of_apply,twSc,hg,hgi,vSc_zero,Matrix.det_one,
    Real.sqrt_one,one_pow,inv_one,one_mul,Matrix.one_apply,w2Sc_leading,
    pd_dipoleTwist _ hz,dipoleShift,_root_.smul_apply,smul_eq_mul,tripleL_apply,
    triple,spinVector,toLpL_apply,norm_toLp_eq_eucR,Fin.sum_univ_three,levi_eq]
  simp
  ring

end StationaryEnds.ADM
