module

public import StationaryEnds.Completion.VacuumTwistJet

/-!
# Affine transformation of the twist covector

A cofactor identity for the shift curvature gives the transformation
law of its metric dual. Since the frame matrix is invertible, closure
in the normalized coordinates is equivalent to closure at the original
point.
-/

@[expose] public section

namespace StationaryEnds.Completion.Twist

open Matrix Filter Topology Set Eikonal
open scoped ContDiff

set_option maxSynthPendingDepth 6

noncomputable def formChange (p : Point) (M : Eikonal.Mat) (s : ℝ)
    (c : Point) (α : Point → Point) (z : Point) : Point :=
  s • (c + Mᵀ *ᵥ α (affMap p M z))

noncomputable def derivativeMatrix (α : Point → Point) (x : Point) : Eikonal.Mat :=
  Matrix.of (derivatives α x)

variable {p z : Point} {M : Eikonal.Mat} {s : ℝ}
  {α : Point → Point} {γ γi : Point → Eikonal.Mat} {V : Point → ℝ}

theorem formChange_apply (p : Point) (M : Eikonal.Mat) (s : ℝ)
    (c : Point) (α : Point → Point) (z : Point) (j : Fin 3) :
    formChange p M s c α z j = s * (c j + ∑ k, M k j * α (affMap p M z) k) := rfl

theorem formChange_smooth {m : WithTop ℕ∞}
    (h : ∀ i, ContDiffAt ℝ m (fun y => α y i) (affMap p M z)) (s : ℝ) (c : Point)
    (i : Fin 3) : ContDiffAt ℝ m (fun y => formChange p M s c α y i) z := by
  simp only [formChange_apply]
  exact contDiffAt_const.mul (contDiffAt_const.add (ContDiffAt.sum fun k _ =>
    contDiffAt_const.mul ((h k).comp z (contDiff_affMap p M).contDiffAt)))

theorem formChange_matrix
    (h : ∀ i, DifferentiableAt ℝ (fun y => α y i) (affMap p M z)) (s : ℝ) (c : Point) :
    derivativeMatrix (formChange p M s c α) z =
      s • (Mᵀ * derivativeMatrix α (affMap p M z) * M) := by
  have hΨ := (contDiff_affMap (k:=1) p M).differentiable one_ne_zero z
  ext i j
  have hd (k : Fin 3) : DifferentiableAt ℝ (fun y => M k j * α (affMap p M y) k) z :=
    ((h k).comp z hΨ).const_mul _
  have hs := DifferentiableAt.fun_sum (u:=Finset.univ) (fun k _ => hd k)
  simp only [derivativeMatrix,Matrix.of_apply,derivatives,formChange_apply]
  rw [pd_const_mul (DifferentiableAt.fun_add (differentiableAt_const _) hs),
    pd_add (differentiableAt_const _) hs,pd_eventually_const (Eventually.of_forall fun _ => rfl),
    pd_sum _ (fun k _ => hd k),zero_add,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_const_mul (f:=fun y => α (affMap p M y) k) ((h k).comp z hΨ),
    pd_comp_affMap (f:=fun y => α y k) (h k),Matrix.mul_apply,mul_comm]
  rfl

set_option maxHeartbeats 800000 in
/-- Cofactor transformation of the alternating part of a matrix. -/
theorem curl_transform (M A : Eikonal.Mat) (s : ℝ) :
    M *ᵥ curl (s • (Mᵀ * A * M)) = (M.det * s) • curl A := by
  ext i
  fin_cases i <;>
    simp [curl,Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.det_fin_three,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;>
    ring

theorem formChange_curl
    (h : ∀ i, DifferentiableAt ℝ (fun y => α y i) (affMap p M z)) (s : ℝ) (c : Point) :
    M *ᵥ curl (derivatives (formChange p M s c α) z) =
      (M.det * s) • curl (derivatives α (affMap p M z)) := by
  change M *ᵥ curl (derivativeMatrix (formChange p M s c α) z) =
    (M.det * s) • curl (derivativeMatrix α (affMap p M z))
  rw [formChange_matrix h,curl_transform]

theorem formChange_closed (hM : IsUnit M.det) (hs : s ≠ 0)
    (h : ∀ i, DifferentiableAt ℝ (fun y => α y i) (affMap p M z)) (c : Point)
    (he : ∀ i j, derivatives (formChange p M s c α) z i j = derivatives (formChange p M s c α) z j i)
    (i j : Fin 3) : derivatives α (affMap p M z) i j = derivatives α (affMap p M z) j i := by
  let A := derivativeMatrix α (affMap p M z)
  have hj : (derivativeMatrix (formChange p M s c α) z)ᵀ =
      derivativeMatrix (formChange p M s c α) z := by
    ext i j
    exact he j i
  rw [formChange_matrix h,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,← Matrix.mul_assoc] at hj
  have ht : Mᵀ * (Aᵀ - A) * M = 0 := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    exact sub_eq_zero.mpr (smul_right_injective _ hs hj)
  exact (congrFun (congrFun (sub_eq_zero.mp (eq_zero_of_transpose_mul_mul hM ht)) j) i)

variable {l : ℝ}

theorem density_transform (hl : 0 < l) (hM : 0 < M.det) (p z : Point)
    (γ : Point → Eikonal.Mat) (V : Point → ℝ) :
    density (fun y => l^2 • pullMetric (affMap p M) γ y)
      (fun y => l^2 * V (affMap p M y)) z =
      (l * M.det⁻¹) * density γ V (affMap p M z) := by
  let x := affMap p M z
  have hd : √((l^2 • pullMetric (affMap p M) γ z).det) = l^3 * M.det * √((γ x).det) := by
    rw [pullMetric_affMap]
    change √((l^2 • (Mᵀ * γ x * M)).det) = _
    rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Fintype.card_fin]
    rw [show (l^2)^3 * (M.det * (γ x).det * M.det) = (l^3 * M.det)^2 * (γ x).det by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  unfold density
  rw [hd,mul_inv,mul_inv]
  unfold x
  field_simp

theorem dual_transform (hl : 0 < l) (hM : 0 < M.det)
    (h : ∀ i, DifferentiableAt ℝ (fun y => α y i) (affMap p M z))
    (γ : Point → Eikonal.Mat) (V : Point → ℝ) (c : Point) :
    dual (fun y => l^2 • pullMetric (affMap p M) γ y)
      (fun y => l^2 * V (affMap p M y)) (formChange p M l⁻¹ c α) z =
      formChange p M (l^2) 0 (dual γ V α) z := by
  have hpull : pullMetric (affMap p M) γ z = Mᵀ * γ (affMap p M z) * M := by
    rw [pullMetric_affMap]
  rw [dual,density_transform hl hM,hpull,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    formChange_curl h,Matrix.mulVec_smul,← Matrix.mulVec_mulVec]
  conv_rhs =>
    rw [formChange,zero_add,dual,Matrix.mulVec_smul]
  rw [smul_smul,smul_smul,smul_smul]
  congr 1
  field_simp

/-- A closed normalized twist covector implies closure in the original
coordinates, using its transformation law in a neighborhood. -/
theorem closed_of_transform (hl : 0 < l) (hM : 0 < M.det)
    (h : ∀ i, ContDiffAt ℝ 2 (fun y => α y i) (affMap p M z))
    (hv : ContDiffAt ℝ 1 V (affMap p M z))
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y => γ y i j) (affMap p M z))
    (hp : 0 < (γ (affMap p M z)).det) (c : Point)
    (he :
      let D := dual (fun y => l^2 • pullMetric (affMap p M) γ y)
        (fun y => l^2 * V (affMap p M y)) (formChange p M l⁻¹ c α)
      ∀ i j, derivatives D z i j = derivatives D z j i)
    (i j : Fin 3) :
    derivatives (dual γ V α) (affMap p M z) i j = derivatives (dual γ V α) (affMap p M z) j i := by
  have hd (k : Fin 3) := (dual_smooth (m:=1) (by norm_num; exact h) hv hg hp k).differentiableAt
    one_ne_zero
  apply formChange_closed (isUnit_iff_ne_zero.mpr hM.ne')
    (pow_ne_zero 2 hl.ne') hd (0:Point) _ i j
  have ha : ∀ᶠ y in 𝓝 (affMap p M z), ∀ k, DifferentiableAt ℝ (fun t => α t k) y :=
    eventually_all.mpr fun k => eventually_differentiableAt_of_c2 (h k)
  have hh (a b : Fin 3) :
      derivatives (formChange p M (l^2) 0 (dual γ V α)) z a b =
      derivatives (dual (fun y => l^2 • pullMetric (affMap p M) γ y)
        (fun y => l^2 * V (affMap p M y)) (formChange p M l⁻¹ c α)) z a b := by
    apply pd_congr
    filter_upwards [(tendsto_affMap p M z).eventually ha] with t ht
    exact congrFun (dual_transform hl hM ht γ V c).symm b
  intro a b
  rw [hh a b,hh b a]
  exact he a b

end StationaryEnds.Completion.Twist
