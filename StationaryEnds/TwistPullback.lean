module

public import StationaryEnds.MomentNormalization
public import StationaryEnds.MarkedIsometry

/-!
# The twist equation under changes of orbit coordinates

The orientation factor is retained explicitly. In particular inversion
interchanges the positive compact-chart convention and the negative
Cartesian convention for the shift primitive.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

abbrev Form := Point → Point
abbrev Maps := Point → Point

structure Fields where
  γ : Point → Eikonal.Mat
  γi : Point → Eikonal.Mat
  V : Point → ℝ
  W : Point → ℝ

def pullForm (F : Maps) (α : Form) (x : Point) := (jacMat F x)ᵀ *ᵥ α (F x)

def curl (α : Form) (x : Point) (i j : Fin 3) :=
  pd i (fun y => α y j) x - pd j (fun y => α y i) x

def Fields.twist (A : Fields) := twistComp A.γ A.γi A.V A.W

def Fields.Primitive (A : Fields) (s : ℝ) (α : Form) (x : Point) : Prop :=
  ContDiffAt ℝ ∞ α x ∧ ∀ i j, curl α x i j = s * A.twist x i j

variable {A B : Fields} {α β : Form} {x : Point} {F L : Maps} {s e : ℝ}

theorem pullForm_smooth (hF : ContDiffAt ℝ ∞ F x) (ha : ContDiffAt ℝ ∞ α (F x)) :
    ContDiffAt ℝ ∞ (pullForm F α) x := by
  rw [contDiffAt_pi]
  intro i
  simp only [pullForm, mulVec, dotProduct, Matrix.transpose_apply]
  exact ContDiffAt.sum fun j _ => (contDiffAt_jacMat hF (by simp) j i).mul
    ((contDiffAt_pi.mp ha j).comp _ hF)

theorem pd_pullForm (hF : ContDiffAt ℝ 2 F x) (ha : DifferentiableAt ℝ α (F x))
    (i j : Fin 3) :
    pd i (fun y => pullForm F α y j) x =
    (∑ m, pd i (fun y => jacMat F y m j) x * α (F x) m) +
      ∑ m, ∑ l, jacMat F x m j * (jacMat F x l i * pd l (fun y => α y m) (F x)) := by
  have hd := hF.differentiableAt (by norm_num)
  have h₁ (m j) := (contDiffAt_jacMat hF (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    m j).differentiableAt one_ne_zero
  have h₂ (m) : DifferentiableAt ℝ (fun y => α y m) (F x) := differentiableAt_pi.mp ha m
  simp only [pullForm, mulVec, dotProduct, Matrix.transpose_apply]
  rw [pd_sum (f := fun m y => jacMat F y m j * α (F y) m) _
      (fun m _ => (h₁ m j).mul ((h₂ m).comp x hd)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pd_mul (h₁ m j) (show DifferentiableAt ℝ (fun y => α (F y) m) x from (h₂ m).comp x hd),
    pd_comp (h₂ m) hd]
  simp only [smul_eq_mul, Finset.mul_sum]

theorem curl_pullForm (hF : ContDiffAt ℝ 2 F x) (ha : DifferentiableAt ℝ α (F x))
    (i j : Fin 3) :
    curl (pullForm F α) x i j =
      ∑ m, ∑ l, jacMat F x m i * jacMat F x l j * curl α (F x) m l := by
  rw [curl, pd_pullForm hF ha, pd_pullForm hF ha]
  have hh (m : Fin 3) : pd i (fun y => jacMat F y m j) x =
      pd j (fun y => jacMat F y m i) x := hessMat_symm hF i m j
  simp only [hh, add_sub_add_left_eq_sub, curl, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

structure Transport (A B : Fields) (F : Maps) (e : ℝ) (x : Point) : Prop where
  smooth : ContDiffAt ℝ ∞ F x
  metric : pullMetric F B.γ x = A.γ x
  inverse : A.γi x * A.γ x = 1
  regular : MetricNear B.γ B.γi (F x)
  lapse : A.V x = B.V (F x)
  twist : A.W =ᶠ[𝓝 x] B.W ∘ F
  diff : DifferentiableAt ℝ B.W (F x)
  sign : (jacMat F x).det = e * |(jacMat F x).det|

theorem Fields.twist_eq (A : Fields) (x : Point) (i j : Fin 3) :
    A.twist x i j = √((A.γ x).det) * (A.V x ^ 2)⁻¹ *
      ∑ k, levi i j k * (A.γi x *ᵥ grad A.W x) k := by
  unfold twist twistComp
  simp only [mulVec, dotProduct, grad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Transport.gradient (T : Transport A B F e x) :
    jacMat F x *ᵥ (A.γi x *ᵥ grad A.W x) = B.γi (F x) *ᵥ grad B.W (F x) := by
  have hg : grad A.W x = (jacMat F x)ᵀ *ᵥ grad B.W (F x) := by
    ext i
    change pd i A.W x = _
    rw [pd_congr T.twist]
    exact pd_comp T.diff (T.smooth.differentiableAt (by simp)) i
  have hi : A.γi x * pullMetric F B.γ x = 1 := by rw [T.metric, T.inverse]
  rw [hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    jacMat_mul_inv_transpose T.regular hi]

theorem Transport.volume (T : Transport A B F e x) :
    √((A.γ x).det) = |(jacMat F x).det| * √((B.γ (F x)).det) := by
  rw [← T.metric, pullMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem Transport.pull_twist (T : Transport A B F e x) (i j : Fin 3) :
    (∑ m, ∑ n, jacMat F x m i * jacMat F x n j * B.twist (F x) m n) =
      e * A.twist x i j := by
  have hco := levi_cofactor (jacMat F x) (A.γi x *ᵥ grad A.W x) i j
  rw [T.gradient, T.sign] at hco
  simp_rw [Fields.twist_eq]
  rw [T.volume, T.lapse]
  let a := √((B.γ (F x)).det) * (B.V (F x) ^ 2)⁻¹
  refine Eq.trans (b := a * (∑ m, ∑ n, jacMat F x m i * jacMat F x n j *
    ∑ k, levi m n k * (B.γi (F x) *ᵥ grad B.W (F x)) k)) ?_ ?_
  · unfold a
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · rw [hco]
    unfold a
    ring

theorem Transport.primitive (T : Transport A B F e x) (ha : B.Primitive s α (F x)) :
    A.Primitive (s * e) (pullForm F α) x := by
  refine ⟨pullForm_smooth T.smooth ha.1, fun i j => ?_⟩
  rw [curl_pullForm (T.smooth.of_le (by norm_num)) (ha.1.differentiableAt (by simp)),
    mul_assoc, ← T.pull_twist]
  simp only [ha.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Fields.Primitive.congr (ha : A.Primitive s α x) (he : α =ᶠ[𝓝 x] β) :
    A.Primitive s β x := by
  refine ⟨ha.1.congr_of_eventuallyEq he.symm, fun i j => ?_⟩
  rw [← ha.2, curl, curl, pd_congr (he.mono fun _ h => congrFun h j),
    pd_congr (he.mono fun _ h => congrFun h i)]

theorem kelvin_sign (x : Point) (hx : x ≠ 0) :
    (jacMat kelvin x).det = (-1 : ℝ) * |(jacMat kelvin x).det| := by
  have hp := radS_pos hx
  have hm : (reflMat x).det = -1 := by
    let t := -(2 * (radS x)⁻¹)
    have he : reflMat x = 1 + replicateCol Unit (t • x) * replicateRow Unit x := by
      ext i j
      simp [reflMat, vecMulVec, Matrix.mul_apply, t]
      ring
    have hn : x ⬝ᵥ x = radS x := by simp [dotProduct, XSpace.radS_eq_sum, sq]
    rw [he, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hn, smul_eq_mul]
    unfold t
    field_simp
    ring
  rw [jacMat_kelvin hp.ne', Matrix.det_smul, hm, abs_mul, abs_neg, abs_one,
    abs_of_pos (pow_pos (inv_pos.mpr hp) _)]
  ring

end

end StationaryEnds.Punctured
