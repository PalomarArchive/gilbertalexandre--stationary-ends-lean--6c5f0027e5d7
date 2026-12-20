module

public import StationaryEnds.Completion.KerrPotentials

/-!
# Regular Cartesian coordinates for the Kerr completion

The axial form vanishes on the axis, so the canonical metric and the
auxiliary radial metric extend smoothly there. Both are analytic at the
added point, where the frame is orthonormal and the defining function
has Hessian twice the metric.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

/-- The smooth axial one-form in Cartesian coordinates. -/
def axisForm (x : Point) : Point := ![-x 1,x 0,0]

def axialMatrix (x : Point) : Eikonal.Mat := vecMulVec (axisForm x) (axisForm x)

def shape (μ a : ℝ) (x : Point) := a^2 / delta μ a x

/-- Removing one factor of the Kerr denominator gives a metric in
radial gauge. Its tangential perturbation has rank at most one. -/
def radial (μ a : ℝ) (x : Point) : Eikonal.Mat := 1 + shape μ a x • axialMatrix x

/-- The canonical compact Kerr metric, written without an axis singularity. -/
def canonical (μ a : ℝ) (x : Point) : Eikonal.Mat := (delta μ a x)⁻¹ • radial μ a x

variable (x : Point) (μ a : ℝ)

theorem axis_orthogonal : axisForm x ⬝ᵥ x = 0 := by
  simp [axisForm,dotProduct,Fin.sum_univ_three]
  ring

theorem axis_square : axisForm x ⬝ᵥ axisForm x = cylinder x := by
  simp [axisForm,cylinder,dotProduct,Fin.sum_univ_three]
  ring

theorem axis_analytic (i : Fin 3) : AnalyticAt ℝ (fun y => axisForm y i) x := by
  fin_cases i
  · exact (analyticAt_coord _ _).neg
  · exact analyticAt_coord _ _
  · exact analyticAt_const

theorem axis_deriv (i : Fin 3) : eulerF (fun y => axisForm y i) x = axisForm x i := by
  fin_cases i
  · change eulerF (fun y => -y 1) x = - x 1
    rw [eulerF_eq_fderiv,fderiv_fun_neg]
    exact congrArg Neg.neg ((eulerF_eq_fderiv (fun y => y 1) x).symm.trans (radial_coord _ x))
  · exact radial_coord _ _
  · exact radial_const _ _

theorem matrix_analytic (i j : Fin 3) :
    AnalyticAt ℝ (fun y => axialMatrix y i j) x :=
  (axis_analytic _ _).mul (axis_analytic _ _)

theorem matrix_deriv (i j : Fin 3) :
    eulerF (fun y => axialMatrix y i j) x = 2 * axialMatrix x i j := by
  simp only [axialMatrix,vecMulVec_apply]
  rw [radial_mul (axis_analytic _ _) (axis_analytic _ _),axis_deriv,axis_deriv]
  ring

theorem matrix_square : axialMatrix x * axialMatrix x = cylinder x • axialMatrix x := by
  rw [axialMatrix,vecMulVec_mul_vecMulVec,axis_square]
  ext i j
  simp only [vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem matrix_trace : (axialMatrix x).trace = cylinder x :=
  (show (axialMatrix x).trace = axisForm x ⬝ᵥ axisForm x from rfl).trans (axis_square x)

theorem gauge : radial μ a x *ᵥ x = x := by
  rw [radial,add_mulVec,one_mulVec,smul_mulVec,axialMatrix,vecMulVec_mulVec,
    axis_orthogonal]
  simp

theorem radial_symmetry : (radial μ a x)ᵀ = radial μ a x := by
  ext i j
  simp [radial,axialMatrix,Matrix.one_apply,eq_comm,mul_comm,vecMulVec_apply]

@[simp] theorem radial_zero : radial μ a 0 = 1 := by
  ext i j
  have h : axisForm 0 = 0 := by ext k; fin_cases k <;> simp [axisForm]
  simp [radial,axialMatrix,h]

theorem shape_an (hn : delta μ a x ≠ 0) : AnalyticAt ℝ (shape μ a) x :=
  analyticAt_const.div (analytic_delta μ a x) hn

theorem radial_analytic (i j : Fin 3) :
    AnalyticAt ℝ (fun y => radial μ a y i j) 0 := by
  simp only [radial,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact analyticAt_const.add ((shape_an 0 μ a (by simp)).mul (matrix_analytic 0 i j))

theorem radial_chart : Chart sqR (radial μ a) := by
  refine ⟨radial_analytic μ a,Eventually.of_forall fun _ => radial_symmetry _ _ _,radial_zero μ a,
    analyticAt_sqR _,?_,by simp [sqR],by simp [pd_sqR],?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sqR_pos hx
  intro i j
  rw [show pd j sqR = fun y => 2 * y j from funext fun _ => pd_sqR _ _,
    pd_const_mul (differentiableAt_coord _ _),pd_coord]
  simp [Matrix.one_apply,eq_comm]

def eigenvalue (μ a : ℝ) (x : Point) := delta μ a x / (B μ a x)^2

theorem B_near : ∀ᶠ y in 𝓝 (0 : Point), 0 < B μ a y :=
  (analytic_B μ a 0).continuousAt.eventually (lt_mem_nhds (by simp))

theorem radial_inv (hd : delta μ a x ≠ 0) (hb : B μ a x ≠ 0) :
    inverse (radial μ a) x = 1 - (a^2 / (B μ a x)^2) • axialMatrix x := by
  apply Matrix.inv_eq_right_inv
  rw [radial,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_sub,
    Matrix.mul_one,Matrix.mul_smul,matrix_square]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,shape]
  field_simp
  unfold delta
  ring

theorem radial_inv_axis (hd : delta μ a x ≠ 0) (hb : B μ a x ≠ 0) :
    inverse (radial μ a) x * axialMatrix x = eigenvalue μ a x • axialMatrix x := by
  rw [radial_inv _ _ _ hd hb,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,matrix_square]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,eigenvalue]
  field_simp
  unfold delta
  ring

theorem eigenvalue_trace : TraceEq (eigenvalue μ a) (denom a) := by
  refine ((delta_trace μ a).div (B_trace μ a).sq (by norm_num)).congr EventuallyEq.rfl ?_
  filter_upwards
  simp

theorem canonical_chart : Chart (defining μ a) (canonical μ a) := by
  let u (x : Point) := (delta μ a x)⁻¹
  have hu : AnalyticAt ℝ u 0 := (analytic_delta μ a 0).inv (by simp)
  have he : defining μ a = fun x => sqR x * u x := by
    funext x
    rw [defining,div_eq_mul_inv]
  have hs := analyticAt_sqR 0
  have h0 : sqR 0 = 0 := by simp [sqR]
  have hu' : u 0 = 1 := by simp [u]
  have hc := radial_chart μ a
  refine ⟨fun i j => hu.mul (hc.metric i j),?_,?_,?_,?_,?_,?_,?_⟩
  · exact hc.symm.mono fun y hy => by rw [canonical,Matrix.transpose_smul,hy]
  · simp [canonical]
  · rw [he]
    exact hs.mul hu
  · filter_upwards [hc.pos,(delta_near μ a).filter_mono nhdsWithin_le_nhds] with x hx hd
    exact div_pos hx hd
  · simp [defining,h0]
  · intro i
    rw [he,pd_mul hs.differentiableAt hu.differentiableAt,hc.grad,h0,zero_mul,zero_mul,zero_add]
  intro i j
  have hh : pd j (defining μ a) =ᶠ[𝓝 0] fun x => pd j sqR x * u x + sqR x * pd j u x := by
    rw [he]
    filter_upwards [hu.eventually_analyticAt] with x hx
    exact pd_mul (analyticAt_sqR x).differentiableAt hx.differentiableAt j
  have hd := (analyticAt_pd hs j).differentiableAt
  have hi := (analyticAt_pd hu j).differentiableAt
  rw [pd_congr hh,pd_add (hd.fun_mul hu.differentiableAt) (hs.differentiableAt.fun_mul hi),
    pd_mul hd hu.differentiableAt,pd_mul hs.differentiableAt hi,hc.grad,hc.grad,h0,hu',
    hc.second]
  ring

end

end StationaryEnds.Kerr
