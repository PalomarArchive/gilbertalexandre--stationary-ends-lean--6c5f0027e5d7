module

public import StationaryEnds.RiemannianAppendix.FrameCurvature
public import StationaryEnds.RiemannianAppendix.RadialJets

/-!
# The Cartan equations as a small radial system

Write the coframe as I + ε H and the connection form as (ε/d) T.
The scalar d balances the two off-diagonal blocks in the evolution
of (H,T). A single choice of d and ε controls every derivative
order on a fixed tangent ball.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology Metric
open scoped ContDiff

namespace Cartan

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 900000

abbrev Form := E3 →L[ℝ] Frame
abbrev State := Frame × Form
abbrev Data := E3 × Tensor 3 × ℝ

/-- Insert the radial vector in the curvature tensor. -/
def insert (x : E3) (Z : Tensor 3) : Form :=
  (continuousMultilinearCurryFin1 ℝ E3 E3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Z.curryLeft x).curryLeft

theorem insert_apply (x : E3) (Z : Tensor 3) (u v : E3) :
    insert x Z u v = Z ![x,u,v] := by
  change Z (Fin.cons x (Fin.cons u (fun _ : Fin 1 => v))) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem insert_smooth : ContDiff ℝ ∞ (fun p : Data => insert p.1 p.2.1) := by
  refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
  simp only [insert_apply]
  apply Tensor.smooth_apply contDiff_snd.fst
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_const
  · exact contDiff_const

def source (d : ℝ) (p : Data) : State := (0,d • insert p.1 p.2.1)

theorem source_smooth (d : ℝ) : ContDiff ℝ ∞ (source d) :=
  contDiff_const.prodMk (insert_smooth.const_smul d)

def boundedLinear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (L : E → F) (ha : ∀ u v, L (u+v) = L u + L v)
    (hs : ∀ (r : ℝ) u, L (r • u) = r • L u) : E →L[ℝ] F :=
  (show E →ₗ[ℝ] F from ⟨⟨L,ha⟩,hs⟩).toContinuousLinearMap

abbrev Endomorphism (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def matrix (d : ℝ) (p : Data) : Endomorphism State :=
  boundedLinear (fun U : State =>
    (d⁻¹ • U.2.flip p.1, (d * p.2.2) • (insert p.1 p.2.1).comp U.1))
      (by
        intro U V
        ext u : 2
        · simp [smul_add]
        · ext v : 1
          simp [smul_add])
      (by
        intro r U
        ext u : 2
        · simp [smul_comm d⁻¹ r]
        · ext v : 1
          simp [smul_comm (d*p.2.2) r])

theorem matrix_apply (d : ℝ) (p : Data) (U : State) :
    matrix d p U = (d⁻¹ • U.2.flip p.1, (d * p.2.2) • (insert p.1 p.2.1).comp U.1) := rfl

theorem matrix_smooth (d : ℝ) : ContDiff ℝ ∞ (matrix d) := by
  refine contDiff_clm_apply_iff.mpr fun U => ?_
  simp only [matrix_apply]
  refine ContDiff.prodMk ?_ ?_
  · exact (U.2.flip.contDiff.comp contDiff_fst).const_smul d⁻¹
  · refine contDiff_clm_apply_iff.mpr fun v => ?_
    simp only [smul_apply,ContinuousLinearMap.comp_apply]
    exact (contDiff_const.mul contDiff_snd.snd).smul (insert_smooth.clm_apply contDiff_const)

theorem matrix_small {d B M : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {p : Data} (hx : ‖p.1‖ ≤ B) (hz : ‖p.2.1‖ ≤ M) (he : 0 ≤ p.2.2)
    (h₁ : d⁻¹ * B ≤ 1/2) (h₂ : d * p.2.2 * M * B ≤ 1/2) :
    ‖matrix d p‖ ≤ 1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro U
  rw [matrix_apply,Prod.norm_def]
  apply max_le
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [smul_apply, norm_smul,Real.norm_of_nonneg (by positivity),
      ContinuousLinearMap.flip_apply]
    have h : ‖U.2 v p.1‖ ≤ ‖U‖ * ‖v‖ * B :=
      ((U.2 v).le_opNorm _).trans (mul_le_mul
        ((U.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _)))
        hx (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d⁻¹)).trans ?_
    rw [show d⁻¹ * (‖U‖ * ‖v‖ * B) = d⁻¹ * B * ‖U‖ * ‖v‖ by ring]
    gcongr
  · apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
    intro v w
    rw [smul_apply, ContinuousLinearMap.comp_apply, smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity), insert_apply]
    have hi := p.2.1.le_opNorm ![p.1, U.1 v,w]
    simp [Fin.prod_univ_succ] at hi
    have hv : ‖U.1 v‖ ≤ ‖U‖ * ‖v‖ :=
      (U.1.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_fst_le _) (norm_nonneg _))
    have h : ‖p.2.1 ![p.1,U.1 v,w]‖ ≤ M * (B * (‖U‖ * ‖v‖ * ‖w‖)) :=
      hi.trans (by gcongr)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d * p.2.2)).trans ?_
    rw [show d * p.2.2 * (M * (B * (‖U‖ * ‖v‖ * ‖w‖))) =
      d * p.2.2 * M * B * ‖U‖ * ‖v‖ * ‖w‖ by ring]
    gcongr

local instance stateModule : Module ℝ State := (inferInstance : NormedSpace ℝ State).toModule

variable {g : E3 → Bil3} {C : MetricConnection g} {S : ℝ} (N : C.NormalFrame S)
  (J : CurvatureTower C) (d ε : ℝ)

def state (x : E3) : State := (ε⁻¹ • (N.e x - ContinuousLinearMap.id ℝ E3),
  (d * ε⁻¹) • N.b x)

def data (x : E3) : Data := (x,N.r J ε 0 x,ε)

theorem state_smooth : ContDiff ℝ ∞ (state N d ε) :=
  ((N.e_smooth.sub contDiff_const).const_smul ε⁻¹).prodMk (N.b_smooth.const_smul (d * ε⁻¹))

theorem data_smooth : ContDiff ℝ ∞ (data N J ε) :=
  contDiff_id.prodMk ((N.r_smooth J ε 0).prodMk contDiff_const)

theorem recover_e (x : E3) (he : 0 < ε) :
    ContinuousLinearMap.id ℝ E3 + ε • (state N d ε x).1 = N.e x := by
  simp only [state,smul_inv_smul₀ he.ne',add_sub_cancel]

theorem recover_b (x : E3) (hd : 0 < d) (he : 0 < ε) :
    (ε*d⁻¹) • (state N d ε x).2 = N.b x := by
  simp only [state,smul_smul, show ε*d⁻¹ * (d*ε⁻¹) = 1 by field_simp, one_smul]

theorem state_deriv (x : E3) :
    fderiv ℝ (state N d ε) x x =
      (ε⁻¹ • fderiv ℝ N.e x x,(d * ε⁻¹) • fderiv ℝ N.b x x) := by
  have he := ((N.e_smooth.differentiable (by simp) x).hasFDerivAt.sub_const
    (ContinuousLinearMap.id ℝ E3)).const_smul ε⁻¹
  have hb := (N.b_smooth.differentiable (by simp) x).hasFDerivAt.const_smul (d * ε⁻¹)
  exact congrArg (fun L : E3 →L[ℝ] State => L x) (he.prodMk hb).fderiv

theorem state_equation (hd : 0 < d) (he : 0 < ε) :
    Radial.Equation 0 (state N d ε)
      (source d ∘ data N J ε + fun y => matrix d (data N J ε y) (state N d ε y)) := by
  intro x
  rw [state_deriv, Nat.cast_zero,zero_add, one_smul, Pi.add_apply, Function.comp_apply,
    matrix_apply]
  apply Prod.ext
  · ext v : 1
    have hv := N.e_equation x v
    rw [NormalFrame.applied N.e_smooth] at hv
    have hv' : fderiv ℝ N.e x x v + (N.e x v - v) = N.b x v x := by
      rw [←add_sub_assoc,hv,add_sub_cancel_left]
    simp only [Prod.fst_add,add_apply,smul_apply,source,state,sub_apply,
      ContinuousLinearMap.id_apply,zero_add, ContinuousLinearMap.flip_apply,data]
    rw [←smul_add,hv',smul_smul,←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
  · ext v w : 2
    have hv := N.b_equation J ε x v w
    rw [N.b_deriv] at hv
    rw [←insert_apply] at hv
    rw [←recover_e N d ε x he,add_apply,smul_apply,ContinuousLinearMap.id_apply,map_add,
      map_smul,add_apply,smul_apply] at hv
    simp only [Prod.snd_add,add_apply,smul_apply,source,ContinuousLinearMap.comp_apply,data]
    change (d*ε⁻¹) • _ + (d*ε⁻¹) • N.b x v w = _
    rw [←smul_add, ←smul_smul,hv,smul_add,smul_smul]

end Cartan

end StationaryEnds.RiemannianAppendix.MetricConnection
