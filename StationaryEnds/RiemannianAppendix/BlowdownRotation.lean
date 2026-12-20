module

public import StationaryEnds.RiemannianAppendix.BlowdownRoundBand

/-!
# Normal coordinates on the round link

A skew linear map generates each great circle. Smoothness in the
tangent parameter, including the zero vector, follows directly from
the analytic exponential of bounded linear operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Round

def pole : E3 := split.symm ((1:ℝ),0)

lemma pole_norm : ‖pole‖ = 1 := by
  have h := split_norm pole
  simp only [pole,ContinuousLinearEquiv.apply_symm_apply,norm_zero,one_pow,
    zero_pow (by decide : 2 ≠ 0),add_zero] at h
  change ‖pole‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg pole]

open scoped InnerProductSpace in
def frameAt (x : Round) : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ (pole - x.val))ᗮ.reflection

lemma frame_pole (x : Round) : frameAt x pole = x.val :=
  Submodule.reflection_sub (pole_norm.trans x.unit.symm)

def tangent (x : Round) : Plane →L[ℝ] E3 :=
  (frameAt x).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Plane))

private lemma split_tangent (w : Plane) : ‖split.symm (0,w)‖ = ‖w‖ := by
  have h := split_norm (split.symm (0,w))
  simp only [ContinuousLinearEquiv.apply_symm_apply,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma tangent_norm (x : Round) (w : Plane) : ‖tangent x w‖ = ‖w‖ := by
  change ‖frameAt x (split.symm (0,w))‖ = _
  rw [LinearIsometryEquiv.norm_map,split_tangent]

lemma tangent_orthogonal (x : Round) (w : Plane) : ⟪x.val,tangent x w⟫ = 0 := by
  change ⟪x.val,frameAt x (split.symm (0,w))⟫ = 0
  rw [← frame_pole x,LinearIsometryEquiv.inner_map_map]
  have h := split_norm (pole + split.symm (0,w))
  rw [norm_add_sq_real,pole_norm] at h
  rw [split_tangent,map_add] at h
  simp only [pole,ContinuousLinearEquiv.apply_symm_apply,Prod.fst_add,
    Prod.snd_add,zero_add,add_zero] at *
  linarith

def skew (x : Round) : Plane →L[ℝ] E3 →L[ℝ] E3 :=
  let m := ContinuousLinearMap.smulRightL ℝ E3 E3
  (m (flatMetric x.val)).comp (tangent x) -
    (m.flip x.val).comp (flatMetric.comp (tangent x))

lemma skew_apply (x : Round) (w : Plane) (v : E3) :
    skew x w v = ⟪x.val,v⟫ • tangent x w - ⟪tangent x w,v⟫ • x.val := by
  simp [skew,flatMetric_apply]

lemma skew_first (x : Round) (w : Plane) : skew x w x.val = tangent x w := by
  rw [skew_apply,real_inner_comm x.val (tangent x w),tangent_orthogonal,real_inner_self_eq_norm_sq,x.unit]
  simp

lemma skew_second (x : Round) (w : Plane) :
    skew x w (tangent x w) = -(‖w‖^2) • x.val := by
  rw [skew_apply,tangent_orthogonal,real_inner_self_eq_norm_sq,tangent_norm]
  simp

lemma solve_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (f : ℝ → E) (h : ∀ t, HasDerivAt f (A (f t)) t) :
    NormedSpace.exp A (f 0) = f 1 := by
  let g (t : ℝ) := NormedSpace.exp ((1-t) • A) (f t)
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have hd := (hasDerivAt_exp_smul_const A (1-t)).scomp t
      ((hasDerivAt_id' t).const_sub 1)
    have hu := hd.clm_apply (h t)
    simpa [g,Function.comp_def] using hu
  have he := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 0 1
  simpa only [g,sub_self,sub_zero,zero_smul,one_smul,NormedSpace.exp_zero,
    one_apply_eq_self] using he

def rotate (x : Round) (w : Plane) := NormedSpace.exp (skew x w) x.val

lemma rotate_zero (x : Round) : rotate x 0 = x.val := by simp [rotate]

lemma rotate_eq (x : Round) (w : Plane) :
    rotate x w = cos ‖w‖ • x.val + sinc ‖w‖ • tangent x w := by
  by_cases h : w = 0
  · simp [h,rotate_zero]
  let f (t : ℝ) := cos (t * ‖w‖) • x.val + (sin (t * ‖w‖) / ‖w‖) • tangent x w
  have hn := norm_ne_zero_iff.mpr h
  have hd (t : ℝ) : HasDerivAt f (skew x w (f t)) t := by
    have ht := (hasDerivAt_id' t).mul_const ‖w‖
    have h' := (ht.cos.smul_const x.val).add ((ht.sin.div_const ‖w‖).smul_const (tangent x w))
    convert h' using 1
    unfold f
    rw [map_add,map_smul,map_smul,skew_first,skew_second,smul_smul,add_comm]
    congr 2 <;> field_simp
  have he := solve_constant _ _ hd
  simpa [rotate,f,sinc_of_ne_zero hn] using he

lemma rotate_smooth (x : Round) (k : ℕ∞ω) : ContDiff ℝ k (rotate x) := by
  have h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
      ContDiff ℝ k (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
    contDiff_iff_contDiffAt.mpr fun _ => (NormedSpace.exp_analytic _).contDiffAt
  exact ((h (E := E3)).comp (skew x).contDiff).clm_apply contDiff_const

lemma rotate_deriv (x : Round) : HasFDerivAt (rotate x) (tangent x) 0 := by
  have hh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
      HasFDerivAt NormedSpace.exp (1 : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) 0 :=
    hasFDerivAt_exp_zero
  have h : HasFDerivAt NormedSpace.exp (1 : (E3 →L[ℝ] E3) →L[ℝ] E3 →L[ℝ] E3)
      (skew x 0) := by rw [map_zero]; exact hh (E := E3)
  convert (h.comp 0 ((skew x).hasFDerivAt)).clm_apply (hasFDerivAt_const x.val 0) using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [skew_first]

lemma rotate_unit (x : Round) (w : Plane) : ‖rotate x w‖ = 1 := by
  have hs : ‖w‖ * sinc ‖w‖ = sin ‖w‖ := by
    by_cases h : w = 0
    · simp [h]
    rw [sinc_of_ne_zero (norm_ne_zero_iff.mpr h),mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  have h : ‖rotate x w‖^2 = 1 := by
    rw [rotate_eq,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      tangent_orthogonal,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      x.unit,tangent_norm,mul_pow,mul_pow,sq_abs,sq_abs]
    have he := sin_sq_add_cos_sq ‖w‖
    rw [← hs,mul_pow] at he
    nlinarith
  nlinarith [norm_nonneg (rotate x w)]

def normalDisk (x : Round) (w : Plane) : Round := ⟨rotate x w,rotate_unit x w⟩

lemma normalDisk_zero (x : Round) : normalDisk x 0 = x := Round.ext (rotate_zero x)

lemma continuous_normalDisk (x : Round) : Continuous (normalDisk x) :=
  continuous_round (rotate_smooth x ∞).continuous

lemma dist_disk (x : Round) (w : Plane) (hw : ‖w‖ ≤ π) :
    dist (normalDisk x w) x = ‖w‖ := by
  rw [dist_comm,dist_eq]
  change arccos ⟪x.val,rotate x w⟫ = _
  rw [rotate_eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    tangent_orthogonal,real_inner_self_eq_norm_sq,x.unit]
  simpa only [one_pow,mul_one,mul_zero,add_zero] using arccos_cos (norm_nonneg _) hw

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
