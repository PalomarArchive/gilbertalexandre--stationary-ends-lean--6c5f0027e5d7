module

public import StationaryEnds.RiemannianAppendix.SpinCross

/-!
# Angular connection of an orthogonal pair

Compute the curvature of the angular connection and its change under
a rotation of the tangent frame. The formulas are local in the domain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : E → E3} {x : E}

def alpha (n m : E → E3) (x a : E) := ⟪cross (n x) (m x), fderiv ℝ m x a⟫

def omega (n : E → E3) (x a b : E) :=
  det3 (n x) (fderiv ℝ n x a) (fderiv ℝ n x b)

lemma derivative_cross (hn : DifferentiableAt ℝ n x) (hm : DifferentiableAt ℝ m x) (a : E) :
    fderiv ℝ (fun y => cross (n y) (m y)) x a =
      cross (fderiv ℝ n x a) (m x) + cross (n x) (fderiv ℝ m x a) := by
  simp_rw [cross_eq]
  have hu := vec.hasFDerivAt.comp x hn.hasFDerivAt
  have hv := vec.hasFDerivAt.comp x hm.hasFDerivAt
  have ht := (coords.hasFDerivAt.comp x (hu.mul' hv)).fderiv
  simpa [Function.comp_def,add_comm,Pi.mul_def] using congrArg (fun T => T a) ht

lemma diff_cross (hn : DifferentiableAt ℝ n x) (hm : DifferentiableAt ℝ m x) :
    DifferentiableAt ℝ (fun y => cross (n y) (m y)) x :=
  (smooth_cross.differentiable (by simp) _).comp x (hn.prodMk hm)

lemma d_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : E → F} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (a : E) :
    fderiv ℝ (fun y => ⟪u y,v y⟫) x a =
      ⟪fderiv ℝ u x a,v x⟫ + ⟪u x,fderiv ℝ v x a⟫ := by
  rw [(hu.hasFDerivAt.inner ℝ hv.hasFDerivAt).fderiv]
  simp [real_inner_comm,add_comm]

lemma d_perp (hn : DifferentiableAt ℝ n x) (hm : DifferentiableAt ℝ m x)
    (ho : ∀ᶠ y in 𝓝 x, ⟪n y,m y⟫ = 0) (a : E) :
    ⟪fderiv ℝ n x a,m x⟫ = -⟪n x,fderiv ℝ m x a⟫ := by
  have he : (fun y => ⟪n y,m y⟫) =ᶠ[𝓝 x] fun _ => 0 := ho
  rw [eq_neg_iff_add_eq_zero,← d_inner hn hm,he.fderiv_eq]
  simp

lemma d_unit (hn : DifferentiableAt ℝ n x)
    (hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (a : E) :
    ⟪n x,fderiv ℝ n x a⟫ = 0 := by
  have he : (fun y => ⟪n y,n y⟫) =ᶠ[𝓝 x] fun _ => 1 :=
    hu.mono fun y h => by simp only [real_inner_self_eq_norm_sq,h,one_pow]
  have hs := d_inner hn hn a
  rw [he.fderiv_eq,real_inner_comm (n x)] at hs
  simp at hs
  linarith

lemma Pair.det_exp {n m : E3} (h : Pair n m) (u v : E3) :
    det3 n u v = ⟪m,u⟫ * ⟪cross n m,v⟫ - ⟪m,v⟫ * ⟪cross n m,u⟫ := by
  have hx := congrArg (fun w => ⟪cross n u,w⟫) (h.expand v)
  simp only [cross_dot_left,inner_add_right,real_inner_smul_right,mul_zero,zero_add] at hx
  have h₁ : ⟪cross n u,m⟫ = -⟪cross n m,u⟫ := by
    rw [cross_dot, cross_dot,triple_cycle n u,triple_flip u m,← triple_cycle n m]
  have h₂ : ⟪cross n u,cross n m⟫ = ⟪m,u⟫ := by
    rw [Surface.cross_dot,real_inner_self_eq_norm_sq,h.norm₁,h.orth,real_inner_comm m u]
    simp
  rw [h₁,h₂,cross_dot] at hx
  linarith

lemma d_axis (hn : DifferentiableAt ℝ n x) (hm : DifferentiableAt ℝ m x)
    (hp : ∀ᶠ y in 𝓝 x, Pair (n y) (m y)) (a b : E) :
    ⟪fderiv ℝ (fun y => cross (n y) (m y)) x a,fderiv ℝ m x b⟫ =
      ⟪cross (n x) (m x),fderiv ℝ n x a⟫ * ⟪m x,fderiv ℝ n x b⟫ := by
  have hx := hp.self_of_nhds
  have ht := diff_cross hn hm
  have hd := d_perp ht hn (hp.mono fun _ h => h.left.swap.orth) a
  have hu := d_unit ht (hp.mono fun _ h => h.norm_cross) a
  have hv := d_unit hm (hp.mono fun _ h => h.norm₂) b
  have hw := d_perp hn hm (hp.mono fun _ h => h.orth) b

  rw [real_inner_comm _ (m x),hw]
  apply Eq.trans (congrArg (fun v => ⟪fderiv ℝ (fun y => cross (n y) (m y)) x a,v⟫)
    (hx.expand (fderiv ℝ m x b)))
  simp only [hv,zero_smul,add_zero,inner_add_right,real_inner_smul_right,hd]
  rw [real_inner_comm (cross (n x) (m x)),hu]
  ring

lemma alpha_curl (hn : DifferentiableAt ℝ n x) (hm : ContDiffAt ℝ 2 m x)
    (hp : ∀ᶠ y in 𝓝 x, Pair (n y) (m y)) (a b : E) :
    fderiv ℝ (fun y => alpha n m y b) x a - fderiv ℝ (fun y => alpha n m y a) x b =
      -omega n x a b := by
  have hx := hp.self_of_nhds
  have hm' := hm.differentiableAt (by simp)
  have ht := diff_cross hn hm'
  have hd : DifferentiableAt ℝ (fderiv ℝ m) x := 
    (hm.fderiv_right (m := 1) (by exact le_rfl)).differentiableAt (by simp)
  have he (u : E) : DifferentiableAt ℝ (fun y => fderiv ℝ m y u) x :=
    hd.clm_apply (differentiableAt_const _)
  unfold alpha omega
  rw [d_inner ht (he _),d_inner ht (he _),
    fderiv_clm_apply hd (differentiableAt_const _),fderiv_clm_apply hd (differentiableAt_const _),
    d_axis hn hm' hp,d_axis hn hm' hp,hx.det_exp]
  simp only [fderiv_const_apply,add_apply,
    ContinuousLinearMap.comp_apply,zero_apply,
    map_zero,zero_add,ContinuousLinearMap.flip_apply,
    (hm.isSymmSndFDerivAt (by simp)).eq a b]
  ring

lemma turn_deriv {θ : E → ℝ} (hθ : DifferentiableAt ℝ θ x)
    (hn : DifferentiableAt ℝ n x) (hm : DifferentiableAt ℝ m x) (a : E) :
    fderiv ℝ (fun y => turn (n y) (m y) (θ y)) x a =
      cos (θ x) • fderiv ℝ m x a +
      (-sin (θ x) * fderiv ℝ θ x a) • m x +
      (sin (θ x) • fderiv ℝ (fun y => cross (n y) (m y)) x a +
      (cos (θ x) * fderiv ℝ θ x a) • cross (n x) (m x)) := by
  have ht := diff_cross hn hm
  change fderiv ℝ (((fun y => cos (θ y)) • m) +
    ((fun y => sin (θ y)) • fun y => cross (n y) (m y))) x a = _
  rw [fderiv_add (hθ.cos.smul hm) (hθ.sin.smul ht),
    fderiv_smul hθ.cos hm,fderiv_smul hθ.sin ht,hθ.hasFDerivAt.cos.fderiv,hθ.hasFDerivAt.sin.fderiv]
  simp

lemma alpha_turn {θ : E → ℝ} (hθ : DifferentiableAt ℝ θ x)
    (hn : DifferentiableAt ℝ n x) (hm : DifferentiableAt ℝ m x)
    (hp : ∀ᶠ y in 𝓝 x, Pair (n y) (m y)) (a : E) :
    alpha n (fun y => turn (n y) (m y) (θ y)) x a =
      alpha n m x a + fderiv ℝ θ x a := by
  have hx := hp.self_of_nhds
  have ht := diff_cross hn hm
  have hu := d_perp ht hm (hp.mono fun _ h => h.right.swap.orth) a
  rw [real_inner_comm (m x)] at hu
  have hv := d_unit hm (hp.mono fun _ h => h.norm₂) a
  have hw := d_unit ht (hp.mono fun _ h => h.norm_cross) a
  unfold alpha
  rw [turn_deriv hθ hn hm,hx.cross_turn]
  simp only [inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hv,hw,hu,real_inner_self_eq_norm_sq,hx.norm_cross,hx.norm₂,hx.right.orth,hx.right.swap.orth]
  linear_combination
    (⟪cross (n x) (m x),fderiv ℝ m x a⟫ + fderiv ℝ θ x a) *
      Real.sin_sq_add_cos_sq (θ x)

end Spin

end StationaryEnds.RiemannianAppendix.Cut
