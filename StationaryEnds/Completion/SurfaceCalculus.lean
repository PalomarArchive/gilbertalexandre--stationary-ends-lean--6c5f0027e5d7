module

public import StationaryEnds.Completion.SurfaceBasis

/-!
# Cartesian formulas for projected surface derivatives

The trace of the accelerations of the projected coordinate fields is
minus the mean curvature times the outward normal. The surface
Laplacian follows by the chain rule.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {x v : E3}

theorem ev_left (i : Fin 3) (v : E3) : ⟪ev i,v⟫ = v i := by
  simp [ev,EuclideanSpace.inner_single_left]

theorem ev_right (i : Fin 3) (v : E3) : ⟪v,ev i⟫ = v i := by
  rw [real_inner_comm,ev_left]

theorem ev_norm (i : Fin 3) : ‖ev i‖ = 1 := by simp [ev]

theorem ev_sum (v : E3) : ∑ i, v i • ev i = v := by
  ext j
  simp [ev,Pi.single_apply]

theorem dot (v w : E3) : ⟪v,w⟫ = ∑ i, v i * w i := by
  nth_rw 1 [← ev_sum v]
  simp [sum_inner,real_inner_smul_left,ev_left]

def D (N : E3 → E3) (i : Fin 3) (f : E3 → ℝ) (x : E3) :=
  fderiv ℝ f x (project N x (ev i))

def H (N : E3 → E3) (x : E3) :=
  ∑ i, ⟪ev i,fderiv ℝ N x (project N x (ev i))⟫

theorem project_dot (N : E3 → E3) (x v w : E3) :
    ⟪project N x v,w⟫ = ⟪v,project N x w⟫ := by
  simp only [project,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (N x),mul_comm]

theorem project_normal (h : ‖N x‖ = 1) (v : E3) : ⟪project N x v,N x⟫ = 0 := by
  simp [project,inner_sub_left,real_inner_smul_left,h]

theorem project_sq (h : ‖N x‖ = 1) (v : E3) :
    ‖project N x v‖ ^ 2 = ‖v‖ ^ 2 - ⟪v,N x⟫ ^ 2 := by
  conv_lhs =>
    rw [← real_inner_self_eq_norm_sq]
    arg 3
    unfold project
  rw [inner_sub_right,real_inner_smul_right,project_normal h, mul_zero, sub_zero,project,inner_sub_left,real_inner_smul_left,real_inner_comm (N x),real_inner_self_eq_norm_sq,sq ⟪_,_⟫]

theorem project_norm (h : ‖N x‖ = 1) (v : E3) : ‖project N x v‖ ≤ ‖v‖ := by
  nlinarith [project_sq h v,sq_nonneg ⟪v,N x⟫,norm_nonneg v]

variable {f : E3 → ℝ}

theorem normal_unit (hf : fderiv ℝ f x ≠ 0) : ‖normal f x‖ = 1 := by
  simp [normal,norm_smul,hf]

theorem normal_dot (v : E3) :
    ⟪normal f x,v⟫ = ‖fderiv ℝ f x‖⁻¹ * fderiv ℝ f x v := by
  simp [normal,real_inner_smul_left,InnerProductSpace.toDual_symm_apply]

theorem normal_smooth (hf : ContDiffAt ℝ ∞ f x) (hn : fderiv ℝ f x ≠ 0) :
    ContDiffAt ℝ ∞ (normal f) x := by
  let v := (InnerProductSpace.toDual ℝ E3).symm ∘ fderiv ℝ f
  have hd : ContDiffAt ℝ ∞ v x :=
    (InnerProductSpace.toDual ℝ E3).symm.contDiff.contDiffAt.comp x
      (hf.fderiv_right (by simp))
  have hv : v x ≠ 0 := (InnerProductSpace.toDual ℝ E3).symm.map_ne_zero_iff.mpr hn
  exact ((hd.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul hd

theorem normal_near (hf : ContDiffAt ℝ ∞ f x) (hn : fderiv ℝ f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ‖normal f y‖ = 1 :=
  (hf.continuousAt_fderiv (by simp)).eventually_ne hn |>.mono fun _ h => normal_unit h

theorem Embedded.smooth (B : Embedded S N) (hx : x ∈ S) : ContDiffAt ℝ ∞ N x := by
  obtain ⟨f,t,rfl,h⟩ := B.level
  exact normal_smooth (h x hx).1 (h x hx).2.1

theorem Embedded.near (B : Embedded S N) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, ‖N y‖ = 1 := by
  obtain ⟨f,t,rfl,h⟩ := B.level
  exact normal_near (h x hx).1 (h x hx).2.1

theorem Embedded.unit (B : Embedded S N) (hx : x ∈ S) : ‖N x‖ = 1 := (B.near hx).self_of_nhds

theorem Embedded.normal_deriv (B : Embedded S N) (hx : x ∈ S) (v : E3) :
    ⟪N x,fderiv ℝ N x v⟫ = 0 := by
  have he : (fun y => ⟪N y,N y⟫) =ᶠ[𝓝 x] fun _ => 1 :=
    (B.near hx).mono fun _ h => by simp [h]
  have hd := ((B.smooth hx).differentiableAt (by simp)).hasFDerivAt
  have ha := (hd.inner ℝ hd).fderiv
  rw [he.fderiv_eq, fderiv_fun_const] at ha
  have hv := DFunLike.congr_fun ha v
  simp [fderivInnerCLM_apply,real_inner_comm (fderiv ℝ N x v)] at hv
  rw [real_inner_comm]
  linarith only [hv]

theorem Embedded.project_smooth (B : Embedded S N) (hx : x ∈ S) (v : E3) :
    ContDiffAt ℝ ∞ (fun y => project N y v) x := by
  have hn := B.smooth hx
  exact contDiffAt_const.sub ((contDiffAt_const.inner ℝ hn).smul hn)

theorem Embedded.H_smooth (B : Embedded S N) (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (H N) x := by
  have hn : ContDiffAt ℝ ∞ (fderiv ℝ N) x := (B.smooth hx).fderiv_right (by simp)
  exact ContDiffAt.sum fun _ _ =>
    contDiffAt_const.inner ℝ (hn.clm_apply (B.project_smooth hx _))

theorem Embedded.gauss_smooth (B : Embedded S N) (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (gauss N) x := by
  have hn : ContDiffAt ℝ ∞ (fderiv ℝ N) x := (B.smooth hx).fderiv_right (by simp)
  have he (i j) : ContDiffAt ℝ ∞
      (fun y => ⟪ev i,fderiv ℝ N y (project N y (ev j))⟫) x :=
    contDiffAt_const.inner ℝ (hn.clm_apply (B.project_smooth hx _))
  exact (((B.H_smooth hx).pow 2).sub (ContDiffAt.sum fun i _ =>
    ContDiffAt.sum fun j _ => (he i j).mul (he j i))).div_const _

theorem project_sum (N : E3 → E3) (x v : E3) :
    ∑ i, v i • project N x (ev i) = project N x v := by
  simp only [project,smul_sub,Finset.sum_sub_distrib,smul_smul,
    ← Finset.sum_smul,ev_sum,ev_left]
  rw [dot]

theorem project_sum_normal (hn : ‖N x‖ = 1) :
    ∑ i, N x i • project N x (ev i) = 0 := by
  rw [project_sum]
  simp [project,hn]

theorem project_trace (hn : ‖N x‖ = 1) :
    ∑ i, ‖project N x (ev i)‖^2 = 2 := by
  have he := dot (N x) (N x)
  rw [real_inner_self_eq_norm_sq,hn] at he
  simp only [project_sq hn,ev_norm,ev_left,Finset.sum_sub_distrib,sq,← he]
  norm_num

theorem project_pair (hn : ‖N x‖ = 1) (v : E3) :
    ∑ i, ⟪project N x (ev i),v⟫^2 = ‖v‖^2 - ⟪v,N x⟫^2 := by
  simp only [project_dot N x _ v,ev_left,sq,← dot,real_inner_self_eq_norm_sq]
  simpa only [sq] using project_sq hn v

theorem Embedded.project_deriv (B : Embedded S N) (hx : x ∈ S) (v w : E3) :
    fderiv ℝ (fun y => project N y v) x w =
      -(⟪v,fderiv ℝ N x w⟫ • N x) - ⟪v,N x⟫ • fderiv ℝ N x w := by
  have hn := ((B.smooth hx).differentiableAt (by simp)).hasFDerivAt
  have hv := hasFDerivAt_const (𝕜 := ℝ) v x
  have he := (hv.sub (((hv.inner ℝ hn)).smul hn)).fderiv
  change fderiv ℝ ((fun _ : E3 => v) - (fun y => ⟪v,N y⟫) • N) x w = _
  rw [he]
  simp [fderivInnerCLM_apply]
  abel

theorem Embedded.acceleration (B : Embedded S N) (hx : x ∈ S) :
    ∑ i, fderiv ℝ (fun y => project N y (ev i)) x (project N x (ev i)) =
      -(H N x • N x) := by
  have he := congrArg (fderiv ℝ N x) (project_sum_normal (B.unit hx))
  simp only [map_sum,map_smul,map_zero] at he
  simp only [B.project_deriv hx, Finset.sum_sub_distrib,Finset.sum_neg_distrib,ev_left,
    ← Finset.sum_smul,H,he,sub_zero]

theorem Embedded.laplace_trace (B : Embedded S N) (hx : x ∈ S) (hf : ContDiffAt ℝ 2 f x) :
    laplace N f x = (∑ i, fderiv ℝ (fderiv ℝ f) x (project N x (ev i))
      (project N x (ev i))) - H N x * fderiv ℝ f x (N x) := by
  have hg := ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt
  have he (i) : fderiv ℝ (fun y => fderiv ℝ f y (project N y (ev i))) x
      (project N x (ev i)) = fderiv ℝ (fderiv ℝ f) x (project N x (ev i)) (project N x (ev i)) +
        fderiv ℝ f x (fderiv ℝ (fun y => project N y (ev i)) x (project N x (ev i))) := by
    have hp := ((B.project_smooth hx (ev i)).differentiableAt (by simp)).hasFDerivAt
    rw [(hg.clm_apply hp).fderiv]
    simp [add_comm]
  simp only [Surface.laplace,he,Finset.sum_add_distrib,← map_sum,
    B.acceleration hx,map_neg,map_smul,smul_eq_mul,sub_eq_add_neg]

theorem Embedded.project_linear (B : Embedded S N) (hx : x ∈ S) (v w : E3) :
    ∑ i, ⟪project N x (ev i),v⟫ * ⟪project N x (ev i),w⟫ = ⟪project N x v,w⟫ := by
  simp only [project_dot N x (ev _),ev_left,← dot]
  rw [show project N x w = w - ⟪w,N x⟫ • N x from rfl,inner_sub_right,
    real_inner_smul_right,project_normal (B.unit hx),mul_zero,sub_zero]

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
