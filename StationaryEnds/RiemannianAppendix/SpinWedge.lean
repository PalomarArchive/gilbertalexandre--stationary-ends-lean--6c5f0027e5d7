module

public import StationaryEnds.RiemannianAppendix.SpinForm
public import StationaryEnds.RiemannianAppendix.SpinCylinderCoordinates

/-!
# Boundary primitive of the moving angular field

Wedge the lifted phase differential with the angular connection.
The product extends through the return path, where its first factor
vanishes on a neighborhood.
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

open Degree hiding triple det3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {A : E → E → ℝ} {x : E} {n m : E → E3}

def wedge (f : E → ℝ) (A : E → E → ℝ) (x u v : E) :=
  fderiv ℝ f x u * A x v - fderiv ℝ f x v * A x u

def cyclic (W : E → E → E → ℝ) (x u v w : E) :=
  fderiv ℝ (fun y => W y v w) x u + fderiv ℝ (fun y => W y w u) x v +
    fderiv ℝ (fun y => W y u v) x w

def curl (A : E → E → ℝ) (x u v : E) :=
  fderiv ℝ (fun y => A y v) x u - fderiv ℝ (fun y => A y u) x v

lemma alpha_smooth (hn : ContDiffAt ℝ 1 n x) (hm : ContDiffAt ℝ 2 m x) (v : E) :
    ContDiffAt ℝ 1 (fun y => alpha n m y v) x := by
  have hc := (smooth_cross.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).contDiffAt.comp x
    (hn.prodMk (hm.of_le (by norm_num)))
  exact hc.inner ℝ ((hm.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const)

lemma wedge_derivative (hf : ContDiffAt ℝ 2 f x)
    (hA : ∀ v, DifferentiableAt ℝ (fun y => A y v) x) (u v w : E) :
    cyclic (wedge f A) x u v w = -(fderiv ℝ f x u * curl A x v w +
      fderiv ℝ f x v * curl A x w u + fderiv ℝ f x w * curl A x u v) := by
  have hh := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have hd (p : E) : DifferentiableAt ℝ (fun y => fderiv ℝ f y p) x :=
    hh.clm_apply (differentiableAt_const _)
  have hs := (hf.isSymmSndFDerivAt (by norm_num)).eq
  have ht (p q) : DifferentiableAt ℝ (fun y => fderiv ℝ f y p * A y q) x :=
    (hd p).mul (hA q)
  simp only [cyclic,wedge,curl,fderiv_fun_sub (ht _ _) (ht _ _),
    fderiv_fun_mul (hd _) (hA _),fderiv_clm_apply hh (differentiableAt_const _),
    sub_apply,add_apply,smul_apply,
    fderiv_const_apply,ContinuousLinearMap.comp_apply,zero_apply,
    map_zero,zero_add,ContinuousLinearMap.flip_apply,smul_eq_mul,hs v u,hs w u,hs w v]
  ring

lemma wedge_smooth (hf : ContDiffAt ℝ 2 f x)
    (hA : ∀ v, ContDiffAt ℝ 1 (fun y => A y v) x) (u v : E) :
    ContDiffAt ℝ 1 (fun y => wedge f A y u v) x := by
  have hd (w : E) : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y w) x :=
    (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  exact ((hd u).mul (hA v)).sub ((hd v).mul (hA u))

lemma wedge_alternating (f : E3 → ℝ) (n m : E3 → E3) (x : E3) :
    Alternating (wedge f (alpha n m) x) := by
  apply alternating_of
  · intro u v w; simp [wedge,alpha,inner_add_right]; ring
  · intro r u v; simp [wedge,alpha,inner_smul_right]; ring
  · intro u v; unfold wedge; ring

lemma Ramp.support (R : Ramp) (hf : ContinuousAt f x) :
    R.active (f x) ∨ ∀ᶠ y in 𝓝 x, fderiv ℝ (R.degree ∘ f) y = 0 := by
  rcases R.cases (f x) with ⟨θ,_,ha,_⟩ | ⟨θ,_,he⟩
  · exact .inl ha.self_of_nhds.1
  refine .inr ?_
  have h : (R.degree ∘ f) =ᶠ[𝓝 x] fun _ => R.degree (f x) :=
    (hf.eventually he).mono fun _ h => h.1
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [hy.fderiv_eq]
  simp

lemma Ramp.wedge_smooth (R : Ramp) (hf : ContDiffAt ℝ 2 f x)
    (hA : R.active (f x) → ∀ v, ContDiffAt ℝ 1 (fun y => A y v) x) (u v : E) :
    ContDiffAt ℝ 1 (fun y => wedge (R.degree ∘ f) A y u v) x := by
  rcases R.support hf.continuousAt with ha | he
  · exact Spin.wedge_smooth
      ((R.degree_smooth.of_le (by simp)).contDiffAt.comp x hf) (hA ha) u v
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  simp [wedge,hy]

theorem Ramp.jac_cyclic (R : Ramp) (hf : ContDiffAt ℝ 2 f x)
    (hn : R.active (f x) → ContDiffAt ℝ 1 n x)
    (hm : R.active (f x) → ContDiffAt ℝ 2 m x)
    (hp : R.active (f x) → ∀ᶠ y in 𝓝 x, Pair (n y) (m y)) (u v w : E) :
    jacAt (fun y => R.code (f y) (n y)) x u v w =
      π/2 * cyclic (wedge (R.degree ∘ f) (alpha n m)) x u v w := by
  have hn' (h) := (hn h).differentiableAt (by simp)
  rw [R.code_jac (hf.differentiableAt (by norm_num)) hn' (fun h => (hp h).mono fun _ h => h.1)]
  congr 1
  rcases R.support hf.continuousAt with ha | he
  · have hd (v) := (alpha_smooth (hn ha) (hm ha) v).differentiableAt (by simp)
    rw [wedge_derivative ((R.degree_smooth.of_le (by simp)).contDiffAt.comp x hf) hd]
    simp only [wedgeArea,curl,alpha_curl (hn' ha) (hm ha) (hp ha)]
    ring
  have hd (u v : E) : (fun y => wedge (R.degree ∘ f) (alpha n m) y u v) =ᶠ[𝓝 x]
      fun _ => 0 := by
    filter_upwards [he] with y hy
    simp [wedge,hy]
  simp [wedgeArea,cyclic,(hd _ _).fderiv_eq,he.self_of_nhds]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
