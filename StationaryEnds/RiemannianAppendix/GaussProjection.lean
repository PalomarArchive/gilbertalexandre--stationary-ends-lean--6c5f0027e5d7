module

public import StationaryEnds.RiemannianAppendix.AdaptedFrame

/-!
# Gauss equation for a regular level surface

The connection on the tangent planes is orthogonal projection of the
ambient connection. Extend a tangent vector by projecting the constant
ambient vector. Commuting the projected derivatives gives the intrinsic
curvature. The two normal terms left by projection yield the determinant
of the tangential Hessian divided by the squared gradient length.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {f : E3 → ℝ} {V : E3 → E3} {x : E3}

def covAlong (V : E3 → E3) (u : E3) (x : E3) := C.covD V x u

theorem covAlong_smooth (hV : ContDiffAt ℝ ∞ V x) (u : E3) :
    ContDiffAt ℝ ∞ (C.covAlong V u) x := by
  have he : C.covAlong V u = fun y => fderiv ℝ V y u + C.Γ y u (V y) :=
    funext fun _ => C.covD_apply _ _ _
  rw [he]
  exact ((hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add
    ((C.smoothΓ.contDiffAt.clm_apply contDiffAt_const).clm_apply hV)


theorem covAlong_deriv (hV : ContDiffAt ℝ ∞ V x) (u v : E3) :
    fderiv ℝ (C.covAlong V v) x u = fderiv ℝ (fderiv ℝ V) x u v +
      (fderiv ℝ C.Γ x u v (V x) + C.Γ x v (fderiv ℝ V x u)) := by
  have hd := along_at ((C.covAlong_smooth hV v).differentiableAt (by simp)) u
  have hh := (along_at ((hV.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) u).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  have hΓ := ((along (C.smoothΓ.differentiable (by simp)) x u).clm_apply
    (hasDerivAt_const (0:ℝ) v)).clm_apply (along_at (hV.differentiableAt (by simp)) u)
  simp only [zero_smul,add_zero,map_zero] at hh hΓ
  exact hd.unique ((hh.fun_add hΓ).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => C.covD_apply _ _ _))

theorem covAlong_commute (hV : ContDiffAt ℝ ∞ V x) (u v : E3) :
    C.covD (C.covAlong V v) x u - C.covD (C.covAlong V u) x v =
      C.curvature x u v (V x) := by
  rw [C.covD_apply,C.covD_apply,C.covAlong_deriv hV,C.covAlong_deriv hV,
    hV.isSymmSndFDerivAt (by simp) u v]
  simp only [covAlong,C.covD_apply,map_add,curvature]
  abel

def project (f : E3 → ℝ) (x u : E3) :=
  u - fderiv ℝ f x u • C.normalized f x

def tangent (f : E3 → ℝ) (V : E3 → E3) (x : E3) := C.project f x (V x)

def surfaceD (f : E3 → ℝ) (V : E3 → E3) (u : E3) := C.tangent f (C.covAlong V u)

def surfaceCurvature (f : E3 → ℝ) (x u v z : E3) :=
  let Z := C.tangent f (fun _ => z)
  C.surfaceD f (C.surfaceD f Z v) u x - C.surfaceD f (C.surfaceD f Z u) v x

variable (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)

theorem projected_tangent (hp : 0 < C.gradientSq f x) (u : E3) :
    fderiv ℝ f x (C.project f x u) = 0 := by
  rw [project,map_sub,map_smul,C.normalized_speed hp,smul_eq_mul,mul_one,sub_self]

theorem project_eq {u : E3} (hu : fderiv ℝ f x u = 0) : C.project f x u = u := by
  rw [project,hu,zero_smul,sub_zero]

theorem normalized_perp {u : E3} (hu : fderiv ℝ f x u = 0) :
    g x (C.normalized f x) u = 0 := by
  rw [normalized,map_smul,smul_apply,C.gradient_pair,hu,smul_zero]

theorem project_pair {u : E3} (hu : fderiv ℝ f x u = 0) (v : E3) :
    g x (C.project f x v) u = g x v u := by
  rw [project,map_sub,sub_apply,map_smul,smul_apply,C.normalized_perp hu,smul_zero,sub_zero]

def pairing (f : E3 → ℝ) (V : E3 → E3) (x : E3) := fderiv ℝ f x (V x)

theorem pairing_smooth (hf : ContDiffAt ℝ ∞ f x) (hV : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (pairing f V) x :=
  (hf.fderiv_right (by simp)).clm_apply hV

include hf

theorem pairing_deriv (hV : ContDiffAt ℝ ∞ V x) (u : E3) :
    fderiv ℝ (pairing f V) x u =
      C.hessian f x u (V x) + fderiv ℝ f x (C.covAlong V u x) := by
  have hd := along_at ((pairing_smooth hf hV).differentiableAt (by simp)) u
  have he := (along_at ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) u).clm_apply
    (along_at (hV.differentiableAt (by simp)) u)
  simp only [zero_smul,add_zero] at he
  rw [hd.unique he,C.hessian_eq hf,covAlong,C.covD_apply,map_add]
  ring

include hp
theorem tangent_smooth (hV : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (C.tangent f V) x :=
  hV.sub ((pairing_smooth hf hV).smul (C.normalized_smooth hf hp))

theorem tangent_deriv (hV : ContDiffAt ℝ ∞ V x) (u : E3) :
    C.covAlong (C.tangent f V) u x = C.covAlong V u x -
      (pairing f V x • C.covAlong (C.normalized f) u x +
      fderiv ℝ (pairing f V) x u • C.normalized f x) := by
  have hn := C.normalized_smooth hf hp
  have hd := along_at ((C.tangent_smooth hf hp hV).differentiableAt (by simp)) u
  have he := (along_at (hV.differentiableAt (by simp)) u).sub
    ((along_at ((pairing_smooth hf hV).differentiableAt (by simp)) u).smul
      (along_at (hn.differentiableAt (by simp)) u))
  simp only [zero_smul,add_zero] at he
  have hraw := hd.unique he
  unfold covAlong
  rw [C.covD_apply,hraw,C.covD_apply,C.covD_apply]
  simp only [tangent,project,pairing,map_sub,map_smul,smul_add]
  abel

theorem tangent_deriv_pair (hV : ContDiffAt ℝ ∞ V x)
    {z : E3} (hz : fderiv ℝ f x z = 0) (u : E3) :
    g x (C.covAlong (C.tangent f V) u x) z =
      g x (C.covAlong V u x) z -
        pairing f V x * (C.hessian f x u z / C.gradientSq f x) := by
  rw [C.tangent_deriv hf hp hV,map_sub,sub_apply,map_add,add_apply,map_smul,map_smul,
    smul_apply,smul_apply,C.normalized_perp hz,smul_zero,add_zero,covAlong,covAlong,
    C.normalized_pair hf hp,C.gradient_pair,hz,mul_zero,zero_div,sub_zero,smul_eq_mul]

theorem second_fundamental (hV : ContDiffAt ℝ ∞ V x) (u : E3) :
    pairing f (C.covAlong (C.tangent f V) u) x =
      -C.hessian f x u (C.tangent f V x) := by
  have hq : ∀ᶠ y in 𝓝 x, 0 < C.gradientSq f y :=
    (C.gradientSq_smooth hf).continuousAt (lt_mem_nhds hp)
  have he : pairing f (C.tangent f V) =ᶠ[𝓝 x] fun _ => 0 :=
    hq.mono fun _ h => C.projected_tangent h _
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const_apply] at hd
  have h := C.pairing_deriv hf (C.tangent_smooth hf hp hV) u
  rw [hd,zero_apply] at h
  unfold pairing
  exact eq_neg_of_add_eq_zero_right h.symm

theorem surface_second_pair (hV : ContDiffAt ℝ ∞ V x)
    {z : E3} (hz : fderiv ℝ f x z = 0) (u v : E3) :
    g x (C.surfaceD f (C.surfaceD f (C.tangent f V) v) u x) z =
      g x (C.covAlong (C.covAlong (C.tangent f V) v) u x) z +
        C.hessian f x v (C.tangent f V x) * (C.hessian f x u z / C.gradientSq f x) := by
  change g x (C.project f x (C.covAlong (C.tangent f
    (C.covAlong (C.tangent f V) v)) u x)) z = _
  rw [C.project_pair hz,C.tangent_deriv_pair hf hp
    (C.covAlong_smooth (C.tangent_smooth hf hp hV) v) hz,C.second_fundamental hf hp hV]
  ring

theorem gauss {z w : E3} (hz : fderiv ℝ f x z = 0) (hw : fderiv ℝ f x w = 0)
    (u v : E3) :
    g x (C.surfaceCurvature f x u v w) z =
      g x (C.curvature x u v w) z +
        (C.hessian f x v w * C.hessian f x u z -
          C.hessian f x u w * C.hessian f x v z) / C.gradientSq f x := by
  have hc : ContDiffAt ℝ ∞ (fun _ : E3 => w) x := contDiffAt_const
  have he := C.covAlong_commute (C.tangent_smooth hf hp hc) u v
  have hx : C.tangent f (fun _ => w) x = w := C.project_eq hw
  rw [hx] at he
  dsimp only [surfaceCurvature]
  rw [map_sub,sub_apply,C.surface_second_pair hf hp hc hz,
    C.surface_second_pair hf hp hc hz,hx,← he,map_sub,sub_apply]
  simp only [covAlong]
  ring

theorem intrinsic_level :
    g x (C.surfaceCurvature f x (C.axis f x 0) (C.axis f x 1) (C.axis f x 1))
        (C.axis f x 0) = C.levelCurvature f x := by
  rw [C.gauss hf hp (C.axis_tangent f x (by decide : (0:Fin 3) ≠ 2))
    (C.axis_tangent f x (by decide : (1:Fin 3) ≠ 2)),levelCurvature,sectionCurvature,
    components,components,components,C.hessian_symm hf (C.axis f x 1) (C.axis f x 0)]
  ring

end MetricConnection

end StationaryEnds.RiemannianAppendix
