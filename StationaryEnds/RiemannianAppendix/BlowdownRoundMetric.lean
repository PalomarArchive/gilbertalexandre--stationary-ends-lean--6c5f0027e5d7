module

public import StationaryEnds.RiemannianAppendix.BlowdownRoundChart

/-!
# The Gauss identity of the round charts

The derivative of the angular rotation is normal to the radius. This
gives the radial decomposition everywhere and the area factor at the
center of every disk.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Round

def H (x : Round) (t : ℝ) := scaledPullback (fun _ => flatMetric) t⁻¹ (chart x)

lemma H_smooth (x : Round) (t : ℝ) : ContDiff ℝ ∞ (H x t) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    smooth_pullback contDiff_const (chart_smooth x ∞).contDiffAt

lemma H_apply (x : Round) (t : ℝ) (u v w : E3) :
    H x t u v w = t^2 * ⟪fderiv ℝ (chart x) u v,fderiv ℝ (chart x) u w⟫ := by
  rw [H,scaledPullback_apply,inv_pow,inv_inv,flatMetric_apply]

lemma H_origin (x : Round) (t : ℝ) (v w : E3) :
    H x t 0 v w = t^2 * ⟪v,w⟫ := by
  rw [H_apply,(chart_deriv x).fderiv]
  exact congrArg (t^2 * ·) ((frameAt x).inner_map_map v w)

lemma H_density (x : Round) {t : ℝ} (ht : 0 < t) :
    density (H x t 0) = t^3 := by
  have he : gram (H x t 0) = (t^2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← gram_flat]
    ext i j
    exact H_origin x t _ _
  rw [density,he,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]
  change √((t^2)^3) = t^3
  rw [show (t^2)^3 = (t^3)^2 by ring,Real.sqrt_sq (by positivity)]

lemma rot_normal (x : Round) (w z : Plane) :
    ⟪rotate x w,fderiv ℝ (rotate x) w z⟫ = 0 := by
  have h := ((rotate_smooth x ∞).differentiable (by simp) w).hasFDerivAt.norm_sq
  simp only [rotate_unit,one_pow] at h
  have he := h.unique (hasFDerivAt_const (1:ℝ) w)
  have hv := congrArg (fun f : Plane →L[ℝ] ℝ => f z) he
  simp at hv
  exact hv

lemma chart_velocity (x : Round) (u v : E3) :
    fderiv ℝ (chart x) u v = radius v • rotate x (angularPart u) +
      (1+radius u) • fderiv ℝ (rotate x) (angularPart u) (angularPart v) := by
  have h := ((rotate_smooth x ∞).differentiable (by simp) (angularPart u)).hasFDerivAt
  have h₁ := radius.hasFDerivAt (x := u) |>.const_add 1
  have h₂ := h.comp u angularPart.hasFDerivAt
  have h₃ := (h₁.smul h₂).fderiv
  unfold chart
  change fderiv ℝ ((fun u => 1+radius u) • (rotate x ∘ angularPart)) u v = _
  rw [h₃]
  simp [add_comm]

lemma H_gauss (x : Round) (t : ℝ) (u v : E3) :
    H x t u v v = (t * (split v).1)^2 + H x t u (transverse v) (transverse v) := by
  have hr : radius (transverse v) = 0 := by simp [radius,transverse]
  have ha : angularPart (transverse v) = angularPart v := by simp [angularPart,transverse]
  rw [H_apply,H_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    chart_velocity,chart_velocity,hr,ha,zero_smul,zero_add,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,rot_normal,
    norm_smul,rotate_unit,Real.norm_eq_abs,mul_one,sq_abs]
  change t^2 * ((split v).1^2 + _ + _) = _
  ring

def dil (S : ℝ) (z : ℝ × Round) : E3 := S • z.1 • z.2.val

lemma dil_norm {S : ℝ} (hS : 0 < S) {z : ℝ × Round} (hz : z.1 ∈ band) :
    ‖dil S z‖ = S * z.1 := by
  rw [dil,norm_smul_of_nonneg hS.le,norm_smul_of_nonneg (band_pos hz).le,
    z.2.unit,mul_one]

lemma dil_inj {S : ℝ} (hS : 0 < S) :
    InjOn (dil S) (radii ×ˢ (univ : Set Round)) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩ ⟨u,y⟩ ⟨hu,_⟩ he
  have hn := congrArg norm he
  rw [dil_norm hS (radii_subset ht),dil_norm hS (radii_subset hu)] at hn
  obtain rfl : t = u := mul_left_cancel₀ hS.ne' hn
  have ht' : 0 < t := band_pos (radii_subset ht)
  change S • t • x.val = S • t • y.val at he
  have hv := congrArg (fun u : E3 => t⁻¹ • S⁻¹ • u) he
  simp only [inv_smul_smul₀ hS.ne',inv_smul_smul₀ ht'.ne'] at hv
  rw [Round.ext hv]

lemma dil_disk (S t : ℝ) (x : Round) :
    dil S ∘ normalMap t (normalDisk x) = (S*t) • chart x := by
  funext u
  change S • (t*(1+radius u)) • rotate x (angularPart u) =
    (S*t) • (1+radius u) • rotate x (angularPart u)
  rw [mul_smul,mul_smul]

lemma dil_metric {S : ℝ} (hS : 0 < S) (t : ℝ) (x : Round) :
    scaledPullback (fun _ => flatMetric) S (dil S ∘ normalMap t (normalDisk x)) =
      H x t := by
  rw [dil_disk]
  funext u
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [scaledPullback_apply,H_apply,flatMetric_apply,fderiv_const_smul_field,
    Pi.smul_apply]
  rw [smul_apply,smul_apply,
    real_inner_smul_left,real_inner_smul_right]
  field_simp

end Round

end StationaryEnds.RiemannianAppendix.Blowdown
