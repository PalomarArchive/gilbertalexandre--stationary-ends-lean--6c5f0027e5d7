module

public import StationaryEnds.Completeness.ExteriorConformal

/-!
# A smooth filling of the inner Schwarzschild end

The regularized radius equals the Euclidean norm outside a ball
and is positive everywhere. The two choices of lapse recapture
opposite signs of unit mass in the coordinate R = 1 + 1/r.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Sharpness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open Completion Completion.Coupled.Ernst
open scoped Matrix ENNReal


def cutoff : ContDiffBump (0 : E3) := ⟨1/2,1,by norm_num,by norm_num⟩

def radius (x : E3) := √(‖x‖ ^ 2 + (cutoff x : ℝ)^2)

lemma radius_aux (x : E3) : 0 < ‖x‖^2 + (cutoff x : ℝ)^2 := by
  by_cases hx : x = 0
  · rw [hx,cutoff.one_of_mem_closedBall (mem_closedBall_self cutoff.rIn_pos.le)]
    simp
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)

lemma radius_pos (x : E3) : 0 < radius x := Real.sqrt_pos.mpr (radius_aux x)

lemma norm_le_radius (x : E3) : ‖x‖ ≤ radius x := by
  exact (Real.sqrt_sq (norm_nonneg x)).ge.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

lemma radius_eq {x : E3} (hx : 1 ≤ ‖x‖) : radius x = ‖x‖ := by
  rw [radius,cutoff.zero_of_le_dist (by rwa [dist_zero_right]),sq (0:ℝ),mul_zero,add_zero,
    Real.sqrt_sq (norm_nonneg _)]

lemma radius_smooth : ContDiff ℝ ∞ radius := by
  have hf : ContDiff ℝ ∞ (fun x : E3 => ‖x‖^2 + (cutoff x : ℝ)^2) :=
    (contDiff_id.norm_sq ℝ).add (cutoff.contDiff.pow 2)
  exact hf.sqrt (fun x => (radius_aux x).ne')

def lapse (pos : Bool) (x : E3) := if pos then (1 + 2*radius x)⁻¹ else 1 + 2*radius x

lemma lapse_pos (pos : Bool) (x : E3) : 0 < lapse pos x := by
  have := radius_pos x
  cases pos <;> simp [lapse] <;> positivity

lemma lapse_smooth (pos : Bool) : ContDiff ℝ ∞ (lapse pos) := by
  have hs : ContDiff ℝ ∞ (fun x => 1 + 2*radius x) :=
    contDiff_const.add (contDiff_const.mul radius_smooth)
  cases pos
  · exact hs
  exact hs.inv (fun x => (lapse_pos false x).ne')

def filled (x : E3) : Bil3 :=
  (radius x ^ 4)⁻¹ • ((1 + 2*radius x) • flatMetric -
    (2/radius x) • (flatMetric x).smulRight (flatMetric x))

lemma filled_apply (x u w : E3) :
    filled x u w = (radius x ^ 4)⁻¹ *
      ((1 + 2*radius x) * ⟪u,w⟫ - (2/radius x) * (⟪x,u⟫ * ⟪x,w⟫)) := rfl

lemma filled_symm (x u w : E3) : filled x u w = filled x w u := by
  rw [filled_apply,filled_apply,real_inner_comm u w,mul_comm ⟪x,u⟫]

lemma filled_smooth : ContDiff ℝ ∞ filled := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [filled_apply]
  have hp (x : E3) := (radius_pos x).ne'
  exact ((radius_smooth.pow 4).inv (fun x => pow_ne_zero _ (hp x))).mul <|
    (((contDiff_const.add (contDiff_const.mul radius_smooth)).mul contDiff_const).sub <|
      (contDiff_const.div radius_smooth hp).mul
        ((contDiff_id.inner ℝ contDiff_const).mul (contDiff_id.inner ℝ contDiff_const)))

lemma filled_lower (x u : E3) : (radius x ^ 4)⁻¹ * ‖u‖^2 ≤ filled x u u := by
  rw [filled_apply,real_inner_self_eq_norm_sq]
  have hp := radius_pos x
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := (abs_real_inner_le_norm x u).trans
    (mul_le_mul_of_nonneg_right (norm_le_radius x) (norm_nonneg u))
  have hi := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at hi
  field_simp
  linarith

lemma filled_pos (x u : E3) (hu : u ≠ 0) : 0 < filled x u u :=
  lt_of_lt_of_le (mul_pos (inv_pos.mpr (pow_pos (radius_pos x) _))
    (sq_pos_of_pos (norm_pos_iff.mpr hu))) (filled_lower _ _)

def connection : MetricConnection filled :=
  leviCivita filled_smooth filled_symm filled_pos

lemma filled_radial {e : E3} (he : ‖e‖ = 1) {r : ℝ} (hr : 1 ≤ r) (a : ℝ) :
    filled (r • e) (a • e) (a • e) = (r^4)⁻¹ * a^2 := by
  have hp : 0 < r := by linarith
  have hh : ‖r • e‖ = r := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg hp.le]
  rw [filled_apply,radius_eq (hr.trans_eq hh.symm),hh]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,he,
    norm_smul,Real.norm_eq_abs,mul_one,sq_abs]
  field_simp
  ring

end StationaryEnds.Completeness.Sharpness
