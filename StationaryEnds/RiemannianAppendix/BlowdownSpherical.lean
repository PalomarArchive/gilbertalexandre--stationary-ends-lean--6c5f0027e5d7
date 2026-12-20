module

public import StationaryEnds.RiemannianAppendix.BlowdownLink

/-!
# Polar frames of Euclidean three-space

The spherical parametrization used in the NUT flux calculation also
gives coordinates for the metric cone. The formulas below keep the
singular azimuthal vector unnormalized until the interior computation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

lemma azimuth {x y r : ℝ} (hr : 0 ≤ r) (hc : x ^ 2 + y ^ 2 = r ^ 2) :
    ∃ φ ∈ Icc 0 (2*π), x = r * cos φ ∧ y = r * sin φ := by
  rcases hr.eq_or_lt with rfl | hp
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨0,⟨le_rfl,by positivity⟩,by simp [hx],by simp [hy]⟩
  let θ := arccos (x/r)
  have hxl : -1 ≤ x/r := (le_div_iff₀ hp).mpr (by nlinarith [sq_nonneg y])
  have hxu : x/r ≤ 1 := (div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg y])
  have hl : 0 ≤ θ := arccos_nonneg _
  have hu : θ ≤ π := arccos_le_pi _
  have hd : x = r * cos θ := by
    rw [cos_arccos hxl hxu]
    field_simp
  have hy : y ^ 2 = (r * sin θ)^2 := by
    rw [hd] at hc
    linear_combination hc - r^2 * sin_sq_add_cos_sq θ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
  · exact ⟨θ,⟨hl,by linarith [pi_pos]⟩,hd,h⟩
  · exact ⟨2*π-θ,⟨by linarith [pi_pos],by linarith⟩,
      by rwa [cos_two_pi_sub],by rwa [sin_two_pi_sub,mul_neg]⟩

lemma norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [Real.norm_eq_abs,sq_abs]

lemma spherical_representation (x : E3) (hr : 0 < ‖x‖) :
    ∃ θ ∈ Icc 0 π, ∃ φ ∈ Icc 0 (2*π), x = sph ‖x‖ θ φ := by
  let r := ‖x‖
  let θ := arccos (x 2 / r)
  have hr' : 0 < r := hr
  have he : r^2 = x 0^2 + x 1^2 + x 2^2 := norm_sq x
  have hxl : -1 ≤ x 2 / r :=
    (le_div_iff₀ hr').mpr (by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)])
  have hxu : x 2 / r ≤ 1 :=
    (div_le_iff₀ hr').mpr (by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)])
  have hl : 0 ≤ θ := arccos_nonneg _
  have hu : θ ≤ π := arccos_le_pi _
  have hz : x 2 = r * cos θ := by
    unfold θ
    rw [cos_arccos hxl hxu]
    field_simp
  have hxy : x 0 ^ 2 + x 1 ^ 2 = (r * sin θ)^2 := by
    rw [hz] at he
    linear_combination -he - r^2 * sin_sq_add_cos_sq θ
  obtain ⟨φ,hφ,hx,hy⟩ := azimuth (mul_nonneg hr'.le (sin_nonneg_of_nonneg_of_le_pi hl hu)) hxy
  refine ⟨θ,⟨hl,hu⟩,φ,hφ,?_⟩
  ext i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,sph,sv_apply_zero,
    sv_apply_one,sv_apply_two,← mul_assoc]
  · exact hx
  · exact hy
  · exact hz

def frame (θ φ a b c : ℝ) : E3 :=
  a • sph 1 θ φ + b • sphT 1 θ φ + c • sphP 1 θ φ

lemma norm_frame (θ φ a b c : ℝ) :
    ‖frame θ φ a b c‖ ^ 2 = a ^ 2 + b ^ 2 + (c * sin θ)^2 := by
  simp only [norm_sq,frame,sph,sphT,sphP,PiLp.add_apply,PiLp.smul_apply,
    sv_apply_zero,sv_apply_one,sv_apply_two,smul_eq_mul,one_mul]
  linear_combination ((a * sin θ + b * cos θ)^2 + (c * sin θ)^2) * sin_sq_add_cos_sq φ +
    (a^2 + b^2) * sin_sq_add_cos_sq θ

theorem frame_surjective {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) (v : E3) :
    ∃ a b c : ℝ, v = frame θ φ a b c := by
  let x := v 0 * cos φ + v 1 * sin φ
  let a := x * sin θ + v 2 * cos θ
  let b := x * cos θ - v 2 * sin θ
  let c := (-v 0 * sin φ + v 1 * cos φ) / sin θ
  have hab : a * sin θ + b * cos θ = x := by
    unfold a b
    linear_combination x * sin_sq_add_cos_sq θ
  have hz : a * cos θ + b * -sin θ = v 2 := by
    unfold a b
    linear_combination v 2 * sin_sq_add_cos_sq θ
  have hc : c * sin θ = -v 0 * sin φ + v 1 * cos φ :=
    div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  refine ⟨a,b,c,?_⟩
  ext i
  fin_cases i <;> simp [frame,sph,sphT,sphP]
  · unfold x at hab
    linear_combination -cos φ * hab + sin φ * hc - v 0 * sin_sq_add_cos_sq φ
  · unfold x at hab
    linear_combination -sin φ * hab - cos φ * hc - v 1 * sin_sq_add_cos_sq φ
  · linarith

end StationaryEnds.RiemannianAppendix.Blowdown
