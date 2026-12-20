module

public import StationaryEnds.RiemannianAppendix.PieceSamples
public import StationaryEnds.RiemannianAppendix.SmoothEvolution

/-!
# A smooth truncation with a Lipschitz bound uniform in the radius
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff NNReal

namespace Straighten

variable {r D B : ℝ} {k : ℕ}

structure TruncationAt (r D : ℝ) where
  F : E3 → E3
  smooth : ContDiff ℝ ∞ F
  fixes : EqOn F id (closedBall 0 r)
  range : ∀ x, F x ∈ closedBall 0 (2*r)
  lip : ∀ x y, dist (F x) (F y) ≤ D * dist x y

theorem unit_truncation : ∃ D : ℝ, 1 ≤ D ∧ Nonempty (TruncationAt 1 D) := by
  obtain ⟨χ, hs, hv, hc, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_ball (x := (0:E3)) (ε := 2)) isClosed_closedBall
    (closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
  have hk : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hc]
    exact (isCompact_closedBall (0:E3) 2).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hs' : ContDiff ℝ ∞ (χ • id) := hs.smul contDiff_id
  have hc' : HasCompactSupport (χ • id) := hk.smul_right
  obtain ⟨C, hC⟩ := (hs'.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc'.fderiv ℝ)
  refine ⟨max 1 C, le_max_left _ _,⟨χ • id,hs',fun x hx => ?_,fun x => ?_,?_⟩⟩
  · simp [(he x).mp hx]
  · have h₀ : χ x ∈ Icc (0:ℝ) 1 := hv (mem_range_self _)
    rw [mem_closedBall,dist_zero_right]
    change ‖χ x • x‖ ≤ 2*1
    rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg h₀.1]
    by_cases h : χ x = 0
    · simp [h]
    have hx : x ∈ Function.support χ := h
    rw [hc,mem_ball,dist_zero_right] at hx
    exact (mul_le_of_le_one_left (norm_nonneg _) h₀.2).trans (by linarith)
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_univ : Convex ℝ (univ : Set E3)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs'.differentiable (by simp) z)
    (fun z _ => (hC z).trans (le_max_right _ _)) (mem_univ _) (mem_univ _)

def TruncationAt.rescale (T : TruncationAt 1 D) (hr : 0 < r) : TruncationAt r D where
  F x := r • T.F (r⁻¹ • x)
  smooth := (T.smooth.comp (contDiff_id.const_smul _)).const_smul _
  fixes x hx := by
    have h : r⁻¹ • x ∈ closedBall (0:E3) 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hr,mul_one]
      simpa only [mem_closedBall,dist_zero_right] using hx
    change r • T.F (r⁻¹ • x) = x
    rw [T.fixes h,id,smul_inv_smul₀ hr.ne']
  range x := by
    have h := T.range (r⁻¹ • x)
    rw [mem_closedBall,dist_zero_right,mul_one] at h
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,mul_comm 2]
    exact mul_le_mul_of_nonneg_left h hr.le
  lip x y := by
    rw [dist_smul₀,Real.norm_of_nonneg hr.le]
    refine (mul_le_mul_of_nonneg_left (T.lip _ _) hr.le).trans (le_of_eq ?_)
    rw [dist_smul₀,Real.norm_of_nonneg (by positivity)]
    field_simp

end Straighten

end StationaryEnds.RiemannianAppendix.Cut
