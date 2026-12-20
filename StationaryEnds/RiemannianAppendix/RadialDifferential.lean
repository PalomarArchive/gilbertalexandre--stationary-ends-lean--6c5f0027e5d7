module

public import StationaryEnds.RiemannianAppendix.ExponentialGauss

/-!
# The radial differential is bounded by metric speed

In a normal neighbourhood, regularize the length of a radial vector by
adding a positive constant under the square root. The resulting smooth
function has derivative bounded along every lifted curve, even at the center.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} {C : MetricConnection g}

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {x : X}
include C in
theorem nonneg (x u : E3) : 0 ≤ g x u u := by
  by_cases h : u = 0
  · simp [h]
  exact (C.pos x u h).le

include C in
theorem cauchy (x u v : E3) : (g x u v)^2 ≤ g x u u * g x v v := by
  by_cases h : v = 0
  · simp [h]
  have hz := C.nonneg x (g x v v • u - g x u v • v)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,C.symm x v u] at hz
  apply le_of_mul_le_mul_left _ (C.pos x v h)
  nlinarith

namespace Exponential
variable (A : C.Exponential Φ x)

lemma differential (u v : E3) :
    ⟪v,u⟫ ^ 2 ≤ g (A.F u) (fderiv ℝ A.F u v) (fderiv ℝ A.F u v) * ‖u‖ ^ 2 := by
  have h : g (A.F u) (fderiv ℝ A.F u u) (fderiv ℝ A.F u u) = ‖u‖ ^ 2 := by
    rw [A.gauss,real_inner_self_eq_norm_sq]
  rw [← A.gauss,← h]
  exact C.cauchy _ _ _

theorem derivative_bound (u v : E3) {ε : ℝ} (hε : 0 < ε) :
    2 * ⟪u,v⟫ / (2 * √(‖u‖^2 + ε^2)) ≤
      √(g (A.F u) (fderiv ℝ A.F u v) (fderiv ℝ A.F u v)) := by
  have hp := C.nonneg (A.F u) (fderiv ℝ A.F u v)
  have hl := (A.differential u v).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ε)) hp)
  rw [div_le_iff₀ (by positivity),real_inner_comm v u]
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul hp] at hs
  linarith [le_abs_self ⟪v,u⟫]

theorem normal_near :
    ∃ B : E3 → E3, B (A.F 0) = 0 ∧ ∀ᶠ y in 𝓝 (A.F 0),
      DifferentiableAt ℝ B y ∧ (A.F ∘ B) =ᶠ[𝓝 y] id := by
  have hin : Function.Injective (fderiv ℝ A.F 0) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ A.F 0).toLinearMap)).mpr
      (frame_onto A.ortho)
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ A.F 0).toLinearMap hin).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ 1 A.F 0 := A.smooth.contDiffAt.of_le (by simp)
  have hd : HasFDerivAt A.F (L : E3 →L[ℝ] E3) 0 :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  let B := hf.localInverse hd one_ne_zero
  have hb : ContDiffAt ℝ 1 B (A.F 0) := hf.to_localInverse hd one_ne_zero
  have hi : (A.F ∘ B) =ᶠ[𝓝 (A.F 0)] id :=
    (hf.hasStrictFDerivAt hd one_ne_zero).eventually_right_inverse
  refine ⟨B,hf.localInverse_apply_image hd one_ne_zero,?_⟩
  filter_upwards [hb.eventually (by simp),hi.eventuallyEq_nhds] with y h₁ h₂
  exact ⟨h₁.differentiableAt one_ne_zero,h₂⟩

end Exponential

end MetricConnection
end StationaryEnds.RiemannianAppendix
