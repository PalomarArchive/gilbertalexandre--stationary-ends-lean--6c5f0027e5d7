module

public import StationaryEnds.RiemannianAppendix.JetResolvent

/-! # Elementary local operations on bounded jets -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric
open scoped ContDiff

namespace JetAt

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} {k : ℕ} {D : ℝ}

theorem constant (k : ℕ) (x : E) (v : F) : JetAt k ‖v‖ (fun _ => v) x := by
  refine ⟨contDiffAt_const,fun j _ => ?_⟩
  by_cases h : j = 0
  · rw [h,norm_iteratedFDeriv_zero]
  rw [iteratedFDeriv_const_of_ne h v]
  simp

theorem congr (h : JetAt k D f x) (he : g =ᶠ[𝓝 x] f) : JetAt k D g x := by
  refine ⟨h.smooth.congr_of_eventuallyEq he,fun j hj => ?_⟩
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
  exact h.bound _ hj

theorem smul (h : JetAt k D f x) (r : ℝ) : JetAt k (|r| * D) (r • f) x := by
  refine ⟨h.smooth.const_smul _, fun j hj => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (h.smooth.of_le (by simp)), norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.bound _ hj) (abs_nonneg _)

theorem add_const (h : JetAt k D f x) (a : F) :
    JetAt k (D + ‖a‖) (fun y => f y + a) x := h.sum (constant _ _ _)

theorem of_sub_const {a : F} (h : JetAt k D (fun y => f y - a) x) :
    JetAt k (D + ‖a‖) f x := by
  simpa only [sub_add_cancel] using h.add_const a

theorem deriv_of_sub_const {a : F} (h : JetAt (k+1) D (fun y => f y - a) x) :
    JetAt k D (fderiv ℝ f) x := by
  have he : fderiv ℝ (fun y => f y - a) = fderiv ℝ f := by
    ext z : 1
    exact fderiv_sub_const a
  rw [← he]
  exact h.deriv

theorem zero_of_vanishing (k : ℕ) (h : ∀ᶠ y in 𝓝 x, f y = 0) :
    JetAt k 0 f x := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 := h
  simpa only [norm_zero] using (constant k x (0:F)).congr he

end JetAt

end StationaryEnds.RiemannianAppendix
