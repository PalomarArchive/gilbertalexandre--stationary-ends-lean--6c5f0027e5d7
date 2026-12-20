module

public import StationaryEnds.RiemannianAppendix.KernelMollification

/-!
# Uniform local mollifiers for all bounded Lipschitz test functions
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open _root_.StationaryEnds.RiemannianAppendix.Lift
open Kernel
open scoped ContDiff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g}
  {a ε δ R D : ℝ} {p o : X} {P : Endpoint C} {k : ℕ}

namespace Kernel

variable {σ M L : ℝ} {f : X → ℝ}

structure ScalarControl (C : MetricConnection g) (Φ : E3 ≃ₜ X) (o : X)
    (σ R a M : ℝ) (f : X → ℝ) : Prop where
  smooth : ∀ p, σ*R ≤ dist p o → ContDiffAt ℝ ∞ (f ∘ Φ) (Φ.symm p)
  jets : ∀ p, σ*R ≤ dist p o → ∀ A : C.Exponential Φ p,
    ∀ x ∈ closedBall (0:E3) 2, JetAt liftOrder M (f ∘ Φ ∘ chart A a R) x

namespace ScalarControl

variable (u : ScalarControl C Φ o σ R a M f)

include u

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem value (hp : σ*R ≤ dist p o) (A : C.Exponential Φ p) : ‖f p‖ ≤ M := by
  have h := (u.jets _ hp A 0 (mem_closedBall_self (by norm_num))).value
  simpa only [Function.comp_apply,chart_zero] using h

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem chart_lip (hp : σ*R ≤ dist p o) (A : C.Exponential Φ p)
    {x y : E3} (hx : x ∈ closedBall (0:E3) 2) (hy : y ∈ closedBall (0:E3) 2) :
    dist (f (Φ (chart A a R x))) (f (Φ (chart A a R y))) ≤ M * dist x y := by
  let F := f ∘ Φ ∘ chart A a R
  have hd (z) (hz : z ∈ closedBall (0:E3) 2) :
      DifferentiableAt ℝ F z := (u.jets _ hp A z hz).smooth.differentiableAt (by simp)
  have hb (z) (hz : z ∈ closedBall (0:E3) 2) : ‖fderiv ℝ F z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one]
    exact (u.jets _ hp A z hz).bound 1 (by unfold liftOrder; omega)
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hd hb hy hx

omit [BorelSpace X] in
theorem lip (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (ha' : 0 < a) (hR : 0 < R) (hM : 0 ≤ M)
    {q : X} (hp : σ*R ≤ dist p o) (hq : σ*R ≤ dist q o) :
    dist (f p) (f q) ≤ 2*M/(a*R) * dist p q := by
  have h₀ := mul_pos ha' hR
  obtain ⟨A⟩ := Exponential.nonempty h C p
  obtain ⟨B⟩ := Exponential.nonempty h C q
  rcases le_total (a*R) (dist p q) with h₁|h₁
  · refine (dist_le_norm_add_norm _ _).trans ?_
    calc
      ‖f p‖ + ‖f q‖ ≤ 2*M := by linarith [u.value hp A,u.value hq B]
      _ = 2*M/(a*R) * (a*R) := (div_mul_cancel₀ _ h₀.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨v,hv,ht⟩ := A.reach (A.reaches h ha) q
  rw [dist_comm p q] at h₁ ⊢
  let y := (a*R)⁻¹ • v
  have hn : dist y 0 = (a*R)⁻¹ * dist q p := by
    rw [dist_zero_right,show y = (a*R)⁻¹ • v from rfl,norm_smul,
      Real.norm_of_nonneg (by positivity),← ht]
  have hy : y ∈ closedBall (0:E3) 2 := by
    rw [mem_closedBall,hn,inv_mul_le_iff₀ h₀]
    linarith
  have h₂ := u.chart_lip hp A hy (mem_closedBall_self (by norm_num))
  have he : Φ (chart A a R y) = q := by
    unfold chart y
    rw [smul_inv_smul₀ h₀.ne',hv]
  rw [he,chart_zero,hn] at h₂
  rw [dist_comm (f q) (f p)] at h₂
  refine h₂.trans ?_
  rw [div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end ScalarControl

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
