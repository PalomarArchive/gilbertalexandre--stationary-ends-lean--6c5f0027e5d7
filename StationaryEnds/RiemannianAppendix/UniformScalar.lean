module

public import StationaryEnds.RiemannianAppendix.ScalarControl

/-!
# Approximation with a prescribed resolution and uniform chart bounds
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

omit [BorelSpace X] in
/-- One reference scale works for the entire exterior. Both the scalar and
the approximation may depend on the chosen center of a distance function. -/
theorem uniform_scalar {J : CurvatureTower C} {r₀ σ t M L : ℝ}
    (hd : J.Decay Φ o r₀) (h : Physical μ Φ g)
    (hσ : 0 < σ) (hL : 0 < L) (ht : 0 < t) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ f : X → ℝ,
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ M) →
      (∀ x y, dist (f x) (f y) ≤ L/R * dist x y) →
      ∃ u : X → ℝ, (∀ x, |u x - f x| ≤ t) ∧ ScalarControl C Φ o σ R a B u := by
  obtain ⟨η,hη⟩ := tolerance
  obtain ⟨a₀,ha₀,ha₀',D,_,hj⟩ :=
    hd.charts h (B := 10) (by norm_num) hσ hη.1.1
  refine ⟨a₀,ha₀,ha₀',fun a ha h₀ => ?_⟩
  let δ := min (a/8) (t/L)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K⟩ := Kernel.exists_kernel hδ
  obtain ⟨P⟩ := C.exists_endpoint h
  obtain ⟨E,hE,hb⟩ := uniform_inverse hη liftOrder (D (liftOrder + 2))
  have hc : 0 < (a^2)^3 * (9/10) := by positivity
  obtain ⟨B,hB,he⟩ := K.uniform_transition hc hE liftOrder
  let U := B * (M * volume.real region)
  refine ⟨max 1 U,le_max_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hj] with R hR hr f hf₀ hf₁ hf
  refine ⟨K.mollify P Φ R f,fun x => (K.close P h hR hδ hL.le hf x).trans ?_,?_⟩
  · rw [mul_comm L]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)
  have hfc : Continuous f := (LipschitzWith.of_dist_le_mul
    (K:=(L/R).toNNReal) (f:=f) (by
      intro p q
      rw [Real.coe_toNNReal _ (div_nonneg hL.le hR.le)]
      exact hf _ _)).continuous
  have aux (p : X) (hp : σ*R ≤ dist p o) (A : C.Exponential Φ p) :
      ∃ _ : Transition P R δ (chart A a R), ∀ x ∈ centers,
        JetAt liftOrder U (K.mollify P Φ R f ∘ Φ ∘ chart A a R) x := by
    have hq := hr a ha h₀ p hp A
    obtain ⟨L',hL'⟩ := hb P hR ha (h₀.trans ha₀') hδ (min_le_left _ _) _
      (chart_smooth A a R) (fun x hx => (hq x hx).1) (fun x hx => (hq x hx).2 _)
    exact ⟨L',K.scalar_jets hB hfc hf₀ hf₁ (chart_smooth A a R).continuous L' hR (he hL')⟩
  constructor
  · intro p hp
    obtain ⟨A⟩ := Exponential.nonempty h C p
    obtain ⟨L',hu⟩ := aux p hp A
    exact physical_smooth A L' fun x hx => (hu x hx).smooth.contDiffWithinAt
  intro p hp A x hx
  obtain ⟨_,hu⟩ := aux p hp A
  exact (hu x (centers_sub hx)).mono le_rfl (le_max_right _ _)

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
