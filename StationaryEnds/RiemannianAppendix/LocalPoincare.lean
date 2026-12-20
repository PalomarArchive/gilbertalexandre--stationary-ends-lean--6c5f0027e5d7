module

public import StationaryEnds.RiemannianAppendix.BallChain
public import StationaryEnds.RiemannianAppendix.BallSubcover

/-!
# A uniform ambient Poincaré estimate near any connected subset
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.Oscillation

variable {X : Type*} [MetricSpace X] {S V : Set X} {r D : ℝ} {B : Finset X}

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} {x y : X} {c m : ℝ}

variable {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g} {o : X}
  {R b r₀ : ℝ} {N : ℕ} {G : X → ℝ} {U : Set X}

/-- The estimate uses the integral of the upper gradient on a surrounding
neighborhood. No lower bound on volumes appears in the constant. -/
theorem local_to_global (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hric : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ C.ricci y u)
    (hr₀ : 0 ≤ r₀) (hc : ExteriorNormals μ o r₀)
    (hR : 0 < R) (hbig : 2*r₀ < R) (hb : 0 < b) (hb' : b ≤ 1/100)
    (hn : AnnularNet o R (b/2) N) (hS : IsConnected S)
    (hA : S ⊆ ball o (20*R) \ ball o R)
    (hV : ∀ z ∈ V, ∃ y ∈ S, dist z y ≤ b*R/2)
    (hU : ∀ x ∈ S, ball x (4*(b*R)) ⊆ U)
    (hk : IsCompact U) (hf : ContinuousOn f U) (hG : ContinuousOn G U)
    (hg : ∀ z, 0 ≤ G z)
    (hd : ∀ x ∈ S, ∀ z, Φ z ∈ ball x (3*(b*R)) →
      DifferentiableAt ℝ (f ∘ Φ) z ∧ ∀ v, |fderiv ℝ (f ∘ Φ) z v| ≤ G (Φ z) * √(g z v v)) :
    ∃ c : ℝ, (∫ z in V, |f z-c| ∂μ) ≤
      N * (17:ℝ)^N * (16*(b*R)*(∫ z in U, G z ∂μ)) := by
  obtain ⟨B,hB,h₁,h₂⟩ := subcover hS.nonempty hA hn
  have hr := mul_pos hb hR
  have hpos : 0 ≤ ∫ z in U, G z ∂μ := integral_nonneg hg
  have hy (x) (hx : x ∈ S) : R ≤ dist x o := le_of_not_gt fun hh => (hA hx).2 (mem_ball.mpr hh)
  refine chain hr (by positivity) hS hB h₁ h₂ hV ?_ ?_ ?_
  · intro x hx
    exact (hf.integrableOn_compact hk).mono_set
      ((ball_subset_ball (show b*R ≤ 4*(b*R) by linarith)).trans (hU x hx))
  · intro x hx
    have h' := hc.double_ball (by linarith : b/2 ≤ 1/100) hR hbig (hy x hx)
    rw [show 2*(b/2*R) = b*R by ring,show b/2*R = b*R/2 by ring] at h'
    have h'' := ENNReal.toReal_mono (by finiteness) h'
    simpa [Measure.real] using h''
  · intro x hx
    have he : ∀ y ∈ ball x (4*(b*R)), r₀ < dist y o := by
      intro y hy'
      linarith [hy x hx,mem_ball.mp hy',dist_triangle x y o,dist_comm y x,
        mul_le_mul_of_nonneg_right hb' hR.le]
    have hv : ball x (3*(b*R)) ⊆ U :=
      (ball_subset_ball (show 3*(b*R) ≤ 4*(b*R) by linarith)).trans (hU x hx)
    have h₃ := hG.mono (hU x hx)
    refine ⟨_,(SegmentPoincare.mean_estimate C h ha hric hr₀ hr he
      (hf.mono (hU x hx)) h₃ (fun y _ => hg y) (SegmentPoincare.upperGradient_of_deriv
        C h₃ (hd x hx))).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hG.integrableOn_compact hk)
      (Eventually.of_forall hg) (Eventually.of_forall hv)) (by positivity)

end Cut.Oscillation

end StationaryEnds.RiemannianAppendix
