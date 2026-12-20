module

public import StationaryEnds.RiemannianAppendix.BallTransfer

/-!
# Uniform integral control on a finite cover of a connected set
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

omit [ProperSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem sum_cover {f : X → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hi : ∀ x ∈ B, IntegrableOn f (ball x r) μ)
    (hs : ∀ z ∈ V, ∃ x ∈ B, z ∈ ball x r)
    (hh : ∀ x ∈ B, (∫ z in ball x r, f z ∂μ) ≤ D) :
    (∫ z in V, f z ∂μ) ≤ B.card * D := by
  classical
  let F (x : X) := (ball x r).indicator f
  have hF (x : X) (hx : x ∈ B) : Integrable (F x) μ :=
    (hi x hx).integrable_indicator measurableSet_ball
  have hp (x z : X) : 0 ≤ F x z := indicator_nonneg (fun z _ => hf z) _
  have hu : V ⊆ ⋃ x ∈ B, ball x r := by
    intro z hz
    obtain ⟨x,hx,hm⟩ := hs z hz
    exact mem_iUnion₂.mpr ⟨x,hx,hm⟩
  have hv : IntegrableOn f V μ := (integrableOn_finset_iUnion.mpr hi).mono_set hu
  have h₁ : Integrable (fun z => ∑ x ∈ B, F x z) μ :=
    integrable_finsetSum _ hF
  have h₂ : (∫ z in V, f z ∂μ) ≤ ∫ z in V, ∑ x ∈ B, F x z ∂μ := by
    refine integral_mono_ae hv h₁.integrableOn ?_
    have he : ∀ᵐ z ∂μ.restrict V, z ∈ ⋃ x ∈ B, ball x r :=
      (ae_restrict_of_ae_restrict_of_subset hu
        (ae_restrict_mem (MeasurableSet.biUnion (Finset.countable_toSet B)
          (fun x _ => measurableSet_ball))))
    filter_upwards [he] with z hz
    obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp hz
    have heq : f z = F x z := (indicator_of_mem hm f).symm
    exact heq.trans_le (Finset.single_le_sum (f := fun i => F i z) (fun i _ => hp i z) hx)
  refine h₂.trans ((setIntegral_le_integral h₁ (Eventually.of_forall fun z =>
    Finset.sum_nonneg fun i _ => hp i z)).trans ?_)
  rw [integral_finsetSum _ hF]
  refine (Finset.sum_le_sum (g := fun _ => D) fun x hx => ?_).trans (by simp)
  unfold F
  rw [integral_indicator measurableSet_ball]
  exact hh x hx

end Cut.Oscillation

end StationaryEnds.RiemannianAppendix
