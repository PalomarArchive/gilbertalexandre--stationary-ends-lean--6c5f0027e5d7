module

public import StationaryEnds.RiemannianAppendix.IntrinsicComparison

/-!
# Null distance spheres and the shifted exterior volume ratio

Every distance sphere lies in the exponential image of a Euclidean
sphere. Critical values and the cut locus cause no ambiguity between
open and closed inner balls.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Φ : E3 ≃ₜ X} {g : E3 → Bil3}
variable {o : X} {r₀ : ℝ}

/-- The open-ball convention for the numerator in Appendix A. -/
def outerRatio (μ : Measure X) (o : X) (r₀ R : ℝ) :=
  μ.real (ball o R \ ball o r₀) / (R-r₀)^3

namespace Blowdown.Physical

variable (h : Physical μ Φ g) (ha : LengthApprox Φ g)
include h ha

theorem sphere_null (o : X) (r : ℝ) : μ (sphere o r) = 0 := by
  obtain ⟨A⟩ := MetricConnection.Exponential.nonempty h h.connection o
  have hs : sphere o r ⊆ Φ '' (A.F '' sphere 0 r) := by
    intro y hy
    obtain ⟨v,hv,he⟩ := A.reaches h ha y
    exact ⟨_,⟨v,mem_sphere_zero_iff_norm.mpr (he.symm.trans (mem_sphere.mp hy)),rfl⟩,hv⟩
  have hc := (isCompact_sphere (0:E3) r).image A.smooth.continuous
  have hn : volume (A.F '' sphere 0 r) = 0 := by
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (A.smooth.differentiable (by simp)).differentiableOn (Measure.addHaar_sphere volume _ _)
  refine measure_mono_null hs ?_
  have hh := h.vol _ hc
  rw [setIntegral_measure_zero _ hn] at hh
  exact (measureReal_eq_zero_iff (hc.image Φ.continuous).measure_lt_top.ne).mp hh

theorem balls_ae (o : X) (r : ℝ) : ball o r =ᵐ[μ] closedBall o r := by
  have hn : ∀ᵐ x ∂μ, x ∉ sphere o r := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using h.sphere_null ha o r
  filter_upwards [hn] with x hx
  have he : dist x o ≠ r := fun hn => hx (mem_sphere.mpr hn)
  exact mem_ball.trans (Iff.trans ⟨le_of_lt,fun hl => lt_of_le_of_ne hl he⟩ mem_closedBall.symm)

theorem ratio_eq (o : X) (r₀ : ℝ) : outerRatio μ o r₀ = excessRatio μ o r₀ := by
  funext R
  unfold outerRatio excessRatio
  congr 1
  apply measureReal_congr
  filter_upwards [h.balls_ae ha o r₀] with x hx
  exact and_congr Iff.rfl (not_congr hx)

variable [BorelSpace X]

theorem ratio_antitone (hric : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ h.connection.ricci y u)
    (hr : 0 ≤ r₀) : AntitoneOn (outerRatio μ o r₀) (Ioi r₀) := by
  rw [h.ratio_eq ha]
  exact (h.comparison_of_intrinsic ha hric hr).2.endNormals.ratio_antitone

end Blowdown.Physical

end StationaryEnds.RiemannianAppendix
