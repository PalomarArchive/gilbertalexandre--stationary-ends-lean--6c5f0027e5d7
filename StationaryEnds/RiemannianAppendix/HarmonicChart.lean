module

public import StationaryEnds.RiemannianAppendix.AppendixAnnuli
public import StationaryEnds.RiemannianAppendix.PointedConvergence

/-!
# Uniform volume and a smooth global chart from the harmonic equations

The coupled orbit equations suffice for sharp volume convergence,
including moving centers. There is no hypothesis on a time section.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open Completion Completion.Coupled.Ernst
open scoped ContDiff

namespace Blowdown.Physical

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {v w : E3 → ℝ}
  (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
  (hv : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x)

include h ha hv

theorem harmonic_chart : Nonempty (FlatExterior g Φ o) := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  let : IsFiniteMeasureOnCompacts μ := h.finite_compacts
  let : μ.IsOpenPosMeasure := h.positive_open
  obtain ⟨r,⟨hn,_⟩,hr⟩ := ((h.comparison_of_harmonic ha o hv).and
    (eventually_ge_atTop 0)).exists
  have hj : LocalAnnuli μ Φ o (Jets g) := by
    intro a ha' k
    filter_upwards [h.harmonic_jets ha o hv a ha' k] with S hs
    intro p hp hp'
    obtain ⟨e,he,hres,hj⟩ := hs p hp hp'
    exact ⟨e,he,hres,hj.1⟩


  have ht := (h.harmonic_rescaled ha o hv).ratio
  obtain ⟨c,hf,hb,hj,he⟩ := global_flat_chart hj h.smooth hn hr (by positivity) ht
  exact ⟨⟨c,hf,hb,hj,he⟩⟩

theorem harmonic_volumes :
    TendstoUniformly (fun R : ℝ => fun p : X => μ.real (ball p R) / R^3)
      (fun _ => π*4/3) atTop := by
  obtain ⟨B⟩ := h.harmonic_chart ha (Φ 0) hv
  exact B.uniform_ball_ratio h ha

theorem harmonic_jets_and_volume :
    TendstoUniformly (fun R : ℝ => fun p : X => μ.real (ball p R) / R^3)
      (fun _ => π*4/3) atTop ∧
    ∃ e : OpenPartialHomeomorph E3 E3, (∀ᶠ x in ADM.infinity, x ∈ e.source) ∧
      (∀ᶠ x in ADM.infinity, x ∈ e.target) ∧
      Tendsto e ADM.infinity ADM.infinity ∧ Tendsto e.symm ADM.infinity ADM.infinity ∧
      (∀ᶠ x in ADM.infinity, ContDiffAt ℝ ∞ e x) ∧
      (∀ᶠ x in ADM.infinity, ContDiffAt ℝ ∞ e.symm x) ∧
      FlatAtInfinity (fun x => (g (e.symm x)).bilinearComp
        (fderiv ℝ e.symm x) (fderiv ℝ e.symm x)) := by
  obtain ⟨B⟩ := h.harmonic_chart ha (Φ 0) hv
  refine ⟨B.uniform_ball_ratio h ha,B.e,B.source_tail,B.target_tail,B.forward,B.backward,
    B.smooth_tail,B.inverse_tail,?_⟩
  have he : scaledPullback g 1 B.e.symm = fun x => (g (B.e.symm x)).bilinearComp
      (fderiv ℝ B.e.symm x) (fderiv ℝ B.e.symm x) := by
    funext x
    simp [scaledPullback]
  rw [← he]
  exact B.jets

end Blowdown.Physical

end StationaryEnds.RiemannianAppendix
