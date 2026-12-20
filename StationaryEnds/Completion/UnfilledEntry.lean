module

public import StationaryEnds.Completion.ExteriorClassification

/-!
# All-order radial estimates and analytic completion on an unfilled exterior
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section

open SectionChange Coupled.Ernst StationaryEnds.Punctured Elliptic
open ADM (infinity)
open Marked (Transform atEnd Admissible)
open Matrix

namespace UnfilledEnd

/-- The same oriented chart and all its estimates work for the original metric.
In particular the chart is independent of the requested derivative order. -/
theorem full_entry (A : UnfilledEnd) :
    ∃ w s d Y B Φ Ψ, (∀ᶠ x in infinity, VacuumAt A.Q A.v w A.α x) ∧
      CompleteEntry A.Q A.v w s d Y ∧
      (∃! a : ℝ, 0 < a ∧ Tendsto (fun y => a * Real.sqrt (A.v y)) infinity (𝓝 1)) ∧
      (∃! c : ℝ, Tendsto (fun y => s⁻¹ * (w y - c)) infinity (𝓝 0)) ∧
      Realizes A.Q A.v A.α s B Φ Ψ := by
  obtain ⟨T,_,hQ,hv,hα⟩ := A.fill
  obtain ⟨w,hw⟩ := RawVacuumAt.stationary A.raw A.regular
  have hVac : ∀ᶠ x in infinity, VacuumAt (chartMetric T.g) T.v w T.α x := by
    have ht := T.vacuum
    rw [hα] at ht ⊢
    filter_upwards [ht,hw,hQ,hv] with x hr he h₁ h₂
    refine ⟨hr.positive,hr.lapse,hr.metric,hr.norm.of_le (by simp),he.1.potential,
      hr.shift.of_le (by simp),?_,hr.ricci⟩
    intro i j
    rw [he.1.twist]
    simp only [twistComp,Coupled.Ernst.inCoords,coordMap_vec,h₁,h₂]
  have hs := stationary_of_vacuum hVac ((T.vacuum.and hw).mono fun _ hx =>
    ⟨hx.1.norm,hx.2.2.potential⟩)
  obtain ⟨C⟩ := T.full_exterior
  obtain ⟨s,d,Y,he⟩ := C.entry T.smooth hs
  have ha : CompleteEntry A.Q A.v w s d Y := by
    have hl := he.estimates.chart.forward
    have eq : pullForm (physicalForm (timeNormalizedMetric (chartMetric T.g) s)) Y
        =ᶠ[infinity] pullForm (physicalForm (timeNormalizedMetric A.Q s)) Y := by
      filter_upwards [hl.eventually hQ] with y hy
      ext a b
      rw [pullForm_apply,pullForm_apply]
      simp only [physicalForm,timeNormalizedMetric,hy]
    have hE : EntryEstimates (timeNormalizedMetric A.Q s) (normalized A.v w s d) Y := by
      refine ⟨he.estimates.chart,fun n => (he.estimates.metric n).congr
        (eq.mono fun _ h => congrArg (· - flatForm) h),?_,?_⟩
      · filter_upwards [he.estimates.radial,eq] with y hr heq
        rw [← heq]
        exact hr
      · intro n k
        apply (he.estimates.potential n k).congr
        filter_upwards [hl.eventually hv] with y hy
        fin_cases k <;> simp [Function.comp,Coupled.Ernst.normalized,hansenPair,hy]
    exact ⟨he.positive,he.lapse.congr' hv,he.twist,hE,he.oriented,
      hE.analytic he.positive (hw.mono fun _ hx => hx.2) A.regular⟩
  have ho := hw.mono fun _ hx => hx.1
  obtain ⟨Φ,Ψ,hr⟩ := ha.realizes_radial ho (A.raw.mono fun _ hx => hx.shift)
  exact ⟨w,s,d,Y,_,Φ,Ψ,ho,ha,ha.unique_time,ha.unique_twist,hr⟩

end UnfilledEnd

end

end StationaryEnds.Completion.Geometry
