module

public import StationaryEnds.Completion.RadialOrientation
public import StationaryEnds.Completion.VacuumTwist
public import StationaryEnds.RiemannianAppendix.CutFlatChart

/-!
# Entry from the physical equations on the original end

The chart in the conclusion maps radial spatial coordinates directly
to the given coordinates of the physical end. Its Jacobian is positive
on a full tail. No twist potential, lapse limit, asymptotic coordinates
or derivative bounds on the physical coefficients are input data.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Set Metric Elliptic Completion Completion.Coupled.Ernst
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

namespace Completion.Coupled.Ernst

variable {Q : MetricField} {v w : Scalar} {s d : ℝ} {Y : R3 → R3}

/-- The original, possibly unnormalized, physical variables and one
oriented chart realizing both the full radial estimates and the analytic
completion. -/
structure CompleteEntry (Q : MetricField) (v w : Scalar) (s d : ℝ) (Y : R3 → R3) : Prop where
  positive : 0 < s
  lapse : Tendsto v infinity (𝓝 s)
  twist : Tendsto w infinity (𝓝 d)
  estimates : EntryEstimates (timeNormalizedMetric Q s) (normalized v w s d) Y
  oriented : ∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords Y) (vec x)).det
  analytic : AnalyticEnd (timeNormalizedMetric Q s) (normalized v w s d) Y

namespace CompleteEntry

variable (h : CompleteEntry Q v w s d Y)
include h

theorem opposite : Opposite Y := h.estimates.chart.opposite h.oriented

theorem unit_limit :
    Tendsto (fun y => (Real.sqrt s)⁻¹ * Real.sqrt (v y)) infinity (𝓝 1) := by
  simpa only [inv_mul_cancel₀ (Real.sqrt_pos.mpr h.positive).ne'] using
    h.lapse.sqrt.const_mul (Real.sqrt s)⁻¹

theorem unique_time :
    ∃! a : ℝ, 0 < a ∧ Tendsto (fun y => a * Real.sqrt (v y)) infinity (𝓝 1) := by
  have hp := Real.sqrt_pos.mpr h.positive
  refine ⟨(Real.sqrt s)⁻¹,⟨inv_pos.mpr hp,h.unit_limit⟩,?_⟩
  intro b hb
  let _ : infinity.NeBot := Orbit.axis_tendsto.neBot
  exact eq_inv_of_mul_eq_one_left (tendsto_nhds_unique (h.lapse.sqrt.const_mul b) hb.2)

theorem unique_twist :
    ∃! c : ℝ, Tendsto (fun y => s⁻¹ * (w y - c)) infinity (𝓝 0) := by
  refine ⟨d,by simpa only [sub_self,mul_zero] using (h.twist.sub_const d).const_mul s⁻¹,?_⟩
  intro c hc
  let _ : infinity.NeBot := Orbit.axis_tendsto.neBot
  have he := tendsto_nhds_unique ((h.twist.sub_const c).const_mul s⁻¹) hc
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (inv_ne_zero h.positive.ne'))).symm

end CompleteEntry

end Completion.Coupled.Ernst

namespace RiemannianAppendix

open MeasureTheory Blowdown

variable {X : Type*} [MetricSpace X] [ProperSpace X]
    {Φ : E3 ≃ₜ X} {o : X} {g : E3 → Bil3}
    {v w : Coupled.Scalar} {α : Coords → Coords}

theorem chartMetric_smooth (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => chartMetric g x i j) y :=
  Eventually.of_forall fun _ _ _ =>
    (hg.contDiffAt.clm_apply contDiffAt_const).clm_apply contDiffAt_const

omit [ProperSpace X] in
theorem FlatExterior.flat (B : FlatExterior g Φ o) :
    FlatChart (changedMetric (chartMetric g) B.e) := by
  have he : scaledPullback g 1 B.e.symm = pullForm g B.e.symm := by
    ext x u v
    rw [scaledPullback_apply,pullForm_apply]
    simp
  rw [changedMetric,chartMetric_field,← he]
  exact B.coefficients

theorem FlatExterior.smooth_exterior (B : FlatExterior g Φ o) : SmoothExterior B.e.symm :=
  SmoothExterior.of_chart B.e B.source_tail B.target_tail B.forward B.backward
    B.smooth_tail B.inverse_tail

theorem FlatExterior.entry (B : FlatExterior g Φ o)
    (hg : ContDiff ℝ ∞ g) (ho : ∀ᶠ x in infinity, StationaryAt (chartMetric g) v w x) :
    ∃ s d Y, CompleteEntry (chartMetric g) v w s d Y := by
  have hq := chartMetric_smooth hg
  have hb := StationaryAt.change B.target_tail B.backward B.smooth_tail B.inverse_tail ho hq
  obtain ⟨s,d,e,u,h⟩ := B.flat.complete hb
  have hm : physicalForm (changedMetric (chartMetric g) B.e) =
      pullForm (physicalForm (chartMetric g)) B.e.symm := chartMetric_field _
  obtain ⟨Y,he,hy⟩ := (h.estimates.raw B.smooth_exterior hm).orient
  have hs := h.normalization.positive
  refine ⟨s,d,Y,hs,?_,?_,he,hy,he.analytic hs ho hq⟩
  · rw [← B.smooth_exterior.cofinal,tendsto_map'_iff]
    exact h.normalization.lapse
  · rw [← B.smooth_exterior.cofinal,tendsto_map'_iff]
    exact h.normalization.twist

/-- Twist reconstruction followed by the analytic completion, all on
the exterior of the given smooth vacuum metric. -/
theorem FlatExterior.vacuum_entry (B : FlatExterior g Φ o)
    (hg : ContDiff ℝ ∞ g) (hv : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x) :
    ∃ w s d Y, (∀ᶠ x in infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  obtain ⟨w,hw⟩ := RawVacuumAt.stationary hv (chartMetric_smooth hg)
  obtain ⟨s,d,Y,h⟩ := B.entry hg (hw.mono fun _ hx => hx.2)
  exact ⟨w,s,d,Y,hw.mono fun _ hx => hx.1,h⟩

variable [MeasurableSpace X] [BorelSpace X] [NoncompactSpace X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {r₀ : ℝ}

/-- With the geometric controls of Appendix A, raw stationary vacuum
gives the unique time normalization and all-order radial entry. -/
theorem Cut.Geometry.intrinsic_entry (H : Cut.Geometry μ Φ o r₀)
    (h : Physical μ Φ g) (hr : 0 ≤ r₀) (hc : Measured μ Φ o g)
    (hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀)
    (hv : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x) :
    ∃ w s d Y, (∀ᶠ x in infinity, VacuumAt (chartMetric g) v w α x) ∧
      CompleteEntry (chartMetric g) v w s d Y := by
  obtain ⟨B⟩ := H.flat_exterior h hr hc hvar
  exact B.vacuum_entry h.smooth hv

end RiemannianAppendix

end StationaryEnds
