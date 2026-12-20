module

public import StationaryEnds.Completion.ExteriorRigidity
public import StationaryEnds.Completion.IntrinsicEntry

/-!
# From the complete-end chart to spacetime classification

The change of time unit and the oriented spatial change give a
four-dimensional isometry on the entire product tail. The centered
moment criterion and the zero-list characterization therefore refer
to the original spacetime metric. Orbit and rest-space completeness
also hold directly for the normalized raw exteriors.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Matrix SectionChange StationaryEnds.Punctured
open Marked (Transform atEnd)

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords}
  {s d : ℝ} {Y : R3 → R3} {A : Compact} {Φ Ψ : Transform}

theorem RawVacuumAt.finite {x : R3} (h : RawVacuumAt Q v α x) : FiniteVacuumAt Q v α x :=
  ⟨h.positive,h.lapse,h.metric,h.norm.of_le (by simp),h.shift.of_le (by simp),h.ricci⟩

namespace CompleteEntry

variable (h : CompleteEntry Q v w s d Y) (hv : ∀ᶠ x in infinity, VacuumAt Q v w α x)
  (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x))

/-- The normalized physical end in the chart constructed by the
complete-end argument. It satisfies the radial hypotheses of Theorem 2. -/
noncomputable def radial : RawEnd where
  Q := entryMetric Q s Y
  v := entryNorm v s Y
  α := entryShift α s Y
  smooth := (h.estimates.vacuum h.positive h.oriented hv ha).2.2
  asymptotics := Or.inl ⟨((h.estimates.vacuum h.positive h.oriented hv ha).1 5).raw (by decide),
    (h.estimates.vacuum h.positive h.oriented hv ha).2.1⟩

include h hv ha in
theorem isometry :
    ∃ Z, Bare atEnd atEnd (h.radial hv ha).metric (stat4 (inCoords v) α (inCoords Q))
        (entryMap s Y) (entryMap s⁻¹ Z) ∧
      Time atEnd (entryMap s Y) (√s)⁻¹ ∧ Oriented atEnd (entryMap s Y) ∧
      Future atEnd (stat4 (inCoords v) α (inCoords Q)) (entryMap s Y) := by
  have hp := hv.mono fun _ hx => hx.lapse
  obtain ⟨Z,hz⟩ := entryMap_bare h.positive h.estimates.chart hp α Q
  exact ⟨Z,hz,entryMap_time_deriv h.estimates.chart s,
    entryMap_oriented h.positive h.estimates.chart h.oriented,
    entryMap_future h.positive h.estimates.chart hp α Q⟩

include h hv ha in
theorem realizes : ∃ A Φ Ψ, Realizes Q v α s A Φ Ψ := by
  obtain ⟨A,_,_,_,_,he⟩ := h.estimates.realizes h.positive h.oriented hv ha
  exact ⟨A,_,_,he⟩

include h hv ha in
theorem realizes_radial : ∃ Φ Ψ, Realizes Q v α s (h.radial hv ha).compact Φ Ψ := by
  obtain ⟨L,R,hr⟩ := (h.radial hv ha).compact_spec
  obtain ⟨Z,hz,ht,ho,hf⟩ := h.isometry hv ha
  have hh : Link innerEnd atEnd (h.radial hv ha).compact.metric (h.radial hv ha).metric L R :=
    hr.bare.link (by simpa using hr.time)
  refine ⟨_,_,h.positive,hr.bare.compose hz,?_,hh.compose_future hz hf,?_⟩
  · simpa only [one_mul] using hr.bare.compose_time hz hh.preserves_time ht
  · filter_upwards [hr.bare.diff,hr.bare.sends.eventually hz.diff,hr.opposite,
      hr.bare.sends.eventually ho] with p hp hi hj hk
    rw [compose_jac hi hp,det_mul]
    exact mul_neg_of_pos_of_neg hk hj

end CompleteEntry

namespace CompleteEntry

variable {Q' : MetricField} {v' w' : Scalar} {α' : Coords → Coords}
  {s' d' : ℝ} {Y' : R3 → R3}

theorem classification
    (h : CompleteEntry Q v w s d Y) (h' : CompleteEntry Q' v' w' s' d' Y')
    (hv : ∀ᶠ x in infinity, VacuumAt Q v w α x)
    (hv' : ∀ᶠ x in infinity, VacuumAt Q' v' w' α' x)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x))
    (ha' : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α' (vec x)) :
    let A := h.radial hv ha
    let B := h'.radial hv' ha'
    let g := stat4 (inCoords v) α (inCoords Q)
    let g' := stat4 (inCoords v') α' (inCoords Q')
    (Product.OrientedIso atEnd g g' ↔ Related A.compact.data B.compact.data) ∧
    (Product.Iso atEnd g g' ↔ RelatedSigned A.compact.data B.compact.data) := by
  obtain ⟨_,_,he⟩ := h.realizes_radial hv ha
  obtain ⟨_,_,he'⟩ := h'.realizes_radial hv' ha'
  exact he.invariants he'

theorem flat_iff
    (h : CompleteEntry Q v w s d Y) (hv : ∀ᶠ x in infinity, VacuumAt Q v w α x)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) :
    (∀ᶠ p in atEnd, FlatAt (stat4 (inCoords v) α (inCoords Q)) p) ↔
      (h.radial hv ha).compact.moments = 0 := by
  obtain ⟨_,_,he⟩ := h.realizes_radial hv ha
  exact he.flat_iff (hv.mono fun _ hx => hx.finite)

theorem minkowski_iff
    (h : CompleteEntry Q v w s d Y) (hv : ∀ᶠ x in infinity, VacuumAt Q v w α x)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) :
    Product.OrientedIso atEnd (stat4 (inCoords v) α (inCoords Q)) (fun _ => eta4) ↔
      (∀ᶠ p in atEnd, FlatAt (stat4 (inCoords v) α (inCoords Q)) p) := by
  obtain ⟨_,_,he⟩ := h.realizes_radial hv ha
  obtain ⟨_,_,hm⟩ := RawEnd.minkowski.compact_spec
  rw [← RawEnd.minkowski_metric,h.flat_iff hv ha]
  exact (he.oriented_iff hm).trans (RawEnd.unmarked_iff.symm.trans
    (((h.radial hv ha).minkowski_iff).trans (h.radial hv ha).flat_iff))

end CompleteEntry

namespace RawEnd

theorem limits (A : RawEnd) : Tendsto A.Q infinity (𝓝 (1:Mat3)) ∧ Tendsto A.v infinity (𝓝 1) := by
  rcases A.asymptotics with ⟨h,_⟩ | ⟨h,_⟩ <;>
    exact ⟨h.metric.limit,h.norm.limit_of_difference (by norm_num)⟩

theorem complete_orbit (A : RawEnd) : ADM.CompleteTowardInfinity A.Q :=
  ADM.complete_of_limit A.limits.1 fun i j =>
    A.vacuum.mono fun _ h => (h.metric i j).continuousAt

/-- This is the rest-space metric of the original stationary observers.
It does not depend on a choice of time section. -/
noncomputable def rest (A : RawEnd) (y : R3) : Mat3 := (A.v y)⁻¹ • A.Q y

theorem complete_rest (A : RawEnd) : ADM.CompleteTowardInfinity A.rest := by
  obtain ⟨hQ,hv⟩ := A.limits
  refine ADM.complete_of_limit ?_ (fun i j => ?_)
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa only [inv_one,one_mul] using!
      (hv.inv₀ one_ne_zero).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ i) j)
  · filter_upwards [A.vacuum] with x hx
    exact (hx.norm.continuousAt.inv₀ hx.lapse.ne').mul (hx.metric i j).continuousAt

end RawEnd

end StationaryEnds.Completion.Coupled.Ernst
