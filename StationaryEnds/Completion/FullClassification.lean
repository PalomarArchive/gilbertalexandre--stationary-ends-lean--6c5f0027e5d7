module

public import StationaryEnds.RiemannianAppendix.AppendixGrowth
public import StationaryEnds.RiemannianAppendix.BlowdownVacuumAnnuli
public import StationaryEnds.Completion.RestSpaceClassification
public import StationaryEnds.Completion.IntrinsicBalls

/-!
# Physical classification from vacuum and rest-space completeness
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
open Marked (atEnd)

namespace RestEnd

variable (A : RestEnd)

/-- Strict positivity for the volume ratio at the original orbit metric. -/
theorem full_cubic :
    ∃ b, 0 < b ∧ Tendsto (fun R => A.μ.real (ball A.origin R) / R ^ 3) atTop (𝓝 b) := by
  let h := physical A.connection
  have ha := approximates A.connection
  obtain ⟨r,hr,hRic⟩ := ((eventually_ge_atTop 0).and (h.ricci_of_vacuum A.origin A.vacuum)).exists
  have hd := h.connection.tower.vacuum_decay h ha A.origin hr A.vacuum
  obtain ⟨_,b,hb,ht,_⟩ := h.cubic_growth ha hd hr hRic
  exact ⟨b,hb,ht⟩

/-- A complete physical end admits a flat exterior and all the derivative estimates. -/
theorem full_exterior : Nonempty (FlatExterior A.g (chart A.connection) A.origin) := by
  obtain ⟨b,hb,ht⟩ := A.full_cubic
  exact (physical A.connection).vacuum_exterior (approximates A.connection) A.origin A.vacuum hb ht

/-- The radial chart, the two constants at infinity and the spacetime comparison
all belong to the same end. -/
theorem full_entry :
    ∃ w s d Y B Φ Ψ, (∀ᶠ x in infinity, VacuumAt (chartMetric A.g) A.v w A.α x) ∧
      CompleteEntry (chartMetric A.g) A.v w s d Y ∧
      (∃! a : ℝ, 0 < a ∧ Tendsto (fun y => a * Real.sqrt (A.v y)) infinity (𝓝 1)) ∧
      (∃! c : ℝ, Tendsto (fun y => s⁻¹ * (w y - c)) infinity (𝓝 0)) ∧
      Realizes (chartMetric A.g) A.v A.α s B Φ Ψ := by
  obtain ⟨b,hb,ht⟩ := A.full_cubic
  obtain ⟨w,s,d,Y,hv,he⟩ :=
    (physical A.connection).vacuum_entry (approximates A.connection) A.origin A.vacuum hb ht
  obtain ⟨_,_,hr⟩ := he.realizes_radial hv (A.vacuum.mono fun _ hx => hx.shift)
  exact ⟨w,s,d,Y,_,_,_,hv,he,he.unique_time,he.unique_twist,hr⟩

theorem full_completion : A.Completable := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hr⟩ := A.full_entry
  exact ⟨_,_,_,_,hr⟩

theorem unique_class : ∃! m, A.HasClass m :=
  class_of_completion A.full_completion

/-- The isometry and Minkowski criteria now apply to all physically complete ends. -/
theorem physical_classification :
    (∀ m : MomentClass, ∃ A : RestEnd, A.HasClass m) ∧
    (∀ A : RestEnd, ∃! m, A.HasClass m) ∧
    (∀ (A B : RestEnd) (m n : MomentClass), A.HasClass m → B.HasClass n →
      (A.Unmarked B ↔ m = n)) ∧
    (∀ (A : RestEnd) (m : MomentClass), A.HasClass m →
      (Product.OrientedIso atEnd A.metric (fun _ => eta4) ↔ m = Quotient.mk _ zeroData)) :=
  ⟨every_class,unique_class,
    fun _ _ _ _ h k => h.isometry_iff k,fun _ _ h => h.minkowski.1⟩

end RestEnd

end

end StationaryEnds.Completion.Geometry
