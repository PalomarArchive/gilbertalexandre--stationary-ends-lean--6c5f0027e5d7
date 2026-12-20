module

public import StationaryEnds.Completion.ExteriorTransfer

/-!
# Filling an arbitrary complete stationary exterior without decay hypotheses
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

/-- No positivity, regularity, field equation, or completeness condition is
imposed in the missing compact interior. Both intrinsic distance tests are
permitted. They become equivalent on the exterior. -/
structure UnfilledEnd where
  Q : MetricField
  v : Coupled.Scalar
  α : Coords → Coords
  regular : ∀ᶠ x in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x
  raw : ∀ᶠ x in infinity, RawVacuumAt Q v α x
  complete : ADM.CompleteTowardInfinity Q ∨
    ADM.CompleteTowardInfinity (fun x => (v x)⁻¹ • Q x)

namespace UnfilledEnd

def metric (A : UnfilledEnd) : Spacetime := stat4 (inCoords A.v) A.α (inCoords A.Q)

variable (A : UnfilledEnd)

theorem fill :
    ∃ B : RestEnd, B.metric =ᶠ[atEnd] A.metric ∧
      chartMetric B.g =ᶠ[infinity] A.Q ∧ B.v =ᶠ[infinity] A.v ∧ B.α = A.α := by
  have hg : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (physicalForm A.Q) x ∧
      Positive (physicalForm A.Q x) := by
    filter_upwards [A.raw,A.regular] with x hx hq
    exact ⟨physical_smooth hq,mat_positive hx.positive⟩
  obtain ⟨g,⟨C⟩,he⟩ := fill_metric hg
  obtain ⟨w,hw,hp,hw'⟩ := fill_lapse (v:=A.v) (A.raw.mono fun _ h => ⟨h.norm,h.lapse⟩)
  have hQ : chartMetric g =ᶠ[infinity] A.Q := by
    filter_upwards [he] with x hx
    ext i j
    exact (congrArg (fun Z : Bil3 => Z (ev i) (ev j)) hx).trans (matBil_single _ i j)
  have hR := vacuum_congr A.raw hQ.symm hw'.symm
  have hc : Completeness.Complete g := by
    rcases A.complete with h|h
    · exact exterior_chart C hQ.symm h
    have D := Completeness.rescaledConnection C (Completeness.smooth_logLapse hw hp) 1
    rw [rest_eq g hp] at D
    refine (Completeness.vacuum_rest_iff C hR hw.continuous hp).mp
      (exterior_chart D ?_ h)
    filter_upwards [hQ,hw'] with x hx hy
    rw [← hx,← hy]
    rfl
  exact ⟨RestEnd.ofOrbit C hw hp hR hc,stat_congr hQ hw',hQ,hw',rfl⟩

theorem both_complete : ADM.CompleteTowardInfinity A.Q ∧
    ADM.CompleteTowardInfinity (fun x => (A.v x)⁻¹ • A.Q x) := by
  obtain ⟨B,_,hQ,hv,_⟩ := A.fill
  have h := (Completeness.complete_iff_exterior B.connection).mp B.complete_orbit
  refine ⟨exterior_transfer h hQ (A.regular.mono fun _ hx i j => (hx i j).continuousAt),?_⟩
  refine exterior_transfer
    ((Completeness.exterior_rest B.connection B.vacuum B.norm B.lapse).mpr h) ?_ ?_
  · filter_upwards [hQ,hv] with x hx hy
    rw [hx,hy]
  · filter_upwards [A.raw,A.regular] with x hx hq
    intro i j
    exact (hx.norm.continuousAt.inv₀ hx.lapse.ne').mul (hq i j).continuousAt

end UnfilledEnd

end

end StationaryEnds.Completion.Geometry
