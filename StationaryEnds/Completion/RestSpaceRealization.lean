module

public import StationaryEnds.Completion.MetricFilling
public import StationaryEnds.Completion.ExteriorRegularity

/-!
# Surjectivity for spacetime germs with complete rest metric

Filling the compact interior leaves the vacuum metric and the normalized
exterior unchanged. This constructs a complete rest metric in the same
sense used by the intrinsic comparison and entry theorems.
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

variable {Q Q' : MetricField} {v v' : Coupled.Scalar} {α : Coords → Coords}

theorem stat_congr (hq : Q =ᶠ[infinity] Q') (hv : v =ᶠ[infinity] v') :
    stat4 (inCoords v) α (inCoords Q) =ᶠ[atEnd] stat4 (inCoords v') α (inCoords Q') := by
  filter_upwards [exterior_space.eventually hq,exterior_space.eventually hv] with p hp hw
  change inCoords Q (spat p) = inCoords Q' (spat p) at hp
  change inCoords v (spat p) = inCoords v' (spat p) at hw
  rw [stat4,stat4,hp,hw]

theorem vacuum_congr (h : ∀ᶠ x in infinity, RawVacuumAt Q v α x)
    (hq : Q =ᶠ[infinity] Q') (hv : v =ᶠ[infinity] v') :
    ∀ᶠ x in infinity, RawVacuumAt Q' v' α x := by
  have ht : Tendsto (slice ∘ vec) infinity atEnd := by
    rw [outer_eq]
    exact (slice_tendsto beyond).comp vec_infinity
  filter_upwards [h,ADM.eventually_local hq,ADM.eventually_local hv,
    ht.eventually (outer_stable (stat_congr (α:=α) hq hv))] with x hx hq hv he
  refine ⟨hq.self_of_nhds ▸ hx.positive,hv.self_of_nhds ▸ hx.lapse,
    fun i j => (hx.metric i j).congr_of_eventuallyEq (hq.mono fun _ e =>
      congrArg (fun B : Mat3 => B i j) e.symm),
    hx.norm.congr_of_eventuallyEq (hv.mono fun _ e => e.symm),hx.shift,?_⟩
  intro i j
  have hi : (fun p => (stat4 (inCoords v) α (inCoords Q) p)⁻¹) =ᶠ[𝓝 (slice (vec x))]
      fun p => (stat4 (inCoords v') α (inCoords Q') p)⁻¹ :=
    he.mono fun _ e => congrArg Inv.inv e
  exact (ricci_congr he hi i j).symm.trans (hx.ricci i j)

theorem realizes_congr {α' : Coords → Coords} {s : ℝ} {B : Compact} {Φ Ψ : Transform}
    (h : Realizes Q v α s B Φ Ψ)
    (he : stat4 (inCoords v) α (inCoords Q) =ᶠ[atEnd] stat4 (inCoords v') α' (inCoords Q')) :
    Realizes Q' v' α' s B Φ Ψ := by
  have hv := h.bare.sends.eventually he
  refine ⟨h.positive,{h.bare with metric := ?_},h.time,?_,h.opposite⟩
  · filter_upwards [h.bare.metric,hv] with p hp hh
    rw [pullMetric,← hh]
    exact hp
  · filter_upwards [h.future,hv] with p hp hh
    rwa [← hh]

namespace RestEnd

/-- Smooth positive fillings of the metric and lapse, with vacuum equations
and the same spacetime on the exterior. -/
theorem fill (A : RawEnd) :
    ∃ B : RestEnd, B.metric =ᶠ[atEnd] A.metric ∧
      B.g =ᶠ[infinity] physicalForm A.Q ∧ B.v =ᶠ[infinity] A.v ∧ B.α = A.α := by
  have hg : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (physicalForm A.Q) x ∧
      Positive (physicalForm A.Q x) := by
    filter_upwards [A.raw,A.regular] with x hx hq
    exact ⟨physical_smooth hq.2,mat_positive hx.positive⟩
  obtain ⟨g,⟨C⟩,he⟩ := fill_metric hg
  obtain ⟨w,hw,hp,hw'⟩ := fill_lapse (v:=A.v) (A.raw.mono fun _ h => ⟨h.norm,h.lapse⟩)
  have hQ : chartMetric g =ᶠ[infinity] A.Q := by
    filter_upwards [he] with x hx
    ext i j
    exact (congrArg (fun Z : Bil3 => Z (ev i) (ev j)) hx).trans (matBil_single _ i j)
  have hc := complete_of_limit C ((physical_limit A.limits.1).congr' he.symm)
  let B := ofOrbit C hw hp (vacuum_congr A.raw hQ.symm hw'.symm) hc
  exact ⟨B,stat_congr hQ hw',he,hw',rfl⟩

/-- Every admissible list occurs on a physical end whose rest metric is
complete in the intrinsic length sense. The tuple includes a radial
representative with the same spacetime germ and the signed ADM charges. -/
theorem prescribed {m : ListPair} (hm : Admissible m) :
    ∃ (B : RestEnd) (C : Compact) (Φ Ψ : Transform),
      Realizes (chartMetric B.g) B.v B.α 1 C Φ Ψ ∧ C.moments = m ∧
      ∃ A : RawEnd, B.metric =ᶠ[atEnd] A.metric ∧ ADM.SliceCharges (m.1 0 Fin.elim0) A.metric := by
  obtain ⟨A,C,Φ,Ψ,h,hc,hs⟩ := RawEnd.prescribed hm
  obtain ⟨B,he,_⟩ := fill A
  exact ⟨B,C,Φ,Ψ,realizes_congr h he.symm,hc,A,he,hs⟩

end RestEnd

end

end StationaryEnds.Completion.Geometry
