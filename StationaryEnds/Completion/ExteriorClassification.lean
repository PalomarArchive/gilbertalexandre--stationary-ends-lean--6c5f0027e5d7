module

public import StationaryEnds.Completion.UnfilledEnd

/-!
# Classification and Minkowski criterion on the original exterior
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

open RestEnd (MomentClass zeroData)

def HasClass (A : UnfilledEnd) (m : MomentClass) : Prop :=
  ∃ s C Φ Ψ, Realizes A.Q A.v A.α s C Φ Ψ ∧
    Quotient.mk CenteredData.rotations C.data = m

variable {A B : UnfilledEnd} {m n : MomentClass}

theorem realization (A : UnfilledEnd) :
    ∃ s C Φ Ψ, Realizes A.Q A.v A.α s C Φ Ψ ∧
      ∃! a : ℝ, 0 < a ∧ Tendsto (fun y => a * Real.sqrt (A.v y)) infinity (𝓝 1) := by
  obtain ⟨T,he,_,hv,_⟩ := A.fill
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,_,hr⟩ := T.full_entry
  refine ⟨_,_,_,_,realizes_congr hr he,?_⟩
  have hc (a : ℝ) : Tendsto (fun y => a * Real.sqrt (A.v y)) infinity (𝓝 1) ↔
      Tendsto (fun y => a * Real.sqrt (T.v y)) infinity (𝓝 1) :=
    tendsto_congr' (hv.symm.mono fun x hx => by dsimp only; rw [hx])
  simp only [hc]
  exact hu

theorem HasClass.unique (h : A.HasClass m) (k : A.HasClass n) : m = n := by
  obtain ⟨_,_,_,_,hh,rfl⟩ := h
  obtain ⟨_,_,_,_,hk,rfl⟩ := k
  exact Quotient.sound (Compact.relate.mp (hh.same_end hk))

theorem unique_class (A : UnfilledEnd) : ∃! m, A.HasClass m := by
  obtain ⟨s,C,Φ,Ψ,hr,_⟩ := A.realization
  have h : A.HasClass (Quotient.mk _ C.data) := ⟨s,C,Φ,Ψ,hr,rfl⟩
  exact ⟨_,h,fun _ k => k.unique h⟩

theorem isometry (h : A.HasClass m) (k : B.HasClass n) :
    Product.OrientedIso atEnd A.metric B.metric ↔ m = n := by
  obtain ⟨_,_,_,_,hh,rfl⟩ := h
  obtain ⟨_,_,_,_,hk,rfl⟩ := k
  exact (hh.invariants hk).1.trans ⟨fun e => Quotient.sound e,fun e => Quotient.exact e⟩

def ofRest (T : RestEnd) : UnfilledEnd where
  Q := chartMetric T.g
  v := T.v
  α := T.α
  regular := Eventually.of_forall fun _ _ _ =>
    ((T.smooth.clm_apply contDiff_const).clm_apply contDiff_const).contDiffAt
  raw := T.vacuum
  complete := .inl ((Completeness.complete_iff_exterior T.connection).mp T.complete_orbit)

theorem every_class (m : MomentClass) : ∃ A : UnfilledEnd, A.HasClass m := by
  obtain ⟨T,h⟩ := RestEnd.every_class m
  exact ⟨ofRest T,h⟩

theorem minkowski (h : A.HasClass m) :
    Product.OrientedIso atEnd A.metric (fun _ => eta4) ↔ m = Quotient.mk _ zeroData := by
  obtain ⟨_,C,_,_,hh,rfl⟩ := h
  have he : Quotient.mk CenteredData.rotations RawEnd.minkowski.compact.data =
      Quotient.mk _ zeroData := by
    have hc : Centered RawEnd.minkowski.compact.moments := by
      rw [RawEnd.minkowski_moments]
      exact centered_zero
    exact (Compact.unmarked_spec (Compact.Unmarked.refl _) hc).trans
      (congrArg _ (show (⟨_,RawEnd.minkowski.compact.admissible,hc⟩ : CenteredData) = zeroData
        from Subtype.ext RawEnd.minkowski_moments))
  rw [← he,← RawEnd.minkowski_metric]
  obtain ⟨_,_,hk⟩ := RawEnd.minkowski.compact_spec
  exact (hh.invariants hk).1.trans ⟨fun e => Quotient.sound e,fun e => Quotient.exact e⟩

theorem classification :
    (∀ m : MomentClass, ∃ A : UnfilledEnd, A.HasClass m) ∧
    (∀ A : UnfilledEnd, ∃! m, A.HasClass m) ∧
    (∀ (A B : UnfilledEnd) (m n : MomentClass), A.HasClass m → B.HasClass n →
      (Product.OrientedIso atEnd A.metric B.metric ↔ m = n)) ∧
    (∀ (A : UnfilledEnd) (m : MomentClass), A.HasClass m →
      (Product.OrientedIso atEnd A.metric (fun _ => eta4) ↔ m = Quotient.mk _ zeroData)) :=
  ⟨every_class,unique_class,fun _ _ _ _ => isometry,fun _ _ => minkowski⟩

end UnfilledEnd

end

end StationaryEnds.Completion.Geometry
