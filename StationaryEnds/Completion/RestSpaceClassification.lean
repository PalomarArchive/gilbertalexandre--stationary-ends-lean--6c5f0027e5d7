module

public import StationaryEnds.Completion.RestSpaceRealization

/-!
# Classes of complete physical product ends

The classification uses the actual time-oriented, orientation-preserving
isometry relation. Existence of a class for every end is conditional on
local cut and disk geometry. Every admissible class is attained without
these hypotheses, and each class determines one spacetime germ.
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section

open SectionChange Coupled.Ernst StationaryEnds.Punctured Elliptic
open Marked (atEnd Admissible)

namespace RestEnd

abbrev MomentClass := Quotient CenteredData.rotations

/-- The class is computed in a chart of the original four-dimensional
spacetime, with its positive normalization of the clock. -/
def HasClass (A : RestEnd) (m : MomentClass) : Prop :=
  ∃ s C Φ Ψ, Realizes (chartMetric A.g) A.v A.α s C Φ Ψ ∧
    Quotient.mk CenteredData.rotations C.data = m

variable {A B : RestEnd} {m n : MomentClass}

theorem HasClass.unique (h : A.HasClass m) (k : A.HasClass n) : m = n := by
  obtain ⟨_,_,_,_,hh,rfl⟩ := h
  obtain ⟨_,_,_,_,hk,rfl⟩ := k
  exact Quotient.sound (Compact.relate.mp (hh.same_end hk))

theorem HasClass.isometry_iff (h : A.HasClass m) (k : B.HasClass n) :
    A.Unmarked B ↔ m = n := by
  obtain ⟨_,_,_,_,hh,rfl⟩ := h
  obtain ⟨_,_,_,_,hk,rfl⟩ := k
  exact (classification hh hk).1.trans ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

theorem class_of_completion (h : A.Completable) : ∃! m, A.HasClass m := by
  obtain ⟨s,C,Φ,Ψ,he⟩ := h
  have hk : A.HasClass (Quotient.mk _ C.data) := ⟨s,C,Φ,Ψ,he,rfl⟩
  exact ⟨_,hk,fun _ h' => h'.unique hk⟩

theorem every_class (m : MomentClass) : ∃ A : RestEnd, A.HasClass m := by
  refine Quotient.inductionOn m fun m => ?_
  obtain ⟨A,C,Φ,Ψ,h,hm,_⟩ := prescribed m.property.1
  have hc : Centered C.moments := hm.symm ▸ m.property.2
  refine ⟨A,1,C,Φ,Ψ,h,?_⟩
  have he : (⟨C.moments,C.admissible,hc⟩ : CenteredData) = m := Subtype.ext hm
  exact (Compact.unmarked_spec (Compact.Unmarked.refl C) hc).trans (congrArg _ he)

def zeroData : CenteredData :=
  ⟨0,by rw [← RawEnd.minkowski_moments]; exact RawEnd.minkowski.compact.admissible,centered_zero⟩

theorem HasClass.minkowski (h : A.HasClass m) :
    (Product.OrientedIso atEnd A.metric (fun _ => eta4) ↔ m = Quotient.mk _ zeroData) ∧
    ((∀ᶠ p in atEnd, FlatAt A.metric p) ↔ m = Quotient.mk _ zeroData) := by
  obtain ⟨_,C,_,_,hh,rfl⟩ := h
  rw [minkowski_iff hh,flat_iff hh,and_self]
  have hm : Quotient.mk CenteredData.rotations RawEnd.minkowski.compact.data =
      Quotient.mk _ zeroData := by
    have hc : Centered RawEnd.minkowski.compact.moments := by
      rw [RawEnd.minkowski_moments]
      exact centered_zero
    exact (Compact.unmarked_spec (Compact.Unmarked.refl _) hc).trans
      (congrArg _ (show (⟨_,RawEnd.minkowski.compact.admissible,hc⟩ : CenteredData) = zeroData
        from Subtype.ext RawEnd.minkowski_moments))
  rw [← hm,← flat_iff hh,← minkowski_iff hh,← RawEnd.minkowski_metric]
  obtain ⟨_,_,he⟩ := RawEnd.minkowski.compact_spec
  exact (hh.invariants he).1.trans ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩

/-- Every class occurs. Existence of the invariant for an arbitrary end
uses the two remaining intrinsic chart inputs, while the isometry and
Minkowski criteria apply to every representative of the invariant. -/
theorem corollary :
    (∀ m : MomentClass, ∃ A : RestEnd, A.HasClass m) ∧
    (∀ A : RestEnd, A.cuts → A.disks → ∃! m, A.HasClass m) ∧
    (∀ (A B : RestEnd) (m n : MomentClass), A.HasClass m → B.HasClass n →
      (A.Unmarked B ↔ m = n)) ∧
    (∀ (A : RestEnd) (m : MomentClass), A.HasClass m →
      (Product.OrientedIso atEnd A.metric (fun _ => eta4) ↔ m = Quotient.mk _ zeroData)) :=
  ⟨every_class,fun A h h' => class_of_completion (A.completable h h'),
    fun _ _ _ _ h k => h.isometry_iff k,fun _ _ h => h.minkowski.1⟩

end RestEnd

end

end StationaryEnds.Completion.Geometry
