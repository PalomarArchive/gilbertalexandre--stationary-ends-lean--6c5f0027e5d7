module

public import StationaryEnds.GeometricCenter

/-!
# The unmarked quotient bijections

A centered representative and a representative of an admissible list
can each be chosen arbitrarily. The two resulting operations on quotient
classes are inverse. The oriented and unoriented formulations use the
same normalization and the same geometric moments.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

abbrev CenteredData := {m : ListPair // Admissible m ∧ Centered m}

namespace Compact

def orientedGerms : Setoid Compact where
  r := Unmarked
  iseqv := ⟨Unmarked.refl, fun h => h.symm, fun h k => h.trans k⟩

def allGerms : Setoid Compact where
  r := Unoriented
  iseqv := ⟨fun A => (Unmarked.refl A).forget, fun h => h.symm, fun h k => h.trans k⟩

def center (A : Compact) := Classical.choose A.centered_chart

theorem center_spec (A : Compact) : A.Unmarked A.center ∧ Centered A.center.moments :=
  Classical.choose_spec A.centered_chart

def data (A : Compact) : CenteredData :=
  ⟨A.center.moments, A.center.admissible, A.center_spec.2⟩

theorem relate {A B : Compact} : A.Unmarked B ↔ Related A.data B.data := by
  have he := centered_iff A.center_spec.2 B.center_spec.2
  refine Iff.trans ?_ he
  exact ⟨fun h => A.center_spec.1.symm.trans (h.trans B.center_spec.1),
    fun h => A.center_spec.1.trans (h.trans B.center_spec.1.symm)⟩

theorem relate_signed {A B : Compact} : A.Unoriented B ↔ RelatedSigned A.data B.data := by
  have he := unoriented_iff A.center_spec.2 B.center_spec.2
  refine Iff.trans ?_ he
  exact ⟨fun h => A.center_spec.1.forget.symm.trans (h.trans B.center_spec.1.forget),
    fun h => A.center_spec.1.forget.trans (h.trans B.center_spec.1.forget.symm)⟩

end Compact

namespace CenteredData

def realize (m : CenteredData) := Classical.choose (Compact.realize m.property.1)

theorem moments (m : CenteredData) : m.realize.moments = m.val :=
  Classical.choose_spec (Compact.realize m.property.1)

theorem centered (m : CenteredData) : Centered m.realize.moments := by
  rw [m.moments]
  exact m.property.2

theorem realize_iff {m n : CenteredData} : m.realize.Unmarked n.realize ↔ Related m n := by
  rw [Compact.centered_iff m.centered n.centered, m.moments, n.moments]

theorem realize_signed_iff {m n : CenteredData} :
    m.realize.Unoriented n.realize ↔ RelatedSigned m n := by
  rw [Compact.unoriented_iff m.centered n.centered, m.moments, n.moments]

def rotations : Setoid CenteredData where
  r m n := Related m n
  iseqv := by
    constructor
    · exact fun m => realize_iff.mp (Compact.Unmarked.refl m.realize)
    · exact fun h => realize_iff.mp (realize_iff.mpr h).symm
    · exact fun h k => realize_iff.mp ((realize_iff.mpr h).trans (realize_iff.mpr k))

def signed : Setoid CenteredData where
  r m n := RelatedSigned m n
  iseqv := by
    constructor
    · exact fun m => realize_signed_iff.mp (Compact.Unmarked.refl m.realize).forget
    · exact fun h => realize_signed_iff.mp (realize_signed_iff.mpr h).symm
    · exact fun h k =>
        realize_signed_iff.mp ((realize_signed_iff.mpr h).trans (realize_signed_iff.mpr k))

end CenteredData

namespace Compact

theorem realize_data (A : Compact) : A.data.realize.Unmarked A :=
  (Isometric.unmarked (isometric_iff.mpr
    (show A.data.realize.moments = A.center.moments from A.data.moments))).trans A.center_spec.1.symm

theorem data_realize (m : CenteredData) : Related m.realize.data m := by
  have h := centered_iff m.realize.center_spec.2 m.centered
  rw [m.moments] at h
  exact h.mp m.realize.center_spec.1.symm

theorem data_realize_signed (m : CenteredData) : RelatedSigned m.realize.data m := by
  have h := unoriented_iff m.realize.center_spec.2 m.centered
  rw [m.moments] at h
  exact h.mp m.realize.center_spec.1.symm.forget

/-- Classes of oriented stationary spacetimes, with no specified Killing
field, correspond to centered lists modulo proper rotations. -/
def unmarkedClassification : Quotient orientedGerms ≃ Quotient CenteredData.rotations where
  toFun := Quotient.lift (fun A : Compact => Quotient.mk _ A.data)
    (fun _ _ h => Quotient.sound (relate.mp h))
  invFun := Quotient.lift (fun m : CenteredData => Quotient.mk _ m.realize)
    (fun _ _ h => Quotient.sound (CenteredData.realize_iff.mpr h))
  left_inv x := Quotient.inductionOn x fun A => Quotient.sound A.realize_data
  right_inv y := Quotient.inductionOn y fun m => Quotient.sound (data_realize m)

/-- Dropping both orientations gives the signed orthogonal action. -/
def signedClassification : Quotient allGerms ≃ Quotient CenteredData.signed where
  toFun := Quotient.lift (fun A : Compact => Quotient.mk _ A.data)
    (fun _ _ h => Quotient.sound (relate_signed.mp h))
  invFun := Quotient.lift (fun m : CenteredData => Quotient.mk _ m.realize)
    (fun _ _ h => Quotient.sound (CenteredData.realize_signed_iff.mpr h))
  left_inv x := Quotient.inductionOn x fun A => Quotient.sound A.realize_data.forget
  right_inv y := Quotient.inductionOn y fun m => Quotient.sound (data_realize_signed m)

/-- Every centered chart of the same oriented germ computes the same orbit. -/
theorem unmarked_spec {A B : Compact} (h : A.Unmarked B) (hb : Centered B.moments) :
    unmarkedClassification (Quotient.mk _ A) = Quotient.mk _ ⟨B.moments, B.admissible, hb⟩ := by
  change Quotient.mk _ A.data = _
  exact Quotient.sound ((centered_iff A.center_spec.2 hb).mp (A.center_spec.1.symm.trans h))

theorem signed_spec {A B : Compact} (h : A.Unoriented B) (hb : Centered B.moments) :
    signedClassification (Quotient.mk _ A) = Quotient.mk _ ⟨B.moments, B.admissible, hb⟩ := by
  change Quotient.mk _ A.data = _
  exact Quotient.sound
    ((unoriented_iff A.center_spec.2 hb).mp (A.center_spec.1.symm.forget.trans h))

theorem quotient_bijections :
    Function.Bijective unmarkedClassification ∧ Function.Bijective signedClassification :=
  ⟨unmarkedClassification.bijective, signedClassification.bijective⟩

end Compact

end

end StationaryEnds.Punctured
