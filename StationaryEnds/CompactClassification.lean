module

public import StationaryEnds.OriginFrame
public import StationaryEnds.Completion.CompactAdapter

/-!
# The marked classification in arbitrary analytic completion charts

The domain consists of vacuum spacetime representatives in an arbitrary
analytic completion, quotiented by full product isometries preserving the
normalized time field, origin and frame. The invariant is the pair of
original Geroch–Hansen sequences. All reductions and chart changes use
these same data.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

open SectionChange Marked

namespace Compact

variable {A B : Compact}

theorem to_radial (D : Radialization A 0) (E : Radialization B 0)
    (h : A.Isometric B) : D.rep.Isometric E.rep := by
  obtain ⟨Φ, Ψ, T, U⟩ := h
  have V := D.link.compose (T.compose (E.link.reverse outer_stable inner_stable))
  exact ⟨_, _, V.radial, conjugate_marked D E T U⟩

theorem of_radial (D : Radialization A 0) (E : Radialization B 0)
    (h : D.rep.Isometric E.rep) : A.Isometric B := by
  obtain ⟨Φ, Ψ, T, U⟩ := h
  have V := (D.link.reverse outer_stable inner_stable).compose
    ((Link.of_radial T).compose E.link)
  exact ⟨_, _, V, conjugate_preserves D E (marked_projection T U)⟩

/-- An arbitrary isometry of marked product ends fixes every moment, and
equality of the lists constructs such an isometry on full neighborhoods. -/
theorem isometric_iff : A.Isometric B ↔ A.moments = B.moments := by
  obtain ⟨D⟩ := A.radialize 0
  obtain ⟨E⟩ := B.radialize 0
  rw [← D.fixed, ← E.fixed, ← Representative.isometric_iff]
  exact ⟨to_radial D E, of_radial D E⟩

theorem admissible (A : Compact) : Admissible A.moments := by
  obtain ⟨D⟩ := A.radialize 0
  rw [← D.fixed]
  exact Marked.admissible (Quotient.mk Representative.sameGerm D.rep)

theorem realize {m : Moments × Moments} (h : Admissible m) : ∃ A : Compact, A.moments = m := by
  obtain ⟨A, hm, -⟩ := realize_admissible h
  exact ⟨compactRepresentative A, hm⟩

def equivalent : Setoid Compact where
  r := Isometric
  iseqv := by
    constructor
    · exact fun _ => isometric_iff.mpr rfl
    · exact fun h => isometric_iff.mpr (isometric_iff.mp h).symm
    · exact fun h k => isometric_iff.mpr ((isometric_iff.mp h).trans (isometric_iff.mp k))

abbrev Germ := Quotient equivalent

def invariant : Germ → {m // Admissible m} :=
  Quotient.lift (fun A : Compact => ⟨A.moments, A.admissible⟩)
    (fun _ _ h => Subtype.ext (isometric_iff.mp h))

theorem classification : Function.Bijective invariant := by
  constructor
  · intro X Y
    refine Quotient.inductionOn₂ X Y ?_
    intro A B h
    exact Quotient.sound (isometric_iff.mpr (congrArg Subtype.val h))
  · intro m
    obtain ⟨A, hA⟩ := realize m.property
    exact ⟨Quotient.mk equivalent A, Subtype.ext hA⟩

end Compact

end

end StationaryEnds.Punctured
