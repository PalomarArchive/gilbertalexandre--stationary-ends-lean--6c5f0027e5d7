module

public import StationaryEnds.OrientationFrame

/-!
# Unmarked stationary spacetime germs

The domain consists of actual smooth spacetime isometries on full
product tails. Time orientation is the sign of a Lorentzian pairing.
No derivative of the map is prescribed. For centered representatives
the quotient is by proper frame rotations. Dropping both orientations
also allows reflections and time reversal.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Set SectionChange Marked Matrix Eikonal
open scoped ContDiff RealInnerProductSpace

noncomputable section

open Full4D

def Compact.Unmarked (A B : Compact) : Prop :=
  ∃ Φ Ψ, Bare innerEnd innerEnd A.metric B.metric Φ Ψ ∧
    Oriented innerEnd Φ ∧ Future innerEnd B.metric Φ

def Compact.Unoriented (A B : Compact) : Prop :=
  ∃ Φ Ψ, Bare innerEnd innerEnd A.metric B.metric Φ Ψ

def Related (m n : ListPair) : Prop :=
  ∃ O : Eikonal.Mat, Oᵀ * O = 1 ∧ O.det = 1 ∧ m = action O 1 n

def RelatedSigned (m n : ListPair) : Prop :=
  ∃ (O : Eikonal.Mat) (ε : ℝ), Oᵀ * O = 1 ∧ (ε = 1 ∨ ε = -1) ∧ m = action O ε n

namespace Compact

variable {A B C : Compact}

theorem isometric_oriented (h : A.Isometric B) :
    ∃ Φ Ψ, Link innerEnd innerEnd A.metric B.metric Φ Ψ ∧ Oriented innerEnd Φ := by
  obtain ⟨Φ, Ψ, T, U⟩ := h
  exact ⟨Φ, Ψ, T, T.oriented_iff.mpr (by rw [frame_identity U.frame, Matrix.det_one])⟩

theorem unmarked_iff_link :
    A.Unmarked B ↔
      ∃ Φ Ψ, Link innerEnd innerEnd A.metric B.metric Φ Ψ ∧ Oriented innerEnd Φ := by
  constructor
  · rintro ⟨Φ, Ψ, T, ho, hf⟩
    by_cases hn : B.moments = 0
    · exact isometric_oriented (isometric_iff.mpr ((T.zero_iff.mpr hn).trans hn.symm))
    exact ⟨Φ, Ψ, T.future_link hn hf, ho⟩
  · rintro ⟨Φ, Ψ, T, ho⟩
    exact ⟨Φ, Ψ, T.bare, ho, T.future B.time_negative⟩

theorem Isometric.unmarked (h : A.Isometric B) : A.Unmarked B :=
  unmarked_iff_link.mpr (isometric_oriented h)

theorem Unmarked.refl (A : Compact) : A.Unmarked A :=
  (isometric_iff.mpr rfl).unmarked

theorem Unmarked.symm (h : A.Unmarked B) : B.Unmarked A := by
  obtain ⟨Φ, Ψ, T, ho⟩ := unmarked_iff_link.mp h
  exact unmarked_iff_link.mpr
    ⟨_, _, T.reverse inner_stable inner_stable, T.bare.reverse_oriented inner_stable ho⟩

theorem Unmarked.trans (h : A.Unmarked B) (k : B.Unmarked C) : A.Unmarked C := by
  obtain ⟨Φ, Ψ, T, ho⟩ := unmarked_iff_link.mp h
  obtain ⟨F, G, U, hu⟩ := unmarked_iff_link.mp k
  exact unmarked_iff_link.mpr
    ⟨_, _, T.compose U, T.bare.compose_oriented U.bare ho hu⟩

theorem Unmarked.forget (h : A.Unmarked B) : A.Unoriented B := by
  obtain ⟨Φ, Ψ, T, _⟩ := h
  exact ⟨Φ, Ψ, T⟩

theorem Unoriented.symm (h : A.Unoriented B) : B.Unoriented A := by
  obtain ⟨Φ, Ψ, T⟩ := h
  exact ⟨Ψ, Φ, T.reverse inner_stable⟩

theorem Unoriented.trans (h : A.Unoriented B) (k : B.Unoriented C) : A.Unoriented C := by
  obtain ⟨Φ, Ψ, T⟩ := h
  obtain ⟨F, G, U⟩ := k
  exact ⟨_, _, T.compose U⟩

theorem centered_chart (A : Compact) : ∃ B : Compact, A.Unmarked B ∧ Centered B.moments := by
  obtain ⟨_, _, _, _, N, h⟩ := A.centered_normalization
  have T := normal_link_end N
  have hf : frame (rise _) = 1 := frame_identity
    (show HasFDerivAt (pointed (rise _)) (ContinuousLinearMap.id ℝ Point) 0 from
      (pointed_rise N.change.vertex).symm ▸ N.change.frame)
  have ho := T.oriented_iff.mpr (by rw [hf, Matrix.det_one])
  exact ⟨normalEnd A N, (unmarked_iff_link.mpr ⟨_, _, T, ho⟩).symm, h⟩

theorem centered_iff (ha : Centered A.moments) (hb : Centered B.moments) :
    A.Unmarked B ↔ Related A.moments B.moments := by
  constructor
  · intro h
    obtain ⟨_, _, T, ho⟩ := unmarked_iff_link.mp h
    exact ⟨_, T.orthogonal, T.oriented_iff.mp ho, T.centered_action ha hb⟩
  · rintro ⟨O, hO, hd, he⟩
    have hs : (1:ℝ) = 1 ∨ (1:ℝ) = -1 := Or.inl rfl
    have hm : A.Isometric (B.rotate hO hs) := isometric_iff.mpr
      (he.trans (B.rotate_moments hO hs).symm)
    have T := (B.rotate_bare hO hs).link (orient_time O 1)
    exact hm.unmarked.trans (unmarked_iff_link.mpr ⟨_, _, T, orient_positive hd⟩)

theorem unoriented_iff (ha : Centered A.moments) (hb : Centered B.moments) :
    A.Unoriented B ↔ RelatedSigned A.moments B.moments := by
  constructor
  · rintro ⟨Φ, Ψ, T⟩
    by_cases hn : B.moments = 0
    · exact ⟨1, 1, by simp, Or.inl rfl, by rw [action_identity, T.zero_iff.mpr hn, hn]⟩
    obtain ⟨ε, hε, ht⟩ := T.stationary hn
    exact ⟨frame Φ, ε, (T.frame_data hε ht).2, hε, T.centered_action ha hb hε ht⟩
  · rintro ⟨O, ε, hO, hε, he⟩
    have hm : A.Isometric (B.rotate hO hε) := isometric_iff.mpr
      (he.trans (B.rotate_moments hO hε).symm)
    exact hm.unmarked.forget.trans ⟨_, _, B.rotate_bare hO hε⟩

end Compact

end

end StationaryEnds.Punctured
