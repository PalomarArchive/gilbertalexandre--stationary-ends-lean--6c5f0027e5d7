module

public import StationaryEnds.VacuumEnd.IntrinsicCharges
public import StationaryEnds.PhysicalClassification

/-!
# ADM mass on the quotient by arbitrary spacetime isometries

The rank-zero mass moment survives the origin, frame and orientation
changes induced by an arbitrary product-germ isometry. This gives the
same signed ADM energy in all decaying radial lifts of a given end. The
flat case uses vanishing moments and needs no choice of time field.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000

open Marked SectionChange Full4D

theorem action_mass_zero (O : Eikonal.Mat) (ε : ℝ) (m : ListPair) :
    (action O ε m).1 0 = m.1 0 := by
  ext i
  simp only [action,actM,rot_apply,Fintype.prod_empty,one_mul,Fintype.sum_unique]
  exact congrArg (fun k => m.1 0 k) (Subsingleton.elim _ _)

variable {A B : Compact} {Φ Ψ : Transform}

theorem Bare.mass_zero (T : Bare innerEnd innerEnd A.metric B.metric Φ Ψ) :
    A.moments.1 0 = B.moments.1 0 := by
  by_cases h : B.moments = 0
  · rw [T.zero_iff.mpr h,h]
  obtain ⟨ε,hε,ht⟩ := T.stationary h
  obtain ⟨_,_,_,_,_,N,he⟩ := T.match_origin hε ht
  rw [← (normal_leading (n := 0) N (fun _ h => (Nat.not_lt_zero _ h).elim)).1,
    he,action_mass_zero]

theorem Compact.charged_chart (C : Compact) :
    ∃ D : Representative, D.moments = C.moments ∧ ADM.Scaled 2 D.α ∧
      ADM.IntegrableCharges (C.moments.1 0 Fin.elim0) D.metric ∧
      ∃ P Q, Link atEnd innerEnd D.metric C.metric P Q := by
  obtain ⟨D⟩ := C.radialize 0
  obtain ⟨E,hE,hα,hadm⟩ := D.rep.charged_section
  have he := Representative.equivalent_iff.mp hE
  obtain ⟨_,_,T,_⟩ := Representative.isometric_iff.mpr he
  exact ⟨E,he.trans D.fixed,hα,D.fixed ▸ hadm,_,_,(Link.of_radial T).compose D.link⟩

theorem Bare.charges {D : Representative}
    (T : Bare innerEnd atEnd A.metric D.metric Φ Ψ) (hα : ADM.Scaled 2 D.α) :
    ADM.IntegrableCharges (A.moments.1 0 Fin.elim0) D.metric := by
  have U := T.compose ((compactRepresentative_link D).bare.reverse outer_stable)
  rw [U.mass_zero]
  exact D.charges hα

theorem Bare.radial_charges {D E : Representative}
    (T : Bare atEnd atEnd D.metric E.metric Φ Ψ) (hα : ADM.Scaled 2 E.α) :
    ADM.IntegrableCharges (D.moments.1 0 Fin.elim0) E.metric :=
  ((compactRepresentative_link D).bare.compose T).charges hα

/-- The radial chart may differ from the original physical frame by
an arbitrary germ isometry, including a reversal of time or space. -/
theorem FramedEnd.charges {C : FramedEnd} {D : Representative}
    (T : Bare innerEnd atEnd C.spacetime.metric D.metric Φ Ψ) (hα : ADM.Scaled 2 D.α) :
    ADM.IntegrableCharges (C.moments.1 0 Fin.elim0) D.metric := by
  rw [C.moments_compact]
  exact ((C.spacetime.frame_link C.axes).bare.compose T).charges hα

theorem FramedEnd.charged_chart (C : FramedEnd) :
    ∃ D : Representative, D.moments = C.moments ∧ ADM.Scaled 2 D.α ∧
      ADM.IntegrableCharges (C.moments.1 0 Fin.elim0) D.metric ∧
      ∃ P Q, Link innerEnd atEnd C.spacetime.metric D.metric P Q := by
  rw [C.moments_compact]
  obtain ⟨D,hd,hα,hadm,_,_,T⟩ := C.compact.charged_chart
  exact ⟨D,hd,hα,hadm,_,_,((C.spacetime.frame_link C.axes).reverse inner_stable inner_stable).compose
    (T.reverse outer_stable inner_stable)⟩

/-- The signed rest energy descends to the full spacetime-isometry
quotient. It is independent of the origin and frame, including the
case with vanishing monopole and nonzero higher moments. -/
noncomputable def PhysicalEnd.energy : Quotient PhysicalEnd.allGerms → ℝ :=
  Quotient.lift (fun C => C.canonical.moments.1 0 Fin.elim0) fun _ _ h => by
    obtain ⟨_,_,T⟩ := PhysicalEnd.canonical_signed_iff.mp h
    rw [T.mass_zero]

theorem PhysicalEnd.energy_eq (C : PhysicalEnd) (e : Frame (C.h 0)) :
    energy (Quotient.mk _ C) = (C.moments e).1 0 Fin.elim0 := by
  change C.canonical.moments.1 0 Fin.elim0 = _
  rw [C.moments_framed]
  have T := (C.frame_link (Frame.ofPositive C.chart.positive)).bare
  exact congrArg (fun z : Tensor 0 => z Fin.elim0)
    (T.compose ((C.frame_link e).bare.reverse inner_stable)).mass_zero

theorem PhysicalEnd.energy_spec (C : PhysicalEnd) (m : ℝ) :
    energy (Quotient.mk _ C) = m ↔
    ∃ (D : Representative) (P Q : Transform), ADM.Scaled 2 D.α ∧
      Bare innerEnd atEnd C.metric D.metric P Q ∧
      ADM.IntegrableCharges m D.metric := by
  let A : FramedEnd := ⟨C,Frame.ofPositive C.chart.positive⟩
  rw [C.energy_eq A.axes]
  constructor
  · rintro rfl
    obtain ⟨D,_,hα,hadm,P,Q,T⟩ := A.charged_chart
    exact ⟨D,P,Q,hα,T.bare,hadm⟩
  · rintro ⟨D,_,_,hα,T,hadm⟩
    have h := FramedEnd.charges (C := A) T hα
    exact tendsto_nhds_unique (h.1 0).2.2.2.1 (hadm.1 0).2.2.2.1

/-- The mass functional on the signed and the oriented moment quotients. -/
noncomputable def CenteredData.energy : Quotient CenteredData.signed → ℝ :=
  Quotient.lift (fun m => m.val.1 0 Fin.elim0) fun m n h => by
    obtain ⟨O,ε,_,_,he⟩ := (show RelatedSigned m n from h)
    rw [he,action_mass_zero]

noncomputable def CenteredData.orientedEnergy : Quotient CenteredData.rotations → ℝ :=
  Quotient.lift (fun m => m.val.1 0 Fin.elim0) fun m n h => by
    obtain ⟨O,_,_,he⟩ := (show Related m n from h)
    rw [he,action_mass_zero]

theorem Compact.energy_eq (C : Compact) :
    CenteredData.energy (Quotient.mk _ C.data) = C.moments.1 0 Fin.elim0 := by
  obtain ⟨_,_,T⟩ := C.center_spec.1.forget
  exact congrArg (fun z : Tensor 0 => z Fin.elim0) T.mass_zero.symm

theorem PhysicalEnd.energy_classification (x : Quotient PhysicalEnd.allGerms) :
    energy x = CenteredData.energy (signedClassification x) := by
  exact Quotient.inductionOn x fun C => C.canonical.energy_eq.symm

end StationaryEnds.Punctured
