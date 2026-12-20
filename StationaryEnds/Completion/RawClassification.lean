module

public import StationaryEnds.Completion.ProductClassification
public import StationaryEnds.Completion.TwistNormalization
public import StationaryEnds.Completion.RecoveredMoments

/-!
# Classification of raw vacuum exteriors

The physical input is a Ricci-flat four-dimensional metric in a
stationary product chart with the finite-order bounds of Theorem 2.
Its germ is taken modulo arbitrary smooth spacetime isometries on
cofinal products. The two quotient bijections use centered geometric
moments. Surjectivity includes the ADM charges of the very same end.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Matrix SectionChange StationaryEnds.Punctured
open Marked (Transform Admissible atEnd)

/-- A physical vacuum end in one of the two coordinate regimes of
Theorem 2. There is no compact chart, twist or time-section decay in
the input. -/
structure RawEnd where
  Q : MetricField
  v : Scalar
  α : Coords → Coords
  smooth : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)
  asymptotics :
    (RawExterior 5 Q v α ∧ ∀ᶠ y in infinity, Q y *ᵥ vec y = vec y) ∨
    (RawExterior 7 Q v α ∧ ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y)

namespace RawEnd

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords}
  {A B : RawEnd} {C D : Compact} {Φ Ψ : Transform}

noncomputable def metric (A : RawEnd) : Spacetime := stat4 (inCoords A.v) A.α (inCoords A.Q)

def Unmarked (A B : RawEnd) : Prop := Product.OrientedIso atEnd A.metric B.metric
def Unoriented (A B : RawEnd) : Prop := Product.Iso atEnd A.metric B.metric

/-- All-order metric decay and normalization of the Killing field
suffice without any prescribed derivative rates on the other fields. -/
noncomputable def normalized (h : ∀ᶠ x in infinity, RawVacuumAt Q v α x)
    (hq : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y)
    (hd : ∀ n, MetricDecay n Q) (hv : Tendsto v infinity (𝓝 1)) : RawEnd :=
  ⟨Q,v,α,h.mono fun _ hx => hx.shift,Or.inr ⟨by
    obtain ⟨_,_,he⟩ := RawVacuumAt.exterior h hq hd hv
    exact (he 7).raw (by decide),hq⟩⟩

theorem completion (A : RawEnd) : ∃ C Φ Ψ, Realizes A.Q A.v A.α 1 C Φ Ψ := by
  rcases A.asymptotics with ⟨h,hr⟩ | ⟨h,hs⟩
  · obtain ⟨_,hw,he⟩ := h.radial hr
    exact compactifies_realizes (he.spacetime opposite_id hw A.smooth)
      (h.vacuum.mono fun _ hx => hx.lapse) opposite_id
  · obtain ⟨_,_,hw,hd,he⟩ := h.cartesian hs
    exact compactifies_realizes (he.spacetime (opposite_displaced hd) hw A.smooth)
      (h.vacuum.mono fun _ hx => hx.lapse) (opposite_displaced hd)

noncomputable def compact (A : RawEnd) : Compact := Classical.choose A.completion

theorem compact_spec (A : RawEnd) : ∃ Φ Ψ, Realizes A.Q A.v A.α 1 A.compact Φ Ψ :=
  Classical.choose_spec A.completion

theorem unmarked_iff : A.Unmarked B ↔ A.compact.Unmarked B.compact := by
  obtain ⟨_,_,h⟩ := A.compact_spec
  obtain ⟨_,_,h'⟩ := B.compact_spec
  exact h.oriented_iff h'

theorem unoriented_iff : A.Unoriented B ↔ A.compact.Unoriented B.compact := by
  obtain ⟨_,_,h⟩ := A.compact_spec
  obtain ⟨_,_,h'⟩ := B.compact_spec
  exact h.iso_iff h'

theorem chart_independence {s : ℝ} (h : Realizes A.Q A.v A.α s C Φ Ψ) :
    A.compact.Unmarked C := by
  obtain ⟨_,_,h'⟩ := A.compact_spec
  exact h'.same_end h

/-- Every admissible pair occurs on a raw physical end with complete
constant-time slices, the prescribed ADM energy and zero momentum.
The product chart identifying it computes those same moments. -/
theorem prescribed {m : ListPair} (hm : Admissible m) :
    ∃ (A : RawEnd) (C : Compact) (Φ Ψ : Transform),
      Realizes A.Q A.v A.α 1 C Φ Ψ ∧ C.moments = m ∧
      ADM.SliceCharges (m.1 0 Fin.elim0) A.metric := by
  obtain ⟨hM,hJ,hFM,hFJ,hJ₀⟩ := hm
  obtain ⟨ρ,P,α,r,U,_,_,hv,hr,hα,_,hadm,he,hg⟩ :=
    Realization.prescribed_moments_completion hM hJ hFM hFJ hJ₀
  have hs : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (shiftComp α) (vec x) := by
    filter_upwards [hα.1] with x hx
    exact contDiffAt_pi.mpr fun i =>
      (hx.comp (vec x) coordMap.contDiff.contDiffAt).clm_apply (contDiffAt_const (c:=ev i))
  let A : RawEnd := ⟨Realization.metric ρ P,Realization.lapse ρ P,shiftComp α,hs,
    Or.inl ⟨(hv 5).raw (by decide),hr⟩⟩
  obtain ⟨d⟩ : Nonempty (KelvinDiffeo ∞ (id ∘ ADM.invert)) := KelvinDiffeo.inversion
  let B : Compact :=
    ⟨radS,inCoords (pulledG A.Q id),inCoords (U 0),inCoords (U 1),
      StationaryEnds.Punctured.pullForm (radialChange id) A.α,
      he.full.toChart,he.full.mass,he.full.current,
      he.primitive d opposite_id (hv 5) hs,he.vacuum d opposite_id (hv 5) hs⟩
  have hl := he.link d opposite_id (hv 5)
  refine ⟨A,B,_,_,Realizes.of_link ((hv 5).vacuum.mono fun _ hx => hx.lapse) hl
    (rise_opposite d opposite_id hl),?_,hadm⟩
  exact Prod.ext (funext fun n => (hg n).1) (funext fun n => (hg n).2)

theorem realize (C : Compact) : ∃ A : RawEnd, A.compact.Unmarked C := by
  obtain ⟨A,B,_,_,h,he,_⟩ := prescribed C.admissible
  exact ⟨A,(chart_independence h).trans
    (Compact.Isometric.unmarked (Compact.isometric_iff.mpr he))⟩

def orientedGerms : Setoid RawEnd where
  r := Unmarked
  iseqv := ⟨fun _ => unmarked_iff.mpr (Compact.Unmarked.refl _),
    fun h => unmarked_iff.mpr (unmarked_iff.mp h).symm,
    fun h k => unmarked_iff.mpr ((unmarked_iff.mp h).trans (unmarked_iff.mp k))⟩

def allGerms : Setoid RawEnd where
  r := Unoriented
  iseqv := ⟨fun _ => unoriented_iff.mpr (Compact.Unmarked.refl _).forget,
    fun h => unoriented_iff.mpr (unoriented_iff.mp h).symm,
    fun h k => unoriented_iff.mpr ((unoriented_iff.mp h).trans (unoriented_iff.mp k))⟩

noncomputable def orientedChart : Quotient orientedGerms ≃ Quotient Compact.orientedGerms :=
  Equiv.ofBijective (Quotient.lift (fun A : RawEnd => Quotient.mk _ A.compact)
    (fun _ _ h => Quotient.sound (unmarked_iff.mp h))) (by
      constructor
      · intro x y
        refine Quotient.inductionOn₂ x y ?_
        exact fun _ _ h => Quotient.sound (unmarked_iff.mpr (Quotient.exact h))
      · intro y
        refine Quotient.inductionOn y ?_
        intro C
        obtain ⟨A,hA⟩ := realize C
        exact ⟨Quotient.mk _ A,Quotient.sound hA⟩)

noncomputable def allChart : Quotient allGerms ≃ Quotient Compact.allGerms :=
  Equiv.ofBijective (Quotient.lift (fun A : RawEnd => Quotient.mk _ A.compact)
    (fun _ _ h => Quotient.sound (unoriented_iff.mp h))) (by
      constructor
      · intro x y
        refine Quotient.inductionOn₂ x y ?_
        exact fun _ _ h => Quotient.sound (unoriented_iff.mpr (Quotient.exact h))
      · intro y
        refine Quotient.inductionOn y ?_
        intro C
        obtain ⟨A,hA⟩ := realize C
        exact ⟨Quotient.mk _ A,Quotient.sound hA.forget⟩)

/-- The oriented physical germs, with no stationary field marked. -/
noncomputable def unmarkedClassification : Quotient orientedGerms ≃ Quotient CenteredData.rotations :=
  orientedChart.trans Compact.unmarkedClassification

/-- Forgetting both orientations gives the signed orthogonal action. -/
noncomputable def signedClassification : Quotient allGerms ≃ Quotient CenteredData.signed :=
  allChart.trans Compact.signedClassification

theorem quotient_bijections :
    Function.Bijective unmarkedClassification ∧ Function.Bijective signedClassification :=
  ⟨unmarkedClassification.bijective,signedClassification.bijective⟩

theorem classification_spec {s : ℝ} (h : Realizes A.Q A.v A.α s C Φ Ψ) (hc : Centered C.moments) :
    unmarkedClassification (Quotient.mk _ A) = Quotient.mk _ ⟨C.moments,C.admissible,hc⟩ ∧
    signedClassification (Quotient.mk _ A) = Quotient.mk _ ⟨C.moments,C.admissible,hc⟩ :=
  ⟨Compact.unmarked_spec (chart_independence h) hc,
    Compact.signed_spec (chart_independence h).forget hc⟩

end RawEnd

end StationaryEnds.Completion.Coupled.Ernst
