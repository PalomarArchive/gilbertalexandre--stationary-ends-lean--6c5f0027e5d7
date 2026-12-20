module

public import StationaryEnds.VacuumEnd.SectionPullback
public import StationaryEnds.Completion.EntryClassification

/-!
# Physical ADM fluxes in the charts of Theorems 2 and 3

The spatial change is fixed by the exterior-completion theorem. After
the two Kelvin inversions cancel, the remaining freedom is a smooth
change of time section. The fluxes below are computed on the pullback
of the input spacetime by this explicit change of coordinates.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000

open StationaryEnds.Elliptic Eikonal SectionChange StationaryEnds.Punctured
open Marked (Representative Transform atEnd)
open ADM (infinity)

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords}
  {Y : R3 → R3} {n : ℕ} {s d : ℝ} {G : Spacetime}

theorem kelvin_cancel (Y : R3 → R3) :
    rise (radialChange Y) ∘ rise kelvin = rise (ADM.inCoords Y) := by
  funext p
  ext i
  cases i using Fin.cases with
  | zero => rw [Function.comp_apply,zero_rise,zero_rise,zero_rise]
  | succ i =>
    change spat (rise (radialChange Y) (rise kelvin p)) i = spat (rise (ADM.inCoords Y) p) i
    rw [spat_rise,spat_rise,spat_rise,radialChange,Function.comp_apply]
    by_cases hn : spat p = 0
    · simp [hn,kelvin]
    rw [kelvin_twice hn]

theorem kelvin_opposite {H : Spacetime}
    (T : Link atEnd innerEnd G H (rise kelvin) (rise kelvin)) :
    ∀ᶠ p in atEnd, (jacMat (rise kelvin) p).det < 0 := by
  have hn : ∀ᶠ p in atEnd, spat p ≠ 0 := by
    rw [outer_eq]
    exact tendsto_comap.eventually beyond_nonzero
  filter_upwards [T.bare.jacobian outer_stable,hn] with p hp hx
  have he := congrArg Matrix.det hp
  rw [det_mul,det_one] at he
  refine lt_of_le_of_ne ?_ (right_ne_zero_of_mul_eq_one he)
  have hd := (contDiffAt_kelvin (k:=1) (radS_pos hx).ne').differentiableAt one_ne_zero
  rw [rise_jac hd,det_affA,one_mul,kelvin_sign _ hx,neg_one_mul]
  exact neg_nonpos.mpr (abs_nonneg _)

theorem AnalyticEnd.exterior_link
    (h : AnalyticEnd Q (hansenPair v w) Y) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ α (vec y)) :
    ∃ (D : Representative) (Ψ : Transform),
      Link atEnd atEnd D.metric (stat4 (inCoords v) α (inCoords Q))
        (rise (ADM.inCoords Y)) Ψ ∧ Oriented atEnd (rise (ADM.inCoords Y)) := by
  obtain ⟨d⟩ := h.chart
  obtain ⟨r,U,he⟩ := h.fields
  obtain ⟨a,hp,hs'⟩ := he.full.radial_solution he.gauge
  let P : Marked.Orbit := ⟨a,hp,inCoords (pulledG Q Y),inCoords (U 0),inCoords (U 1),hs'⟩
  obtain ⟨D,_,T⟩ := exterior_of_compact P (he.primitive d hs hv ha)
  have L := he.link d hs hv
  rw [← kelvin_cancel Y]
  refine ⟨D,_,T.compose L,?_⟩
  filter_upwards [T.diff,T.sends.eventually L.diff,kelvin_opposite T,
    T.sends.eventually (rise_opposite d hs L)] with p hd hi h₁ h₂
  rw [compose_jac hi hd,det_mul]
  exact mul_pos_of_neg_of_neg h₂ h₁

/-- The coordinates are the prescribed product change followed by the
indicated choice of time section. The integrals use the pullback metric
itself. The radial representative records the spacetime isometry. -/
def ChargedSection (G : Spacetime) (F : Transform) (c m : ℝ) : Prop :=
  ∃ (f : R3 → ℝ) (R : ℝ) (E : Representative) (Ψ : Transform),
    0 < R ∧ ContDiffOn ℝ ∞ f (exterior R) ∧ ADM.Scaled 2 E.α ∧
    E.moments.1 0 Fin.elim0 = m ∧
    Bare atEnd atEnd E.metric G (F ∘ change f) Ψ ∧
    Time atEnd (F ∘ change f) c ∧ Oriented atEnd (F ∘ change f) ∧
    Future atEnd G (F ∘ change f) ∧
    ADM.IntegrableCharges m (pullMetric (F ∘ change f) G)

theorem AnalyticEnd.charged_section
    (h : AnalyticEnd Q (hansenPair v w) Y) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ α (vec y)) :
    ∃ m, ChargedSection (stat4 (inCoords v) α (inCoords Q)) (rise (ADM.inCoords Y)) 1 m := by
  obtain ⟨D,Ψ,T,ho⟩ := h.exterior_link hs hv ha
  obtain ⟨f,R,E,hr,hf,he,hα,hf',L,hadm⟩ := T.charged_section (ADM.rise_affine _)
  refine ⟨_,f,R,E,_,hr,hf,hα,?_,L.bare,L.preserves_time,?_,L.future ?_,hadm⟩
  · rw [he]
  · filter_upwards [hf',(Marked.section_tendsto f).eventually ho,
      (Marked.section_tendsto f).eventually T.diff,
      Marked.eventually_tail.mpr ⟨R,hr,fun _ hp => (change_smooth hf).contDiffAt
        ((tail_open R).mem_nhds hp)⟩] with p hp hq hd hi
    rw [compose_jac hd (hi.differentiableAt (by simp)),det_mul]
    exact mul_pos hq hp
  · filter_upwards [exterior_space.eventually hv.vacuum] with p hp
    exact neg_lt_zero.mpr hp.lapse

theorem RawExterior.radial_charges (h : RawExterior 5 Q v α)
    (hr : ∀ᶠ y in infinity, Q y *ᵥ vec y = vec y)
    (ha : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ α (vec y)) :
    ∃ m, ChargedSection (stat4 (inCoords v) α (inCoords Q)) id 1 m := by
  obtain ⟨w,hw,he⟩ := h.radial hr
  have h₀ : rise (ADM.inCoords (id : R3 → R3)) = id := by
    funext p
    ext i
    cases i using Fin.cases <;> rfl
  rw [← h₀]
  exact he.charged_section opposite_id hw ha

theorem RawExterior.cartesian_charges (h : RawExterior 7 Q v α)
    (hs : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y)
    (ha : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ α (vec y)) :
    ∃ d, Straightens 6 (exteriorConnection (physicalForm Q)) d ∧
      ∃ m, ChargedSection (stat4 (inCoords v) α (inCoords Q))
        (rise (ADM.inCoords (displaced d))) 1 m := by
  obtain ⟨w,d,hw,hd,he⟩ := h.cartesian hs
  exact ⟨d,hd,he.charged_section (opposite_displaced hd) hw ha⟩

variable {F F' T T' : Transform} {c c' m m' : ℝ} {G' : Spacetime}

theorem ChargedSection.invariant (h : ChargedSection G F c m)
    (h' : ChargedSection G' F' c' m') (H : Bare atEnd atEnd G G' T T') : m = m' := by
  obtain ⟨_,_,D,_,_,_,_,rfl,L,_⟩ := h
  obtain ⟨_,_,E,_,_,_,_,rfl,L',_⟩ := h'
  have U := (compactRepresentative_link D).bare.compose L
  have U' := (compactRepresentative_link E).bare.compose L'
  exact congrArg (fun z : StationaryEnds.Tensor 0 => z Fin.elim0)
    (U.compose (H.compose (U'.reverse outer_stable))).mass_zero

theorem ChargedSection.energy_eq {A : Compact} {Φ Ψ : Transform}
    (h : ChargedSection (stat4 (inCoords v) α (inCoords Q)) F c m)
    (hr : Realizes Q v α s A Φ Ψ) : m = A.moments.1 0 Fin.elim0 := by
  obtain ⟨_,_,D,_,_,_,_,rfl,L,_⟩ := h
  have U := (compactRepresentative_link D).bare.compose L
  exact congrArg (fun z : StationaryEnds.Tensor 0 => z Fin.elim0)
    (U.compose (hr.bare.reverse outer_stable)).mass_zero

/-- Coordinates allowed by the two clauses of Theorem 2. -/
def RawEnd.chargeCoordinates (A : RawEnd) (F : Transform) : Prop :=
  F = id ∨ ∃ d, Straightens 6 (exteriorConnection (physicalForm A.Q)) d ∧
    F = rise (ADM.inCoords (displaced d))

/-- The ADM energy measured on any of the normalized decaying lifts
is exactly the rank-zero mass in the classification of the unmarked
spacetime germ. Zero is allowed even when the germ is nonflat. -/
theorem RawEnd.energy_spec (A : RawEnd) (m : ℝ) :
    CenteredData.energy (signedClassification (Quotient.mk _ A)) = m ↔
    ∃ F, A.chargeCoordinates F ∧ ChargedSection A.metric F 1 m := by
  change CenteredData.energy (Quotient.mk _ A.compact.data) = m ↔ _
  rw [A.compact.energy_eq]
  obtain ⟨_,_,hr⟩ := A.compact_spec
  constructor
  · rintro rfl
    rcases A.asymptotics with ⟨h,hg⟩ | ⟨h,hs⟩
    · obtain ⟨a,ha⟩ := h.radial_charges hg A.smooth
      exact ⟨id,Or.inl rfl,(ha.energy_eq hr) ▸ ha⟩
    · obtain ⟨d,hd,a,ha⟩ := h.cartesian_charges hs A.smooth
      exact ⟨_,Or.inr ⟨d,hd,rfl⟩,(ha.energy_eq hr) ▸ ha⟩
  · rintro ⟨_,_,h⟩
    exact (h.energy_eq hr).symm

theorem entryMap_affine (s : ℝ) (Y : R3 → R3) :
    ADM.TimeAffine (entryMap s Y) (√s)⁻¹ := by
  intro p a
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [entryMap_time,Pi.add_apply,Pi.add_apply,entryMap_time]
    simp [vector,mul_add]
  | succ i =>
    change spat (entryMap s Y (p + a • vector)) i =
      spat (entryMap s Y p + ((√s)⁻¹ * a) • vector) i
    rw [ADM.spat_translate,entryMap_space,ADM.spat_translate,entryMap_space]

/-- In the complete-end coordinates, the section uses the same
spatial chart and the same clock factor as the analytic completion.
Only its smooth time origin function remains to be chosen. -/
theorem CompleteEntry.charged_section (h : CompleteEntry Q v w s d Y)
    (hv : ∀ᶠ x in infinity, VacuumAt Q v w α x)
    (ha : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ α (vec y)) :
    ChargedSection (stat4 (inCoords v) α (inCoords Q)) (entryMap s Y) (√s)⁻¹
      ((h.radial hv ha).compact.moments.1 0 Fin.elim0) := by
  obtain ⟨_,_,hR⟩ := (h.radial hv ha).compact_spec
  obtain ⟨h₅,hg,ha'⟩ := h.estimates.vacuum h.positive h.oriented hv ha
  obtain ⟨m,hm⟩ := ((h₅ 5).raw (by decide)).radial_charges hg ha'
  rw [← hm.energy_eq hR]
  obtain ⟨f,R,E,_,hr,hf,hα,rfl,L,ht,ho,_⟩ := hm
  obtain ⟨Z,T,ht',ho',hf'⟩ := h.isometry hv ha
  have W := L.compose T
  have hc := (entryMap_affine s Y).comp (ADM.change_affine f)
  refine ⟨f,R,E,_,hr,hf,hα,rfl,W,?_,L.compose_oriented T ho ho',
    (L.link ht).compose_future T hf',?_⟩
  · simpa only [one_mul,Function.id_comp] using L.compose_time T ht ht'
  · exact hc.integrable W.metric hα

end StationaryEnds.Completion.Coupled.Ernst
