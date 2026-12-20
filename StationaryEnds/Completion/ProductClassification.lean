module

public import StationaryEnds.Completion.EntryLink
public import StationaryEnds.PhysicalClassification

/-!
# Isometries of vacuum exteriors and their compact ends

Both inversions reverse orientation. Conjugating a spacetime isometry
through the two changes therefore preserves its orientation sign.
The time condition also survives the two positive changes in clock
rate. This identifies the actual spacetime germ with its geometric
moment class independently of the chart used for completion.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Matrix SectionChange StationaryEnds.Punctured
open Marked (Transform)

namespace Product

/-- Bare isometry with both orientations preserved. -/
def OrientedIso (l : Filter Event) (g h : Spacetime) : Prop :=
  ∃ Φ Ψ, Bare l l g h Φ Ψ ∧ Oriented l Φ ∧ Future l h Φ

/-- Bare isometry with neither orientation imposed. -/
def Iso (l : Filter Event) (g h : Spacetime) : Prop :=
  ∃ Φ Ψ, Bare l l g h Φ Ψ

/-- A chart containing one spatial inversion, with a positive constant
change in time unit. This is a condition on the charts alone. The
isometries between spacetimes need not respect the time coordinate. -/
structure ChartChange (l m : Filter Event) (g h : Spacetime) (Φ Ψ : Transform) : Prop where
  bare : Bare l m g h Φ Ψ
  scale : ∃ s : ℝ, 0 < s ∧ Time l Φ s
  negative : ∀ᶠ p in l, (jacMat Φ p).det < 0

variable {l m n : Filter Event} {g h k a b : Spacetime} {Φ Ψ Υ Χ : Transform}

theorem ChartChange.reverse (T : ChartChange l m g h Φ Ψ) (hl : Stable l) (hm : Stable m) :
    ChartChange m l h g Ψ Φ := by
  obtain ⟨s,hs,ht⟩ := T.scale
  refine ⟨T.bare.reverse hm,⟨s⁻¹,inv_pos.mpr hs,?_⟩,?_⟩
  · filter_upwards [T.bare.returns.eventually (hl T.bare.left),T.bare.right,
      T.bare.returns.eventually T.bare.diff,T.bare.diff_inv,
      T.bare.returns.eventually ht] with p he hr hd hi hh
    change Φ (Ψ p) = p at hr
    have h := congrArg (fun L : Event →L[ℝ] Event => L vector)
      ((show Ψ ∘ Φ =ᶠ[𝓝 (Ψ p)] id from he).fderiv_eq (𝕜:=ℝ))
    rw [fderiv_comp _ (by rwa [hr]) hd,ContinuousLinearMap.comp_apply,fderiv_id,
      ContinuousLinearMap.id_apply,hr,hh,map_smul] at h
    exact (eq_inv_smul_iff₀ hs.ne').mpr h
  · filter_upwards [(T.bare.reverse hm).jacobian hm,T.bare.returns.eventually T.negative]
      with p hp hq
    have he := congrArg Matrix.det hp
    rw [det_mul,det_one] at he
    exact neg_of_mul_pos_right (by rw [he]; exact one_pos) hq.le

theorem ChartChange.future_left (T : ChartChange l m g h Φ Ψ)
    (U : Bare m n h k Υ Χ) (hu : Future m k Υ) : Future l k (Υ ∘ Φ) := by
  obtain ⟨s,hs,ht⟩ := T.scale
  filter_upwards [T.bare.diff,T.bare.sends.eventually U.diff,ht,T.bare.sends.eventually hu]
    with p hd hi he hh
  rw [fderiv_comp _ hi hd,ContinuousLinearMap.comp_apply,he,map_smul,smul_dotProduct,
    smul_eq_mul]
  exact mul_neg_of_pos_of_neg hs hh

theorem ChartChange.future_right (U : ChartChange m n h k Υ Χ)
    (T : Bare l m g h Φ Ψ) (ht : Future l h Φ) : Future l k (Υ ∘ Φ) := by
  obtain ⟨s,hs,hu⟩ := U.scale
  filter_upwards [T.diff,T.sends.eventually U.bare.diff,T.sends.eventually U.bare.metric,
    T.sends.eventually hu,ht] with p hd hi he hh hj
  rw [Marked.pairing_pull hi he,hh,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul] at hj
  rw [fderiv_comp _ hi hd,ContinuousLinearMap.comp_apply]
  exact neg_of_mul_neg_right hj hs.le

theorem ChartChange.conjugate (T : ChartChange l m g h Φ Ψ)
    (U : ChartChange m l k a Υ Χ) (hi : OrientedIso m h k) : OrientedIso l g a := by
  obtain ⟨F,G,hf,ho,ht⟩ := hi
  have he := hf.compose U.bare
  refine ⟨_,_,T.bare.compose he,?_,T.future_left he (U.future_right hf ht)⟩
  filter_upwards [T.bare.diff,T.bare.sends.eventually he.diff,T.bare.sends.eventually hf.diff,
    T.bare.sends.eventually (hf.sends.eventually U.bare.diff),T.negative,
    T.bare.sends.eventually ho,T.bare.sends.eventually (hf.sends.eventually U.negative)]
    with p h1 h2 h3 h4 h5 h6 h7
  rw [compose_jac h2 h1,compose_jac h4 h3,det_mul,det_mul]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h7 h6) h5

theorem ChartChange.oriented_iff (T : ChartChange l m g h Φ Ψ)
    (U : ChartChange l m a b Υ Χ) (hl : Stable l) (hm : Stable m) :
    OrientedIso m h b ↔ OrientedIso l g a :=
  ⟨T.conjugate (U.reverse hl hm),(T.reverse hl hm).conjugate U⟩

theorem ChartChange.iso_iff (T : ChartChange l m g h Φ Ψ)
    (U : ChartChange l m a b Υ Χ) (hl : Stable l) (hm : Stable m) :
    Iso m h b ↔ Iso l g a := by
  constructor
  · rintro ⟨_,_,H⟩
    exact ⟨_,_,T.bare.compose (H.compose (U.bare.reverse hm))⟩
  · rintro ⟨_,_,H⟩
    exact ⟨_,_,(T.reverse hl hm).bare.compose (H.compose U.bare)⟩

end Product

variable {Q Q' : MetricField} {v v' w : Scalar} {α α' : Coords → Coords}
  {s s' : ℝ} {A B : Compact} {Φ Ψ Υ Χ : Transform} {Y : R3 → R3}

namespace Realizes

theorem chart (h : Realizes Q v α s A Φ Ψ) :
    Product.ChartChange innerEnd Marked.atEnd A.metric
      (stat4 (inCoords v) α (inCoords Q)) Φ Ψ :=
  ⟨h.bare,⟨_,inv_pos.mpr (Real.sqrt_pos.mpr h.positive),h.time⟩,h.opposite⟩

theorem of_link (hv : ∀ᶠ x in infinity, 0 < v x)
    (hl : Link innerEnd Marked.atEnd A.metric (stat4 (inCoords v) α (inCoords Q)) Φ Ψ)
    (ho : ∀ᶠ p in innerEnd, (jacMat Φ p).det < 0) : Realizes Q v α 1 A Φ Ψ := by
  refine ⟨one_pos,hl.bare,by simpa using hl.preserves_time,hl.future ?_,ho⟩
  filter_upwards [exterior_space.eventually hv] with p hp
  exact neg_lt_zero.mpr hp

theorem physical (h : Realizes Q v α s A Φ Ψ) :
    ∃ (C : StationaryEnds.Punctured.PhysicalEnd) (e : Frame (C.h 0)),
      C.Ω = A.Ω ∧ C.h = A.g ∧ C.M = A.M ∧ C.J = A.J ∧ C.α = A.α ∧
      C.moments e = A.moments ∧
      Bare innerEnd Marked.atEnd C.metric (stat4 (inCoords v) α (inCoords Q)) Φ Ψ ∧
      Time innerEnd Φ (√s)⁻¹ :=
  ⟨StationaryEnds.Punctured.PhysicalEnd.ofCompact A,Frame.standard A.chart.base,
    rfl,rfl,rfl,rfl,rfl,StationaryEnds.Punctured.PhysicalEnd.moments_ofCompact A,h.bare,h.time⟩

theorem oriented_iff (h : Realizes Q v α s A Φ Ψ) (h' : Realizes Q' v' α' s' B Υ Χ) :
    Product.OrientedIso Marked.atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) ↔ A.Unmarked B :=
  h.chart.oriented_iff h'.chart inner_stable outer_stable

theorem iso_iff (h : Realizes Q v α s A Φ Ψ) (h' : Realizes Q' v' α' s' B Υ Χ) :
    Product.Iso Marked.atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) ↔ A.Unoriented B :=
  h.chart.iso_iff h'.chart inner_stable outer_stable

theorem centered (h : Realizes Q v α s A Φ Ψ) (h' : Realizes Q' v' α' s' B Υ Χ)
    (ha : Centered A.moments) (hb : Centered B.moments) :
    (Product.OrientedIso Marked.atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) ↔ Related A.moments B.moments) ∧
    (Product.Iso Marked.atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) ↔ RelatedSigned A.moments B.moments) :=
  ⟨(h.oriented_iff h').trans (Compact.centered_iff ha hb),
    (h.iso_iff h').trans (Compact.unoriented_iff ha hb)⟩

end Realizes

theorem compactifies_realizes (hc : Compactifies Q v w α Y)
    (hv : ∀ᶠ x in infinity, 0 < v x) (ho : Opposite Y) :
    ∃ A Φ Ψ, Realizes Q v α 1 A Φ Ψ := by
  obtain ⟨d,_,_,A,_,_,_,_,_,_,hl⟩ := hc
  exact ⟨A,_,_,Realizes.of_link hv hl (rise_opposite d ho hl)⟩

theorem Realizes.same_end (h : Realizes Q v α s A Φ Ψ)
    (h' : Realizes Q v α s' B Υ Χ) : A.Unmarked B :=
  (h.oriented_iff h').mp ((h.oriented_iff h).mpr (Compact.Unmarked.refl A))

theorem Realizes.invariants (h : Realizes Q v α s A Φ Ψ)
    (h' : Realizes Q' v' α' s' B Υ Χ) :
    (Product.OrientedIso Marked.atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) ↔ Related A.data B.data) ∧
    (Product.Iso Marked.atEnd (stat4 (inCoords v) α (inCoords Q))
      (stat4 (inCoords v') α' (inCoords Q')) ↔ RelatedSigned A.data B.data) :=
  ⟨(h.oriented_iff h').trans Compact.relate,(h.iso_iff h').trans Compact.relate_signed⟩

end StationaryEnds.Completion.Coupled.Ernst
