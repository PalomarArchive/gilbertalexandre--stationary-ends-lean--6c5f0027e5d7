module

public import StationaryEnds.Completion.ExteriorClassification

/-!
# Centered clock charts of complete exterior germs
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

variable {A : UnfilledEnd} {s : ℝ} {C D : Compact} {Φ Ψ : Transform}

lemma recenter (h : Realizes A.Q A.v A.α s C Φ Ψ) (hd : C.Unmarked D) :
    ∃ φ ψ, Realizes A.Q A.v A.α s D φ ψ := by
  obtain ⟨U,V,T,ho⟩ := Compact.unmarked_iff_link.mp hd.symm
  have ht := T.bare.compose_time h.bare T.preserves_time h.time
  rw [one_mul] at ht
  refine ⟨_,_,h.positive,T.bare.compose h.bare,ht,?_,?_⟩
  · filter_upwards [ht,T.sends.eventually (h.bare.sends.eventually
      (exterior_space.eventually (A.raw.mono fun _ hx => hx.lapse)))] with p hp hj
    rw [hp,smul_dotProduct,smul_eq_mul,vector_norm]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr h.positive))
      (neg_lt_zero.mpr hj)
  filter_upwards [T.bare.diff,T.sends.eventually h.bare.diff,ho,T.sends.eventually h.opposite]
    with p hp hq ha hb
  rw [compose_jac hq hp,Matrix.det_mul]
  exact mul_neg_of_neg_of_pos hb ha

theorem centered (A : UnfilledEnd) :
    ∃ C Φ Ψ s, Realizes A.Q A.v A.α s C Φ Ψ ∧ Centered C.moments ∧
      Tendsto (fun x => (Real.sqrt s)⁻¹ * Real.sqrt (A.v x)) infinity (𝓝 1) := by
  obtain ⟨T,he,_,hv,_⟩ := A.fill
  obtain ⟨_,s,_,_,B,_,_,_,hs,_,_,hr⟩ := T.full_entry
  obtain ⟨D,hd,hc⟩ := B.centered_chart
  obtain ⟨_,_,hq⟩ := recenter (A:=A) (realizes_congr hr he) hd
  exact ⟨_,_,_,_,hq,hc,hs.unit_limit.congr' (hv.mono fun _ hx => by dsimp only; rw [hx])⟩

theorem prescribe {m : ListPair} (hm : Admissible m) :
    ∃ (A : UnfilledEnd), ∃ C Φ Ψ, Realizes A.Q A.v A.α 1 C Φ Ψ ∧
      C.moments = m ∧ Tendsto A.v infinity (𝓝 1) := by
  obtain ⟨T,B,Φ,Ψ,hr,hb,D,hd,_⟩ := RestEnd.prescribed hm
  have ht : Tendsto (slice ∘ vec) infinity atEnd := by
    rw [outer_eq]
    exact (slice_tendsto beyond).comp vec_infinity
  refine ⟨ofRest T,B,Φ,Ψ,hr,hb,D.limits.2.congr' ?_⟩
  filter_upwards [ht.eventually hd] with z hz
  change T.metric (slice (vec z)) = D.metric (slice (vec z)) at hz
  have hh := congrArg (fun m => m 0 0) hz
  change -T.v z = -D.v z at hh
  exact neg_injective hh.symm

end UnfilledEnd

end

end StationaryEnds.Completion.Geometry
