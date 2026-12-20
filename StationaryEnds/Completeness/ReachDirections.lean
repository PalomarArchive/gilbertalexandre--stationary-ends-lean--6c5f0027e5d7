module

public import StationaryEnds.Completeness.RadialSegments

/-!
# A common direction towards the metric boundary

For each compact radius, keep the unit directions on which the
radius of compactness falls at unit speed. Uniqueness and the triangle
inequality make these nonempty compact subsets of the initial sphere
nested. A single unit direction survives at every smaller radius.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


variable {x : X} {B : Frame} {R S : ℝ}

namespace Radial

def towards (A : Radial C Φ x B R) : Set E3 :=
  {v | ‖v‖ = 1 ∧ reachRadius (Φ (A.F (R • v))) = reachRadius x - R}

variable (hn : ¬ ProperSpace X)

omit [MeasurableSpace X] in
include hn in
lemma compact_towards (A : Radial C Φ x B R) : IsCompact A.towards := by
  have ht : Continuous (fun v : E3 => reachRadius (Φ (A.F (R • v)))) :=
    (radius_continuous hn).comp (Φ.continuous.comp
      (A.smooth.continuous.comp (show Continuous (fun v : E3 => R • v) by fun_prop)))
  exact (isCompact_sphere 0 1).of_isClosed_subset
    ((isClosed_eq continuous_norm continuous_const).inter (isClosed_eq ht continuous_const))
    fun v hv => mem_sphere_zero_iff_norm.mpr hv.1

omit [MeasurableSpace X] in
include hn in
lemma nonempty_towards (A : Radial C Φ x B R) (hi : IntermediatePoints X)
    (hr : R ∈ Ioo 0 (reachRadius x)) : A.towards.Nonempty := by
  obtain ⟨y,hd,he⟩ := radius_target hn hi hr.1.le hr.2
  obtain ⟨v,hv,hf⟩ := A.point hr.1 hd
  exact ⟨v,hv,by rwa [hf]⟩

include hn in
lemma towards_restrict (h : Physical μ Φ g) (A : Radial C Φ x B R) {v : E3}
    (hv : v ∈ A.towards) (ht : t ∈ Icc 0 R) :
    dist (Φ (A.F (t • v))) x = t ∧
      reachRadius (Φ (A.F (t • v))) = reachRadius x - t := by
  have hu := A.unit v hv.1
  have h₁ := arc_distance h (unit_subarc hu le_rfl ht.2) ht.1
  have h₂ := arc_distance h (unit_subarc hu ht.1 le_rfl) ht.2
  simp only [zero_smul,A.base,sub_zero] at h₁
  have hi := radius_le hn x (Φ (A.F (t • v)))
  have hj := radius_le hn (Φ (A.F (t • v))) (Φ (A.F (R • v)))
  constructor <;> linarith only [h₁,h₂,hi,hj,hv.2]

include hn in
lemma towards_mono (h : Physical μ Φ g) (A : Radial C Φ x B R) (P : Radial C Φ x B S)
    (hs : 0 ≤ S) (hr : S ≤ R) : A.towards ⊆ P.towards := by
  intro v hv
  refine ⟨hv.1,?_⟩
  rw [← (A.agrees P hv.1 hs hr le_rfl).1]
  exact (towards_restrict hn h A hv ⟨hs,hr⟩).2

include hn in
theorem shared_direction (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (A : ∀ r : Ioo 0 (reachRadius x), Radial C Φ x B r.val) :
    ∃ v : E3, ‖v‖ = 1 ∧ ∀ r, v ∈ (A r).towards := by
  have := chart_local Φ
  have hp := radius_pos hn x
  let i : Ioo 0 (reachRadius x) := ⟨_,half_pos hp,half_lt_self hp⟩
  have : Nonempty (Ioo 0 (reachRadius x)) := ⟨i⟩
  have hd : Directed (· ⊇ ·) (fun r => (A r).towards) := by
    intro r s
    rcases le_total r.1 s.1 with he|he
    · exact ⟨s,towards_mono hn h (A s) (A r) r.2.1.le he,subset_rfl⟩
    exact ⟨r,subset_rfl,towards_mono hn h (A r) (A s) s.2.1.le he⟩
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun r => (A r).towards) hd
    (fun r => nonempty_towards hn (A r) (chart_intermediate h ha) r.property)
    (fun r => compact_towards hn (A r)) (fun r => (compact_towards hn (A r)).isClosed)
  exact ⟨v,(mem_iInter.mp hv i).1,mem_iInter.mp hv⟩

end Radial

end StationaryEnds.Completeness
