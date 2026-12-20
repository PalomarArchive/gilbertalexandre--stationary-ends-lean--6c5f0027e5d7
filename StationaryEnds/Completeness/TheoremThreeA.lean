module

public import StationaryEnds.Completeness.AtlasHorizontalLift

/-!
# Physical completeness on an arbitrary stationary product

The three-manifold may have several ends and a compact smooth boundary.
All geodesics are tested by the Euler equation in spatial product
coordinates. An escaping curve eventually avoids the entire compact
boundary, so its length at infinity can be measured on an interior
terminal subinterval.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

variable {c : ℝ → ℝ × X} {r : ℝ → Event} {p : ℝ × ℝ}

/-- An arbitrary escaping continuous curve has a terminal interval in
the interior with infinite length. -/
def CompleteAtInfinity (G : Riemannian A) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ q : ℝ → X, ContinuousOn q (Ioc 0 b) →
    Tendsto q (𝓝[>] 0) (cocompact X) → ∃ a ∈ Ioc 0 b,
      MapsTo q (Ioc 0 a) A.boundaryᶜ ∧ curveLength G q a = ⊤

lemma complete_at_infinity_iff (G : Riemannian A) : CompleteAtInfinity G ↔ Complete G := by
  constructor
  · intro h b hb q hq _ he
    obtain ⟨a,ha,_,hm⟩ := h b hb q hq he
    apply top_unique
    rw [← hm]
    unfold curveLength
    refine iSup_mono fun n => iSup_mono fun t => iSup_mono' fun ht => ?_
    exact ⟨⟨fun i hi => Ioc_subset_Ioc_right ha.2 (ht.1 i hi),ht.2⟩,le_rfl⟩
  intro h b hb q hq he
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (he A.compact.compl_mem_cocompact)
  have hd₀ : 0 < min b d := lt_min hb hd
  have hs : Ioc 0 (min b d) ⊆ Ioc 0 b := Ioc_subset_Ioc_right (min_le_left _ _)
  have hm : MapsTo q (Ioc 0 (min b d)) A.boundaryᶜ :=
    fun _ ht => hd' (Ioc_subset_Ioc_right (min_le_right _ _) ht)
  exact ⟨_,⟨hd₀,min_le_left _ _⟩,hm,h _ hd₀ q (hq.mono hs) hm he⟩

lemma geodesic_iff {J : Set ℝ} (ho : IsOpen J) :
    (∀ t ∈ J, GeoAt S c t) ↔ ContinuousOn c J ∧ ∀ t ∈ J, (c t).2 ∉ A.boundary ∧
      ∀ i, (c t).2 ∈ (A.patch i).target →
        AffineAt (S.spacetime i) (patchCoord A i ∘ c) (deriv (patchCoord A i ∘ c)) t := by
  refine ⟨fun h => ⟨fun t ht => (h t ht).continuous.continuousWithinAt,
    fun t ht => ⟨(h t ht).interior,fun _ hi => (h t ht).chart hi⟩⟩,?_⟩
  rintro ⟨hc,h⟩ t ht
  obtain ⟨i,hi⟩ := A.cover _ (h t ht).1
  have hh := (hc.continuousAt (ho.mem_nhds ht)).snd.eventually
    (eventually_mem_set.mpr ((A.patch i).open_target.mem_nhds hi))
  refine ⟨i,hh,?_⟩
  filter_upwards [hh,ho.mem_nhds ht] with s hs hs'
  exact (h _ hs').2 _ hs

lemma ProductMetric.power (S : ProductMetric G) (p : ℝ) (hv : v ∈ (A.patch i).source) :
    (S.conformal p).form i v = S.norm (A.patch i v) ^ (-p) • G.form i v := by
  have hp : 0 < S.norm (A.patch i v) := (S.vacuum i _ hv).lapse
  change Real.exp (-p * (Real.log (S.norm (A.patch i v))/2)) ^ 2 • G.form i v = _
  rw [Real.rpow_def_of_pos hp,sq,← Real.exp_add]
  congr 2
  ring

variable [T2Space X] [PreconnectedSpace X] [LocallyCompactSpace X] [Nonempty X]

/-- Theorem 3(a), including the forward implication at both critical
exponents. The rest-space conformal factor is the reciprocal of the
squared lapse. -/
theorem ProductMetric.completeness (S : ProductMetric G) (hs : SmoothBoundary S) :
    (CompleteAtInfinity S.restSpace ↔ CompleteAtInfinity G) ∧
    (AffineComplete S ↔ CompleteAtInfinity G) ∧
    (∀ p : ℝ, |p| < 2 → (CompleteAtInfinity (S.conformal p) ↔ CompleteAtInfinity G)) ∧
    (CompleteAtInfinity G → ∀ p : ℝ, |p| ≤ 2 → CompleteAtInfinity (S.conformal p)) := by
  obtain ⟨D,_⟩ := Core.enlarge A isCompact_empty
  simp only [complete_at_infinity_iff]
  exact ⟨S.rest_iff D,S.affine_iff D hs,fun _ h => S.conformal_iff D h,
    fun hg _ h => S.conformal_endpoint D h hg⟩

end StationaryEnds.Completeness.Full
