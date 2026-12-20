module

public import StationaryEnds.Completeness.SpacelikeEscape

/-!
# The maximal spacelike obstruction at infinity

No boundary regularity is needed to detect completeness by excluding
geodesics that escape compact sets. If completeness fails, an actual
maximal geodesic with unit spacelike energy and zero stationary momentum
has a finite lower endpoint and escapes every compact set there.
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


variable {d : ℝ → ℝ × X} {J : Set ℝ}

lemma Continuation.inf_eq (h : Continuation S c d J)
    (ha : a < 0) (h₁ : Ioo a 0 ⊆ J) (h₂ : a ∉ J) : BddBelow J ∧ sInf J = a := by
  have hu : a ∈ lowerBounds J := by
    intro t ht
    exact le_of_not_ge (fun hta => h₂ (h.interval.out ht h.start ⟨hta,ha.le⟩))
  have hs : BddBelow J := ⟨a,hu⟩
  refine ⟨hs,le_antisymm (le_of_not_gt fun hlt => ?_) (le_csInf ⟨_,h.start⟩ hu)⟩
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  exact (not_le.mpr hb') (csInf_le hs (h₁ ⟨hb,hb'.trans_le (csInf_le hs h.start)⟩))

lemma HasConstants.translate (h : HasConstants S c (s+t) p)
    (hg : GeoAt S c (s+t)) : HasConstants S (fun r => c (s+r)) t p := by
  intro i hi
  have he := ((hg.chart hi).tangent.scomp t ((hasDerivAt_id' t).const_add s)).deriv
  rw [one_smul] at he
  change deriv (patchCoord A i ∘ (fun r => c (s+r))) t = deriv (patchCoord A i ∘ c) (s+t) at he
  rw [constants,state,he]
  exact h i hi

lemma HasConstants.congr (h : HasConstants S c t p) (he : c =ᶠ[𝓝 t] d) :
    HasConstants S d t p := by
  intro i hi
  rw [← he.self_of_nhds] at hi
  have h' := he.fun_comp (patchCoord A i)
  rw [constants,state,← h'.deriv_eq,← h'.self_of_nhds]
  exact h i hi

lemma HasConstants.translate_iff (hg : GeoAt S c (s+t)) :
    HasConstants S (fun r => c (s+r)) t p ↔ HasConstants S c (s+t) p := by
  refine ⟨?_,fun h => h.translate hg⟩
  intro h i hi
  have he := ((hg.chart hi).tangent.scomp t ((hasDerivAt_id' t).const_add s)).deriv
  rw [one_smul] at he
  change deriv (patchCoord A i ∘ (fun r => c (s+r))) t = deriv (patchCoord A i ∘ c) (s+t) at he
  rw [constants,state,← he]
  exact h i hi

lemma Continuation.constants (h : Continuation S c d J)
    (ht : t ∈ J) (hp : HasConstants S d 0 p) : HasConstants S d t p := by
  have hm₁ : min 0 t ∈ J := (min_choice 0 t).elim
    (fun he => he.symm ▸ h.start) (fun he => he.symm ▸ ht)
  have hm₂ : max 0 t ∈ J := (max_choice 0 t).elim
    (fun he => he.symm ▸ h.start) (fun he => he.symm ▸ ht)
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_set.mpr
    (show J ∈ 𝓝[<] (min 0 t) from mem_nhdsWithin_of_mem_nhds
      (h.domain.mem_nhds hm₁)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨b,hb,hb'⟩ := (eventually_mem_set.mpr
    (show J ∈ 𝓝[>] (max 0 t) from mem_nhdsWithin_of_mem_nhds
      (h.domain.mem_nhds hm₂)) |>.and self_mem_nhdsWithin).exists
  have hs : Ioo a b ⊆ J := Ioo_subset_Icc_self.trans (h.interval.out ha hb)
  have hm (s : ℝ) (hs' : s ∈ Ioo 0 (b-a)) : GeoAt S d (a+s) :=
    h.affine _ (hs ⟨by linarith [hs'.1],by linarith [hs'.2]⟩)
  have hg : Geodesic S (fun r => d (a+r)) (b-a) := fun s hs' =>
    (hm _ hs').change_time (f := fun r => a+r) (fun r => (hasDerivAt_id' r).const_add a)
  rw [lt_min_iff] at ha'
  rw [max_lt_iff] at hb'
  have h₁ : 0-a ∈ Ioo (0:ℝ) (b-a) := ⟨by linarith [ha'.1],by linarith [hb'.1]⟩
  have h₂ : t-a ∈ Ioo (0:ℝ) (b-a) := ⟨by linarith [ha'.2],by linarith [hb'.2]⟩
  have hh : HasConstants S (fun r => d (a+r)) (0-a) p ↔
      HasConstants S (fun r => d (a+r)) (t-a) p := by
    rcases le_total (0-a) (t-a) with ht'|ht'
    · exact hg.hasConstants_iff p h₁ h₂ ht'
    exact (hg.hasConstants_iff p h₂ h₁ ht').symm
  rw [HasConstants.translate_iff (hm _ h₁),HasConstants.translate_iff (hm _ h₂),
    show a + (0-a) = 0 by ring,show a + (t-a) = t by ring] at hh
  exact hh.mp hp

variable [T2Space X] [PreconnectedSpace X] [LocallyCompactSpace X] [Nonempty X]

theorem ProductMetric.no_escape (S : ProductMetric G) (hc : CompleteAtInfinity G)
    (hb : 0 < b) (hg : Geodesic S c b) :
    ¬ Tendsto (fun t => (c t).2) (𝓝[>] 0) (cocompact X) := by
  obtain ⟨D,_⟩ := Core.enlarge A isCompact_empty
  obtain ⟨x,hx⟩ := hg.spatial_cluster D ((complete_at_infinity_iff G).mp hc) hb
  intro he
  exact ((ClusterPt.mono hx he).neBot.ne) (disjoint_iff.mp (disjoint_nhds_cocompact x))

/-- A finite lower end at which the maximal geodesic escapes every
compact subset of the spatial manifold. -/
def MaximalEscape (S : ProductMetric G) : Prop :=
  ∃ (c : ℝ → ℝ × X) (J : Set ℝ), 0 ∈ J ∧ IsOpen J ∧ OrdConnected J ∧
    (∀ t ∈ J, GeoAt S c t ∧ HasConstants S c t (1,0)) ∧
    (∀ d K, Continuation S c d K → K ⊆ J) ∧ BddBelow J ∧
    Tendsto (fun t => (c (sInf J+t)).2) (𝓝[>] 0) (cocompact X)

theorem ProductMetric.maximal_escape (S : ProductMetric G) (hn : ¬ CompleteAtInfinity G) :
    MaximalEscape S := by
  obtain ⟨b,c,hb,hg,hp,he⟩ := S.escape hn
  let s := b/2
  have hs : 0 < s := half_pos hb
  have hw (t : ℝ) (ht : t ∈ Ioo (-s) s) : s+t ∈ Ioo (0:ℝ) b := by
    dsimp [s] at ht ⊢
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let u := fun r => c (s+r)
  have hu : Continuation S u u (Ioo (-s) s) := by
    refine ⟨⟨neg_lt_zero.mpr hs,hs⟩,isOpen_Ioo,ordConnected_Ioo,EventuallyEq.rfl,?_⟩
    intro t ht
    exact (hg _ (hw t ht)).change_time (f := fun r => s+r)
      (fun r => (hasDerivAt_id' r).const_add s)
  obtain ⟨d,hd⟩ := (hu.affine _ hu.start).maximal
  have hp₀ : HasConstants S d 0 (1,0) :=
    ((hp _ (hw _ hu.start)).translate (hg _ (hw _ hu.start))).congr hd.agrees
  have he' : Tendsto (fun t => (d (-s+t)).2) (𝓝[>] 0) (cocompact X) := by
    apply he.congr'
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    have ht : -s+r ∈ Ioo (-s) s := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have hh := hd.overlap hu ⟨hu.subset ht,ht⟩
    change d (-s+r) = c (s+(-s+r)) at hh
    rw [show s+(-s+r) = r by ring] at hh
    exact congrArg Prod.snd hh.symm
  have hn' : -s ∉ lifetime S u := by
    intro hx
    have h₀ : ContinuousAt (fun t => (d (-s+t)).2) 0 :=
      (hd.affine (-s+0) (by rwa [add_zero])).continuous.snd.comp (by fun_prop)
    exact (h₀.tendsto.mono_left nhdsWithin_le_nhds).not_tendsto
      (disjoint_nhds_cocompact _) he'
  obtain ⟨hl,hl'⟩ := hd.inf_eq (neg_lt_zero.mpr hs)
    ((Ioo_subset_Ioo_right hs.le).trans hu.subset) hn'
  refine ⟨d,_,hd.start,hd.domain,hd.interval,fun t ht => ⟨hd.affine t ht,hd.constants ht hp₀⟩,
    ?_,hl,by rwa [hl']⟩
  intro e K hk
  exact Continuation.subset (show Continuation S u e K from
    {hk with agrees := hd.agrees.trans hk.agrees})

theorem ProductMetric.incomplete_iff (S : ProductMetric G) :
    ¬ CompleteAtInfinity G ↔ MaximalEscape S := by
  refine ⟨S.maximal_escape,?_⟩
  rintro ⟨c,J,h₀,ho,hi,hg,_,hl,he⟩ hc
  obtain ⟨s,hs,hs'⟩ := (eventually_mem_set.mpr
    (show J ∈ 𝓝[<] (0:ℝ) from mem_nhdsWithin_of_mem_nhds
      (ho.mem_nhds h₀)) |>.and self_mem_nhdsWithin).exists
  have hp : sInf J < 0 := (csInf_le hl hs).trans_lt hs'
  refine S.no_escape (c := fun t => c (sInf J+t)) hc (neg_pos.mpr hp) ?_ he
  intro t ht
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt ⟨_,h₀⟩
    (show sInf J < sInf J+t from lt_add_of_pos_right _ ht.1)
  have hh : sInf J+t ∈ J := hi.out ha h₀ ⟨ha'.le,by linarith [ht.2]⟩
  exact (hg _ hh).1.change_time (f := fun r => sInf J+r)
    (fun r => (hasDerivAt_id' r).const_add (sInf J))
end StationaryEnds.Completeness.Full
