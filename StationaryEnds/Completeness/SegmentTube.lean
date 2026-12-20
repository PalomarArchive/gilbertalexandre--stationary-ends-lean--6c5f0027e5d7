module

public import StationaryEnds.Completeness.TubeTransition

/-!
# Smooth tubes over compact metric segments

Glue coordinate maps at consecutive subdivision times. The transition
adjustment makes the maps equal on a full neighborhood of each seam,
and preserves their common values on the entire time axis. The tube
is a local diffeomorphism along the segment. Global injectivity is
unnecessary for the later variation arguments.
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


variable {T S : Set ℝ} {γ : ℝ → X} {F H K : E3 → X}

omit [TopologicalSpace X] in
lemma splice (he : H =ᶠ[𝓝 (axis s)] F) :
    ∃ K : E3 → X,
      (∀ t ≤ s, K =ᶠ[𝓝 (axis t)] F) ∧ ∀ t ≥ s, K =ᶠ[𝓝 (axis t)] H := by
  let K := fun z => if clock z ≤ s then F z else H z
  have hh : K =ᶠ[𝓝 (axis s)] F := by
    filter_upwards [he] with z hz
    simp [K,hz]
  have hc (t : ℝ) : Tendsto clock (𝓝 (axis t)) (𝓝 t) := by
    simpa only [clock_axis] using clock.continuous.tendsto (axis t)
  refine ⟨K,fun t ht => ?_,fun t ht => ?_⟩
  · rcases ht.eq_or_lt with rfl|ht
    · exact hh
    filter_upwards [(hc t).eventually (gt_mem_nhds ht)] with z hz
    exact ite_eq_left (le_of_lt hz)
  rcases ht.eq_or_lt with rfl|ht
  · exact hh.trans he.symm
  filter_upwards [(hc t).eventually (lt_mem_nhds ht)] with z hz
  exact ite_eq_right (not_le_of_gt hz)

lemma TubeNear.congr (h : TubeNear A γ T S F)
    (he : ∀ t ∈ S, K =ᶠ[𝓝 (axis t)] F) : TubeNear A γ T S K := by
  intro t ht
  have hu := smooth_axis.continuous.continuousAt.eventually
    (eventually_eventually_nhds.mpr (he t ht))
  filter_upwards [h t ht,mem_nhdsWithin_of_mem_nhds hu] with r hr hr'
  exact hr.congr hr'

lemma TubeNear.comp (h : TubeNear A γ T S F) {L : E3 → E3}
    (hL : ∀ t, L (axis t) = axis t ∧ LocalChart L (axis t)) :
    TubeNear A γ T S (F ∘ L) := by
  intro t ht
  filter_upwards [h t ht] with r hr
  exact ⟨Coordinates.comp (by rw [(hL r).1]; exact hr.1) (hL r).2,
    (congrArg F (hL r).1).trans hr.2⟩

lemma TubeNear.join (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (h : TubeNear A γ (Icc a b) (Icc a s) F)
    (k : TubeNear A γ (Icc a b) (Icc s t) H) :
    ∃ K : E3 → X, TubeNear A γ (Icc a b) (Icc a t) K := by
  rcases has.eq_or_lt with rfl|has
  · exact ⟨H,k⟩
  rcases hst.eq_or_lt with rfl|hst
  · exact ⟨F,h⟩
  have ht := h s (right_mem_Icc.mpr has.le)
  have hu := k s (left_mem_Icc.mpr hst.le)
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds has (hst.trans_le htb))] at ht hu
  have he : F ∘ axis =ᶠ[𝓝 s] H ∘ axis := by
    filter_upwards [ht,hu] with r hr hr'
    exact hr.2.trans hr'.2.symm
  obtain ⟨L,hL,hl⟩ := match_charts ht.self_of_nhds.1 hu.self_of_nhds.1 he
  obtain ⟨K,h₁,h₂⟩ := splice hL
  refine ⟨K,fun r hr => ?_⟩
  rcases le_total r s with hs|hs
  · exact h.congr (fun _ h => h₁ _ h.2) r ⟨hr.1,hs⟩
  exact (k.comp hl).congr (fun _ h => h₂ _ h.1) r ⟨hs,hr.2⟩

lemma glue_tube (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ F : E3 → X, ∀ᶠ s in 𝓝[Icc a b] t, TubeAt A γ F s) :
    ∃ F : E3 → X, ∀ t ∈ Icc a b, TubeAt A γ F t := by
  have H : ∃ F : E3 → X, TubeNear A γ (Icc a b) (Icc a b) F := by
    refine on_segment (P := fun s t => ∃ F : E3 → X,
      TubeNear A γ (Icc a b) (Icc s t) F) hab ?_ ?_ ?_
    · obtain ⟨F,hF⟩ := h a (left_mem_Icc.mpr hab)
      exact ⟨F,fun t ht => by rwa [le_antisymm ht.2 ht.1]⟩
    · rintro s t has hst htb ⟨F,hF⟩ ⟨H,hH⟩
      exact hF.join has hst htb hH
    intro x hx
    obtain ⟨F,hF⟩ := h x hx
    exact ⟨_,eventually_eventually_nhdsWithin.mpr hF,
      fun _ _ _ _ _ hs => ⟨F,fun _ ht => hs ht⟩⟩
  obtain ⟨F,hF⟩ := H
  exact ⟨F,fun _ ht => hF.at_point ht ht⟩

variable [T2Space X] [PreconnectedSpace X] {D : Core A} {p : ℝ → Point G D}

theorem UnitArc.tube (h : UnitArc p (Icc a b)) (hab : a < b)
    (hn : ∀ t ∈ Icc a b, p t ≠ base G D) :
    ∃ F : E3 → X, ∀ t ∈ Icc a b, TubeAt A (fun r => (p r).val) F t :=
  glue_tube hab.le fun t ht => h.coordinates hab ht (hn t ht)

end StationaryEnds.Completeness.Full
