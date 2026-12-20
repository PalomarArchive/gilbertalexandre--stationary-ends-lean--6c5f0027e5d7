module

public import StationaryEnds.Completeness.MaximalComplete

/-!
# Escaping unit spacelike geodesics detect incompleteness

A horizontal lift of a finite escaping rest-space minimizer has
Lorentzian energy one and vanishing stationary momentum in every
chart. Hence testing only this class of spacelike geodesics suffices.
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


variable [T2Space X] [PreconnectedSpace X]
variable {γ : ℝ → Point S.restSpace D} {τ : ℝ → ℝ}

lemma UnitArc.lift_constants (h : UnitArc γ (Ioc 0 b)) (ht : t ∈ Ioo 0 b)
    (hn : γ t ≠ base S.restSpace D) (hτ : HorizontalTime S γ b τ) :
    HasConstants S (horizontalPath γ τ) t (1,0) := by
  intro i hi
  change (γ t).val ∈ (A.patch i).target at hi
  have hv : inPatch γ i t ∈ (A.patch i).source := (A.patch i).map_target hi
  obtain ⟨g,C,hc,he⟩ := S.restSpace.model hv
  obtain ⟨q,u,hq,hq',_⟩ := h.rest_line ht hn hi C hc he
  have hm : Spacetime.rest (G.form i) (S.lapse i) (inPatch γ i t)
      (deriv (inPatch γ i) t) (deriv (inPatch γ i) t) = 1 := by
    rw [← S.rest_eq i hv,← he.self_of_nhds,← hq'.self_of_nhds,
      ← hq'.deriv_eq,(hq.tangent t).deriv]
    exact hq.unit t
  have hd : deriv (patchCoord A i ∘ horizontalPath γ τ) t =
      (timeRate S γ i t,deriv (inPatch γ i) t) :=
    ((hτ t ht i hi).prodMk
      (((h.coords ht hn hi).1.differentiableAt (by simp)).hasDerivAt)).deriv
  have hz : Spacetime.clock (S.form i) ((patchCoord A i ∘ horizontalPath γ τ) t)
      (timeRate S γ i t,deriv (inPatch γ i) t) = 0 := by
    change -(S.form i (inPatch γ i t) (deriv (inPatch γ i) t)) +
      S.form i (inPatch γ i t) (deriv (inPatch γ i) t) = 0
    exact neg_add_cancel _
  rw [constants,state,hd,Spacetime.energy,Spacetime.momentum,ProductMetric.spacetime]
  simp only [metric_apply,hz,zero_mul,mul_zero,zero_add,time,map_zero,neg_zero]
  exact Prod.ext hm rfl

variable [LocallyCompactSpace X] [Nonempty X]

theorem ProductMetric.escape (S : ProductMetric G) (hn : ¬ CompleteAtInfinity G) :
    ∃ (b : ℝ) (c : ℝ → ℝ × X), 0 < b ∧ Geodesic S c b ∧ Conserved S c b (1,0) ∧
      Tendsto (fun t => (c t).2) (𝓝[>] 0) (cocompact X) := by
  obtain ⟨D,_⟩ := Core.enlarge A isCompact_empty
  have hh : ¬ ProperSpace (Point S.restSpace D) := fun hp =>
    hn ((complete_at_infinity_iff G).mpr ((S.rest_iff D).mp
      ((complete_iff_proper S.restSpace D).mpr hp)))
  obtain ⟨b,γ,hb,hγ,h₀,hesc⟩ := incomplete_arc (intermediate S.restSpace D)
    (base S.restSpace D) hh
  obtain ⟨τ,hτ⟩ := hγ.horizontal_time hb h₀
  exact ⟨b,horizontalPath γ τ,hb,fun t ht => hγ.lift_affine ht
    (h₀ t (Ioo_subset_Ioc_self ht)) hτ,fun t ht => hγ.lift_constants ht
    (h₀ t (Ioo_subset_Ioc_self ht)) hτ,val_cocompact.comp hesc⟩

omit [T2Space X] [PreconnectedSpace X] [Nonempty X] in
lemma AffineComplete.no_escape (ha : AffineComplete S) (hb : 0 < b)
    (hc : Geodesic S c b) : ¬ Tendsto (fun t => (c t).2) (𝓝[>] 0) (cocompact X) := by
  obtain ⟨z,hz,_⟩ := (ha 0 b hb c hc).1
  have ht : Tendsto (fun t => (c t).2) (𝓝[>] (0:ℝ)) (𝓝 z.2) := by
    simpa only [zero_add] using hz.snd_nhds
  exact ht.not_tendsto (disjoint_nhds_cocompact _)

theorem ProductMetric.complete_iff_spacelike (S : ProductMetric G) (hs : SmoothBoundary S) :
    CompleteAtInfinity G ↔
      ∀ b : ℝ, 0 < b → ∀ c, Geodesic S c b → Conserved S c b (1,0) →
        ¬ Tendsto (fun t => (c t).2) (𝓝[>] 0) (cocompact X) := by
  refine ⟨fun h _ hb _ hc _ => ((S.completeness hs).2.1.mpr h).no_escape hb hc,?_⟩
  intro h
  by_contra hh
  obtain ⟨b,c,hb,hc,hp,he⟩ := S.escape hh
  exact h b hb c hc hp he
end StationaryEnds.Completeness.Full
