module

public import StationaryEnds.RiemannianAppendix.IntrinsicComparison
public import StationaryEnds.Completion.IntrinsicMetric
public import StationaryEnds.Completeness.ConformalCompleteness

/-!
# Metric completeness and compact closed balls

If properness fails, a terminal minimizing segment approaches a
missing point at finite parameter. Metric completeness would make its
image converge and contradict escape.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {g : E3 → Bil3}
variable {C : MetricConnection g} {q u : ℝ → E3} {b : ℝ}

theorem terminal_cauchy (A : Completeness.Terminal C Φ q u b) :
    Cauchy (Filter.map (Φ ∘ q) (𝓝[>] 0)) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  let s := Ioc 0 (min b ε)
  have hs : s ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT (lt_min A.positive hε)
  refine ⟨(Φ ∘ q) '' s,image_mem_map hs,?_⟩
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩ _ ⟨r,⟨hr,hr'⟩,rfl⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hr'
  change dist (Φ (q t)) (Φ (q r)) < ε
  rcases le_total t r with h | h
  · rw [dist_comm,A.distance _ _ ht h h₃]
    linarith
  rw [A.distance _ _ hr h h₁]
  linarith

theorem no_terminal [CompleteSpace X] (A : Completeness.Terminal C Φ q u b) : False := by
  obtain ⟨x,hx⟩ := CompleteSpace.complete (terminal_cauchy A)
  have hh : Tendsto q (𝓝[>] 0) (𝓝 (Φ.symm x)) := by
    simpa [Function.comp_def] using Φ.symm.continuous.continuousAt.tendsto.comp
      (show Tendsto (Φ ∘ q) (𝓝[>] 0) (𝓝 x) from hx)
  have hd := (disjoint_nhds_cocompact (Φ.symm x)).mono hh A.escapes
  exact (show (Filter.map q (𝓝[>] 0)).NeBot from inferInstance).ne (disjoint_self.mp hd)

namespace Blowdown.Physical

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem proper_of_metric [CompleteSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g) :
    ProperSpace X := by
  by_contra hn
  obtain ⟨_,_,_,A⟩ := Completeness.escaping_segment h ha h.connection hn
  exact no_terminal A

theorem complete_equivalence (h : Physical μ Φ g) (ha : LengthApprox Φ g) :
    Completeness.Complete g ↔ CompleteSpace X := by
  constructor
  · intro hc
    let := Completeness.proper_of_complete h ha h.connection hc
    infer_instance
  intro _
  let := h.proper_of_metric ha
  exact Completeness.complete_of_proper h ha

end Blowdown.Physical

end StationaryEnds.RiemannianAppendix
