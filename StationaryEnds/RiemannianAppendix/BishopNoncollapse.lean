module

public import StationaryEnds.RiemannianAppendix.AnnulusChain

/-!
# Local Bishop comparison along annular chains

The marked volume test propagates to every point of the finite-jump
component. The final contraction gives a uniform lower bound for all
smaller balls, with the cubic scaling needed for the exponential maps.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {p q o : X} {S r R r₀ l : ℝ} {Φ : E3 ≃ₜ X}

theorem relative_lower (G : ExteriorNormals μ o r₀)
    (hp : R + r₀ ≤ dist p o) (hl : 0 < l) (hl' : l < 1) (hr : l*R ≤ r) :
    l^3 * μ.real (ball p R) ≤ μ.real (ball p r) := by
  obtain ⟨C⟩ := G.normal p (ball p R) measurableSet_ball
    (fun y hy => by linarith [mem_ball.mp hy,dist_triangle p y o,dist_comm p y]) l ⟨hl,hl'⟩
  have hs : C.shrink (ball p R) ⊆ ball p r := by
    rintro _ ⟨y,hy,rfl⟩
    apply mem_ball.mpr
    rw [C.radial _ hy,mul_zero,add_zero]
    exact (mul_lt_mul_of_pos_left (mem_ball.mp hy.1) hl).trans_le hr
  have ht := (C.shrink_spec hl hl'.le Subset.rfl measurableSet_ball).2.trans (measure_mono hs)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hl.le _)]
    using ENNReal.toReal_mono measure_ball_lt_top.ne ht

def chainMass (μ : Measure X) (S : ℝ) (p : X) := μ.real (ball p (S/10000))

theorem transfer_mass (G : ExteriorNormals μ o r₀) (hs : 0 < S) (hr : r₀ ≤ S/100)
    (hq : q ∈ outer o S) (hd : dist p q ≤ jump*S + 2*(jump*S)) :
    chainMass μ S p ≤ 8 * chainMass μ S q := by
  have hh : S/10000 + dist p q ≤ S/5000 := by unfold jump at hd; linarith
  have ht : μ.real (ball p (S/10000)) ≤ μ.real (ball q (S/5000)) :=
    measureReal_mono (ball_subset_ball' hh) measure_ball_lt_top.ne
  have h := relative_lower G (p:=q) (R:=S/5000)
    (by linarith [hq.1]) (l:=1/2) (by norm_num) (by norm_num) (r:=S/10000) (by linarith)
  unfold chainMass
  linarith

theorem chain_mass (G : ExteriorNormals μ o r₀) (hs : 0 < S) (hr : r₀ ≤ S/100)
    {N : ℕ} {B : Finset X} (hN : B.card ≤ N) (hB : (B : Set X) ⊆ reachable o S p)
    (hcov : ∀ x ∈ reachable o S p, ∃ y ∈ B, dist x y < jump*S)
    (hq : q ∈ reachable o S p) :
    chainMass μ S p ≤ 8^(N+2) * chainMass μ S q := by
  have h : Travel (outer o S) (jump*S) p q := hq
  obtain ⟨u,hu,hd⟩ := hcov p (Travel.start h.left)
  obtain ⟨y,hy,he,ht⟩ := h.internal.project (B:=(B : Set X)) hcov u hu hd
  have hstep (x : X) (hx : x ∈ B) (z : X) (hz : z ∈ B) :=
    transfer_mass G (p:=x) hs hr (reachable_outer (hB hz))
  have h₁ := transfer_mass G hs hr (reachable_outer (hB hu))
    (p:=p) (by linarith [mul_pos jump_pos hs])
  have h₂ := ht.cost (u:=chainMass μ S) hN (fun _ => measureReal_nonneg) hstep
  have h₃ := transfer_mass G hs hr (reachable_outer hq)
    (p:=y) (by linarith [mul_pos jump_pos hs,dist_comm y q])
  calc
    _ ≤ 8*(8^N*(8*chainMass μ S q)) := h₁.trans (mul_le_mul_of_nonneg_left
      (h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by norm_num))
    _ = _ := by ring

variable [NoncompactSpace X] [μ.IsOpenPosMeasure]

theorem noncollapse (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀) {b : ℝ} (hb : 0 < b)
    (Φ : E3 ≃ₜ X) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ᶠ S : ℝ in atTop, ∀ x, Pass μ Φ o b S x →
      ∀ q ∈ reachable o S (Φ x), ∀ a : ℝ, 0 < a → a ≤ jump →
        ν * (a*S)^3 ≤ μ.real (ball q (a*S/100)) := by
  obtain ⟨N,hN⟩ := reachable_covers G hr jump_pos
  refine ⟨(1/5)^3*b/8^(N+2), by positivity, ?_⟩
  filter_upwards [hN,eventually_ge_atTop (100*r₀)] with S h hs
  intro x hx q hq a ha ha'
  have hS := hx.1
  have h₀ : r₀ ≤ S/100 := by linarith
  obtain ⟨B,hB,hb,hcov⟩ := h (Φ x) hx.2.1
  have h₁ := chain_mass G hS h₀ hB hb hcov hq
  have h₂ : (1/500)^3 * (b*S^3) ≤ chainMass μ S (Φ x) := by
    refine (mul_le_mul_of_nonneg_left hx.2.2 (by norm_num)).trans ?_
    exact relative_lower G (by linarith [hx.2.1]) (by norm_num) (by norm_num) (by linarith)
  have h₃ : (100*a)^3 * chainMass μ S q ≤ μ.real (ball q (a*S/100)) :=
    relative_lower G (by linarith [(reachable_outer hq).1]) (by positivity)
      (by unfold jump at ha'; linarith) (by linarith)
  refine le_trans ?_ h₃
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (h₂.trans h₁) (pow_nonneg ha.le 3)]

end StationaryEnds.RiemannianAppendix.Blowdown
