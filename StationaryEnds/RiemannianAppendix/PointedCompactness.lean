module

public import StationaryEnds.RiemannianAppendix.PointedDiagonal

/-!
# Pointed Gromov–Hausdorff compactness on the physical annulus

A single marked volume test and exterior normal comparison produce a
compact metric limit, simultaneous convergence maps and quantitative
volume bounds for every lift above the interior band.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3}

theorem PointedGH.buffer (P : PointedGH Φ o S p) :
    ∀ᶠ n in atTop, ∀ z, P.s z ∈ interiorBand →
      dist (P.l n z) o / S n ∈ Icc (1/25) 35 := by
  filter_upwards [P.radial (1/100) (by norm_num)] with n hn z hz
  have h := abs_lt.mp (hn z)
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem Sampling.Exhausts.local_cover {P : PointedGH Φ o S p} (h : Sampling.Exhausts P)
    (hs : ∀ n, 0 < S n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, P.s z ∈ interiorBand →
      ∀ q ∈ ball (P.l n z) (jump*S n), ∃ y, dist q (P.l n y) < ε*S n := by
  filter_upwards [P.buffer,h.2 ε hε] with n hn he z hz q hq
  obtain ⟨y,hy⟩ := he q (reachable_ball (hs n) (h.1 n z) (hn z hz) hq)
  exact ⟨y,(div_lt_iff₀ (hs n)).mp hy⟩

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [NoncompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {r₀ a : ℝ}

theorem Sampling.Exhausts.thick {P : PointedGH Φ o S p} (h : Sampling.Exhausts P)
    (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀) (ha : 0 < a)
    (hS : Tendsto S atTop atTop) (hp : ∀ n, Pass μ Φ o a (S n) (p n)) :
    P.Thick μ := by
  obtain ⟨ν,hν,h'⟩ := noncollapse G hr ha Φ
  refine ⟨jump,ν,jump_pos,by norm_num [jump],hν,
    h.local_cover (fun n => (hp n).1),?_⟩
  filter_upwards [hS.eventually h'] with n hn z _
  exact hn (p n) (hp n) (P.l n z) (h.1 n z)

/-- Precompactness and uniform interior noncollapse from the marked
volume test. No volume asymptotic, lower injectivity radius or
asymptotic coordinates are required. -/
theorem pointed_compactness (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (ha : 0 < a) (hS : Tendsto S atTop atTop)
    (hp : ∀ n, Pass μ Φ o a (S n) (p n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ P : PointedGH Φ o (S ∘ σ) (p ∘ σ), P.Thick μ := by
  obtain ⟨T⟩ := Sampling.nets_exist G hr hS hp
  obtain ⟨σ,hσ,P,he⟩ := T.realization
  exact ⟨σ,hσ,P,he.thick G hr ha (hS.comp hσ.tendsto_atTop) (fun n => hp (σ n))⟩

end StationaryEnds.RiemannianAppendix.Blowdown
