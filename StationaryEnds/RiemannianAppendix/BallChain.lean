module

public import StationaryEnds.RiemannianAppendix.BallIntegral

/-!
# A single choice of average on the whole inner tube
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.Oscillation

variable {X : Type*} [MetricSpace X] {S V : Set X} {r D : ℝ} {B : Finset X}

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} {x y : X} {c m : ℝ}

theorem chain {N : ℕ} (hr : 0 < r) (hD : 0 ≤ D) (hS : IsConnected S)
    (hn : B.card ≤ N)
    (hb : ∀ x ∈ B, x ∈ S) (hc : ∀ z ∈ S, ∃ x ∈ B, dist z x < r/4)
    (ht : ∀ z ∈ V, ∃ y ∈ S, dist z y ≤ r/2)
    (hi : ∀ x ∈ S, IntegrableOn f (ball x r) μ)
    (hd : ∀ x ∈ S, μ.real (ball x r) ≤ 8 * μ.real (ball x (r/2)))
    (hm : ∀ x ∈ S, ∃ m : ℝ, (∫ z in ball x r, |f z - m| ∂μ) ≤ D) :
    ∃ c : ℝ, (∫ z in V, |f z-c| ∂μ) ≤ N * (17:ℝ)^N * D := by
  obtain ⟨z,hz⟩ := hS.nonempty
  obtain ⟨p,hp,-⟩ := hc z hz
  obtain ⟨c,hp'⟩ := hm p (hb p hp)
  let P (n : ℕ) (x : X) := (∫ z in ball x r, |f z - c| ∂μ) ≤ (17:ℝ)^n * D
  have hmono (n : ℕ) (x : X) (h : P n x) : P (n+1) x := by
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hD)
  have step (n : ℕ) (x : X) (hx : x ∈ B) (y : X) (hy : y ∈ B)
      (h : dist x y < r/2) (h' : P n x) : P (n+1) y := by
    obtain ⟨m,hm⟩ := hm y (hb y hy)
    refine (transfer h (hd y (hb y hy)) (hi x (hb x hx)) (hi y (hb y hy)) h' hm).trans ?_
    rw [pow_succ]
    linarith [le_mul_of_one_le_left hD (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 17) (n:=n))]
  have hcov : ∀ z ∈ V, ∃ x ∈ B, z ∈ ball x r := by
    intro w hw
    obtain ⟨y,hy,hy'⟩ := ht w hw
    obtain ⟨x,hx,hx'⟩ := hc y hy
    exact ⟨x,hx,mem_ball.mpr (by linarith [dist_triangle w y x])⟩
  have h₀ : ∃ x ∈ B, P 0 x := ⟨p,hp,by simpa only [P,pow_zero,one_mul] using hp'⟩
  have hg := propagation hS.isPreconnected hb hc hr P hmono step h₀
  refine ⟨c,(sum_cover (fun _ => abs_nonneg _)
    (fun x hx => deviation (hi x (hb x hx)) c) hcov hg).trans ?_⟩
  rw [mul_assoc]
  gcongr
  norm_num

end Cut.Oscillation

end StationaryEnds.RiemannianAppendix
