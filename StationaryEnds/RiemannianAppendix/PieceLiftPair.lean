module

public import StationaryEnds.RiemannianAppendix.FacePhase
public import StationaryEnds.RiemannianAppendix.MinimizingReach

/-!
# Pairs of normal charts around points of a truncated piece
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff

namespace Cut.Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X} {i : J.Index}
variable (Q : Controls g Φ D L)

open Kernel Straighten

/-- The second chart takes values in one face whenever the small ball
meets the boundary. Both parametrizations stay in the piece. -/
structure LiftPair (x : X) (b c ρ M : ℝ) where
  p : X
  mem : p ∈ J.S
  E : C.Exponential Φ p
  φ : Bool → E3 → E3
  zero : ∀ t, φ t 0 = 0
  size : ∀ t, ∀ z ∈ closedBall (0:E3) 3, φ t z ∈ closedBall (0:E3) c
  jets : ∀ t, ∀ z ∈ closedBall (0:E3) 3, JetAt liftOrder M (φ t) z
  side : ∀ t, ∀ z ∈ closedBall (0:E3) 3, Φ (chart E b (decade n J.k) (φ t z)) ∈ J.S
  cover : ∀ y ∈ J.S, dist x y ≤ ρ * decade n J.k →
    ∃ z ∈ closedBall (0:E3) 1, Φ (chart E b (decade n J.k) (φ false z)) = y
  boundary : ∀ i, ∀ y ∈ J.surface i, dist x y ≤ ρ * decade n J.k →
    (∃ z ∈ closedBall (0:E3) 1, Φ (chart E b (decade n J.k) (φ true z)) = y) ∧
    ∀ z ∈ closedBall (0:E3) 3, Φ (chart E b (decade n J.k) (φ true z)) ∈ J.surface i

variable {b c ρ M : ℝ}
variable {p : X}

omit [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
include Q in
theorem chart_ball (E : C.Exponential Φ p) (hb : 0 < b)
    (hd : dist p y ≤ b * ρ * decade n J.k) :
    ∃ z ∈ closedBall (0:E3) ρ, Φ (chart E b (decade n J.k) z) = y := by
  obtain ⟨v,hv,ht⟩ := E.reach (E.reaches h Q.length) y
  have hR := decade_pos n J.k
  have hp := mul_pos hb hR
  refine ⟨(b*decade n J.k)⁻¹ • v,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,
      Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,← ht]
    linarith [dist_comm p y]
  · rw [chart,smul_inv_smul₀ hp.ne',hv]

include Q in
theorem boundary_lifts (hb : 0 < b) (hbt : b ≤ thickness w L)
    (hc : c ≤ 1) {s : ℝ} (hs : s ≤ 1) (hρ : 2*ρ ≤ b*s)
    (hp : p ∈ J.surface i) (hd : dist p x ≤ ρ * decade n J.k)
    (E : C.Exponential Φ p) (P : Phase liftOrder (phaseBound b D w)) (he : P.f = J.levelChart i E b)
    (F : Flattening P c s M) :
    Nonempty (J.LiftPair x b c ρ M) := by
  have hl (t : Bool) (z) (hz : z ∈ closedBall (0:E3) 3) :
      Φ (chart E b (decade n J.k) (F.φ t z)) ∈ J.zone i :=
    (J.near_chart Q E hb hbt hp _ (closedBall_subset_closedBall hc (F.size t z hz))).1
  have hcover (y : X) (hy : y ∈ J.S) (hxy : dist x y ≤ ρ * decade n J.k) :
      ∃ u ∈ closedBall (0:E3) s, Φ (chart E b (decade n J.k) u) = y ∧
        P.f u ≤ 0 ∧ y ∈ J.zone i := by
    obtain ⟨u,hu,hv⟩ := J.chart_ball Q (y:=y) (ρ:=s) E hb
      ((dist_triangle _ x _).trans (by
        linarith [mul_le_mul_of_nonneg_right hρ (decade_pos n J.k).le]))
    have hi := (J.near_chart Q E hb hbt hp u (closedBall_subset_closedBall hs hu)).1
    refine ⟨u,hu,hv,?_,by rwa [← hv]⟩
    rw [he,levelChart,Function.comp_apply,Function.comp_apply,← J.side_iff hi,hv]
    exact hy
  refine ⟨p,J.surface_subset i hp,E,F.φ,F.origin,F.size,F.jets,
    fun t z hz => (J.side_iff (hl t z hz)).mpr ?_,fun y hy hxy => ?_,fun j y hy hxy => ?_⟩
  · have h₁ := F.side t z hz
    rw [he] at h₁
    exact h₁
  · obtain ⟨u,hu,hv,hf,-⟩ := hcover y hy hxy
    obtain ⟨z,hz,he⟩ := F.cover false u hu hf (by simp)
    exact ⟨z,hz,by rw [he,hv]⟩
  · obtain ⟨u,hu,hv,hf,hz⟩ := hcover y (J.surface_subset j hy) hxy
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (J.apart hne) hz (J.on_face hy)
    subst j
    have h₀ : P.f u = 0 := by
      rw [he,levelChart,Function.comp_apply,Function.comp_apply,hv,J.defining_zero hy]
    obtain ⟨z,hm,hu'⟩ := F.cover true u hu hf (fun _ => h₀)
    refine ⟨⟨z,hm,by rw [hu',hv]⟩,fun w hw => (J.face_iff (hl true w hw)).mpr ?_⟩
    have h₁ := F.face w hw
    rw [he] at h₁
    exact h₁

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
