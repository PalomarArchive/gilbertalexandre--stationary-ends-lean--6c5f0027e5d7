module

public import StationaryEnds.RiemannianAppendix.PieceSamples
public import StationaryEnds.RiemannianAppendix.LiftDistortion

/-!
# Intrinsic lifts of small balls and derivative bounds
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
variable {N : ℕ} {K : ℝ} (U : AnnularNet o (decade n J.k) (thickness w L) N)
variable (H : Uniform N D w L K)
variable (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K)


open Kernel

variable {b c ρ M : ℝ}

namespace LiftPair

variable (F : J.LiftPair x b c ρ M)

def ψ (t : Bool) (z : E3) := J.retract Q (Φ (chart F.E b (decade n J.k) (F.φ t z)))

theorem embedded (t : Bool) {z : E3} (hz : z ∈ closedBall (0:E3) 3) :
    (J.domain Q).e (F.ψ J Q t z) = Φ (chart F.E b (decade n J.k) (F.φ t z)) :=
  (J.retract_eq Q (J.self_vicinity Q.L_pos (F.side t z hz))).trans
    (J.project_of_mem (F.side t z hz))

include U H in
theorem radius (t : Bool) (hb : 0 < b) {z : E3} (hz : z ∈ closedBall (0:E3) 1) :
    dist (F.ψ J Q t z) (F.ψ J Q t 0) ≤ K * b * c := by
  have hz' := closedBall_subset_closedBall (show (1:ℝ) ≤ 3 by norm_num) hz
  have hR := decade_pos n J.k
  have hK := H.pos
  refine (J.control_distance Q U H _ _).trans ?_
  rw [F.embedded J Q t hz',F.embedded J Q t (mem_closedBall_self (by norm_num)),
    F.zero,chart_zero]
  refine (mul_le_mul_of_nonneg_left (chart_distance _ h hb hR _) (by positivity)).trans ?_
  have hz₁ : ‖F.φ t z‖ ≤ c := by simpa using F.size t z hz'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz₁
    (mul_pos hb hR).le) (by positivity)).trans (le_of_eq ?_)
  field_simp

include U H in
theorem distortion (t : Bool) (hb : 0 < b) (hc : c ≤ 1) {B : ℝ}
    (hd : ∀ z ∈ closedBall (0:E3) 1,
      ‖scaledPullback g (b*decade n J.k) (chart F.E b (decade n J.k)) z‖ ≤ B)
    {u v : E3} (hu : u ∈ closedBall (0:E3) 3) (hv : v ∈ closedBall (0:E3) 3) :
    dist (F.ψ J Q t u) (F.ψ J Q t v) ≤ K * Real.sqrt B * b * M * dist u v := by
  have hR := decade_pos n J.k
  have hK := H.pos
  refine (J.control_distance Q U H _ _).trans ?_
  rw [F.embedded J Q t hu,F.embedded J Q t hv]
  have h₁ := chart_distortion F.E h hb hR hd _ _
    (closedBall_subset_closedBall hc (F.size t v hv))
    (closedBall_subset_closedBall hc (F.size t u hu))
  refine (mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left (F.lip J t hu hv) (by positivity))) (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem data_jets {δ D' : ℝ} {l : ℕ} {S : NetDistances (J.Point Q) l δ}
    (E : S.Extension C Φ o (J.domain Q).e (decade n J.k) b D')
    (hc : c ≤ 1) (hm : 1 ≤ M) (hd : 0 ≤ D') (t : Bool) (j : Fin l) {z : E3}
    (hz : z ∈ closedBall (0:E3) 2) :
    JetAt liftOrder (liftOrder.factorial * D' * M ^ liftOrder) (S.d j ∘ F.ψ J Q t) z := by
  have hz' := closedBall_subset_closedBall (show (2:ℝ) ≤ 3 by norm_num) hz
  have hp : 1 * decade n J.k ≤ dist F.p o := by
    rw [one_mul]
    exact le_of_not_gt fun hh => (J.annulus F.mem).2 (mem_ball.mpr hh)
  have h₁ := (E.control j).jets F.p hp F.E _
    (closedBall_subset_closedBall (hc.trans (by norm_num : (1:ℝ) ≤ 2)) (F.size t z hz'))
  apply (h₁.comp (F.jets t z hz') hd hm).congr
  filter_upwards [closedBall_mem_nhds_of_mem (show z ∈ ball (0:E3) 3 from
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by norm_num)))] with y hy
  simp only [E.restrict,Function.comp_apply,F.embedded J Q t hy]

end LiftPair

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
