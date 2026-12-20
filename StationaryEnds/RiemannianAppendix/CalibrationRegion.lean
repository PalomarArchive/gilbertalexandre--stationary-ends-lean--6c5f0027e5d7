module

public import StationaryEnds.RiemannianAppendix.CalibrationFace
public import StationaryEnds.RiemannianAppendix.PhysicalPiece

/-!
# The entire compact side with its unscaled length metric

Near the incoming face we use the retraction already constructed
for the adjacent piece. Farther points require no modification of
a short ambient segment. This gives a compact length space with no
bound needed on its diameter.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection Truncation GradientFlow

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X}

theorem frontier_side : frontier (closure J.P.U) = frontier J.P.U := by
  refine subset_antisymm frontier_closure_subset ?_
  intro x hx
  refine ⟨by rw [closure_closure]; exact frontier_subset_closure hx,?_⟩
  exact fun h' => disjoint_left.mp (J.E.outer J.k J.P) h'
    (J.P.frontier_mem (J.E.compact J.k).isClosed hx)

theorem far_region (hx : x ∈ closure J.P.U) : decade n J.k < dist x o := by
  by_contra! hh
  exact disjoint_left.mp (J.E.avoids J.k J.P) hx
    ((A.T J.k).contains G (decade_pos _ _) (mem_closedBall.mpr hh))

theorem piece_near (hx : x ∈ closure J.P.U) (hy : y ∈ frontier J.P.U)
    (hd : dist x y ≤ 2*decade n J.k) : x ∈ J.S := by
  have he : dist y o < 2*decade n J.k := J.outer_zone none (J.on_face (i := none) hy)
  exact ⟨hx,interior_subset ((A.T (J.k+1)).contains G (decade_pos _ _)
    (mem_closedBall.mpr (by
      linarith [dist_triangle x y o,decade_succ n J.k,decade_pos n J.k])))⟩

def reachSide (w L : ℝ) := min (thickness w L) 1

theorem reachSide_pos (hw : 0 < w) (hL : 0 < L) : 0 < reachSide w L :=
  lt_min (thickness_pos hw hL) one_pos

theorem path_region (Q : Controls g Φ D L) (hx : x ∈ closure J.P.U)
    (hy : y ∈ closure J.P.U) (hd : dist x y ≤ reachSide w L * decade n J.k) :
    UnitTrace (closure J.P.U) x y (distortion D w L * dist x y) := by
  let R := decade n J.k
  have hR := decade_pos n J.k
  have he : dist x y ≤ R := hd.trans (mul_le_of_le_one_left hR.le (min_le_right _ _))
  by_cases near : ∃ z ∈ frontier J.P.U, dist x z ≤ R
  · obtain ⟨z,hz,hz'⟩ := near
    have hx' := piece_near J hx hz (by unfold R at hz'; linarith)
    have hy' := piece_near J hy hz (by
      unfold R at hz' he; linarith [dist_triangle_left y z x])
    obtain ⟨ha,p,hp,h₀,h₁,hv⟩ := J.local_path Q hx' hy'
      (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le))
    exact ⟨ha,p,fun t => (hp t).1,h₀,h₁,hv⟩
  obtain ⟨p⟩ := Segment.exists_of_length C h Q.length x y
  have hm (t : ℝ) (ht : t ∈ Icc 0 1) : Φ (p.γ t) ∈ closure J.P.U := by
    by_contra hh
    obtain ⟨q⟩ := Segment.exists_of_length C h Q.length x (Φ (p.γ t))
    obtain ⟨s,hs,hz⟩ := q.crosses hx hh
    rw [frontier_side] at hz
    exact near ⟨_,hz,by
      rw [dist_comm]
      exact (q.near hs).trans (by rw [dist_comm]; exact (p.near ht).trans he)⟩
  suffices hh : UnitTrace (closure J.P.U) (Φ (p.γ 0)) (Φ (p.γ 1))
      (distortion D w L * dist x y) by rwa [p.start,p.finish] at hh
  refine UnitTrace.of_path hm ?_
  intro s _ t _
  exact (p.lip s t).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left dist_nonneg
    (distortion_ge hw Q.L_pos D)) (abs_nonneg _))

def region (Q : Controls g Φ D L) (hne : J.P ≠ J.E.main J.k) :
    LengthDomain Φ (closure J.P.U) 1 where
  scale := one_pos
  compact := J.E.compact_side J.k J.P hne
  connected := J.P.connected.closure
  c := reachSide w L * decade n J.k
  K := distortion D w L
  radius := mul_pos (reachSide_pos hw Q.L_pos) (decade_pos _ _)
  positive := zero_lt_one.trans_le (distortion_ge hw Q.L_pos D)
  local_path _ hx _ hy hd := path_region J Q hx hy (by simpa using hd)

end StationaryEnds.RiemannianAppendix.Cut.Calibration
