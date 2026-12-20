module

public import StationaryEnds.RiemannianAppendix.LocalPoincare
public import StationaryEnds.RiemannianAppendix.SlabHeight
public import StationaryEnds.RiemannianAppendix.LiftedDerivative

/-!
# From uniform ambient balls to a collar inequality
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X} {d : ℝ}

variable [ProperSpace X] [IsFiniteMeasureOnCompacts μ]


namespace MetricFace

open Surface GradientFlow FaceAtlas Calibration

variable {L b r₀ : ℝ} {N : ℕ} {u : E3 → ℝ} (B : MetricFace C Φ μ P)
  (Q : Truncation.Controls g Φ D L)
  (hb : T.Bounds C Φ L) (hc : ExteriorNormals μ o r₀)
  (hric : ∀ y, r₀ < dist (Φ y) o → ∀ v, 0 ≤ C.ricci y v)
  (hr₀ : 0 ≤ r₀) (hbig : 2*r₀ < R)

def radius (w L : ℝ) := min (1/100) (reach w L / 4)

theorem radius_pos (hw : 0 < w) (hL : 0 < L) : 0 < radius w L :=
  lt_min (by norm_num) (by have := reach_pos hw hL; positivity)

include Q hb

omit [IsFiniteMeasureOnCompacts μ] in
theorem near_face {x y : X} (hx : x ∈ frontier P.U) (hy : y ∈ ball x (4 * (radius w L * R))) :
    |T.f o y - T.t| < width w ∧ B.F.foot y ∈ frontier P.U := by
  obtain ⟨p⟩ := Segment.exists_of_length C B.physical Q.length x y
  have hd : dist x y ≤ reach w L * R := by
    rw [dist_comm]
    refine (mem_ball.mp hy).le.trans ?_
    rw [← mul_assoc]
    have hl : radius w L ≤ reach w L / 4 := min_le_right _ _
    exact mul_le_mul_of_nonneg_right (by linarith) B.scale.le
  obtain ⟨h₁,h₂⟩ := B.F.from_face B.scale B.regular Q.L_pos hb p hx hd
  exact ⟨by linarith [width_pos B.regular],h₂⟩

variable [PreconnectedSpace X]

include hc hric hr₀ hbig

theorem oscillation (hn : AnnularNet o R (radius w L/2) N)
    (hu : ∀ z ∈ face Φ P, ContDiffAt ℝ 2 u z) :
    ∃ m : ℝ, (∫ z in B.F.slab P (height D w (radius w L)), |u (Φ.symm (B.F.foot z))-m| ∂μ) ≤
      N * (17:ℝ)^N * (16*(radius w L*R)*(∫ z in B.F.toFlow.tube P,
        stretchFactor D w L * gradNorm C (T.pull Φ) u (Φ.symm (B.F.foot z)) ∂μ)) := by
  have hR := B.scale
  have hw := B.regular
  have hr := radius_pos hw Q.L_pos
  have hs := P.face_connected Φ (T.closed hR) (T.connected hR)
  have hA : frontier P.U ⊆ ball o (20*R) \ ball o R := by
    intro x hx
    have ht := mem_ball.mp (T.outer hR (P.frontier_mem (T.closed hR) hx))
    exact ⟨mem_ball.mpr (by linarith),fun hh => (T.inner hR (ball_subset_closedBall hh)).ne
      (T.boundary hR (P.frontier_subset (T.closed hR) hx))⟩
  have hU (x) (hx : x ∈ frontier P.U) : ball x (4*(radius w L*R)) ⊆ B.F.toFlow.tube P := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := B.near_face Q hb hx hy
    exact (B.F.tube_iff hR hw).mpr ⟨h₁.le,h₂⟩
  have hf : ContinuousOn u (face Φ P) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hG := (metricLevel B).gradNorm_continuous _ _ (fun x hx =>
    (hu x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  refine Oscillation.local_to_global B.physical Q.length hric hr₀ hc hR hbig hr (min_le_left _ _)
    hn hs hA (B.slab_near Q.D_pos) hU (B.F.toFlow.tube_compact hR P)
    (B.F.lift_continuous hR hw hf)
    ((B.F.lift_continuous hR hw hG).const_mul (stretchFactor D w L))
    (fun _ => mul_nonneg (exp_pos _).le (gradNorm_nonneg _ _ _ _)) ?_
  intro x hx z hz
  obtain ⟨h₁,h₂⟩ := B.near_face Q hb hx
    (ball_subset_ball (by linarith [mul_pos hr hR] : 3*(radius w L*R) ≤ 4*(radius w L*R)) hz)
  exact B.F.lifted_derivative hw hR Q.D_pos Q.L_pos hb hu h₁ h₂

end MetricFace

end Cut

end StationaryEnds.RiemannianAppendix
