module

public import StationaryEnds.RiemannianAppendix.CalibrationPrimitive

/-!
# Uniform radial extension of compact-side phases

Project the short exterior collar onto its central torus. Inside use
the intrinsic length metric, which agrees with the ambient distance
on sufficiently small balls away from the face.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Blowdown MetricConnection GradientFlow Truncation

variable {X : Type*} [MetricSpace X]
    {S : Set X} {Φ : E3 ≃ₜ X} {o x y z p : X} {R a D w L : ℝ}

/-- A retraction with a uniform Lipschitz constant at every local
distance scale on the specified compact side. -/
structure Extension (U : LengthDomain Φ S 1) (o : X) (δ K : ℝ) where
  get : X → U.Point
  left : ∀ x, get (U.e x) = x
  lip : ∀ p ∈ S, ∀ x ∈ closedBall p (δ * dist p o), ∀ y ∈ closedBall p (δ * dist p o),
    dist (get x) (get y) ≤ K * dist x y

def margin (D w L : ℝ) := min (1/16) (min (windowSize D w L/8) (reachSide w L/8))

def expansion (D w L : ℝ) := max (distortion D w L) (stretchFactor D w L)

theorem margin_pos (hD : 0 < D) (hw : 0 < w) (hL : 0 < L) : 0 < margin D w L :=
  lt_min (by norm_num) (lt_min (div_pos (window_pos hD hw hL) (by norm_num))
    (div_pos (reachSide_pos hw hL) (by norm_num)))

theorem expansion_ge (D : ℝ) (hw : 0 < w) (hL : 0 < L) : 1 ≤ expansion D w L :=
  (distortion_ge hw hL D).trans (le_max_left _ _)

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] {μ : Measure X} {g : E3 → Bil3} {C : MetricConnection g}
    {T : RegularCut o R a D w} {P : Side T.core} (B : MetricFace C Φ μ P)
    (Q : Controls g Φ D L) (hb : T.Bounds C Φ L)
    (U : LengthDomain Φ (closure P.U) 1)

open Classical in
def retract (x : X) : U.Point :=
  (compactDomain U).π (if x ∈ closure P.U then x else B.F.foot x)

omit [BorelSpace X] [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem retract_inside (hx : x ∈ closure P.U) :
    retract B U x = (compactDomain U).π x := by
  simp only [retract,hx,↓reduceIte]

omit [ProperSpace X] [PreconnectedSpace X] in
theorem retract_foot
    (hx : x ∉ closure P.U ∨ x ∈ frontier P.U) :
    retract B U x = (compactDomain U).π (B.F.foot x) := by
  rcases hx with hx|hx
  · simp only [retract,hx,↓reduceIte]
  rw [B.F.fixed B.scale hx,retract_inside B U (frontier_subset_closure hx)]

include Q hb

theorem outer_pair (hx : x ∉ closure P.U ∨ x ∈ frontier P.U)
    (hy : y ∉ closure P.U ∨ y ∈ frontier P.U)
    (hz : z ∈ frontier P.U) (h₁ : dist z x ≤ windowSize D w L * R)
    (h₂ : dist x y ≤ windowSize D w L * R) :
    dist (retract B U x) (retract B U y) ≤ expansion D w L * dist x y := by
  have hw := mul_pos (window_pos Q.D_pos B.regular Q.L_pos) B.scale
  obtain ⟨hₓ,hₓ'⟩ := tube_data B Q hb hz (show dist z x ≤ 3*(windowSize D w L*R) by linarith)
  have hᵧ := (tube_data B Q hb hz
    (show dist z y ≤ 3*(windowSize D w L*R) by linarith [dist_triangle z x y])).2
  let u := facepoint B _ hₓ'
  let v := facepoint B _ hᵧ
  have hu : Φ u.x = B.F.foot x := Φ.apply_symm_apply _
  have hv : Φ v.x = B.F.foot y := Φ.apply_symm_apply _
  rw [retract_foot B U hx, retract_foot B U hy, ← hu, ← hv]
  refine ((face_base_lip U B).dist_le_mul u v).trans ?_
  rw [Real.coe_toNNReal _ B.scale.le,B.physical_distance,hu,hv,mul_comm R]
  obtain ⟨s⟩ := Segment.exists_of_length C B.physical Q.length x y
  have hd : dist x y ≤ reach w L * R := h₂.trans (mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (by linarith [reach_pos B.regular Q.L_pos])) B.scale.le)
  exact ((le_div_iff₀ B.scale).mp (B.F.face_lipschitz B.scale Q.D_pos B.regular Q.L_pos hb
    B.physical s hₓ hₓ' hd)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

omit Q hb [BorelSpace X] [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem inside_pair (hk : U.K = distortion D w L) (hx : x ∈ closure P.U)
    (hy : y ∈ closure P.U) (hd : dist x y ≤ U.c) :
    dist (retract B U x) (retract B U y) ≤ expansion D w L * dist x y := by
  have hi (t : X) (ht : t ∈ closure P.U) : U.e (retract B U t) = t := by
    rw [retract_inside B U ht]
    exact (compactDomain U).inv ((compact_range U).symm.subset ht)
  rw [U.distance,hi _ hx,hi _ hy]
  have h := U.near hx hy (by simpa using hd)
  rw [hk,div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

theorem mixed_pair (hf : frontier (closure P.U) = frontier P.U)
    (hk : U.K = distortion D w L) (hx : x ∈ closure P.U) (hy : y ∉ closure P.U)
    (hd : dist x y ≤ U.c) (hw : dist x y ≤ windowSize D w L*R) :
    dist (retract B U x) (retract B U y) ≤ expansion D w L * dist x y := by
  obtain ⟨z,hz,he⟩ := crosses C B.physical Q.length _ x hx y hy
  rw [hf] at hz
  refine (dist_triangle _ (retract B U z) _).trans ?_
  rw [← he,mul_add]
  exact add_le_add
    (inside_pair B U hk hx (frontier_subset_closure hz) (by linarith [dist_nonneg (x:=z) (y:=y)]))
    (outer_pair B Q hb U (Or.inr hz) (Or.inl hy) hz
      (by rw [dist_self]; exact dist_nonneg.trans hw)
      (by linarith [dist_nonneg (x:=x) (y:=z)]))

omit hb [PreconnectedSpace X] in
theorem far_pair (hf : frontier (closure P.U) = frontier P.U)
    (hp : p ∈ closure P.U) (hd : 4*R ≤ dist p o)
    (hx : dist x p ≤ dist p o/16) (hy : dist y p ≤ dist p o/16) :
    dist (retract B U x) (retract B U y) ≤ expansion D w L * dist x y := by
  have hm (z : X) (hz : dist z p ≤ dist p o/2) : z ∈ closure P.U := by
    by_contra h
    obtain ⟨u,hu,he⟩ := crosses C B.physical Q.length _ p hp z h
    rw [hf] at hu
    have he' := mem_ball.mp (T.outer B.scale
      (P.frontier_mem (T.closed B.scale) hu))
    linarith [dist_triangle p u o,dist_comm p z,dist_nonneg (x:=u) (y:=z),B.scale]
  have hi (t : X) (ht : dist t p ≤ dist p o/16) : (compactDomain U).i (retract B U t) = t := by
    have hs := hm t (by linarith [B.scale])
    rw [retract_inside B U hs]
    exact (compactDomain U).inv ((compact_range U).symm.subset hs)
  have he (t : X) (ht : t ∈ ball ((compactDomain U).i (retract B U x)) (dist p o/4)) :
      t ∈ range (compactDomain U).i := by
    rw [mem_ball, hi _ hx] at ht
    exact (compact_range U).symm.subset (hm _ (by linarith [dist_triangle t x p,B.scale]))
  rw [(compactDomain U).equal (Domain.ambient_segments C B.physical Q.length)
    (x := retract B U x) (y := retract B U y) (fun _ => he _) (by
      rw [hi _ hx,hi _ hy]
      linarith [dist_triangle_right x y p,B.scale]),hi _ hx,hi _ hy]
  exact le_mul_of_one_le_left dist_nonneg (expansion_ge D B.regular Q.L_pos)

def project (hf : frontier (closure P.U) = frontier P.U)
    (hk : U.K = distortion D w L) (hc : U.c = reachSide w L * R) :
    Extension U o (margin D w L) (expansion D w L) where
  get := retract B U
  left x := by
    rw [retract_inside B U (x := U.e x) x.mem]
    exact (compactDomain U).left x
  lip p hp x hx y hy := by
    have hd := mem_closedBall.mp hx
    have he := mem_closedBall.mp hy
    have hr := margin_pos Q.D_pos B.regular Q.L_pos
    rcases le_total (4*R) (dist p o) with h|h
    · have hu := mul_le_mul_of_nonneg_right
        (show margin D w L ≤ 1/16 from min_le_left _ _) (dist_nonneg (x:=p) (y:=o))
      exact far_pair B Q U hf hp h (by linarith) (by linarith)
    have hm := mul_le_mul_of_nonneg_left h hr.le
    have h₁ := mul_le_mul_of_nonneg_right
      (show margin D w L ≤ windowSize D w L/8 from
        (min_le_right _ _).trans (min_le_left _ _)) B.scale.le
    have h₂ := mul_le_mul_of_nonneg_right
      (show margin D w L ≤ reachSide w L/8 from
        (min_le_right _ _).trans (min_le_right _ _)) B.scale.le
    have hU : dist x y ≤ U.c := by rw [hc]; linarith [dist_triangle_right x y p]
    have hW : dist x y ≤ windowSize D w L * R := by linarith [dist_triangle_right x y p]
    by_cases hₓ : x ∈ closure P.U
    · by_cases hᵧ : y ∈ closure P.U
      · exact inside_pair B U hk hₓ hᵧ hU
      exact mixed_pair B Q hb U hf hk hₓ hᵧ hU hW
    by_cases hᵧ : y ∈ closure P.U
    · rw [dist_comm,dist_comm x y]
      exact mixed_pair B Q hb U hf hk hᵧ hₓ (by rwa [dist_comm]) (by rwa [dist_comm])
    obtain ⟨z,hz,he'⟩ := crosses C B.physical Q.length _ p hp x hₓ
    rw [hf] at hz
    exact outer_pair B Q hb U (Or.inl hₓ) (Or.inl hᵧ) hz
      (by linarith [dist_nonneg (x:=p) (y:=z),dist_comm p x,dist_nonneg (x:=x) (y:=p)]) hW

end StationaryEnds.RiemannianAppendix.Cut.Calibration
