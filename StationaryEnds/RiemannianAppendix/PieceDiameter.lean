module

public import StationaryEnds.RiemannianAppendix.PhysicalPiece
public import StationaryEnds.RiemannianAppendix.AnnularDiameter

/-!
# Uniform intrinsic diameters of the actual truncations and faces

A single ambient annular net works for the whole compact region
and for every face. The projection estimate supplies the local
distance comparison for each intrinsic surface metric.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Truncation

open GradientFlow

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
variable {N : ℕ}

theorem annulus (hx : x ∈ J.S) : x ∈ ball o (20 * decade n J.k) \ ball o (decade n J.k) :=
  ⟨J.radius none hx,fun h => disjoint_left.mp J.away hx (ball_subset_closedBall h)⟩

abbrev Front (i : J.Index) := (J.face i).Point

def loc (p : J.Front i) := Φ p.x

theorem loc_surface (p : J.Front i) : J.loc p ∈ J.surface i := p.mem

theorem loc_inj (i : J.Index) : Function.Injective (J.loc (i := i)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ he
  obtain rfl : x = y := Φ.injective he
  rfl

def lift (i : J.Index) (x : X) (hx : x ∈ J.surface i) : J.Front i :=
  ⟨Φ.symm x,by simpa⟩

theorem loc_lift (hx : x ∈ J.surface i) : J.loc (J.lift i x hx) = x := Φ.apply_symm_apply _

theorem loc_dist (p q : J.Front i) :
    dist (J.loc p) (J.loc q) ≤ 10 * decade n J.k * dist p q :=
  ((J.face i).ambient_distance p q).trans (mul_le_mul_of_nonneg_right (J.scale_bound i).2 dist_nonneg)

def diamBound (N : ℕ) (D w L : ℝ) := N * (distortion D w L * thickness w L)

variable (U : AnnularNet o (decade n J.k) (thickness w L) N)

include U in
theorem diameter (p q : J.Point Q) : dist p q ≤ diamBound N D w L := by
  let : ConnectedSpace (J.Point Q) := (J.domain Q).home.connectedSpace_iff.mpr
    (isConnected_iff_connectedSpace.mp J.connected)
  exact U.diameter (thickness_pos hw Q.L_pos) (decade_pos _ _)
    (zero_lt_one.trans_le (distortion_ge hw Q.L_pos D)) (J.domain Q).e
    (fun p => J.annulus p.mem) (fun p q => (J.domain Q).near p.mem q.mem) p q

include Q

theorem surface_estimate (hx : x ∈ J.narrow i)
    (hd : dist x y ≤ thickness w L * decade n J.k) :
    (A.T (J.level i)).distance g Φ (J.foot i x) (J.foot i y) ≤
      distortion D w L * dist x y / decade n J.k := by
  obtain ⟨p⟩ := Segment.exists_of_length C h Q.length x y
  have hh := (J.face i).F.face_lipschitz (decade_pos _ _) Q.D_pos hw Q.L_pos
    (A.bounds _) h p hx.2 (J.zone_iff.mp hx.1).2
    (by linarith [J.reach_ge Q.L_pos i,dist_nonneg (x := x) (y := y)])
  refine hh.trans (div_le_div₀ ?_ ?_ (decade_pos _ _) (J.scale_bound i).1)
  · exact mul_nonneg (zero_le_one.trans (distortion_ge hw Q.L_pos D)) dist_nonneg
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg

theorem local_surface (p q : J.Front i)
    (hd : dist (J.loc p) (J.loc q) ≤ thickness w L * decade n J.k) :
    dist p q ≤ distortion D w L * dist (J.loc p) (J.loc q) / decade n J.k := by
  have hn : J.loc p ∈ J.narrow i :=
    J.from_boundary Q.L_pos Q.length (J.loc_surface p) (by
      rw [dist_self]
      exact mul_nonneg (by norm_num) (mul_pos (thickness_pos hw Q.L_pos) (decade_pos _ _)).le)
  have he := J.surface_estimate Q hn hd
  rw [J.fixed (J.loc_surface p),J.fixed (J.loc_surface q)] at he
  exact he

theorem connected_surface (i : J.Index) : ConnectedSpace (J.Front i) := by
  let e : J.surface i → J.Front i := fun z => J.lift i z.val z.property
  have hcont : Continuous e := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hr := decade_pos n J.k
    have hc := thickness_pos hw Q.L_pos
    have hp := zero_lt_one.trans_le (distortion_ge hw Q.L_pos D)
    refine ⟨min (thickness w L * decade n J.k) (ε * decade n J.k / distortion D w L),
      by positivity,fun y hy => ?_⟩
    have hxy : dist (J.loc (e y)) (J.loc (e x)) = dist y x := by
      unfold e
      rw [J.loc_lift,J.loc_lift]
      rfl
    rw [← hxy] at hy
    exact (J.local_surface Q _ _ (lt_min_iff.mp hy).1.le).trans_lt
      ((div_lt_iff₀ hr).mpr ((lt_div_iff₀' hp).mp (lt_min_iff.mp hy).2))
  have hsurj : Function.Surjective e := fun p =>
    ⟨⟨J.loc p,J.loc_surface p⟩,J.loc_inj i (J.loc_lift _)⟩
  let : ConnectedSpace (J.surface i) := isConnected_iff_connectedSpace.mp (J.parts.connected i)
  exact hsurj.connectedSpace hcont

include U in
theorem surface_diameter (p q : J.Front i) : dist p q ≤ diamBound N D w L := by
  let := J.connected_surface Q i
  exact U.diameter (thickness_pos hw Q.L_pos) (decade_pos _ _)
    (zero_lt_one.trans_le (distortion_ge hw Q.L_pos D)) J.loc
    (fun p => J.annulus (J.surface_subset i (J.loc_surface p))) (J.local_surface Q) p q

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
