module

public import StationaryEnds.RiemannianAppendix.ActualBlock
public import StationaryEnds.RiemannianAppendix.NormalPartition

/-!
# Bounded metric extensions and uniform nets on actual pieces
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

include U H in
theorem control_distance (p q : J.Point Q) :
    dist p q ≤ K / decade n J.k * dist ((J.domain Q).e p) ((J.domain Q).e q) := by
  have hp := J.self_vicinity Q.L_pos p.mem
  have hq := J.self_vicinity Q.L_pos q.mem
  have h := J.retract_global Q (J.diameter Q U) H.square H.retract (x := (J.domain Q).e p)
    (y := (J.domain Q).e q) hp hq
  rwa [J.retract_center,J.retract_center] at h

include U H in
theorem distance_extension (p : J.Point Q) :
    ∃ f : X → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ K) ∧
      (∀ x y, dist (f x) (f y) ≤ K / decade n J.k * dist x y) ∧
      (∀ q, f ((J.domain Q).e q) = dist q p) := by
  let d := fun x => dist (J.retract Q x) p
  have hd : LipschitzOnWith (K / decade n J.k).toNNReal d J.vicinity := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (dist_dist_dist_le_left _ _ _).trans
      ((J.retract_lipschitz Q (J.diameter Q U) H.square H.retract).dist_le_mul x hx y hy)
  obtain ⟨u,hu,he⟩ := hd.extend_real
  refine ⟨fun x => min (max (u x) 0) K,fun _ => le_min (le_max_right _ _) H.pos.le,
    fun _ => min_le_right _ _,?_,?_⟩
  · intro x y
    have ht := ((hu.max_const 0).min_const K).dist_le_mul x y
    rwa [Real.coe_toNNReal _ (div_nonneg H.pos.le (decade_pos _ _).le)] at ht
  intro q
  dsimp only
  rw [← he (show (J.domain Q).e q ∈ J.vicinity from J.self_vicinity Q.L_pos q.mem)]
  unfold d
  rw [J.retract_center,max_eq_left dist_nonneg,min_eq_left ((J.diameter Q U q p).trans H.diameter)]

def mesh (δ K : ℝ) := min 1 δ / K

theorem mesh_pos {δ : ℝ} (hδ : 0 < δ) (hK : 0 < K) : 0 < mesh δ K :=
  div_pos (lt_min one_pos hδ) hK

include U H in
theorem metric_net {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (V : AnnularNet o (decade n J.k) (mesh δ K) m) :
    ∃ l ≤ m, ∃ c : Fin l → J.Point Q, ∀ p, ∃ i, dist p (c i) < δ := by
  classical
  obtain ⟨B,hm,hB⟩ := V
  refine ⟨B.card,hm,fun i => J.retract Q (B.equivFin.symm i),fun p => ?_⟩
  let e := (J.domain Q).e
  let R := decade n J.k
  have hR := decade_pos n J.k
  have hK := H.pos
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hB (J.annulus p.mem))
  obtain ⟨hb,hh⟩ := mem_iUnion.mp hy
  refine ⟨B.equivFin ⟨y,hb⟩,?_⟩
  simp only [Equiv.symm_apply_apply]
  have hn : dist (e p) y < mesh δ K/4*R := mem_ball.mp hh
  have hd : K / R * dist (e p) y < min 1 δ := by
    calc
      _ < K/R * (mesh δ K/4*R) := mul_lt_mul_of_pos_left hn (div_pos hK hR)
      _ = min 1 δ / 4 := by unfold mesh R; field_simp
      _ < min 1 δ := by linarith [lt_min one_pos hδ]
  have hr : y ∈ ball (e p) (decade n J.k / K) := by
    rw [mem_ball,dist_comm,lt_div_iff₀ hK,mul_comm]
    rw [div_mul_eq_mul_div] at hd
    exact (div_lt_one hR).mp (hd.trans_le (min_le_left _ _))
  have hv := J.covers Q hK H.radius (mem_iUnion.mpr ⟨p,hr⟩)
  have hq := J.retract_global Q (J.diameter Q U) H.square H.retract
    (x := (J.domain Q).e p) (J.self_vicinity Q.L_pos p.mem) hv
  rw [J.retract_center] at hq
  exact hq.trans_lt (hd.trans_le (min_le_right _ _))

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
