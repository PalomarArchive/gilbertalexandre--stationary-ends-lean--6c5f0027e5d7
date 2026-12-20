module

public import StationaryEnds.RiemannianAppendix.PieceDiameter

/-!
# Uniform comparison constants and boundary projection

The compact region uses the inner radius for its units. A surface
at the next cut uses ten times that radius. The common Lipschitz
constant absorbs this ratio as well as the large-distance regime.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut.Truncation

open GradientFlow

structure Uniform (N : ℕ) (D w L K : ℝ) : Prop where
  one : 1 ≤ K
  radius : 1 ≤ K * thickness w L
  distortion_le : 10 * distortion D w L ≤ K
  product : 10 * diamBound N D w L ≤ K * thickness w L
  diameter : diamBound N D w L ≤ K
  square : distortion D w L ^ 2 ≤ K
  retract : diamBound N D w L * distortion D w L ≤ K * thickness w L

namespace Uniform

variable {N : ℕ} {D w L K R B d : ℝ} (H : Uniform N D w L K)

theorem eventually (N : ℕ) (D : ℝ) (hw : 0 < w) (hL : 0 < L) :
    ∀ᶠ K : ℝ in atTop, Uniform N D w L K := by
  have hc := thickness_pos hw hL
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/thickness w L),
    eventually_ge_atTop (10 * distortion D w L),
    eventually_ge_atTop (10 * diamBound N D w L / thickness w L),
    eventually_ge_atTop (diamBound N D w L),eventually_ge_atTop (distortion D w L ^ 2),
    eventually_ge_atTop (diamBound N D w L * distortion D w L / thickness w L)]
    with K hk h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨hk,(div_le_iff₀ hc).mp h₁,h₂,(div_le_iff₀ hc).mp h₃,h₄,h₅,(div_le_iff₀ hc).mp h₆⟩

include H

theorem pos : 0 < K := zero_lt_one.trans_le H.one


theorem extend (hR : 0 < R) (hd : 0 ≤ d) (hb : B ≤ diamBound N D w L)
    (hs : d ≤ thickness w L * R → B ≤ distortion D w L * d / R) :
    B ≤ K / 10 * d / R := by
  rcases le_total d (thickness w L * R) with h|h
  · exact (hs h).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [H.distortion_le]) hd) hR.le)
  have hK := H.pos
  refine hb.trans ((le_div_iff₀ hR).mpr ?_)
  calc
    _ ≤ K / 10 * thickness w L * R := mul_le_mul_of_nonneg_right (by linarith [H.product]) hR.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity)

end Uniform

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

def inc (p : J.Front i) : J.Point Q :=
  (J.domain Q).point _ (J.surface_subset i (J.loc_surface p))

theorem inc_apply (p : J.Front i) : (J.domain Q).e (J.inc Q p) = J.loc p :=
  (J.domain Q).e_point _ _

include H U in
theorem inc_lip (i : J.Index) : LipschitzWith K.toNNReal (J.inc (i := i) Q) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.coe_toNNReal _ H.pos.le]
  have hd := J.diameter Q U (J.inc Q p) (J.inc Q q)
  refine (H.extend (decade_pos n J.k) (dist_nonneg (x := J.loc p) (y := J.loc q)) hd ?_).trans ?_
  · intro hs
    rw [(J.domain Q).distance,J.inc_apply,J.inc_apply]
    exact (J.domain Q).near (J.surface_subset i (J.loc_surface p))
      (J.surface_subset i (J.loc_surface q)) hs
  · have hK := H.pos
    refine (div_le_iff₀ (decade_pos _ _)).mpr ?_
    exact (mul_le_mul_of_nonneg_left (J.loc_dist p q) (by positivity : 0 ≤ K/10)).trans_eq (by ring)

def band (i : J.Index) := (J.domain Q).e ⁻¹' J.narrow i

include H in
theorem band_ball (p : J.Front i) : ball (J.inc Q p) (1/K) ⊆ J.band Q i := by
  intro q hq
  rw [mem_ball,dist_comm] at hq
  apply J.from_boundary Q.L_pos Q.length (J.loc_surface p)
  have hh := (J.domain Q).ambient (J.inc Q p) q
  rw [J.inc_apply] at hh
  refine hh.trans ?_
  have hc := thickness_pos hw Q.L_pos
  have hr := decade_pos n J.k
  have hm : dist (J.inc Q p) q ≤ thickness w L :=
    hq.le.trans ((div_le_iff₀' H.pos).mpr H.radius)
  nlinarith [mul_le_mul_of_nonneg_left hm hr.le,mul_pos hc hr]

theorem inc_band (p : J.Front i) : J.inc Q p ∈ J.band Q i := by
  rw [band,mem_preimage,J.inc_apply]
  apply J.from_boundary Q.L_pos Q.length (J.loc_surface p)
  rw [dist_self]
  exact mul_nonneg (by norm_num) (mul_pos (thickness_pos hw Q.L_pos) (decade_pos _ _)).le

open Classical in
def ontoFace (i : J.Index) (p : J.Point Q) : J.Front i :=
  if hp : p ∈ J.band Q i then J.lift i _ (J.zone_iff.mp hp.1).2
  else J.lift i _ (J.parts.connected i).nonempty.choose_spec

theorem onto_apply {p : J.Point Q} (hp : p ∈ J.band Q i) :
    J.loc (J.ontoFace Q i p) = J.foot i ((J.domain Q).e p) := by
  rw [ontoFace,dite_eq_left hp,J.loc_lift]

theorem onto_inc (p : J.Front i) : J.ontoFace Q i (J.inc Q p) = p := by
  apply J.loc_inj i
  rw [J.onto_apply Q (J.inc_band Q p),J.inc_apply,J.fixed (J.loc_surface p)]

include H U in
theorem onto_lip (i : J.Index) :
    LipschitzOnWith K.toNNReal (J.ontoFace Q i) (J.band Q i) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [Real.coe_toNNReal _ H.pos.le]
  have hd := J.surface_diameter Q U (J.ontoFace Q i p) (J.ontoFace Q i q)
  refine (H.extend (decade_pos n J.k)
    (dist_nonneg (x := (J.domain Q).e p) (y := (J.domain Q).e q)) hd ?_).trans ?_
  · intro hs
    change (A.T (J.level i)).distance g Φ (J.loc (J.ontoFace Q i p))
      (J.loc (J.ontoFace Q i q)) ≤ _
    rw [J.onto_apply Q hp,J.onto_apply Q hq]
    exact J.surface_estimate Q hp hs
  · have hK := H.pos
    refine (div_le_iff₀ (decade_pos _ _)).mpr ?_
    refine (mul_le_mul_of_nonneg_left ((J.domain Q).ambient p q) (by positivity : 0 ≤ K/10)).trans ?_
    rw [show K / 10 * (decade n J.k * dist p q) = K / 10 * dist p q * decade n J.k by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
      (decade_pos _ _).le

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
