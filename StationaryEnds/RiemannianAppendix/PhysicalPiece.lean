module

public import StationaryEnds.RiemannianAppendix.PieceProjection
public import StationaryEnds.RiemannianAppendix.InnerMeasure

/-!
# The intrinsic measured piece and its neighborhood retraction

Take the infimum of travel time in the physical ambient metric and
rescale by the inner radius. Projecting short geodesics supplies the
local comparison with ambient distance. Thus the piece is a compact
length space with its physical volume in the same units.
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

structure Controls (g : E3 → Bil3) (Φ : E3 ≃ₜ X) (D L : ℝ) : Prop where
  D_pos : 0 < D
  L_pos : 0 < L
  length : LengthApprox Φ g

variable (Q : Controls g Φ D L)

include Q in
theorem local_path (hx : x ∈ J.S) (hy : y ∈ J.S)
    (hd : dist x y ≤ thickness w L * decade n J.k) :
    UnitTrace J.S x y (distortion D w L * dist x y) := by
  obtain ⟨p⟩ := Segment.exists_of_length C h Q.length x y
  let f (t : ℝ) := J.project (Φ (p.γ t))
  have hw' (t : ℝ) (ht : t ∈ Icc 0 1) : Φ (p.γ t) ∈ J.vicinity :=
    ⟨x,hx,by rw [dist_comm]; exact (p.near ht).trans hd⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) : f t ∈ J.S :=
    J.project_mem Q.L_pos Q.length (hw' _ ht)
  have he : f 0 = x := by simp [f,p.start,J.project_of_mem hx]
  have he' : f 1 = y := by simp [f,p.finish,J.project_of_mem hy]
  suffices hh : UnitTrace J.S (f 0) (f 1) (distortion D w L * dist x y) by rwa [he,he'] at hh
  refine UnitTrace.of_path hf ?_
  intro s hs t ht
  have hp := p.lip s t
  have hn : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  have hst := hp.trans ((mul_le_of_le_one_right dist_nonneg hn).trans hd)
  rw [mul_assoc]
  exact (J.project_lip Q.D_pos Q.L_pos Q.length (hw' s hs) hst).trans
    (mul_le_mul_of_nonneg_left hp (zero_le_one.trans (distortion_ge hw Q.L_pos D)))

def domain : LengthDomain Φ J.S (decade n J.k) where
  scale := decade_pos _ _
  compact := J.compact
  connected := J.connected
  c := thickness w L
  K := distortion D w L
  positive := zero_lt_one.trans_le (distortion_ge hw Q.L_pos D)
  radius := thickness_pos hw Q.L_pos
  local_path _ hx _ hy hd := J.local_path Q hx hy hd

abbrev Point := (J.domain Q).Point

open Classical in
def retract (x : X) : J.Point Q :=
  if hx : x ∈ J.vicinity then (J.domain Q).point _ (J.project_mem Q.L_pos Q.length hx)
  else (J.domain Q).point _ J.connected.nonempty.choose_spec

theorem retract_eq (hx : x ∈ J.vicinity) : (J.domain Q).e (J.retract Q x) = J.project x := by
  rw [retract,dite_eq_left hx,(J.domain Q).e_point]

theorem retract_center (p : J.Point Q) : J.retract Q ((J.domain Q).e p) = p := by
  apply (J.domain Q).inj
  exact (J.retract_eq Q (J.self_vicinity Q.L_pos p.mem)).trans (J.project_of_mem p.mem)

instance positive : ((J.domain Q).volume μ).IsOpenPosMeasure :=
  (J.domain Q).positive_volume μ J.regular

theorem retract_short (hx : x ∈ J.vicinity) (hy : y ∈ J.vicinity)
    (hd : distortion D w L * dist x y ≤ thickness w L * decade n J.k) :
    dist (J.retract Q x) (J.retract Q y) ≤ distortion D w L ^ 2 * dist x y / decade n J.k := by
  have he := distortion_ge hw Q.L_pos D
  have hxy := (le_mul_of_one_le_left dist_nonneg he).trans hd
  have hp := J.project_lip Q.D_pos Q.L_pos Q.length hx hxy
  rw [(J.domain Q).distance,J.retract_eq Q hx,J.retract_eq Q hy]
  refine ((J.domain Q).near (J.project_mem Q.L_pos Q.length hx)
    (J.project_mem Q.L_pos Q.length hy) (hp.trans hd)).trans ?_
  rw [pow_two,mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (zero_le_one.trans he)) (decade_pos _ _).le

theorem retract_global {M K : ℝ} (hdiam : ∀ p q : J.Point Q, dist p q ≤ M)
    (hK : distortion D w L ^ 2 ≤ K) (hb : M * distortion D w L ≤ K * thickness w L)
    (hx : x ∈ J.vicinity) (hy : y ∈ J.vicinity) :
    dist (J.retract Q x) (J.retract Q y) ≤ K / decade n J.k * dist x y := by
  rw [div_mul_eq_mul_div]
  rcases le_total (distortion D w L * dist x y) (thickness w L * decade n J.k) with hd|hd
  · exact (J.retract_short Q hx hy hd).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK dist_nonneg) (decade_pos _ _).le)
  have hc := thickness_pos hw Q.L_pos
  have hr := decade_pos n J.k
  have h₀ : 0 ≤ M := dist_nonneg.trans (hdiam (J.retract Q x) (J.retract Q y))
  refine (hdiam _ _).trans ((le_div_iff₀ hr).mpr ?_)
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = M * (thickness w L * decade n J.k) := by ring
    _ ≤ M * (distortion D w L * dist x y) := mul_le_mul_of_nonneg_left hd h₀
    _ = M * distortion D w L * dist x y := by ring
    _ ≤ K * thickness w L * dist x y := mul_le_mul_of_nonneg_right hb dist_nonneg
    _ = _ := by ring

theorem covers {K : ℝ} (hK : 0 < K) (hb : 1 ≤ K * thickness w L) :
    (⋃ p : J.Point Q, ball ((J.domain Q).e p) (decade n J.k / K)) ⊆ J.vicinity := by
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  refine ⟨_,p.mem,?_⟩
  change dist ((J.domain Q).e p) x ≤ _
  rw [dist_comm]
  refine (mem_ball.mp hp).le.trans ((div_le_iff₀ hK).mpr ?_)
  calc
    _ = 1 * decade n J.k := by ring
    _ ≤ K * thickness w L * decade n J.k := mul_le_mul_of_nonneg_right hb (decade_pos _ _).le
    _ = _ := by ring

theorem retract_lipschitz {M K : ℝ} (hdiam : ∀ p q : J.Point Q, dist p q ≤ M)
    (hK : distortion D w L ^ 2 ≤ K) (hb : M * distortion D w L ≤ K * thickness w L) :
    LipschitzOnWith (K / decade n J.k).toNNReal (J.retract Q) J.vicinity := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ (div_nonneg ((sq_nonneg _).trans hK) (decade_pos _ _).le)]
  exact J.retract_global Q hdiam hK hb hx hy

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
