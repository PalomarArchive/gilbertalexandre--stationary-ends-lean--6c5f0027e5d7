module

public import StationaryEnds.RiemannianAppendix.PieceInclusion
public import StationaryEnds.RiemannianAppendix.CurvatureTransport

/-!
# Normal sheets for the measured compact truncations

Both the radius of the ambient retraction and its Lipschitz bound
come from the actual cut levels. Curvature decay then supplies the
sheets uniformly on the entire decade sequence.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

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

theorem far (p : J.Point Q) : decade n J.k ≤ dist ((J.domain Q).e p) o :=
  le_of_not_gt fun h => (J.annulus p.mem).2 (mem_ball.mpr h)

include H in
theorem ambient_bound (p q : J.Point Q) :
    dist ((J.domain Q).e p) ((J.domain Q).e q) ≤ K * decade n J.k * dist p q :=
  ((J.domain Q).ambient p q).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (decade_pos _ _).le H.one) dist_nonneg)

include U H in
theorem retraction_at (p : J.Point Q) {y : X}
    (hy : y ∈ ball ((J.domain Q).e p) (decade n J.k / K)) :
    ∀ᶠ z in 𝓝 y, dist (J.retract Q z) (J.retract Q y) ≤ K / decade n J.k * dist z y := by
  have hs : ball ((J.domain Q).e p) (decade n J.k / K) ⊆ J.vicinity :=
    (subset_iUnion (fun p => ball ((J.domain Q).e p) (decade n J.k / K)) p).trans
      (J.covers Q H.pos H.radius)
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact J.retract_global Q (J.diameter Q U) H.square H.retract (hs hz) (hs hy)

variable [NoncompactSpace X] {B : CurvatureTower C}

theorem uniform_sheets (hd : B.Decay Φ o r₀) (h : Physical μ Φ g)
    (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀) (hw : 0 < w) (Q : Controls g Φ D L)
    (a : ℝ) (σ : Averages X) :
    ∃ N : ℕ, ∀ᶠ K : ℝ in atTop, Uniform N D w L K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : MetricSequence C Φ o σ n a D w L, ∀ J : Truncation A h hw G,
        AnnularNet o (decade n J.k) (thickness w L) N ∧ Nonempty (SheetAtlas (J.Point Q) K) := by
  obtain ⟨N,hN⟩ := G.nets hr (thickness_pos hw Q.L_pos)
  obtain ⟨M,hM⟩ := (Uniform.eventually N D hw Q.L_pos).exists
  obtain ⟨K₀,_,hK⟩ := hd.sheet_atlas h Q.length zero_lt_one hM.one
  refine ⟨N,?_⟩
  filter_upwards [Uniform.eventually N D hw Q.L_pos,eventually_ge_atTop K₀] with K hK' hk
  refine ⟨hK',?_⟩
  filter_upwards [far_decade hN,far_decade hK] with n hn hs A J
  have hu := hn J.k
  refine ⟨hu,hs J.k K hk (J.domain Q).e (J.retract Q) ?_ ?_
    (J.ambient_bound Q hM) (J.retract_center Q) (fun p _ => J.retraction_at Q hu hM p)⟩
  · intro p
    rw [one_mul]
    exact J.far Q p
  exact fun p q => (J.diameter Q hu p q).trans hM.diameter

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
