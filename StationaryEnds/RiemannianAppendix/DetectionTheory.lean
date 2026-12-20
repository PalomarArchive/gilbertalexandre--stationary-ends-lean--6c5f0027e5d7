module

public import StationaryEnds.RiemannianAppendix.CompactReduction

/-!
# Direct period detection on small bounded faces

Only a face of small diameter needs the separate bounded-region
calculation. Otherwise the carried direction already coincides
with the line of every short essential loop on the face.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

def DetectionTheory (C : MetricConnection g) (h : Physical μ Φ g)
    (o : X) (r₀ : ℝ) (σ : Averages X) : Prop :=
  ∀ a D L w : ℝ, 0 < a → 0 < D → 0 < L → ∀ hw : 0 < w, w ≤ 1 →
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : MetricSequence C Φ o σ n a D w L, ∀ G : ExteriorNormals μ o r₀,
      ∀ J : Truncation A h hw G, J.P ≠ J.E.main J.k → ∀ Y : J.Orient none,
        ∀ c ∈ Ioc (0:ℝ) M, (Y.A.surface (J.face none)).torus.diam ≤ 4*c →
          Y.boundary.Detects (Y.boundary_range.subset.trans frontier_subset_closure) c

def Boundary.SmallDetection {T : Torus} (b : Boundary X T) {S : Set X}
    (hs : range b.e ⊆ S) (c : ℝ) : Prop := T.diam ≤ 4*c → b.Detects hs c

namespace Truncation

variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable (Q : Controls g Φ D L) {N : ℕ} {K c : ℝ}
variable (U : AnnularNet o (decade n J.k) (thickness w L) N) (H : Uniform N D w L K)
variable (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K)

theorem incoming_detection
    (hn : (Y none).boundary.SmallDetection
      ((Y none).boundary_range.subset.trans frontier_subset_closure) c) :
    let B := J.block Q U H Y W
    let j := Block.entry (E := J.E) (k := J.k) (P := J.P) B
    (B.face j).SmallDetection
      ((Block.entry_eq (E := J.E) (k := J.k) (P := J.P) B).subset.trans frontier_subset_closure) c := by
  let B := J.block Q U H Y W
  let j : Fin J.count := Block.entry (E := J.E) (k := J.k) (P := J.P) B
  have he : J.enumerate j = none := J.incoming_label Q U H Y W
  have hh : ∀ hs : range (Y (J.enumerate j)).boundary.e ⊆ closure J.P.U,
      (Y (J.enumerate j)).boundary.SmallDetection hs c := by
    rw [he]
    exact fun _ => hn
  rw [← J.boundary_eq_face Q U H Y W j] at hh
  exact hh _

end Truncation

open Truncation

def ShortSurvival (C : MetricConnection g) (h : Physical μ Φ g)
    (o : X) (r₀ : ℝ) (σ : Averages X) : Prop :=
  ∀ a D L w : ℝ, 0 < a → ∀ Q : Controls g Φ D L, ∀ hw : 0 < w, w ≤ 1 →
    ∀ N : ℕ, ∀ᶠ K : ℝ in atTop, ∀ H : Uniform N D w L K, ∀ c₀ : ℝ, 0 < c₀ →
      ∃ c ∈ Ioc (0:ℝ) c₀, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
        ∀ A : MetricSequence C Φ o σ n a D w L, ∀ G : ExteriorNormals μ o r₀,
        ∀ J : Truncation A h hw G, ∀ U : AnnularNet o (decade n J.k) (thickness w L) N,
        ∀ Y : ∀ i, J.Orient i, ∀ W : SheetAtlas (J.Point Q) K,
          (J.block Q U H Y W).G.mass < ε → Nonempty (Carried (J.block Q U H Y W).G c)

theorem PieceAnalysis.survival {h : Physical μ Φ g} (hp : PieceAnalysis C h o r₀ σ) :
    ShortSurvival C h o r₀ σ := by
  intro a D L w ha Q hw hw' N
  filter_upwards [hp a D L w ha Q hw hw' N] with K hk H c₀ hc
  have hK := H.pos
  let c := min (c₀/K) (1/(2*K))
  have hpc : 0 < c := by unfold c; positivity
  have hl : K*c ≤ c₀ := by
    rw [mul_comm,← le_div_iff₀ hK]
    exact min_le_left _ _
  have hs : c < 1/K := by
    refine (min_le_right _ _).trans_lt ?_
    gcongr
    linarith
  obtain ⟨δ,hδ,hscale⟩ := Body.scale hK hpc
  obtain ⟨m,r,M,hM,h₀⟩ := hk H δ hδ
  refine ⟨K*c,⟨by positivity,hl⟩,(short_survival m r hM).choose,
    (short_survival m r hM).choose_spec.1,?_⟩
  filter_upwards [h₀] with n hn A G J U Y W hmass
  obtain ⟨d,hd,⟨L⟩⟩ := hn A G J U Y W
  exact ((J.block Q U H Y W).G.carries_of_small hK hpc hs
    (le_trans (by linarith [hd.2]) hscale) hM L (Fin.pos (J.block Q U H Y W).entry) hmass).select


namespace Exhaustion.Pieces

variable [NoncompactSpace X] {E : Exhaustion X} {K c : ℝ} (G : E.Pieces K)

def SmallFaces (c : ℝ) : Prop := ∀ k P, P ≠ E.main k →
    (G.incoming k P).SmallDetection (G.incoming_inside k P) c

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem bounded_of_small (A : ∀ k P, Carried (G.B k P).G c) (H : G.SmallFaces c) :
    ∀ k P, P ≠ E.main k → G.Detection c k P := by
  refine E.bounded_induction (G.Detection c) ?_
  intro k P hp ih
  let B := G.B k P
  let T := {j | j ≠ B.entry}
  have D : B.toCell.Filling T B.far := B.filling (by simp [T])
  have hd : D.Detects c := by
    intro j hj
    obtain ⟨Q,rfl⟩ := B.out_surjective hj
    exact G.detects_out k P Q (ih _ Q.property) D hj
  by_cases h : (B.G.torus B.entry).diam ≤ 4*c
  · exact H k P hp h
  intro γ hγ hl
  exact D.branch (A k P) hd B.entry (fun _ => Iff.rfl) γ hγ
    (Torus.shared ((A k P).through B.entry) ((A k P).rep B.entry) ⟨γ,rfl,hl⟩
      (lt_of_not_ge h)) B.whole (G.incoming_inside _ _)

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem obstruction_of_small (A : ∀ k P, Carried (G.B k P).G c) (H : G.SmallFaces c) :
    False := by
  have hd := G.bounded_of_small A H
  apply E.obstruction
  intro k
  obtain ⟨he,hx⟩ := G.trunk A hd k
  let B := G.B k (E.main k)
  exact ⟨⟨_,B.face B.entry,B.entry_eq,he⟩,⟨_,B.face B.exit,B.exit_eq,hx⟩⟩


end Exhaustion.Pieces

end Cut

end StationaryEnds.RiemannianAppendix
