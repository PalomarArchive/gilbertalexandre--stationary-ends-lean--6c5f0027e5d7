module

public import StationaryEnds.RiemannianAppendix.PhaseLifts
public import StationaryEnds.RiemannianAppendix.SpinPhysicalLevel
public import StationaryEnds.RiemannianAppendix.UniformPartitions

/-!
# Regular physical bands for all uniformly bounded integral cocycles

All constants are chosen before the piece, its set of angular
parametrizations, and the integral cocycle. The signed defining
functions agree with the outward orientations of the collars.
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
variable (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K)

variable {l r m : ℕ} {δ B D' : ℝ} (T : NetPartition (J.Point Q) l δ) {c : Cochain l}

theorem phase_center (j : Fin J.count) (z : Plane) :
    Φ.symm ((J.domain Q).e (((J.block Q U H Y W).G.parameter j).φ z)) =
      (Y (J.enumerate j)).A.u z := by
  have he : Φ ((Y (J.enumerate j)).tube.slice 0 z) =
      (J.domain Q).e (((J.block Q U H Y W).G.parameter j).φ z) := J.indexed_center Q U H Y j z
  rw [← he,Φ.symm_apply_apply,(Y _).center]


theorem phase_band (hT : T.Ambient C Φ (J.domain Q).e J.S (decade n J.k) B)
    (Z : NormalLifts T (J.block Q U H Y W).G.parameter r D') (hB : 0 < B) (hD : 0 < D')
    (hn : l ≤ m) (hc : Cocycle T.graph c) (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound m) :
    ∃ f D₁ t₀, Spin.SmoothPhase (Φ ⁻¹' J.S) f D₁ ∧
      (∀ p, (f (Φ.symm ((J.domain Q).e p)) : Circle) = T.map hc p) ∧
      (∀ x ∈ Φ ⁻¹' J.S, ∀ u v, g x u u = 1 → g x v v = 1 →
        decade n J.k * |D₁ x u| ≤ liftBudget m B ∧
        decade n J.k ^ 2 * |fderiv ℝ D₁ x u v - D₁ x (C.Γ x u v)| ≤ liftBudget m B) ∧
      0 ≤ t₀ ∧ t₀ + bandWidth m r D' ≤ 1 ∧ ∀ t ∈ Icc t₀ (t₀ + bandWidth m r D'),
        (∀ x ∈ Φ ⁻¹' J.S, (f x : Circle) = (t : Circle) →
          ∃ u, g x u u = 1 ∧ bandWidth m r D' / D' ≤ decade n J.k * |D₁ x u|) ∧
        (∀ j z,
          let x := (Y (J.enumerate j)).A.u z
          (f x : Circle) = (t : Circle) → ∃ u, g x u u = 1 ∧
            fderiv ℝ (J.defining (J.enumerate j) ∘ Φ) x u = 0 ∧
            bandWidth m r D' / D' ≤ decade n J.k * |D₁ x u|) := by
  have hR := decade_pos n J.k
  obtain ⟨f,D₁,hf,hm,hj⟩ := hT.phase (J.domain Q).image J.regular hR hB hn hc hb
  obtain ⟨t₀,ht₀,ht₁,hi⟩ := (Sard.uniform_band E3 (Fin r) (liftBudget m D')).choose_spec.2
    (Z.lift c) (Z.lift_bound hD hn hb)
  refine ⟨f,D₁,t₀,hf,hm,hj,ht₀,ht₁,fun t ht => ⟨?_,?_⟩⟩
  · intro x
    exact Z.physical_level C hD hc (J.domain Q).image (J.domain Q).continuous
      (J.domain Q).ambient hf hm h Q.length hR hn hb (bandWidth_pos m r D') ht hi
  intro j z
  dsimp only
  intro ht'
  have hh := J.spinDefining (Y (J.enumerate j))
  exact Z.physical_boundary C hD hc (J.domain Q).image (J.domain Q).continuous
    (J.domain Q).ambient hf hm h Q.length hR hn hb (bandWidth_pos m r D') ht hi
    j z (J.phase_center Q U H Y W j z) ht' ((hh.regular z).differentiableAt (by simp))
    (hh.nonzero z) (fun y => by rw [J.phase_center]; exact hh.level y)


variable [NoncompactSpace X] {V : CurvatureTower C}

theorem uniform_phase_partitions (hd : V.Decay Φ o r₀) (h : Physical μ Φ g)
    (hr : 0 ≤ r₀) (hg : ExteriorNormals μ o r₀) (hw : 0 < w) (hw' : w ≤ 1)
    (Q : Controls g Φ D L) (ha : 0 < a) (σ : Averages X) (H : Uniform N D w L K)
    (hδ : 0 < δ) :
    ∃ m r : ℕ, ∃ B' : ℝ, 1 ≤ B' ∧ ∃ D' : ℝ, 1 ≤ D' ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : MetricSequence C Φ o σ n a D w L, ∀ G : ExteriorNormals μ o r₀,
        ∀ J : Truncation A h hw G, ∀ (U : AnnularNet o (decade n J.k) (thickness w L) N)
          (Y : ∀ i, J.Orient i) (W : SheetAtlas (J.Point Q) K),
          ∃ l ≤ m, ∃ T : NetPartition (J.Point Q) l δ,
            T.Ambient C Φ (J.domain Q).e J.S (decade n J.k) B' ∧
            (∀ i, T.Tangential ((J.block Q U H Y W).G.parameter i) D') ∧
            Nonempty (NormalLifts T (J.block Q U H Y W).G.parameter r D') := by
  obtain ⟨m,r,B',hB,D',hD,hp⟩ := uniform_partitions hd h hr hg hw hw' Q ha σ H hδ
  refine ⟨m,r,B',hB,D',hD,?_⟩
  filter_upwards [hp] with n hn A _ J U Y W using hn A J U Y W

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
