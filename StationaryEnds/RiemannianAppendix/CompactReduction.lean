module

public import StationaryEnds.RiemannianAppendix.ActualEntry

/-!
# Reduction to the three remaining local inputs

Zero total intrinsic curvature is used only to parametrize an
actual boundary torus. The new normal sheets, metric region and
angular collars then yield the scaled block. The local analytic
inputs refer to those particular regions, charts and measures.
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

def ZeroTori (C : MetricConnection g) (Φ : E3 ≃ₜ X) (μ : Measure X) (o : X) :=
  ∀ {R a D w : ℝ} {T : RegularCut o R a D w} {P : Side T.core},
    MetricFace C Φ μ P → ∀ A : FaceAtlas Φ P,
      (∫ x : FaceAtlas.face Φ P, FaceAtlas.intrinsic T C Φ x.val ∂A.area g) = 0 →
        Nonempty (Angles Φ P)

namespace Truncation

variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)

theorem integral_zero {l : ℕ} (P : Side (A.T l).core)
    (ht : (A.measured h hw G).torus l P) :
    (∫ x : FaceAtlas.face Φ P, FaceAtlas.intrinsic (A.T l) C Φ x.val ∂(A.A l P).area g) = 0 := by
  have hh : (A.closed l P).choose = 1 := ht (0 : Fin 1)
  have he := (A.closed l P).choose_spec
  rw [hh] at he
  simpa using he.symm

theorem angles (hc : ZeroTori C Φ μ o)
    (ht : (A.measured h hw G).AllTori J.k J.P) :
    Nonempty (∀ i, J.Orient i) := by
  have h₁ (i : J.Index) : (A.measured h hw G).torus (J.level i) (J.side i) := by
    cases i with
    | none => exact ht.1
    | some Q => exact ht.2 Q
  exact ⟨fun i => Classical.choice (J.orient i
    (hc (J.face i) (A.A _ _) (integral_zero (J.side i) (h₁ i))))⟩

end Truncation

open Truncation

def NeumannTheory (C : MetricConnection g) (h : Physical μ Φ g)
    (o : X) (r₀ : ℝ) (σ : Averages X) : Prop :=
  ∀ a D L w : ℝ, 0 < a → 0 < D → 0 < L → ∀ hw : 0 < w, w ≤ 1 →
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : MetricSequence C Φ o σ n a D w L, ∀ G : ExteriorNormals μ o r₀,
      ∀ J : Truncation A h hw G, J.P ≠ J.E.main J.k → ∀ Y : J.Orient none,
        Y.boundary.Incoming μ o (decade n J.k) ((A.measured h hw G).area J.k J.P)
          (closure J.P.U) M

def PieceAnalysis (C : MetricConnection g) (h : Physical μ Φ g)
    (o : X) (r₀ : ℝ) (σ : Averages X) : Prop :=
  ∀ a D L w : ℝ, 0 < a → ∀ Q : Controls g Φ D L, ∀ hw : 0 < w, w ≤ 1 →
    ∀ N : ℕ, ∀ᶠ K : ℝ in atTop, ∀ H : Uniform N D w L K, ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ (m r : ℕ) (M : ℝ), 0 < M ∧ ∀ᶠ n : ℕ in atTop,
        ∀ A : MetricSequence C Φ o σ n a D w L, ∀ G : ExteriorNormals μ o r₀,
        ∀ J : Truncation A h hw G, ∀ U : AnnularNet o (decade n J.k) (thickness w L) N,
        ∀ Y : ∀ i, J.Orient i, ∀ W : SheetAtlas (J.Point Q) K,
          ∃ δ ∈ Ioc 0 δ₀, Nonempty ((J.block Q U H Y W).G.Analysis δ M m r)

variable [NoncompactSpace X]

theorem compact_theory {B : CurvatureTower C} (hd : B.Decay Φ o r₀)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (hc : ZeroTori C Φ μ o) (hn : NeumannTheory C h o r₀ σ) (hp : PieceAnalysis C h o r₀ σ) :
    CompactTheory C h o r₀ σ := by
  intro a D L w ha' hD hL hw hw'
  let Q : Controls g Φ D L := ⟨hD,hL,ha⟩
  obtain ⟨N,hN⟩ := uniform_sheets hd h hr G hw Q a σ
  obtain ⟨K,⟨H,hs⟩,hk⟩ := (hN.and (hp a D L w ha' Q hw hw' N)).exists
  obtain ⟨C₀,hC,h₀⟩ := hn a D L w ha' hD hL hw hw'
  refine ⟨K,C₀,H.pos,hC,?_⟩
  intro δ₀ hδ
  obtain ⟨m,r,M,hM,hm⟩ := hk H δ₀ hδ
  refine ⟨m,r,M,hM,?_⟩
  filter_upwards [hs,h₀,hm] with n h₁ h₂ h₃ A G' k P ht
  let J : Truncation A h hw G' := ⟨k,P⟩
  obtain ⟨U,⟨W⟩⟩ := h₁ A J
  obtain ⟨Y⟩ := J.angles hc ht
  refine ⟨⟨J.block Q U H Y W,J.scaled Q U H Y W,h₃ A G' J U Y W,?_⟩⟩
  intro hP
  obtain ⟨_,he⟩ := J.incoming Q U H Y W (h₂ A G' J hP (Y none))
  exact he

end Cut

end StationaryEnds.RiemannianAppendix
