module

public import StationaryEnds.RiemannianAppendix.ActualBlock

/-!
# The incoming torus with its physical embedding

The label assigned to the inner boundary by the incidence
construction is characterized by its image. It agrees with the
incoming oriented chart and carries exactly the same frame.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection

namespace Cut

namespace Boundary

variable {X : Type*} [MetricSpace X] {Z : Torus}

theorem same {p q : Boundary X Z} (he : p.e = q.e) (hf : p.frame = q.frame) : p = q := by
  cases p
  cases q
  cases he
  cases hf
  rfl

variable [MeasurableSpace X]

def Incoming (p : Boundary X Z) (μ : Measure X) (o : X) (R : ℝ)
    (area : Set X → ℝ) (S : Set X) (D : ℝ) :=
  ∃ hs : range p.e ⊆ S, ∃ H : p.Neumann hs D, Nonempty (Boundary.Physical μ o R area H)

end Boundary

namespace OrientedFace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable {B : MetricFace C Φ μ P} {c : ℝ} (Y : OrientedFace B c)

def boundary : Boundary X (Y.A.surface B).torus where
  e := Y.A.ambient B
  continuous := B.ambient_continuous
  inj := by
    change Function.Injective (fun p : B.Point => Φ p.x)
    rintro ⟨x,hx⟩ ⟨y,hy⟩ he
    obtain rfl : x = y := Φ.injective he
    rfl
  frame := (Y.A.surface B).frame

theorem boundary_range : range Y.boundary.e = frontier P.U := Y.A.ambient_range B

end OrientedFace

namespace Truncation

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

theorem boundary_eq_face (j : Fin J.count) :
    (J.block Q U H Y W).face j = (Y (J.enumerate j)).boundary := by
  have he : ((J.block Q U H Y W).face j).e = (Y (J.enumerate j)).boundary.e :=
    funext fun p => J.inc_apply Q (i := J.enumerate j) p
  exact Boundary.same he rfl

theorem incoming_label :
    let B := J.block Q U H Y W
    J.enumerate (Block.entry (E := J.E) (k := J.k) (P := J.P) B) = none := by
  let B := J.block Q U H Y W
  let j := Block.entry (E := J.E) (k := J.k) (P := J.P) B
  have he : range (B.face j).e = frontier J.P.U :=
    Block.entry_eq (E := J.E) (k := J.k) (P := J.P) B
  exact J.parts.unique ((J.face_range Q U H Y W j).symm.trans he)

theorem incoming {M : ℝ}
    (hn : (Y none).boundary.Incoming μ o (decade n J.k)
      ((A.measured h hw G).area J.k J.P) (closure J.P.U) M) :
    let B := J.block Q U H Y W
    (B.face (Block.entry (E := J.E) (k := J.k) (P := J.P) B)).Incoming μ o (decade n J.k)
      ((A.measured h hw G).area J.k J.P) (closure J.P.U) M := by
  let B := J.block Q U H Y W
  let j : Fin J.count := Block.entry (E := J.E) (k := J.k) (P := J.P) B
  have he : J.enumerate j = none := J.incoming_label Q U H Y W
  have hh : (Y (J.enumerate j)).boundary.Incoming μ o (decade n J.k)
      ((A.measured h hw G).area J.k J.P) (closure J.P.U) M := by
    rw [he]
    exact hn
  rw [← J.boundary_eq_face Q U H Y W j] at hh
  exact hh

end Truncation
end Cut

end StationaryEnds.RiemannianAppendix
