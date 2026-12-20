module

public import StationaryEnds.RiemannianAppendix.ActualBoundary
public import StationaryEnds.RiemannianAppendix.PieceSheets
public import StationaryEnds.RiemannianAppendix.EmbeddedBlock

/-!
# The scaled block of a physical truncation

The charts and normal sheets are used on the same compact length
space. Volume and area agree on every measurable subset of the
ambient space. The norm on every boundary torus is exactly its
intrinsic physical distance in units of its own cut.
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

def embedded : Embedded Φ J.S K where
  P := J.Point Q
  μ := (J.domain Q).volume μ
  intrinsic := (J.domain Q).intrinsic
  e := (J.domain Q).e
  continuous := (J.domain Q).continuous
  inj := (J.domain Q).inj
  image := (J.domain Q).image
  n := J.count
  A j := J.torusFace (Y (J.enumerate j))
  B j := J.collar Q U H (Y (J.enumerate j))
  T j := (Y (J.enumerate j)).tube
  cover := J.indexed_cover Y
  disjoint := J.indexed_apart Y
  sign j _ hx := J.oriented_sign _ (Y (J.enumerate j)) hx
  center := J.indexed_center Q U H Y
  transport := W

def block : Block J.S K :=
  (J.embedded Q U H Y W).block J.connected

theorem face_range (j : Fin J.count) :
    range ((J.block Q U H Y W).face j).e = J.surface (J.enumerate j) :=
  ((J.embedded Q U H Y W).face_image J.connected j).trans (J.central_image Y _)

theorem volume_eq (V : Set X) :
    let B := J.block Q U H Y W
    B.G.μ.real (B.e ⁻¹' V) = μ.real (V ∩ J.S) / decade n J.k ^ 3 :=
  (J.domain Q).volume_eq μ V

theorem boundary_eq (j : Fin J.count) {l : ℕ} (P : Side (J.E.K l))
    (he : range ((J.block Q U H Y W).face j).e = frontier P.U) {V : Set X} (hv : MeasurableSet V) :
    let B := J.block Q U H Y W
    (∫ z in square ∩ ((B.e ∘ (B.G.parameter j).φ) ⁻¹' V), (B.G.parameter j).density z) =
      (A.measured h hw G).area l P V := by
  have ha := (J.face_range Q U H Y W j).symm.trans he
  obtain rfl := J.unique_level P ha
  obtain rfl := J.unique_side P ha
  exact J.parameter_area Q U H (Y (J.enumerate j)) hv

theorem metric_eq (j : Fin J.count) {l : ℕ} (P : Side (J.E.K l))
    (he : range ((J.block Q U H Y W).face j).e = frontier P.U) :
    let B := J.block Q U H Y W
    ∀ p q, dist p q = (A.measured h hw G).distance l ((B.face j).e p) ((B.face j).e q) := by
  have ha := (J.face_range Q U H Y W j).symm.trans he
  obtain rfl := J.unique_level P ha
  exact J.parameter_metric Q U H (Y (J.enumerate j))

theorem scaled : (A.measured h hw G).Scaled μ n (k := J.k) (P := J.P)
    (J.block Q U H Y W) := by
  constructor
  · intro V _
    exact (J.volume_eq Q U H Y W V).le.trans (le_mul_of_one_le_left
      (div_nonneg measureReal_nonneg (pow_nonneg (decade_pos _ _).le 3)) H.one)
  · intro j l P he V hv
    have ha := (J.face_range Q U H Y W j).symm.trans he
    have hl : 1 ≤ decade n l / decade n J.k :=
      (one_le_div (decade_pos _ _)).mpr (by rw [← J.unique_level P ha]; exact (J.scale_bound _).1)
    have hm : 0 ≤ (A.measured h hw G).area l P V := by
      exact measureReal_nonneg
    exact (J.boundary_eq Q U H Y W j P he hv).le.trans
      (le_mul_of_one_le_left hm (one_le_mul_of_one_le_of_one_le H.one (one_le_pow₀ hl)))
  intro j l P he
  exact J.metric_eq Q U H Y W j P he

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
