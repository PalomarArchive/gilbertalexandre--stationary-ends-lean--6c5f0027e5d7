module

public import StationaryEnds.RiemannianAppendix.IntrinsicLifts

/-!
# Finite interior and boundary covering in the intrinsic metric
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


open Kernel

variable {b c ρ M : ℝ} {m : ℕ} {p : Fin m → J.Point Q}

theorem range_parameter (j : Fin J.count) (q : J.Point Q) :
    q ∈ range ((J.block Q U H Y W).G.parameter j).φ ↔
      (J.domain Q).e q ∈ J.surface (J.enumerate j) := by
  rw [← J.central_image Y]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨z,rfl⟩,J.central_parameter Q U H (Y (J.enumerate j)) z⟩
  · rintro ⟨_,⟨z,rfl⟩,he⟩
    exact ⟨z,(J.domain Q).inj ((J.central_parameter Q U H (Y (J.enumerate j)) z).symm.trans he)⟩

def paired (F : ∀ i, J.LiftPair ((J.domain Q).e (p i)) b c ρ M)
    (i : Fin m × Bool) := (F i.1).ψ J Q i.2

variable (F : ∀ i, J.LiftPair ((J.domain Q).e (p i)) b c ρ M)
    (hp : ∀ q, ∃ i, dist q (p i) < ρ)

include hp in
theorem index_near (q : J.Point Q) :
    ∃ i, dist ((J.domain Q).e (p i)) ((J.domain Q).e q) ≤ ρ * decade n J.k := by
  obtain ⟨i,hi⟩ := hp q
  refine ⟨i,?_⟩
  rw [dist_comm,mul_comm]
  exact ((J.domain Q).ambient q _).trans (mul_le_mul_of_nonneg_left hi.le (decade_pos _ _).le)

include hp in
theorem paired_cover (q : J.Point Q) :
    ∃ i, ∃ z ∈ closedBall (0:E3) 1, J.paired Q F i z = q := by
  obtain ⟨i,hi⟩ := J.index_near Q hp q
  obtain ⟨z,hz,he⟩ := (F i).cover _ q.mem hi
  refine ⟨(i,false),z,hz,?_⟩
  apply (J.domain Q).inj
  exact ((F i).embedded J Q false
    (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 3) hz)).trans he

include hp in
theorem paired_boundary (j : Fin J.count) (u : Plane) :
    let T := ((J.block Q U H Y W).G.parameter j).φ
    ∃ i, ∃ z ∈ closedBall (0:E3) 1, J.paired Q F i z = T u ∧
      ∀ᶠ y in 𝓝 z, J.paired Q F i y ∈ range T := by
  intro T
  obtain ⟨i,hi⟩ := J.index_near Q hp (T u)
  have ht := (J.range_parameter Q U H Y W j (T u)).mp ⟨u,rfl⟩
  obtain ⟨⟨z,hz,he⟩,hf⟩ := (F i).boundary _ _ ht hi
  refine ⟨(i,true),z,hz,(J.domain Q).inj (((F i).embedded J Q true
    (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 3) hz)).trans he),?_⟩
  filter_upwards [closedBall_mem_nhds_of_mem
    (closedBall_subset_ball (show (1:ℝ) < 3 by norm_num) hz)] with y hy
  apply (J.range_parameter Q U H Y W j _).mpr
  rw [paired,(F i).embedded J Q true hy]
  exact hf y hy

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
