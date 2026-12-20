module

public import StationaryEnds.RiemannianAppendix.NormalLiftGradients
public import StationaryEnds.RiemannianAppendix.JetResolvent
public import StationaryEnds.RiemannianAppendix.JetCalculus

/-!
# Smooth partitions from uniformly approximated distances
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric Real
open scoped ContDiff

variable {P : Type} [MetricSpace P] {n N : ℕ} {δ M : ℝ}

/-- A finite δ-net and one scalar function per center. -/
structure NetDistances (P : Type) [MetricSpace P] (n : ℕ) (δ : ℝ) where
  pos : 0 < δ
  center : Fin n → P
  near : P → Fin n
  close : ∀ x, dist x (center (near x)) < δ
  d : Fin n → P → ℝ
  continuous : ∀ i, Continuous (d i)
  error : ∀ i p, |d i p - dist p (center i)| ≤ δ/20

namespace NetDistances

def bump (δ t : ℝ) := smoothTransition (19 - 10*t/δ)

lemma bump_smooth (δ : ℝ) : ContDiff ℝ ∞ (bump δ) :=
  smoothTransition.contDiff.comp (by fun_prop)

variable (A : NetDistances P n δ)

def weight (i : Fin n) (p : P) := bump δ (A.d i p)

lemma weight_cont (i : Fin n) : Continuous (A.weight i) :=
  (bump_smooth δ).continuous.comp (A.continuous i)

lemma weight_bounds (i : Fin n) (p : P) : A.weight i p ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

lemma weight_one (p : P) : A.weight (A.near p) p = 1 := by
  apply smoothTransition.one_of_one_le
  rw [le_sub_comm,div_le_iff₀ A.pos]
  linarith [(abs_le.mp (A.error (A.near p) p)).2,A.close p,A.pos]

lemma weight_pos {i : Fin n} {p : P} (h : dist p (A.center i) < 9/5*δ) :
    0 < A.weight i p := by
  apply smoothTransition.pos_of_pos
  rw [sub_pos,div_lt_iff₀ A.pos]
  linarith [(abs_le.mp (A.error i p)).2,A.pos]

lemma weight_zero {i : Fin n} {p : P} (h : 2 * δ ≤ dist p (A.center i)) :
    A.weight i p = 0 := by
  apply smoothTransition.zero_of_nonpos
  rw [sub_nonpos,le_div_iff₀ A.pos]
  linarith [(abs_le.mp (A.error i p)).1,A.pos]

def total (p : P) := ∑ i, A.weight i p

lemma total_cont : Continuous A.total := continuous_finsetSum _ fun i _ => A.weight_cont i

lemma total_bounds (p : P) : A.total p ∈ Icc 1 (n:ℝ) := by
  constructor
  · rw [← A.weight_one p]
    exact Finset.single_le_sum (f := fun i => A.weight i p)
      (fun i _ => (A.weight_bounds i p).1) (Finset.mem_univ _)
  · simpa [total] using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (A.weight_bounds i p).2))

lemma total_pos (p : P) : 0 < A.total p := zero_lt_one.trans_le (A.total_bounds p).1

def partition : NetPartition P n δ where
  pos := A.pos
  center := A.center
  near := A.near
  close := A.close
  ψ i p := A.weight i p / A.total p
  cont i := (A.weight_cont i).div A.total_cont (fun p => (A.total_pos p).ne')
  nonneg i p := div_nonneg (A.weight_bounds i p).1 (A.total_pos p).le
  total p := by rw [← Finset.sum_div]; exact div_self (A.total_pos p).ne'
  positive i p hp := div_pos (A.weight_pos hp) (A.total_pos p)
  support i p h := lt_of_not_ge fun hp => h (by rw [A.weight_zero hp,zero_div])

lemma smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → P}
    {x : E} {k : ℕ} (h : ∀ i, ContDiffAt ℝ k (A.d i ∘ φ) x) (i : Fin n) :
    ContDiffAt ℝ k (A.partition.ψ i ∘ φ) x := by
  have hc (j : Fin n) : ContDiffAt ℝ k (A.weight j ∘ φ) x :=
    ((bump_smooth δ).contDiffAt.of_le (by simp)).comp x (h j)
  have ht : ContDiffAt ℝ k (A.total ∘ φ) x := by
    change ContDiffAt ℝ k (fun y => ∑ j, A.weight j (φ y)) x
    exact ContDiffAt.sum fun j _ => hc j
  exact (hc i).div ht (A.total_pos _).ne'

end NetDistances

end StationaryEnds.RiemannianAppendix.Cut
