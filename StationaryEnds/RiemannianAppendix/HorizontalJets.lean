module

public import StationaryEnds.RiemannianAppendix.Bochner

/-!
# Horizontal derivatives of the Ernst coframe

Components are indexed by a word of horizontal directions and one
of the six entries of the hyperbolic coframe. The order-k energy
sums their squares over every such choice.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {g : E3 → Bil3} (C : MetricConnection g)
    {f h : Field} {z : State} {i j k : Index}

open Completion.Coupled.Ernst

variable {v w : E3 → ℝ}

abbrev Word (n : ℕ) := Fin n → Index
abbrev Entry := Bool × Index

def seed (v w : E3 → ℝ) (a : Entry) : Field :=
  if a.1 then A v a.2 else B v w a.2

def wordD : (n : ℕ) → Word n → Field → Field
  | 0, _, f => f
  | n+1, q, f => H C (q 0) (wordD n (Fin.tail q) f)

def jet (v w : E3 → ℝ) (n : ℕ) (q : Word n) (a : Entry) : Field :=
  wordD C n q (seed v w a)

def E (v w : E3 → ℝ) (n : ℕ) (z : State) : ℝ :=
  ∑ q : Word n, ∑ a : Entry, (jet C v w n q a z)^2

theorem word_cons {n : ℕ} (q : Word n) (i : Index) (f : Field) :
    wordD C (n+1) (Fin.cons i q) f = H C i (wordD C n q f) := by
  simp only [wordD,Fin.cons_zero,Fin.tail_cons]

theorem jet_cons {n : ℕ} (q : Word n) (i : Index) (a : Entry) :
    jet C v w (n+1) (Fin.cons i q) a = H C i (jet C v w n q a) := word_cons C q i _

theorem smooth_word (hf : ContDiffAt ℝ ∞ f z) (n : ℕ) (q : Word n) :
    ContDiffAt ℝ ∞ (wordD C n q f) z := by
  induction n with
  | zero => exact hf
  | succ n ih => exact smooth_H C _ (ih _)

theorem smooth_jet (ho : Orbit g v w z) (n : ℕ) (q : Word n) (a : Entry) :
    ContDiffAt ℝ ∞ (jet C v w n q a) z := by
  apply smooth_word
  rw [seed]
  split
  · exact smooth_A ho.here _
  · exact smooth_B ho.here _

theorem smooth_E (ho : Orbit g v w z) (n : ℕ) : ContDiffAt ℝ ∞ (E C v w n) z :=
  ContDiffAt.sum fun q _ => ContDiffAt.sum fun a _ => (smooth_jet C ho n q a).pow 2

theorem E_nonneg (v w : E3 → ℝ) (n : ℕ) (z : State) : 0 ≤ E C v w n z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jet_sq_le (v w : E3 → ℝ) (n : ℕ) (q : Word n) (a : Entry) (z : State) :
    (jet C v w n q a z)^2 ≤ E C v w n z :=
  (Finset.single_le_sum (f:=fun a => (jet C v w n q a z)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f:=fun q => ∑ a, (jet C v w n q a z)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ q))

theorem E_zero (v w : E3 → ℝ) (hz : regular g z) :
    E C v w 0 z = 2 * C.ernstEnergy v w z.1 := by
  rw [energy_frame C v w hz]
  have he (q : Word 0) : (∑ a : Entry, (jet C v w 0 q a z)^2) =
      ∑ i, ((A v i z)^2 + (B v w i z)^2) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
    simp [jet,wordD,seed]
  simp only [E,he,Fintype.sum_unique]
  ring

theorem E_succ (v w : E3 → ℝ) (n : ℕ) (z : State) :
    E C v w (n+1) z = ∑ i, ∑ q : Word n, ∑ a,
      (H C i (jet C v w n q a) z)^2 := by
  let e : Index × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Index)
  rw [E,← e.sum_comp,Fintype.sum_prod_type]
  simp only [e,Fin.consEquiv_apply,jet_cons]

abbrev Terms (n : ℕ) := Word n × Entry

def U (v w : E3 → ℝ) (n : ℕ) (a : Terms n) := jet C v w n a.1 a.2

theorem E_eq (v w : E3 → ℝ) (n : ℕ) :
    E C v w n = fun y => ∑ a : Terms n, (U C v w n a y)^2 :=
  funext fun y => (Fintype.sum_prod_type (fun a => (U C v w n a y)^2)).symm

theorem E_next (v w : E3 → ℝ) (n : ℕ) (z : State) :
    E C v w (n+1) z = ∑ i, ∑ a : Terms n, (H C i (U C v w n a) z)^2 := by
  simp only [E_succ,Fintype.sum_prod_type,U]

theorem smooth_U (ho : Orbit g v w z) (n : ℕ) (a : Terms n) :
    ContDiffAt ℝ ∞ (U C v w n a) z := smooth_jet C ho n _ _

theorem H_energy (ho : Orbit g v w z) (n : ℕ) (i : Index) :
    H C i (E C v w n) z =
      2 * ∑ a : Terms n, U C v w n a z * H C i (U C v w n a) z := by
  rw [E_eq,H_sum C i (fun a => (smooth_U C ho n a).pow 2),Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ =>
    (H_square C i (smooth_U C ho n a)).trans (mul_assoc _ _ _)

theorem H_energy_bound (ho : Orbit g v w z) (n : ℕ) :
    (∑ i, (H C i (E C v w n) z)^2) ≤ 4 * E C v w n z * E C v w (n+1) z := by
  rw [E_next C v w n z,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [H_energy C ho n i,mul_pow,show (2:ℝ)^2 = 4 by norm_num,mul_assoc,
    E_eq C v w n]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by norm_num)

theorem L_energy (ho : Orbit g v w z) (n : ℕ) :
    L C (E C v w n) z = 2 * E C v w (n+1) z +
      2 * ∑ a : Terms n, U C v w n a z * L C (U C v w n a) z := by
  rw [E_eq C v w n,L_sum C (fun a => (smooth_U C ho n a).pow 2),E_next C v w n z]
  simp only [L_square C (smooth_U C ho n _),Finset.sum_add_distrib]
  rw [add_comm,Finset.sum_comm (f:=fun i a => (H C i (U C v w n a) z)^2)]
  simp only [Finset.mul_sum,mul_assoc]


end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
