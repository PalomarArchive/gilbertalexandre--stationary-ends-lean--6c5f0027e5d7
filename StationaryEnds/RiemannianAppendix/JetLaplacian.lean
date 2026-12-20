module

public import StationaryEnds.RiemannianAppendix.CurvaturePolynomial

/-!
# Differentiated harmonic-map equations

The vertical action on every differentiated component replaces one index.
Commuting two horizontal derivatives contributes one curvature factor.
After the dimension-three curvature reduction all terms in the rough
Laplacian of a jet have at least two factors.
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

namespace Poly

variable (v w : E3 → ℝ)

theorem vertical_jet (n : ℕ) (q : Word n) (a : Entry) (u b : Index) :
    Poly C v w n 1 (V u b (jet C v w n q a)) := by
  induction n with
  | zero =>
    rcases a with ⟨_ | _,i⟩
    · apply ((firstB C v w u).gate (b=i)).congr
        (fun _ ho => smooth_V u b (smooth_B ho.here i))
      intro z ho _
      exact (vertical_component ho.here.norm ho.here.potential ho.here.lapse u b i).symm
    · apply ((firstA C v w u).gate (b=i)).congr
        (fun _ ho => smooth_V u b (smooth_A ho.here i))
      intro z ho _
      exact (vertical_component ho.here.norm ho.here.norm ho.here.lapse u b i).symm
  | succ n ih =>
    have h : Poly C v w n 1 (jet C v w n (Fin.tail q) a) := atom _ _ _
    apply (((ih (Fin.tail q)).derivative (q 0)).add ((h.derivative u).gate (b=q 0))).congr
      (fun _ ho => smooth_V u b (smooth_jet C ho _ _ _))
    exact fun _ ho _ => (V_H_commute C u b (q 0) (h.smooth ho)).symm

def commutator (i j : Index) (f : Field) (z : State) : ℝ :=
  H C i (H C j f) z - H C j (H C i f) z

theorem bracket (n : ℕ) (q : Word n) (a : Entry) (i j : Index) :
    Poly C v w n 3 (commutator C i j (jet C v w n q a)) := by
  have hb := (sum fun b => sum fun u =>
    (curvature C v w i j b u).mul (vertical_jet C v w n q a u b)).neg
  rw [Nat.zero_add] at hb
  apply hb.congr
  · intro z ho
    have h := smooth_jet C ho n q a
    exact (smooth_H C i (smooth_H C j h)).sub (smooth_H C j (smooth_H C i h))
  exact fun _ ho hz => (H_commute_frame C i j (smooth_jet C ho n q a) hz).symm

theorem laplace_A (j : Index) : Poly C v w 1 2 (L C (A v j)) := by
  have hp (i : Index) := ((ricci C v w j i).mul (firstA C v w i)).relax
  have h := sum fun i => (hp i).sub
    (((firstB C v w i).scale 2).mul ((firstB C v w i).derivative j))
  apply h.congr (fun _ ho => smooth_L C (smooth_A ho.here j))
  intro z ho hz
  rw [L_A C ho hz]
  simp only [ricci_components C ho.here]

theorem laplace_B (j : Index) : Poly C v w 1 2 (L C (B v w j)) := by
  have hp (i : Index) := ((ricci C v w j i).mul (firstB C v w i)).relax
  have he (i : Index) := ((firstB C v w j).mul
    (((firstA C v w i).pow_two).add ((firstB C v w i).pow_two))).relax
  have h := sum fun i => ((hp i).add
    (((firstB C v w i).scale 2).mul ((firstA C v w j).derivative i))).add (he i)
  apply h.congr (fun _ ho => smooth_L C (smooth_B ho.here j))
  intro z ho hz
  rw [L_B C ho hz]
  simp only [ricci_components C ho.here]

theorem commute_L (i : Index) (hf : ContDiffAt ℝ ∞ f z) :
    H C i (L C f) z + (∑ j, (H C j (commutator C j i f) z +
      commutator C j i (H C j f) z)) = L C (H C i f) z := by
  unfold L
  rw [H_sum C i (fun j => smooth_H C j (smooth_H C j hf)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold commutator
  rw [H_sub C j (smooth_H C j (smooth_H C i hf)) (smooth_H C i (smooth_H C j hf))]
  ring

theorem laplacian (n : ℕ) (q : Word n) (a : Entry) :
    Poly C v w (n+1) 2 (L C (jet C v w n q a)) := by
  induction n with
  | zero =>
    rcases a with ⟨_ | _,i⟩
    · exact laplace_B C v w i
    · exact laplace_A C v w i
  | succ n ih =>
    have hc (j : Index) := bracket C v w (n+1) (Fin.cons j (Fin.tail q)) a j (q 0)
    have h (j : Index) : Poly C v w (n+1) 3
        (commutator C j (q 0) (H C j (jet C v w n (Fin.tail q) a))) := by
      rw [← jet_cons]
      exact hc j
    have hp := sum fun j => ((bracket C v w n (Fin.tail q) a j (q 0)).derivative j).add (h j)
    apply (((ih (Fin.tail q)).derivative (q 0)).add hp.relax).congr
      (fun _ ho => smooth_L C (smooth_jet C ho _ _ _))
    exact fun _ ho _ => commute_L C (q 0) (smooth_jet C ho n (Fin.tail q) a)

end Poly

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
