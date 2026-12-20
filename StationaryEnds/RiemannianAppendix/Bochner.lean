module

public import StationaryEnds.RiemannianAppendix.ErnstCommutator
public import StationaryEnds.RiemannianAppendix.HorizontalProduct

/-!
# The stationary harmonic-map Bochner inequality

Contracting the rough equations gives twice the squared Ricci norm
and two sums of squares. The lower bound for the energy then follows
from the trace inequality in dimension three.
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

def squares (v w : E3 → ℝ) (z : State) : ℝ :=
  ∑ j, ((A v j z)^2 + (B v w j z)^2)

theorem smooth_squares (ho : StationaryAt (chartMetric g) v w z.1) :
    ContDiffAt ℝ ∞ (squares v w) z :=
  ContDiffAt.sum fun j _ => ((smooth_A ho j).pow 2).add ((smooth_B ho j).pow 2)

theorem laplace_squares (ho : Orbit g v w z) (hz : regular g z) :
    C.laplace (C.ernstEnergy v w) z.1 = (1/2:ℝ) * L C (squares v w) z := by
  have hq := ho.here
  rw [← L_base C (C.ernstEnergy_smooth hq.norm hq.potential hq.lapse) hz,
    ← L_scale C _ (smooth_squares hq)]
  refine L_congr C ?_ ?_ hz ?_
  · exact ho.near.mono fun _ h =>
      smooth_base (C.ernstEnergy_smooth h.here.norm h.here.potential h.here.lapse)
  · exact ho.near.mono fun _ h => contDiffAt_const.mul (smooth_squares h.here)
  · filter_upwards with y hy
    rw [base,energy_frame C v w hy,squares]
    ring

def excess (v w : E3 → ℝ) (i j : Index) (z : State) : ℝ :=
  (H C i (A v j) z + B v w i z * B v w j z)^2 +
  (H C i (B v w j) z - A v i z * B v w j z)^2

def cross (v w : E3 → ℝ) (i j : Index) (z : State) : ℝ :=
  2 * A v i z * B v w j z * H C i (B v w j) z

theorem square_law (ho : Orbit g v w z) (hz : regular g z) (j : Index) :
    (1/2:ℝ) * L C (fun y => (A v j y)^2 + (B v w j y)^2) z =
      ∑ i, (2 * (C.ricciPair z.1 (column j z) (column i z))^2 + excess C v w i j z +
        cross C v w i j z - cross C v w j i z) := by
  have ha := smooth_A ho.here j
  have hb := smooth_B ho.here j
  rw [L_add C (ha.pow 2) (hb.pow 2),L_square C ha,L_square C hb,L_A C ho hz,L_B C ho hz]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [excess,cross,cross,ricci_components C ho.here]
  ring

theorem energy_identity (ho : Orbit g v w z) (hz : regular g z) :
    C.laplace (C.ernstEnergy v w) z.1 = ∑ j, ∑ i,
      (2 * (C.ricciPair z.1 (column j z) (column i z))^2 + excess C v w i j z) := by
  have hp (j : Index) : ContDiffAt ℝ ∞ (fun y => (A v j y)^2 + (B v w j y)^2) z :=
    ((smooth_A ho.here j).pow 2).add ((smooth_B ho.here j).pow 2)
  rw [laplace_squares C ho hz]
  unfold squares
  rw [L_sum C hp,Finset.mul_sum]
  simp only [square_law C ho hz,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun j i => cross C v w i j z)]
  abel

theorem energy_trace (ho : StationaryAt (chartMetric g) v w z.1) (hz : regular g z) :
    C.ernstEnergy v w z.1 = ∑ i, C.ricciPair z.1 (column i z) (column i z) := by
  rw [energy_frame C v w hz,Finset.sum_div]
  simp only [ricci_components C ho,sq]

theorem trace_bound (a : Index → ℝ) :
    (2/3:ℝ) * (∑ i, a i)^2 ≤ ∑ i, 2 * (a i)^2 := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 - a 1),sq_nonneg (a 1 - a 2),sq_nonneg (a 2 - a 0)]

theorem bochner_frame (ho : Orbit g v w z) (hz : regular g z) :
    2/3 * C.ernstEnergy v w z.1 ^ 2 ≤ C.laplace (C.ernstEnergy v w) z.1 := by
  rw [energy_identity C ho hz,energy_trace C ho.here hz]
  refine (trace_bound _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (le_add_of_nonneg_right (by unfold excess; positivity)).trans
    (Finset.single_le_sum (f:=fun i =>
      2 * (C.ricciPair z.1 (column j z) (column i z))^2 + excess C v w i j z)
      (fun _ _ => by unfold excess; positivity) (Finset.mem_univ j))

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Filter Topology Completion.Coupled.Ernst

/-- The harmonic-map energy inequality on the given metric.
No assumption on the size or the asymptotics of the norm is needed. -/
theorem bochner {g : E3 → Bil3} (C : MetricConnection g) {v w : E3 → ℝ} {x : E3}
    (h : ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y) :
    2/3 * C.ernstEnergy v w x ^ 2 ≤ C.laplace (C.ernstEnergy v w) x := by
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  exact Horizontal.bochner_frame C (z:=(x,W)) h hw

end StationaryEnds.RiemannianAppendix.MetricConnection
