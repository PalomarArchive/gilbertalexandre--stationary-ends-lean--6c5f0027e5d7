module

public import StationaryEnds.RiemannianAppendix.ErnstFrame

/-!
# The rough Laplacian of the hyperbolic coframe

The curvature term in the commutator contracts to the domain Ricci
tensor. The first-order terms in these identities arise from the
connection of the standard coframe on the target.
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

/-- The physical equations hold on a neighborhood of the base point. -/
def Orbit (g : E3 → Bil3) (v w : E3 → ℝ) (z : State) : Prop :=
  ∀ᶠ x in 𝓝 z.1, StationaryAt (chartMetric g) v w x

theorem Orbit.here (ho : Orbit g v w z) : StationaryAt (chartMetric g) v w z.1 :=
  Eventually.self_of_nhds ho

theorem Orbit.near (ho : Orbit g v w z) : ∀ᶠ y in 𝓝 z, Orbit g v w y :=
  continuous_fst.continuousAt.eventually (eventually_eventually_nhds.mpr ho)

theorem contracted_commutator (hv : ContDiffAt ℝ ∞ v z.1) (hw : ContDiffAt ℝ ∞ w z.1)
    (hp : 0 < v z.1) (hz : regular g z) (j : Index) :
    (∑ i, H C i (H C j (component v w i)) z) =
      (∑ i, H C j (H C i (component v w i)) z) +
      ∑ a, C.ricciPair z.1 (column j z) (column a z) * component v w a z := by
  rw [add_comm,← sub_eq_iff_eq_add,← Finset.sum_sub_distrib]
  simp only [component_commute C hv hw hp hz,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← R_ricci C hz,← Finset.sum_mul,neg_mul]

theorem H_div_A (ho : Orbit g v w z) (hz : regular g z) (j : Index) :
    (∑ i, H C j (H C i (A v i)) z) = -(∑ i, 2 * B v w i z * H C j (B v w i) z) := by
  let p := fun i => H C i (A v i)
  have hp (i : Index) : ContDiffAt ℝ ∞ (p i) z := smooth_H C i (smooth_A ho.here i)
  let q := fun i y => (B v w i y)^2
  have hq (i : Index) : ContDiffAt ℝ ∞ (q i) z := (smooth_B ho.here i).pow 2
  have he : H C j (fun y => ∑ i, p i y) z = H C j (fun y => -(∑ i, q i y)) z :=
    H_congr C j (ContDiffAt.sum fun i _ => hp i)
      (ContDiffAt.sum fun i _ => hq i).neg hz (ho.near.mono fun _ h => div_A C h.here)
  rw [H_sum C j hp,H_neg,H_sum C j hq] at he
  exact he.trans (congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
    H_square C j (smooth_B ho.here i)))

theorem H_div_B (ho : Orbit g v w z) (hz : regular g z) (j : Index) :
    (∑ i, H C j (H C i (B v w i)) z) = ∑ i,
      (H C j (A v i) z * B v w i z + A v i z * H C j (B v w i) z) := by
  let p := fun i => H C i (B v w i)
  have hp (i : Index) : ContDiffAt ℝ ∞ (p i) z := smooth_H C i (smooth_B ho.here i)
  let q := fun i y => A v i y * B v w i y
  have hq (i : Index) : ContDiffAt ℝ ∞ (q i) z :=
    (smooth_A ho.here i).mul (smooth_B ho.here i)
  have he : H C j (fun y => ∑ i, p i y) z = H C j (fun y => ∑ i, q i y) z :=
    H_congr C j (ContDiffAt.sum fun i _ => hp i)
      (ContDiffAt.sum fun i _ => hq i) hz (ho.near.mono fun _ h => div_B C h.here)
  rw [H_sum C j hp,H_sum C j hq] at he
  exact he.trans (Finset.sum_congr rfl fun i _ =>
    H_mul C j (smooth_A ho.here i) (smooth_B ho.here i))

theorem L_A (ho : Orbit g v w z) (hz : regular g z) (j : Index) :
    L C (A v j) z = ∑ i,
      (C.ricciPair z.1 (column j z) (column i z) * A v i z -
        2 * B v w i z * H C j (B v w i) z) := by
  have he (i : Index) : H C i (H C i (A v j)) z = H C i (H C j (A v i)) z :=
    H_local C i (ho.near.mono fun _ h => A_symm C h.here i j)
  have hc := contracted_commutator C ho.here.norm ho.here.norm ho.here.lapse hz j
  simp only [L,he,Finset.sum_sub_distrib]
  rw [hc,H_div_A C ho hz j,sub_eq_add_neg,add_comm]

theorem B_second (ho : Orbit g v w z) (i j : Index) :
    H C i (H C i (B v w j)) z =
      H C i (H C j (B v w i)) z +
      (H C i (B v w i) z * A v j z + B v w i z * H C i (A v j) z) -
      (H C i (B v w j) z * A v i z + B v w j z * H C i (A v i) z) := by
  have he : H C i (B v w j) =ᶠ[𝓝 z] (fun y => H C j (B v w i) y +
      B v w i y * A v j y - B v w j y * A v i y) :=
    ho.near.mono fun _ h => B_curl C h.here i j
  have hq := smooth_H C j (smooth_B ho.here i)
  have hp := fun a b => (smooth_B ho.here a).mul (smooth_A ho.here b)
  rw [H_local C i he,H_sub C i (hq.add (hp i j)) (hp j i),H_add C i hq (hp i j),
    H_mul C i (smooth_B ho.here i) (smooth_A ho.here j),
    H_mul C i (smooth_B ho.here j) (smooth_A ho.here i)]

theorem L_B (ho : Orbit g v w z) (hz : regular g z) (j : Index) :
    L C (B v w j) z = ∑ i,
      (C.ricciPair z.1 (column j z) (column i z) * B v w i z +
        2 * B v w i z * H C i (A v j) z +
        B v w j z * ((A v i z)^2 + (B v w i z)^2)) := by
  have hc := contracted_commutator C ho.here.norm ho.here.potential ho.here.lapse hz j
  simp only [L,B_second C ho,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum]
  rw [hc,H_div_B C ho hz j,div_A C ho.here hz,div_B C ho.here hz]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_neg,← Finset.sum_neg_distrib]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A_symm C ho.here j i,B_curl C ho.here i j]
  ring

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
