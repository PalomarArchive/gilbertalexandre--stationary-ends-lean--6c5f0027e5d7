module

public import StationaryEnds.RiemannianAppendix.HorizontalCurvature

/-!
# From orthonormal components to operator bounds

The finite multilinear expansion costs one factor of the dimension
per input. All projection coefficients are bounded by the intrinsic
length, independently of coordinate conditioning.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {g : E3 → Bil3} {z : State} {n : ℕ} {v : E3} {M : ℝ}

def coeff (g : E3 → Bil3) (z : State) (a : Index) (v : E3) :=
  g z.1 (column a z) v

theorem norm_square (hz : regular g z) (v : E3) :
    normAt g (z.1,v)^2 = ∑ a, coeff g z a v ^ 2 := by
  have hh : 0 ≤ g z.1 v v := by
    obtain ⟨u,rfl⟩ := frame_onto hz v
    rw [frame_pairing hz,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [normAt,Real.sq_sqrt hh]
  conv_lhs => arg 1; rw [← frame_resolution hz v]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,sq,coeff,column]

theorem coeff_le (hz : regular g z) (a : Index) (v : E3) :
    |coeff g z a v| ≤ normAt g (z.1,v) := by
  have he : (coeff g z a v)^2 ≤ (normAt g (z.1,v))^2 := by
    rw [norm_square hz]
    exact Finset.single_le_sum (f:=fun i => (coeff g z i v)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  simpa only [abs_of_nonneg (show 0 ≤ normAt g (z.1,v) from Real.sqrt_nonneg _)]
    using sq_le_sq.mp he

theorem norm_control (hz : regular g z) (hm : 0 ≤ M)
    (h : ∀ a, |coeff g z a v| ≤ M) : normAt g (z.1,v) ≤ 3*M := by
  have he : (normAt g (z.1,v))^2 ≤ ∑ _ : Index, M^2 := by
    rw [norm_square hz]
    exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((h i).trans (le_abs_self M))
  simp [Index] at he
  nlinarith [sq_nonneg M]

theorem expand_tensor (hz : regular g z) (T : Tensor n) (V : Fin n → E3) :
    T V = ∑ q : Word n, (∏ i, coeff g z (q i) (V i)) •
      T (fun i => column (q i) z) := by
  have he : V = fun i => ∑ a : Index, coeff g z a (V i) • column a z :=
    funext fun i => (frame_resolution hz (V i)).symm
  conv_lhs => rw [he,T.map_sum (α:=fun _ => Index)]
  exact Finset.sum_congr rfl fun q _ =>
    T.map_smul_univ (fun i => coeff g z (q i) (V i)) (fun i => column (q i) z)

theorem projection_bound (hz : regular g z) (hm : 0 ≤ M) (T : Tensor n)
    (h : ∀ (q : Word n) (a : Index), |coeff g z a (T (fun i => column (q i) z))| ≤ M)
    (V : Fin n → E3) (a : Index) :
    |coeff g z a (T V)| ≤ Fintype.card (Word n) * M * ∏ i, normAt g (z.1,V i) := by
  rw [expand_tensor hz]
  simp only [coeff,map_sum,map_smul,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh : (∑ _ : Word n, M * ∏ i, normAt g (z.1,V i)) =
      Fintype.card (Word n) * M * ∏ i, normAt g (z.1,V i) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  refine le_trans ?_ hh.le
  apply Finset.sum_le_sum
  intro q _
  rw [abs_mul,Finset.abs_prod,mul_comm]
  exact mul_le_mul (h q a) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => coeff_le hz (q i) (V i))) (Finset.prod_nonneg fun _ _ => abs_nonneg _) hm

theorem tensor_bound (hz : regular g z) (hm : 0 ≤ M) (T : Tensor n)
    (h : ∀ (q : Word n) (a : Index), |coeff g z a (T (fun i => column (q i) z))| ≤ M)
    (V : Fin n → E3) :
    normAt g (z.1,T V) ≤ 3 * Fintype.card (Word n) * M * ∏ i, normAt g (z.1,V i) := by
  have ht := norm_control hz (M:=Fintype.card (Word n) * M * ∏ i, normAt g (z.1,V i))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hm)
      (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)) (projection_bound hz hm T h V)
  simpa only [mul_assoc] using ht

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
