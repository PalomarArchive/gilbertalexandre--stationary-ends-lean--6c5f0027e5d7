module

public import StationaryEnds.STFAlgebra

/-!
# Hermitian norms for complex trace-free tensor products

Use a pair of real tensor components for each complex rank. Before
projection, the Hermitian Hilbert–Schmidt norm of their tensor
product is the product of the norms.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace HermitianBlocks

variable {i j : ℕ}

/-- Hermitian Hilbert–Schmidt norm at one tensor rank. -/
def size (u v : Tensor i) : ℝ := ‖WithLp.toLp 2 (u,v)‖

lemma nonneg (u v : Tensor i) : 0 ≤ size u v := norm_nonneg _

lemma sq (u v : Tensor i) : size u v ^ 2 = ‖u‖^2 + ‖v‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

lemma sq' (u v : Tensor i) : size u v ^ 2 = ∑ a, (u a ^ 2 + v a ^ 2) := by
  rw [sq,tensor_norm_sq,tensor_norm_sq,Finset.sum_add_distrib]

lemma left (u v : Tensor i) : ‖u‖ ≤ size u v :=
  WithLp.norm_fst_le (Tensor i) (WithLp.toLp 2 (u,v))

lemma right (u v : Tensor i) : ‖v‖ ≤ size u v :=
  WithLp.norm_snd_le (Tensor i) (WithLp.toLp 2 (u,v))

lemma add (u v x y : Tensor i) : size (u+x) (v+y) ≤ size u v + size x y :=
  norm_add_le (WithLp.toLp 2 (u,v)) (WithLp.toLp 2 (x,y))

lemma neg (u v : Tensor i) : size (-u) (-v) = size u v :=
  norm_neg (WithLp.toLp 2 (u,v))

lemma real (u : Tensor i) : size u 0 = ‖u‖ := by
  apply (pow_left_inj₀ (nonneg _ _) (norm_nonneg _) two_ne_zero).mp
  rw [sq,norm_zero,zero_pow two_ne_zero,add_zero]

lemma imaginary (v : Tensor i) : size 0 v = ‖v‖ := by
  apply (pow_left_inj₀ (nonneg _ _) (norm_nonneg _) two_ne_zero).mp
  rw [sq,norm_zero,zero_pow two_ne_zero,zero_add]

lemma le (u v : Tensor i) : size u v ≤ ‖u‖ + ‖v‖ := by
  simpa only [real,imaginary,zero_add,add_zero] using add u 0 0 v

lemma finset {α : Type*} (S : Finset α) (u v : α → Tensor i) :
    size (∑ a ∈ S, u a) (∑ a ∈ S, v a) ≤ ∑ a ∈ S, size (u a) (v a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [real]
  | @insert a S h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,Finset.sum_insert h]
    exact (add _ _ _ _).trans (add_le_add le_rfl ih)

lemma projection (u v : Tensor i) : size (stfProj i u) (stfProj i v) ≤ size u v := by
  apply (sq_le_sq₀ (nonneg _ _) (nonneg _ _)).mp
  rw [sq,sq]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_stfProj_le _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_stfProj_le _) _)

lemma scale (z : ℂ) (u v : Tensor i) :
    size (z.re • u - z.im • v) (z.re • v + z.im • u) = ‖z‖ * size u v := by
  apply (pow_left_inj₀ (nonneg _ _) (mul_nonneg (norm_nonneg _) (nonneg _ _)) two_ne_zero).mp
  rw [sq,norm_sub_sq_real,norm_add_sq_real,mul_pow,sq,Complex.sq_norm,
    Complex.normSq_apply]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_comm v u,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma product (u v : Tensor i) (x y : Tensor j) :
    size (tprod u x - tprod v y) (tprod u y + tprod v x) = size u v * size x y := by
  apply (pow_left_inj₀ (nonneg _ _) (mul_nonneg (nonneg _ _) (nonneg _ _)) two_ne_zero).mp
  rw [sq',mul_pow,sq',sq',sum_split,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [PiLp.sub_apply,PiLp.add_apply,tprod_apply,append_comp_castAdd,append_comp_natAdd]
  ring

lemma stf_product (u v : Tensor i) (x y : Tensor j) :
    size (stfMul u x - stfMul v y) (stfMul u y + stfMul v x) ≤ size u v * size x y := by
  unfold stfMul
  rw [← map_sub,← map_add]
  exact (projection _ _).trans_eq (product u v x y)

lemma homogeneous (n : ℕ) (u v : Tensor i) (x y : Tensor j) :
    size (gstf n i j u x - gstf n i j v y) (gstf n i j u y + gstf n i j v x) ≤
      size u v * size x y := by
  by_cases h : i+j=n
  · subst n
    simpa only [gstf_of_eq rfl,castT_rfl] using stf_product u v x y
  simp only [gstf,dite_eq_right h,sub_zero,add_zero,real,norm_zero]
  exact mul_nonneg (nonneg _ _) (nonneg _ _)

end HermitianBlocks

end StationaryEnds
