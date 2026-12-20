module

public import StationaryEnds.RiemannianAppendix.SpinContraction
public import StationaryEnds.RiemannianAppendix.SurfaceAlgebra

/-!
# The oriented third axis and angular form

The cross product in Euclidean tangent components is the vector
part of quaternionic multiplication. A change of spin trivialization
acts by twice the axial phase on the transverse pair.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

abbrev cross := Surface.cross

lemma cross_eq (u v : E3) : cross u v = coords (vec u * vec v) := by
  rw [vec_apply,vec_apply,coords_apply]
  ext i
  fin_cases i <;> simp [cross,Surface.cross] <;> ring

lemma cross_rev (u v : E3) : cross u v = -cross v u := by
  ext i
  fin_cases i <;> simp [cross,Surface.cross] <;> ring

lemma cross_self (u : E3) : cross u u = 0 := by
  ext i
  fin_cases i <;> simp [cross,Surface.cross] <;> ring

lemma cross_dot (u v w : E3) : ⟪cross u v,w⟫ = det3 u v w := by
  simp [dot,cross,Surface.cross,det3]
  ring

lemma triple_cycle (u v w : E3) : det3 u v w = det3 v w u := by
  unfold det3
  ring

lemma triple_flip (u v w : E3) : det3 u v w = -det3 v u w := by
  rw [← cross_dot,← cross_dot,cross_rev u v,inner_neg_left]

lemma triple_self (u v : E3) : det3 u u v = 0 := by
  rw [← cross_dot,cross_self,inner_zero_left]

lemma cross_dot_left (u v : E3) : ⟪cross u v,u⟫ = 0 := by
  rw [cross_dot,triple_cycle,triple_cycle,triple_self]

lemma cross_dot_right (u v : E3) : ⟪cross u v,v⟫ = 0 := by
  rw [cross_dot,triple_cycle,triple_self]

lemma cross_cross (u v w : E3) : cross u (cross v w) = ⟪u,w⟫ • v - ⟪u,v⟫ • w :=
  Surface.triple_cross u v w

lemma smooth_cross : ContDiff ℝ ∞ (fun p : E3 × E3 => cross p.1 p.2) := by
  simp_rw [cross_eq]
  fun_prop

variable {n m : E3} {q : ℍ}

lemma Pair.vec_cross (h : Pair n m) : vec (cross n m) = vec n * vec m := by
  rw [cross_eq]
  apply vec_coords
  rw [vec_apply,vec_apply]
  have ht := h.orth
  rw [dot] at ht
  simp
  linarith

lemma Pair.norm_cross (h : Pair n m) : ‖cross n m‖ = 1 := by
  rw [← norm_vec,h.vec_cross,norm_mul,norm_vec,norm_vec,h.norm₁,h.norm₂,one_mul]

lemma Pair.swap (h : Pair n m) : Pair m n :=
  ⟨h.norm₂,h.norm₁,(real_inner_comm n m).trans h.orth⟩

lemma Pair.right (h : Pair n m) : Pair m (cross n m) :=
  ⟨h.norm₂,h.norm_cross,(real_inner_comm _ _).trans (cross_dot_right _ _)⟩

lemma Pair.left (h : Pair n m) : Pair n (cross n m) :=
  ⟨h.norm₁,h.norm_cross,(real_inner_comm _ _).trans (cross_dot_left _ _)⟩

lemma Pair.cross_right (h : Pair n m) : cross m (cross n m) = n := by
  rw [cross_cross,real_inner_self_eq_norm_sq,h.norm₂,h.swap.orth]
  simp

lemma Pair.cross_left (h : Pair n m) : cross n (cross n m) = -m := by
  rw [cross_cross,real_inner_self_eq_norm_sq,h.norm₁,h.orth]
  simp

lemma Pair.triple (h : Pair n m) : det3 n m (cross n m) = 1 := by
  rw [← cross_dot,real_inner_self_eq_norm_sq,h.norm_cross,one_pow]

lemma Pair.expand (h : Pair n m) (v : E3) :
    v = ⟪n,v⟫ • n + ⟪m,v⟫ • m + ⟪cross n m,v⟫ • cross n m := by
  have he := cross_cross n v n
  rw [real_inner_self_eq_norm_sq,h.norm₁,one_pow,one_smul] at he
  have h₁ := cross_cross v m (cross n m)
  rw [h.cross_right, real_inner_comm _ v, real_inner_comm _ v] at h₁
  rw [h₁] at he
  have h₂ (a b : ℝ) : cross n (a • m - b • cross n m) =
      a • cross n m - b • cross n (cross n m) := by
    simp [cross_eq,map_sub,map_smul,mul_sub]
  rw [h₂,h.cross_left,smul_neg,sub_neg_eq_add] at he
  refine (sub_add_cancel v (⟪n,v⟫ • n)).symm.trans ?_
  rw [← he]
  abel


lemma Lift.last (h : Lift n m q) : vec (cross n m) * q = q * k := by
  rw [h.pair.vec_cross,mul_assoc,h.transverse,← mul_assoc,h.axis,mul_assoc,ij]

lemma Lift.turn_axis (h : Lift n m q) (t : ℝ) :
    orient (q * spin t) i = n := by
  have hu : ‖q * spin t‖ = 1 := by rw [norm_mul,h.unit,norm_spin,one_mul]
  rw [orient_act hu,act, mul_assoc q (spin t) i,← spin_axis,
    ← mul_assoc q i,← h.axis,mul_assoc (vec n) q,
    mul_inv_cancel_right₀ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)),coords_vec]

lemma Lift.turn_second (h : Lift n m q) (t : ℝ) :
    orient (q * spin t) j = cos (2*t) • m + sin (2*t) • cross n m := by
  have hu : ‖q * spin t‖ = 1 := by rw [norm_mul,h.unit,norm_spin,one_mul]
  rw [orient_act hu,act,mul_inv_rev,← mul_assoc _ (spin t)⁻¹,
    mul_assoc q (spin t) j, mul_assoc q _ (spin t)⁻¹,spin_transverse,
    mul_add,mul_smul_comm,mul_smul_comm,← h.transverse,← h.last,
    add_mul,smul_mul_assoc,smul_mul_assoc,
    mul_inv_cancel_right₀ h.nonzero,mul_inv_cancel_right₀ h.nonzero,
    map_add,map_smul,map_smul,coords_vec,coords_vec]

lemma orient_pair (hq : ‖q‖ = 1) : Pair (orient q i) (orient q j) := by
  rw [orient_act hq,orient_act hq]
  exact act_pair hq

def turn (n m : E3) (t : ℝ) := cos t • m + sin t • cross n m

lemma Pair.turn_pair (h : Pair n m) (t : ℝ) : Pair n (turn n m t) := by
  obtain ⟨q,hq⟩ := project_exists n m
  have hl := lift_sectionAt h hq
  have h' := orient_pair (q := sectionAt n m q * spin (t/2))
    (by rw [norm_mul,hl.unit,norm_spin,one_mul])
  rw [hl.turn_axis,hl.turn_second,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h'
  exact h'

lemma Pair.cross_turn (h : Pair n m) (t : ℝ) :
    cross n (turn n m t) = cos t • cross n m - sin t • m := by
  have ha (a b : ℝ) : cross n (a • m + b • cross n m) =
      a • cross n m + b • cross n (cross n m) := by
    simp [cross_eq,map_add,map_smul,mul_add]
  rw [turn,ha,h.cross_left,smul_neg,← sub_eq_add_neg]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
