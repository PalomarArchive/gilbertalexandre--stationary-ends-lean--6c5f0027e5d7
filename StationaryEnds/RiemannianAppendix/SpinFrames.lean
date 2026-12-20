module

public import StationaryEnds.NutObstruction
public import StationaryEnds.RiemannianAppendix.PlanarPeriods

/-!
# Spin lifts of oriented frames

Realize the space of oriented orthonormal pairs in three dimensions
as a double quotient of the unit quaternions. A polynomial local
projection recovers the lift and its differentiability.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace


namespace Spin

open Quaternion


def vec : E3 →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap {
    toFun x := ⟨0,x 0,x 1,x 2⟩
    map_add' := fun _ _ => by ext <;> simp
    map_smul' := fun _ _ => by ext <;> simp }

def coords : ℍ →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap {
    toFun q := !₂[q.imI,q.imJ,q.imK]
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }

lemma vec_apply (x : E3) : vec x = ⟨0,x 0,x 1,x 2⟩ := rfl

lemma coords_apply (q : ℍ) : coords q = !₂[q.imI,q.imJ,q.imK] := rfl

lemma vec_coords (q : ℍ) (h : q.re = 0) : vec (coords q) = q := by
  rw [vec_apply, coords_apply]
  exact Quaternion.ext _ _ h.symm rfl rfl rfl

lemma coords_vec (n : E3) : coords (vec n) = n := by
  rw [vec_apply,coords_apply]
  ext i
  fin_cases i <;> rfl

lemma dot (u v : E3) : ⟪u,v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_succ]
  ring

lemma norm_vec (u : E3) : ‖vec u‖ = ‖u‖ := by
  have h : ‖vec u‖^2 = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      Quaternion.inner_self,normSq_def',vec_apply,dot]
    simp
    ring
  nlinarith [norm_nonneg (vec u), norm_nonneg u]

def i : ℍ := ⟨0,1,0,0⟩
def j : ℍ := ⟨0,0,1,0⟩
def k : ℍ := ⟨0,0,0,1⟩

lemma ii : i*i = -1 := by ext <;> norm_num [i]
lemma jj : j*j = -1 := by ext <;> norm_num [j]
lemma ij : i*j = k := by ext <;> norm_num [i,j,k]
lemma ji : j*i = -k := by ext <;> norm_num [i,j,k]

lemma sq {n : E3} (h : ‖n‖ = 1) : vec n * vec n = -1 := by
  have ht := real_inner_self_eq_norm_sq n
  rw [h,dot] at ht
  rw [vec_apply]
  ext <;> simp <;> linarith

lemma anticomm {n m : E3} (h : ⟪n,m⟫ = 0) : vec n * vec m = -(vec m * vec n) := by
  rw [dot] at h
  rw [vec_apply,vec_apply]
  ext <;> simp <;> linarith

structure Pair (n m : E3) : Prop where
  norm₁ : ‖n‖ = 1
  norm₂ : ‖m‖ = 1
  orth : ⟪n,m⟫ = 0

structure Lift (n m : E3) (q : ℍ) : Prop where
  unit : ‖q‖ = 1
  axis : vec n * q = q * i
  transverse : vec m * q = q * j

variable {n m : E3} {q r : ℍ}

def align (n : E3) (u q : ℍ) := q - vec n * q * u

def project (n m : E3) (q : ℍ) := align n i (align m j q)

lemma align_axis (h : ‖n‖ = 1) {u : ℍ} (hu : u*u = -1) (q : ℍ) :
    vec n * align n u q = align n u q * u := by
  simp only [align,mul_sub,sub_mul,← mul_assoc,sq h]
  rw [mul_assoc _ u u,hu]
  simp
  abel

lemma project_axis (h : Pair n m) (q : ℍ) :
    vec n * project n m q = project n m q * i := align_axis h.norm₁ ii _

lemma project_transverse (h : Pair n m) (q : ℍ) :
    vec m * project n m q = project n m q * j := by
  let a := align m j q
  have he : vec m * a = a * j := align_axis h.norm₂ jj _
  change vec m * (a - vec n * a * i) = (a - vec n * a * i) * j
  rw [mul_sub,sub_mul,he,← mul_assoc,← mul_assoc,← neg_eq_iff_eq_neg.mpr (anticomm h.orth),
    neg_mul,neg_mul,mul_assoc _ (vec m) a,he,mul_assoc _ (a*j) i,
    mul_assoc a j i,ji,← mul_assoc, mul_assoc _ i j,ij]
  simp [mul_assoc]

lemma project_exists (n m : E3) : ∃ q, project n m q ≠ 0 := by
  by_contra! h
  have h₀ := congrArg QuaternionAlgebra.re (h 1)
  have h₁ := congrArg QuaternionAlgebra.imI (h i)
  have h₂ := congrArg QuaternionAlgebra.imJ (h j)
  have h₃ := congrArg QuaternionAlgebra.imK (h k)
  simp [project,align,i,j,k,vec_apply] at h₀ h₁ h₂ h₃
  linarith

lemma Lift.project_self (h : Lift n m q) : project n m q = (4:ℝ) • q := by
  unfold project align
  rw [h.transverse,mul_assoc q j j,jj,mul_neg_one,mul_sub,h.axis,mul_neg,h.axis]
  rw [sub_mul,neg_mul,mul_assoc,ii,mul_neg_one]
  module

def sectionAt (n m : E3) (q : ℍ) := ‖project n m q‖⁻¹ • project n m q

lemma lift_sectionAt (h : Pair n m) (hq : project n m q ≠ 0) :
    Lift n m (sectionAt n m q) where
  unit := by
    rw [sectionAt,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  axis := by rw [sectionAt,mul_smul_comm,project_axis h,smul_mul_assoc]
  transverse := by rw [sectionAt,mul_smul_comm,project_transverse h,smul_mul_assoc]

lemma Lift.sectionAt_self (h : Lift n m q) : sectionAt n m q = q := by
  rw [sectionAt,h.project_self,norm_smul,h.unit,smul_smul]
  norm_num

def act (q : ℍ) (u : ℍ) := coords (q * u * q⁻¹)

lemma action_real (q u : ℍ) (h : u.re = 0) :
    vec (act q u) = q * u * q⁻¹ := by
  apply vec_coords
  have h' (p r : ℍ) : (p*r).re = (r*p).re := by simp; ring
  by_cases hq : q = 0
  · simp [hq]
  rw [h',inv_mul_cancel_left₀ hq,h]

lemma norm_act (hq : ‖q‖ = 1) (u : ℍ) (h : u.re = 0) : ‖act q u‖ = ‖u‖ := by
  rw [← norm_vec,action_real q u h,norm_mul,norm_mul,norm_inv,hq]
  simp

lemma pure_norm {q : ℍ} (h : q*q = -1) : ‖q‖ = 1 := by
  have hu := congrArg norm h
  rw [norm_mul,norm_neg,norm_one] at hu
  nlinarith [norm_nonneg q]

lemma act_pair (hq : ‖q‖ = 1) : Pair (act q i) (act q j) where
  norm₁ := (norm_act hq _ rfl).trans (pure_norm ii)
  norm₂ := (norm_act hq _ rfl).trans (pure_norm jj)
  orth := by
    have hne := norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero)
    have he : vec (act q i) * vec (act q j) = q * k * q⁻¹ := by
      rw [action_real q i rfl,action_real q j rfl,← mul_assoc _ (q*j) q⁻¹,
        mul_assoc _ q⁻¹,inv_mul_cancel_left₀ hne,mul_assoc q,ij]
    have hz : (q * k * q⁻¹).re = 0 := by
      rw [← action_real q k rfl,vec_apply]
    rw [← he,vec_apply,vec_apply] at hz
    simp at hz
    rw [dot]
    linarith

lemma Lift.nonzero (h : Lift n m q) : q ≠ 0 :=
  norm_ne_zero_iff.mp (h.unit.trans_ne one_ne_zero)

lemma Lift.neg (h : Lift n m q) : Lift n m (-q) where
  unit := by rw [norm_neg,h.unit]
  axis := by rw [mul_neg,h.axis,neg_mul]
  transverse := by rw [mul_neg,h.transverse,neg_mul]

lemma central {p : ℍ} (hi : i * p = p * i) (hj : j * p = p * j) : p = (p.re : ℍ) := by
  have h₁ := congrArg QuaternionAlgebra.imK hj
  have h₂ := congrArg QuaternionAlgebra.imJ hi
  have h₃ := congrArg QuaternionAlgebra.imK hi
  simp [i,j] at h₁ h₂ h₃
  ext <;> simp <;> linarith

lemma Lift.eq_or_neg (h : Lift n m q) (hr : Lift n m r) : q = r ∨ q = -r := by
  have hi : i * (r⁻¹ * q) = (r⁻¹ * q) * i := by
    apply mul_left_cancel₀ hr.nonzero
    rw [← mul_assoc,← hr.axis,mul_assoc,mul_inv_cancel_left₀ hr.nonzero,
      ← mul_assoc,mul_inv_cancel_left₀ hr.nonzero,h.axis]
  have hj : j * (r⁻¹ * q) = (r⁻¹ * q) * j := by
    apply mul_left_cancel₀ hr.nonzero
    rw [← mul_assoc,← hr.transverse,mul_assoc,mul_inv_cancel_left₀ hr.nonzero,
      ← mul_assoc,mul_inv_cancel_left₀ hr.nonzero,h.transverse]

  have he := central hi hj
  have hu : ‖r⁻¹ * q‖ = 1 := by rw [norm_mul,norm_inv,h.unit,hr.unit]; simp
  rw [he,Quaternion.norm_coe,Real.norm_eq_abs,abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hu
  rcases hu with hu|hu
  · rw [hu,Quaternion.coe_one] at he
    exact .inl ((inv_mul_eq_one₀ hr.nonzero).mp he).symm
  · rw [hu,Quaternion.coe_neg,Quaternion.coe_one] at he
    apply Or.inr
    rw [← mul_inv_cancel_left₀ hr.nonzero q,he]
    simp

lemma Lift.eq_of_close (h : Lift n m q) (hr : Lift n m r) (hqr : ‖q-r‖ < 2) : q = r := by
  refine (h.eq_or_neg hr).resolve_right ?_
  rintro rfl
  rw [show -r-r = (-2:ℝ) • r by module,norm_smul,hr.unit] at hqr
  norm_num at hqr

lemma lift_act (hq : ‖q‖ = 1) : Lift (act q i) (act q j) q where
  unit := hq
  axis := by
    rw [action_real q i rfl,inv_mul_cancel_right₀ (norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero))]
  transverse := by
    rw [action_real q j rfl,inv_mul_cancel_right₀ (norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero))]

lemma Lift.recover (h : Lift n m q) : (act q i,act q j) = (n,m) := by
  unfold act
  rw [←h.axis,←h.transverse,mul_inv_cancel_right₀ h.nonzero,
    mul_inv_cancel_right₀ h.nonzero,coords_vec,coords_vec]

lemma Lift.project_ne (h : Lift n m q) : project n m q ≠ 0 := by
  rw [h.project_self]
  exact smul_ne_zero (by norm_num) h.nonzero

lemma smooth_project (q : ℍ) : ContDiff ℝ ∞ (fun p : E3 × E3 => project p.1 p.2 q) := by
  unfold project align
  fun_prop

lemma smooth_sectionAt {x : E3 × E3} (h : project x.1 x.2 q ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : E3 × E3 => sectionAt p.1 p.2 q) x :=
  (((smooth_project q).contDiffAt.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul
    (smooth_project q).contDiffAt

end Spin

end StationaryEnds.RiemannianAppendix.Cut
