module

public import StationaryEnds.Completion.KerrBL

/-!
# First integrals for Kerr

The compact orientation gives a positive curl sign in `(r, cos θ, φ)`.
The squared norms of the lapse and twist derivatives have a diagonal sum.
-/

@[expose] public section

namespace StationaryEnds.Kerr

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted
open scoped ContDiff

noncomputable section

open Punctured

namespace BL

variable {μ a : ℝ} {x : Point}

theorem Domain.pd_v (H : Domain μ a x) (i : Fin 3) : pd i (lapse μ a) x =
    ![2*μ*(x 0 ^ 2 - a ^ 2 * x 1 ^ 2)/q a x ^ 2,4*μ*a^2*x 0*x 1/q a x ^ 2,0] i := by
  unfold lapse
  rw [pd_quot ((smooth_h μ a x).differentiableAt (by simp))
    ((smooth_q a x).differentiableAt (by simp)) H.hq.ne',pd_h,pd_q]
  fin_cases i <;> simp [h,q] <;> ring

theorem Domain.pd_w (H : Domain μ a x) (i : Fin 3) : pd i (twist μ a) x =
    ![-4*μ*a*x 0*x 1/q a x ^ 2,2*μ*a*(x 0 ^ 2-a^2*x 1^2)/q a x ^ 2,0] i := by
  unfold twist
  rw [pd_quot (f:=fun z : Point => 2*μ*a*z 1) (by fun_prop)
    ((smooth_q a x).differentiableAt (by simp)) H.hq.ne',pd_q]
  simp (disch:=fun_prop) only [pd_mul,pd_const_fun,pd_coord]
  fin_cases i <;> simp [q] <;> ring

theorem Domain.pd_shift (H : Domain μ a x) (i j : Fin 3) :
    pd i (fun z => shift μ a z j) x =
    (if j = 2 then ![-2*μ*a*l x*(x 0^2-a^2*x 1^2)/h μ a x ^ 2,
      -4*μ*a*x 0*x 1*d μ a x/h μ a x ^ 2,0] i else 0) := by
  fin_cases j
  · exact pd_const_fun (0:ℝ) i x
  · exact pd_const_fun (0:ℝ) i x
  simp [shift]
  rw [pd_quot (f:=fun z : Point => 2*μ*a*z 0*l z) (by unfold l; fun_prop)
    ((smooth_h μ a x).differentiableAt (by simp)) H.hh.ne',pd_h,
    pd_mul (f:=fun z : Point => 2*μ*a*z 0) (by fun_prop)
      ((smooth_l x).differentiableAt (by simp)),pd_l]
  simp (disch:=fun_prop) only [pd_mul,pd_const_fun,pd_coord]
  fin_cases i <;> simp [h,l,d] <;> ring

set_option maxHeartbeats 800000 in
theorem Domain.twist (H : Domain μ a x) (i j : Fin 3) :
    curl (shift μ a) x i j = twistComp (orbit μ a) (dual μ a) (lapse μ a) (BL.twist μ a) x i j := by
  rw [curl,H.pd_shift,H.pd_shift,twistComp,H.determinant,Real.sqrt_sq H.hh.le]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ,levi,dual,Matrix.diagonal_apply, H.pd_w,lapse] <;>
    field_simp [H.hh.ne',H.hq.ne']

theorem Domain.primitive (H : Domain μ a x) : (fields μ a).Primitive 1 (shift μ a) x :=
  ⟨H.smooth_shift,fun i j => by rw [one_mul]; exact H.twist i j⟩

theorem Domain.dd_v (H : Domain μ a x) (i : Fin 3) : pd i (pd i (lapse μ a)) x =
    ![-4*μ*x 0*(x 0 ^ 2 - 3*a ^ 2*x 1 ^ 2)/q a x ^ 3,
      4*μ*a^2*x 0*(x 0 ^ 2 - 3*a ^ 2*x 1 ^ 2)/q a x ^ 3,0] i := by
  rw [pd_congr (H.near.mono fun _ e => e.pd_v i) i]
  have hd : DifferentiableAt ℝ (fun z => q a z ^ 2) x := by unfold q; fun_prop
  have hn : q a x ^ 2 ≠ 0 := pow_ne_zero _ H.hq.ne'
  fin_cases i <;> simp [pd_const_fun]
  all_goals
    rw [pd_quot _ hd hn,pd_sq ((smooth_q a x).differentiableAt (by simp)),pd_q]
    · simp (disch:=fun_prop) only [pd_sub,pd_mul,pd_sq,pd_coord,pd_const_fun]
      simp
      field_simp [H.hq.ne']
      unfold q
      ring
    · fun_prop

def source (μ a : ℝ) (x : Point) : Eikonal.Mat :=
  Matrix.diagonal ![2*μ^2/h μ a x^2,2*μ^2*a^2/h μ a x^2,0]

set_option maxHeartbeats 600000 in
theorem Domain.stress (H : Domain μ a x) (i j : Fin 3) : source μ a x i j =
    (pd i (lapse μ a) x * pd j (lapse μ a) x + pd i (BL.twist μ a) x * pd j (BL.twist μ a) x) /
      (2 * lapse μ a x ^ 2) := by
  simp only [H.pd_w,H.pd_v,lapse,source]
  fin_cases i <;> fin_cases j <;> simp <;>
    field_simp [H.hh.ne',H.hq.ne'] <;> unfold q <;> ring

end BL

end

end StationaryEnds.Kerr
