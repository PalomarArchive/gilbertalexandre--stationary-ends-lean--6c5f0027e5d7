module

public import StationaryEnds.RiemannianAppendix.FrameConnection

/-!
# Components of the curvature tower in radial gauge

A single normalization parameter is allowed for the whole tower.
The scale of each additional covariant derivative cancels exactly
against the differential of the base map.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.NormalFrame

open Set Filter Topology MeasureTheory Metric Blowdown
open scoped ContDiff RealInnerProductSpace

variable {g : E3 → Bil3} {C : MetricConnection g} {S : ℝ} (N : C.NormalFrame S)
  (J : CurvatureTower C) (ε : ℝ)

/-- Ambient tensor brought into the radial orthonormal frame, with
one power of S for each derivative and two for curvature. -/
def r (k : ℕ) (x : E3) : Tensor (k+3) :=
  (ε⁻¹ * S^(k+2)) • (N.W x).inverse.compContinuousMultilinearMap
    ((J.D k (N.F x)).compContinuousLinearMap (fun _ => N.W x))

theorem r_apply (k : ℕ) (x : E3) (V : Fin (k+3) → E3) :
    N.r J ε k x V =
      (ε⁻¹ * S^(k+2)) • (N.W x).inverse (J.D k (N.F x) (fun i => N.W x (V i))) := rfl

theorem frame_r (k : ℕ) (x : E3) (V : Fin (k+3) → E3) :
    N.W x (N.r J ε k x V) =
      (ε⁻¹ * S^(k+2)) • J.D k (N.F x) (fun i => N.W x (V i)) := by
  rw [r_apply,map_smul,N.apply_inverse]

theorem r_smooth (k : ℕ) : ContDiff ℝ ∞ (N.r J ε k) := by
  apply Tensor.smooth_of_apply
  intro V
  simp only [r_apply]
  have h := Tensor.smooth_apply ((J.smooth k).comp N.smoothF)
    (v := fun x i => N.W x (V i)) (fun _ => N.smoothW.clm_apply contDiff_const)
  exact (N.inverse_smooth.clm_apply h).const_smul _

private theorem cons_smul {n : ℕ} (T : Tensor (n+1)) (s : ℝ) (u : E3) (v : Fin n → E3) :
    T (Fin.cons (s • u) v) = s • T (Fin.cons u v) := by
  change T.curryLeft (s • u) v = s • T.curryLeft u v
  rw [map_smul,smul_apply]

theorem frame_r_cons (k : ℕ) (x a : E3) (V : Fin (k+3) → E3) :
    N.W x (N.r J ε (k+1) x (Fin.cons (N.e x a) V)) =
      (ε⁻¹ * S^(k+2)) • J.D (k+1) (N.F x)
        (Fin.cons (fderiv ℝ N.F x a) (fun i => N.W x (V i))) := by
  rw [frame_r,← N.frame_e,cons_smul (n := k+3),smul_smul]
  have he : (fun i => N.W x ((Fin.cons (N.e x a) V : Fin (k+4) → E3) i)) =
      Fin.cons (N.W x (N.e x a)) (fun i => N.W x (V i)) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [he]
  congr 1
  rw [show k+1+2 = k+2+1 by omega,pow_succ, mul_assoc]

theorem frame_r_update (k : ℕ) (x a : E3) (V : Fin (k+3) → E3) (i : Fin (k+3)) :
    N.W x (N.r J ε k x (Function.update V i (N.b x a (V i)))) =
      (ε⁻¹ * S^(k+2)) • J.D k (N.F x)
        (Function.update (fun j => N.W x (V j)) i (N.cov (fun y => N.W y (V i)) a x)) := by
  rw [frame_r,← N.frame_b]
  congr 2
  funext j
  by_cases h : j = i
  · simp [h]
  simp [h]

theorem r_directional (k : ℕ) (x a : E3) (V : Fin (k+3) → E3) :
    fderiv ℝ (fun y => N.r J ε k y V) x a + N.b x a (N.r J ε k x V) =
      N.r J ε (k+1) x (Fin.cons (N.e x a) V) +
        ∑ i, N.r J ε k x (Function.update V i (N.b x a (V i))) := by
  have hv (i) : ContDiff ℝ ∞ (fun y => N.W y (V i)) :=
    N.smoothW.clm_apply contDiff_const
  have hd := J.directional (k := k) (v := fun i y => N.W y (V i))
    (N.smoothF.differentiable (by simp) x) (fun i => (hv i).differentiable (by simp) _) a
  have hs : ContDiff ℝ ∞ (fun y => J.D k (N.F y) (fun i => N.W y (V i))) :=
    Tensor.smooth_apply ((J.smooth k).comp N.smoothF) (v := fun y i => N.W y (V i)) hv
  have hr : ContDiff ℝ ∞ (fun y => N.r J ε k y V) :=
    Tensor.smooth_apply (N.r_smooth J ε k) (v := fun _ => V) (fun _ => contDiff_const)
  have he : (fun y => N.W y (N.r J ε k y V)) = fun y =>
      (ε⁻¹ * S^(k+2)) • J.D k (N.F y) (fun i => N.W y (V i)) :=
    funext fun y => N.frame_r J ε k y V
  apply (N.bijective x).1
  rw [← N.product hr, he,N.cov_smul hs, map_add, N.frame_r_cons, map_sum]
  simp only [N.frame_r_update, ←Finset.smul_sum,←smul_add]
  exact congrArg (fun v => (ε⁻¹ * S^(k+2)) • v) hd

theorem r_equation (k : ℕ) (x a : E3) :
    fderiv ℝ (N.r J ε k) x a =
      (N.r J ε (k+1) x).curryLeft (N.e x a) - (N.r J ε k x).action (N.b x a) := by
  ext V : 1
  have he := N.r_directional J ε k x a V
  have hs := (N.r_smooth J ε k).differentiable (by simp) x
  have hd := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k+3) => E3) E3 V).hasFDerivAt.comp
    x hs.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => N.r J ε k y V) x = _ at hd
  rw [hd] at he
  rw [sub_apply,Tensor.action_apply,ContinuousMultilinearMap.curryLeft_apply,
    sub_sub_eq_add_sub]
  exact eq_sub_of_add_eq he

private theorem curvature_scale (C : MetricConnection g) (x a b c : E3) (s : ℝ) :
    C.curvature x (s • a) (s • b) c = s^2 • C.curvature x a b c := by
  simp only [curvature,map_smul, smul_apply, sq, ←smul_smul, smul_add, smul_sub]

theorem b_equation (x v w : E3) :
    ε⁻¹ • (fderiv ℝ (fun y => N.b y v w) x x + N.b x v w) =
      N.r J ε 0 x ![x,N.e x v,w] := by
  apply (N.bijective x).1
  rw [map_smul,N.b_curvature, N.radial, ← N.frame_e x v, curvature_scale, N.frame_r]
  have he : (fun i => N.W x (![x,N.e x v,w] i)) =
      ![N.W x x,N.W x (N.e x v),N.W x w] := by
    funext i
    fin_cases i <;> rfl
  rw [he, J.initial,smul_smul]

theorem b_deriv (x a v w : E3) :
    fderiv ℝ (fun y => N.b y v w) x a = fderiv ℝ N.b x a v w := by
  rw [applied (N.b_smooth.clm_apply contDiff_const),
    fderiv_clm_apply (N.b_smooth.differentiable (by simp) _) (differentiableAt_const _)]
  simp

theorem orthonormal_norm (x v : E3) :
    normAt g (N.F x,N.W x v) = ‖v‖ := by
  simp only [normAt, frame_pairing (N.ortho x), real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]

theorem r_norm {k : ℕ} {x : E3} {M : ℝ} (hm : 0 ≤ M) (hε : 0 < ε)
    (h : ∀ V, normAt g (N.F x,J.D k (N.F x) V) ≤ M * ∏ i, normAt g (N.F x,V i)) :
    ‖N.r J ε k x‖ ≤ ε⁻¹ * S^(k+2) * M := by
  have hS := N.positive
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro V
  have hv := h (fun i => N.W x (V i))
  simp only [N.orthonormal_norm] at hv
  rw [←N.orthonormal_norm x, N.frame_r, normAt_smul (by positivity),mul_assoc (ε⁻¹ * S^(k+2)) M]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

end StationaryEnds.RiemannianAppendix.MetricConnection.NormalFrame
