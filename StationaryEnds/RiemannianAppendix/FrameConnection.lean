module

public import StationaryEnds.RiemannianAppendix.RadialFrame
public import StationaryEnds.RiemannianAppendix.CurvatureDifferential

/-!
# Covariant differentiation in a transported frame

The coframe and connection form satisfy the torsion and curvature
equations on the entire tangent space. Only the ambient frame is
inverted, so the formulas remain valid at a conjugate point.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.NormalFrame

open Set Filter Topology MeasureTheory Metric Blowdown
open scoped ContDiff RealInnerProductSpace

variable {g : E3 → Bil3} {C : MetricConnection g} {S : ℝ} (N : C.NormalFrame S)

theorem bijective (x : E3) : Function.Bijective (N.W x) :=
  ⟨(LinearMap.injective_iff_surjective (f := (N.W x).toLinearMap)).mpr
    (frame_onto (N.ortho x)),frame_onto (N.ortho x)⟩

theorem invertible (x : E3) : (N.W x).IsInvertible := by
  have h := N.bijective x
  exact ⟨ContinuousLinearEquiv.ofBijective (N.W x)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2),rfl⟩

theorem inverse_apply (x v : E3) : (N.W x).inverse (N.W x v) = v :=
  (N.invertible x).inverse_apply_eq.mpr rfl

theorem apply_inverse (x v : E3) : N.W x ((N.W x).inverse v) = v :=
  ((N.invertible x).inverse_apply_eq.mp rfl).symm

theorem inverse_smooth : ContDiff ℝ ∞ (fun x => (N.W x).inverse) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (N.invertible x).contDiffAt_map_inverse.comp x N.smoothW.contDiffAt

theorem tangent_smooth : ContDiff ℝ ∞ (fderiv ℝ N.F) :=
  N.smoothF.fderiv_right (by simp)

theorem frame_deriv_smooth : ContDiff ℝ ∞ (fderiv ℝ N.W) :=
  N.smoothW.fderiv_right (by simp)

/-- Covariant differentiation along the map F with a fixed input. -/
def cov (U : E3 → E3) (a x : E3) :=
  fderiv ℝ U x a + C.Γ (N.F x) (fderiv ℝ N.F x a) (U x)

theorem cov_smooth {U : E3 → E3} (hU : ContDiff ℝ ∞ U) (a : E3) :
    ContDiff ℝ ∞ (N.cov U a) :=
  ((hU.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const).add
    (((C.smoothΓ.comp N.smoothF).clm_apply
      (N.tangent_smooth.clm_apply contDiff_const)).clm_apply hU)

theorem cov_smul {U : E3 → E3} (hU : ContDiff ℝ ∞ U) (r : ℝ) (a x : E3) :
    N.cov (fun y => r • U y) a x = r • N.cov U a x := by
  have hd : fderiv ℝ (fun y => r • U y) x = r • fderiv ℝ U x :=
    ((hU.differentiable (by simp) x).hasFDerivAt.const_smul r).fderiv
  simp only [cov, hd, smul_apply, map_smul, smul_add]

theorem applied {T : E3 → Frame} (hT : ContDiff ℝ ∞ T) (x a v : E3) :
    fderiv ℝ (fun y => T y v) x a = fderiv ℝ T x a v := by
  rw [fderiv_clm_apply (hT.differentiable (by simp) _) (differentiableAt_const _)]
  simp

theorem torsion (x a b : E3) :
    N.cov (fun y => fderiv ℝ N.F y b) a x =
    N.cov (fun y => fderiv ℝ N.F y a) b x := by
  have hs := N.smoothF.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  rw [cov,cov,applied N.tangent_smooth,applied N.tangent_smooth,hs a b,C.torsion]

theorem cov_deriv {U : E3 → E3} (hU : ContDiff ℝ ∞ U) (x a b : E3) :
    fderiv ℝ (N.cov U b) x a =
      fderiv ℝ (fderiv ℝ U) x a b +
      (fderiv ℝ C.Γ (N.F x) (fderiv ℝ N.F x a) (fderiv ℝ N.F x b) (U x) +
        C.Γ (N.F x) (fderiv ℝ (fderiv ℝ N.F) x a b) (U x) +
        C.Γ (N.F x) (fderiv ℝ N.F x b) (fderiv ℝ U x a)) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
  have hd := along ((N.cov_smooth hU b).differentiable (by simp)) x a
  have hd' := (along (hD.differentiable (by simp)) x a).clm_apply (hasDerivAt_const _ b)
  have hf := along (N.smoothF.differentiable (by simp)) x a
  have hf' := (along (N.tangent_smooth.differentiable (by simp)) x a).clm_apply
    (hasDerivAt_const _ b)
  have hu := along (hU.differentiable (by simp)) x a
  have he := hd.unique (hd'.add (C.connection_rule hf hf' hu))
  simpa only [zero_smul, add_zero, map_zero] using he

theorem commutator {U : E3 → E3} (hU : ContDiff ℝ ∞ U) (x a b : E3) :
    N.cov (N.cov U b) a x - N.cov (N.cov U a) b x =
      C.curvature (N.F x) (fderiv ℝ N.F x a) (fderiv ℝ N.F x b) (U x) := by
  have hF := N.smoothF.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  have h := hU.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (N.cov U b) x a + C.Γ (N.F x) (fderiv ℝ N.F x a) (N.cov U b x) -
    (fderiv ℝ (N.cov U a) x b + C.Γ (N.F x) (fderiv ℝ N.F x b) (N.cov U a x)) = _
  rw [N.cov_deriv hU, N.cov_deriv hU, hF a b, h a b]
  simp only [curvature,cov,map_add]
  abel

/-- Normalized components of the differential of the exponential. -/
def e (x : E3) : Frame :=
  S⁻¹ • ((N.W x).inverse.comp (fderiv ℝ N.F x))

/-- Connection form in the transported frame. -/
def b (x : E3) : E3 →L[ℝ] Frame :=
  let m := ContinuousLinearMap.compL ℝ E3 E3 E3
  (m (N.W x).inverse).comp (fderiv ℝ N.W x +
    (m.flip (N.W x)).comp ((C.Γ (N.F x)).comp (fderiv ℝ N.F x)))

theorem e_smooth : ContDiff ℝ ∞ N.e := by
  exact (N.inverse_smooth.clm_comp N.tangent_smooth).const_smul _

theorem b_apply (x u v : E3) :
    N.b x u v = (N.W x).inverse
      (fderiv ℝ N.W x u v + C.Γ (N.F x) (fderiv ℝ N.F x u) (N.W x v)) := rfl

theorem b_smooth : ContDiff ℝ ∞ N.b := by
  refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
  simp only [b_apply]
  exact N.inverse_smooth.clm_apply
    (((N.frame_deriv_smooth.clm_apply contDiff_const).clm_apply contDiff_const).add
      (((C.smoothΓ.comp N.smoothF).clm_apply (N.tangent_smooth.clm_apply contDiff_const)).clm_apply
        (N.smoothW.clm_apply contDiff_const)))

theorem frame_e (x u : E3) : S • N.W x (N.e x u) = fderiv ℝ N.F x u := by
  rw [e,smul_apply,ContinuousLinearMap.comp_apply,map_smul, N.apply_inverse,
    smul_inv_smul₀ N.positive.ne']

theorem frame_b (x u v : E3) :
    N.W x (N.b x u v) = N.cov (fun y => N.W y v) u x := by
  rw [b_apply,N.apply_inverse,cov,applied N.smoothW]

theorem e_radial (x : E3) : N.e x x = x := by
  rw [e,smul_apply,ContinuousLinearMap.comp_apply,N.radial,map_smul,N.inverse_apply,
    inv_smul_smul₀ N.positive.ne']

theorem b_radial (x v : E3) : N.b x x v = 0 := by
  rw [b_apply,N.parallel,neg_add_cancel,map_zero]

theorem product {U : E3 → E3} (hU : ContDiff ℝ ∞ U) (a x : E3) :
    N.cov (fun y => N.W y (U y)) a x =
      N.W x (fderiv ℝ U x a + N.b x a (U x)) := by
  rw [cov, fderiv_clm_apply (N.smoothW.differentiable (by simp) _)
    (hU.differentiable (by simp) _), map_add, N.frame_b, cov, applied N.smoothW]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_assoc]

theorem e_moving (x v : E3) :
    fderiv ℝ (fun y => N.e y x) x v + N.e x v = v := by
  have h : (fun y => N.e y y) = id := funext N.e_radial
  have he := congrArg (fun f : E3 → E3 => fderiv ℝ f x v) h
  rw [fderiv_clm_apply (N.e_smooth.differentiable (by simp) _) (u := fun y => y) differentiableAt_id] at he
  rw [applied N.e_smooth,add_comm]
  simpa using he

theorem b_moving (x v w : E3) :
    fderiv ℝ (fun y => N.b y x w) x v + N.b x v w = 0 := by
  have h : (fun y => N.b y y) = fun _ => (0 : Frame) :=
    funext fun y => ContinuousLinearMap.ext (N.b_radial y)
  have he := congrArg (fun f : E3 → Frame => fderiv ℝ f x v w) h
  rw [fderiv_clm_apply (N.b_smooth.differentiable (by simp) _) (u := fun y => y) differentiableAt_id] at he
  rw [applied (N.b_smooth.clm_apply contDiff_const), add_comm,
    fderiv_clm_apply (N.b_smooth.differentiable (by simp) _) (differentiableAt_const _)]
  simpa using he

theorem cov_tangent (x u v : E3) :
    N.cov (fun y => fderiv ℝ N.F y v) u x =
      S • N.W x (fderiv ℝ (fun y => N.e y v) x u + N.b x u (N.e x v)) := by
  have he : (fun y => fderiv ℝ N.F y v) = fun y => S • N.W y (N.e y v) :=
    funext fun y => (N.frame_e y v).symm
  have h : ContDiff ℝ ∞ (fun y => N.e y v) := N.e_smooth.clm_apply contDiff_const
  rw [he,N.cov_smul (N.smoothW.clm_apply h),N.product h]

theorem cov_column (x u v w : E3) :
    N.cov (N.cov (fun y => N.W y w) v) u x =
      N.W x (fderiv ℝ (fun y => N.b y v w) x u + N.b x u (N.b x v w)) := by
  have he : N.cov (fun y => N.W y w) v = fun y => N.W y (N.b y v w) :=
    funext fun y => (N.frame_b y v w).symm
  have h : ContDiff ℝ ∞ (fun y => N.b y v w) :=
    (N.b_smooth.clm_apply contDiff_const).clm_apply contDiff_const
  rw [he,N.product h]

/-- First structure equation, contracted with the radial vector field. -/
theorem e_equation (x v : E3) :
    fderiv ℝ (fun y => N.e y v) x x + N.e x v = v + N.b x v x := by
  have he := N.torsion x x v
  rw [N.cov_tangent, N.cov_tangent, N.b_radial, N.e_radial, add_zero] at he
  have he' := (N.bijective x).1 (smul_right_injective E3 N.positive.ne' he)
  rw [he', add_right_comm, N.e_moving]

/-- Second structure equation, contracted with the radial vector field. -/
theorem b_curvature (x v w : E3) :
    N.W x (fderiv ℝ (fun y => N.b y v w) x x + N.b x v w) =
      C.curvature (N.F x) (fderiv ℝ N.F x x) (fderiv ℝ N.F x v) (N.W x w) := by
  have he := N.commutator (U := fun y => N.W y w)
    (N.smoothW.clm_apply contDiff_const) x x v
  rw [N.cov_column, N.cov_column, N.b_radial,N.b_radial,map_zero,add_zero,add_zero,
    eq_neg_of_add_eq_zero_left (N.b_moving x v w), map_neg, sub_neg_eq_add, ←map_add] at he
  exact he

end StationaryEnds.RiemannianAppendix.MetricConnection.NormalFrame
