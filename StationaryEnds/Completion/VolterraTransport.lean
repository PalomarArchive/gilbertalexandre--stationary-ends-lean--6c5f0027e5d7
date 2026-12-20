module

public import StationaryEnds.Completion.ProfileIntegral
public import StationaryEnds.Completion.FixedPointDecay

/-! # Parallel transport on short paths

Right multiplication by the connection coefficient followed by the
Volterra integral has norm at most the size of that coefficient.
When the coefficient is small, the resolvent controls parametric
derivatives of both homogeneous and inhomogeneous equations.
-/

@[expose] public section

namespace StationaryEnds.Completion.Profile

open Filter Topology Set Metric Elliptic ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

noncomputable def volterra (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    C(RayTime,R) →L[ℝ] C(RayTime,R) →L[ℝ] C(RayTime,R) :=
  ContinuousLinearMap.compL ℝ _ _ _ (primitive R) ∘L
    (ContinuousLinearMap.mul ℝ C(RayTime,R)).flip

theorem volterra_apply (A U : C(RayTime,R)) : volterra R A U = primitive R (U * A) := rfl

theorem volterra_bound (A : C(RayTime,R)) : ‖volterra R A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro U
  rw [volterra_apply,mul_comm]
  exact (norm_primitive_le _).trans (norm_mul_le _ _)

noncomputable def pathInverse (A : C(RayTime,R)) : C(RayTime,R) →L[ℝ] C(RayTime,R) := Ring.inverse (1 - volterra R A)

/-- Transport of the initial datum through the entire path. -/
noncomputable def transport (A : C(RayTime,R)) (U : R) : C(RayTime,R) := pathInverse A (constant RayTime R U)

variable {A : C(RayTime,R)}

theorem resolvent_unit (hA : ‖A‖ ≤ 1/2) :
    IsUnit (1 - volterra R A) ∧ (1 - volterra R A).IsInvertible ∧ ‖pathInverse A‖ ≤ 2 :=
  linearized_inverse ((volterra_bound A).trans hA)

theorem resolvent_eq (hA : ‖A‖ ≤ 1/2) (H : C(RayTime,R)) :
    pathInverse A H = H + primitive R (pathInverse A H * A) := by
  have he : (1 - volterra R A) (pathInverse A H) = H := by
    rw [pathInverse,ContinuousLinearMap.ringInverse_eq_inverse]
    exact (resolvent_unit hA).2.1.self_apply_inverse H
  exact sub_eq_iff_eq_add.mp he

theorem eq_resolvent (hA : ‖A‖ ≤ 1/2) {F H : C(RayTime,R)}
    (he : F = H + primitive R (F * A)) : F = pathInverse A H := by
  rw [pathInverse,ContinuousLinearMap.ringInverse_eq_inverse]
  have hh : (1 - volterra R A) F = H := sub_eq_iff_eq_add.mpr he
  rw [← hh]
  exact ((resolvent_unit hA).2.1.inverse_apply_self F).symm

theorem transport_eq (hA : ‖A‖ ≤ 1/2) (U : R) :
    transport A U = constant RayTime R U + primitive R (transport A U * A) :=
  resolvent_eq hA _

theorem transport_zero (hA : ‖A‖ ≤ 1/2) (U : R) :
    transport A U 0 = U := by
  rw [transport_eq hA, ContinuousMap.add_apply,constant_apply,primitive_zero,add_zero]

theorem derivative_of_eq {F H : C(RayTime,R)} {U : R}
    (he : F = constant RayTime R U + primitive R H) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (curve F) (curve H t) t := by
  rw [he]
  exact (derivative H ht).const_add U

theorem transport_derivative (hA : ‖A‖ ≤ 1/2) (U : R)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (curve (transport A U)) (curve (transport A U) t * curve A t) t :=
  derivative_of_eq (transport_eq hA U) ht

theorem resolvent_smooth (hA : ‖A‖ ≤ 1/2) :
    ContDiffAt ℝ ∞ pathInverse A := by
  obtain ⟨u,hu⟩ := (resolvent_unit hA).1
  have hh : ContDiffAt ℝ ∞ Ring.inverse (1 - volterra R A) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hh.comp A (contDiffAt_const.sub (volterra R).contDiff.contDiffAt)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Scale X} {x : X} {a : X → C(RayTime,R)} {b : X → R} {n : ℕ}

theorem transport_smooth (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hA : ‖a x‖ ≤ 1/2) :
    ContDiffAt ℝ ∞ (fun y => transport (a y) (b y)) x :=
  ((resolvent_smooth hA).comp x ha).clm_apply
    ((constant RayTime R).contDiff.contDiffAt.comp x hb)

theorem resolve_rate (ha : Estimate S n 0 a)
    (hA : ∀ᶠ x in S.tail, ‖a x‖ ≤ 1/2) : Estimate S n 0 (fun x => pathInverse (a x)) := by
  have hh := (Estimate.const S n (1:C(RayTime,R) →L[ℝ] C(RayTime,R))).sub (ha.map (volterra R))
  apply hh.ring_inverse (hA.mono fun _ hx => (resolvent_unit hx).1)
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [hA] with x hx
  rw [Real.rpow_zero,mul_one]
  exact (resolvent_unit hx).2.2

theorem transport_rate (ha : Estimate S n 0 a) (hb : Estimate S n 0 b)
    (hA : ∀ᶠ x in S.tail, ‖a x‖ ≤ 1/2) :
    Estimate S n 0 (fun x => transport (a x) (b x)) := by
  have hh := (resolve_rate ha hA).clm_apply (hb.map (constant RayTime R))
  rw [zero_add] at hh
  exact hh

/-- The variational equation for a family of parallel transports.
Spatial derivatives take values in the same space of continuous paths. -/
theorem transport_variation (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hA : ∀ᶠ y in 𝓝 x, ‖a y‖ ≤ 1/2) (u : X) :
    let F := fun y => transport (a y) (b y)
    fderiv ℝ F x u = constant RayTime R (fderiv ℝ b x u) +
      primitive R (F x * fderiv ℝ a x u + fderiv ℝ F x u * a x) := by
  intro F
  have hF := (transport_smooth ha hb hA.self_of_nhds).differentiableAt (by simp)
  have hd := ((constant RayTime R).hasFDerivAt.comp x
    (hb.differentiableAt (by simp)).hasFDerivAt).add
      ((primitive R).hasFDerivAt.comp x
        (hF.hasFDerivAt.mul' (ha.differentiableAt (by simp)).hasFDerivAt))
  have he : F =ᶠ[𝓝 x] (constant RayTime R ∘ b) +
      (primitive R ∘ (F * a)) := hA.mono fun y hy => transport_eq hy _
  exact congrArg (fun L : X →L[ℝ] C(RayTime,R) => L u)
    (hd.congr_of_eventuallyEq he).fderiv

/-- Any solution of the variational equation with a prescribed forcing
term is given by the same uniformly bounded inverse. -/
theorem forced {F H : C(RayTime,R)} (hA : ‖A‖ ≤ 1/2)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (curve F) (curve H t + curve F t * curve A t) t) :
    F = pathInverse A (constant RayTime R (F 0) + primitive R H) := by
  apply eq_resolvent hA
  have he := fundamental (A:=F) (B:=H + F*A) hd
  rwa [map_add,← add_assoc] at he

end StationaryEnds.Completion.Profile
