module

public import StationaryEnds.Completion.ParallelProfiles

/-! # Integration on a compact path

The primitive is a bounded linear map on continuous profiles, so it
commutes with differentiation in the spatial parameter of a path.
-/

@[expose] public section

namespace StationaryEnds.Completion.Profile

open Filter Topology Set Metric Elliptic ADM MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]


omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Evaluate a profile along the real line, with constant endpoint extensions. -/
noncomputable def curve (H : C(RayTime,X)) (t : ℝ) : X := H (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem curve_continuous (H : C(RayTime,X)) : Continuous (curve H) :=
  H.continuous.comp continuous_projIcc

omit [NormedSpace ℝ X] [CompleteSpace X] in
@[simp] theorem curve_coe (H : C(RayTime,X)) (t : RayTime) : curve H t = H t := by
  exact congrArg H (by ext; simp [projIcc,t.2.1,t.2.2])

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem curve_eq (H : C(RayTime,X)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    curve H t = H ⟨t,ht⟩ := curve_coe H ⟨t,ht⟩

theorem deriv_integral (H : C(RayTime,X)) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, curve H s) (curve H t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((curve_continuous H).intervalIntegrable _ _)
    ((curve_continuous H).stronglyMeasurableAtFilter _ _)
    (curve_continuous H).continuousAt

noncomputable def pathIntegralProfile (H : C(RayTime,X)) : C(RayTime,X) :=
  ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), curve H s,
    (continuous_iff_continuousAt.mpr (fun t => (deriv_integral H t).continuousAt)).comp
      continuous_subtype_val⟩

theorem integral_bound (H : C(RayTime,X)) : ‖pathIntegralProfile H‖ ≤ ‖H‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=(t:ℝ)) (f:=curve H) (C:=‖H‖) (fun _ _ => H.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.2.1] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.2.2)

/-- The Volterra integral on the unit interval. -/
noncomputable def primitive (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : C(RayTime,X) →L[ℝ] C(RayTime,X) := by
  let L : C(RayTime,X) →ₗ[ℝ] C(RayTime,X) := {
    toFun := pathIntegralProfile
    map_add' := by
      intro f g
      ext t
      exact intervalIntegral.integral_add ((curve_continuous f).intervalIntegrable _ _)
        ((curve_continuous g).intervalIntegrable _ _)
    map_smul' := by
      intro c f
      ext t
      exact intervalIntegral.integral_smul c (curve f) }
  exact L.mkContinuous 1 fun H => by rw [one_mul]; exact integral_bound H

theorem norm_primitive_le (H : C(RayTime,X)) : ‖primitive X H‖ ≤ ‖H‖ := integral_bound H

theorem primitive_apply (H : C(RayTime,X)) (t : RayTime) :
    primitive X H t = ∫ s in (0:ℝ)..(t:ℝ), curve H s := rfl

@[simp] theorem primitive_zero (H : C(RayTime,X)) :
    primitive X H 0 = 0 := by rw [primitive_apply]; simp

theorem derivative (H : C(RayTime,X)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (curve (primitive X H)) (curve H t) t := by
  apply (deriv_integral H t).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [curve_eq _ (Ioo_subset_Icc_self hs)]
  rfl

theorem fundamental {A B : C(RayTime,X)}
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (curve A) (curve B t) t) :
    A = constant RayTime X (A 0) + primitive X B := by
  ext t
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    t.2.1 (curve_continuous A).continuousOn
    (fun s hs => hd s ⟨hs.1,hs.2.trans_le t.2.2⟩)
    ((curve_continuous B).intervalIntegrable _ _)
  rw [curve_coe,show curve A 0 = A 0 from curve_coe A 0] at hh
  rw [ContinuousMap.add_apply,constant_apply,primitive_apply,hh,add_sub_cancel]

end StationaryEnds.Completion.Profile
