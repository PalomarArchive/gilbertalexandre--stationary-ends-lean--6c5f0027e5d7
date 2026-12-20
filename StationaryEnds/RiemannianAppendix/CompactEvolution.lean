module

public import Mathlib

/-!
# Existence on an entire compact interval for uniformly Lipschitz ODEs

Conjugating the integral operator by the exponential weight
exp(-2 K t) gives a contraction regardless of the length of the interval.
The clipped extension outside the parameter range gives ordinary
two-sided derivatives also at the endpoints.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped NNReal
namespace Evolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ) (v : E) (f : ℝ → E → E)
  (hf : Continuous (Function.uncurry f))

def extend (u : C(Icc 0 T, E)) (t : ℝ) : E :=
  Real.exp (2*K*t) • u (Set.projIcc 0 T hT t)

omit [CompleteSpace E] in
theorem extend_cont (u : C(Icc 0 T, E)) : Continuous (extend hT K u) := by
  unfold extend
  exact Continuous.smul (by fun_prop) (u.continuous.comp continuous_projIcc)

def update (u : C(Icc 0 T, E)) (t : ℝ) :=
  v + ∫ s in (0:ℝ)..t, f s (extend hT K u s)

omit [CompleteSpace E] in
include hf in
theorem integrand_cont (u : C(Icc 0 T, E)) :
    Continuous (fun t => f t (extend hT K u t)) :=
  hf.comp (continuous_id.prodMk (extend_cont hT K u))

include hf in
theorem deriv_update (u : C(Icc 0 T, E)) (t : ℝ) :
    HasDerivAt (update hT K v f u) (f t (extend hT K u t)) t := by
  have hc := integrand_cont hT K f hf u
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add v

def iterate (hf : Continuous (Function.uncurry f)) (u : C(Icc 0 T, E)) : C(Icc 0 T, E) where
  toFun t := (Real.exp (2*K*t.1))⁻¹ • update hT K v f u t
  continuous_toFun := by
    have hc : Continuous (update hT K v f u) := continuous_iff_continuousAt.mpr
      fun t => (deriv_update hT K v f hf u t).continuousAt
    exact Continuous.smul (by fun_prop (disch := intro; positivity)) (hc.comp continuous_subtype_val)

variable (hK : 0 ≤ K)
  (lip : ∀ t ∈ Icc 0 T, ∀ x y, ‖f t x - f t y‖ ≤ K * ‖x - y‖)

omit [CompleteSpace E] in
include hK lip hf in
theorem update_bound (u w : C(Icc 0 T, E)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖update hT K v f u t - update hT K v f w t‖ ≤ Real.exp (2*K*t) * ‖u-w‖ / 2 := by
  have hu := integrand_cont hT K f hf u
  have hw := integrand_cont hT K f hf w
  let major (s : ℝ) := K * (Real.exp (2*K*s) * ‖u-w‖)
  have hi : IntervalIntegrable major volume 0 t :=
    (show Continuous major by unfold major; fun_prop).intervalIntegrable _ _
  have hd (s : ℝ) : HasDerivAt (fun r => Real.exp (2*K*r)*‖u-w‖/2) (major s) s := by
    refine (((((hasDerivAt_id' s).const_mul (2*K)).exp).mul_const ‖u-w‖).div_const
      2).congr_deriv ?_
    unfold major
    ring
  unfold update
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub (hu.intervalIntegrable 0 t)
    (hw.intervalIntegrable 0 t)]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
    (ae_of_all _ fun s hs => ?_) hi).trans ?_
  · refine (lip s ⟨hs.1.le,hs.2.trans ht.2⟩ _ _).trans ?_
    unfold extend major
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((u-w).norm_coe_le_norm _) (Real.exp_pos _).le) hK

  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi]
    exact sub_le_self _ (by positivity)

include hK lip in
theorem contracting : ContractingWith (1/2 : ℝ≥0) (iterate hT K v f hf) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun u w => ?_)⟩
  rw [dist_eq_norm,dist_eq_norm]
  norm_num
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖(Real.exp (2*K*t.1))⁻¹ • update hT K v f u t -
    (Real.exp (2*K*t.1))⁻¹ • update hT K v f w t‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hp := Real.exp_pos (2*K*t.1)
  rw [inv_mul_le_iff₀ hp]
  linarith [update_bound hT K v f hf hK lip u w t.2]

include hT hf hK lip in
theorem exists_solution :
    ∃ y : ℝ → E, y 0 = v ∧ ∀ t ∈ Icc 0 T, HasDerivAt y (f t (y t)) t := by
  let S := iterate hT K v f hf
  have hc := contracting hT K v f hf hK lip
  let u := ContractingWith.fixedPoint S hc
  have he : S u = u := ContractingWith.fixedPoint_isFixedPt hc
  refine ⟨update hT K v f u,by simp [update],fun t ht => ?_⟩
  have h : extend hT K u t = update hT K v f u t := by
    unfold extend
    rw [projIcc_of_mem hT ht]
    have h' := congrArg (fun p : C(Icc 0 T,E) => p ⟨t,ht⟩) he
    change (Real.exp (2*K*t))⁻¹ • update hT K v f u t = u ⟨t,ht⟩ at h'
    rw [← h',smul_inv_smul₀ (Real.exp_pos _).ne']
  simpa only [h] using deriv_update hT K v f hf u t

end Evolutions
end StationaryEnds.RiemannianAppendix
