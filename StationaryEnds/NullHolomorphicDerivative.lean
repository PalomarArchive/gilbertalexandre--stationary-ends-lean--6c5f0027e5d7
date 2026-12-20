module

public import StationaryEnds.NullHolomorphicEvaluation

/-!
# Holomorphic differentiation on the weighted disc

When a formal derivative is represented at the same radius, the
corresponding functions have the expected Fréchet derivative throughout
the open ball.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

open ComplexSTF

variable {r : ℝ} {M D : SeriesL1 STFAlg r}

lemma term_derivative (hD : coeffPS D = derivative (R := STFAlg) (coeffPS M))
    (n : ℕ) (x : ComplexSTF) :
    HasFDerivAt (fun y => term M y (n+1)) (ContinuousLinearMap.mul ℂ _ (term D x n)) x := by
  have hcf : cf D n = cf M (n+1) * ((n:STFAlg) + 1) := by
    rw [← coeff_coeffPS,hD,coeff_derivative,coeff_coeffPS]
  have h := ((hasFDerivAt_id (𝕜 := ℂ) x).pow (n+1)).const_mul (includeReal (cf M (n+1)))
  have he :
      includeReal (cf M (n+1)) •
        (((n+1) • x^((n+1)-1) : ComplexSTF) • ContinuousLinearMap.id ℂ ComplexSTF) =
        ContinuousLinearMap.mul ℂ _ (term D x n) := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [term,hcf,map_mul,map_add,map_one,map_natCast,smul_apply,
      ContinuousLinearMap.id_apply,nsmul_eq_mul,smul_eq_mul,ContinuousLinearMap.mul_apply',
      Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  exact he ▸ h

lemma term_derivative_bound (hr : 0 < r) (n : ℕ) {x : ComplexSTF} (hx : ‖x‖ ≤ r) :
    ‖ContinuousLinearMap.mul ℂ ComplexSTF (term D x n)‖ ≤ ‖sc D n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => ?_)
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_term hr D hx n) (norm_nonneg _))

/-- The closed-ball summability of the derivative gives termwise
differentiation at every interior point. -/
lemma realization_derivative (hr : 0 < r)
    (hD : coeffPS D = derivative (R := STFAlg) (coeffPS M))
    {x : ComplexSTF} (hx : ‖x‖ < r) :
    HasFDerivAt M.realize (ContinuousLinearMap.mul ℂ _ (D.realize x)) x := by
  have hx' : x ∈ Metric.ball (0 : ComplexSTF) r := by simpa using hx
  have hx₀ := (term_abs hr M hx.le).of_norm
  have h := hasFDerivAt_tsum_of_isPreconnected
    (f := fun n y => term M y (n+1))
    (f' := fun n y => ContinuousLinearMap.mul ℂ _ (term D y n))
    (summable_norm D) (Metric.isOpen_ball (x := (0:ComplexSTF)) (ε := r))
    (convex_ball _ _).isPreconnected
    (fun n y _ => term_derivative hD n y)
    (fun n y hy => term_derivative_bound hr n (by simpa using (Metric.mem_ball.mp hy).le))
    hx' ((summable_nat_add_iff 1).mpr hx₀) hx'
  rw [← (ContinuousLinearMap.mul ℂ ComplexSTF).map_tsum (term_abs hr D hx.le).of_norm] at h
  refine (h.const_add (includeReal (cf M 0))).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
  have hy' : ‖y‖ ≤ r := by simpa using (Metric.mem_ball.mp hy).le
  rw [realize,(term_abs hr M hy').of_norm.tsum_eq_zero_add]
  simp [term]

lemma primitive_derivative (hr : 0 < r) (u : SeriesL1 STFAlg r)
    {x : ComplexSTF} (hx : ‖x‖ < r) :
    HasFDerivAt (realize (integS u)) (ContinuousLinearMap.mul ℂ _ (realize u x)) x :=
  realization_derivative hr (derivative_coeffPS_integS hr.ne' u).symm hx

end SeriesL1

end StationaryEnds
