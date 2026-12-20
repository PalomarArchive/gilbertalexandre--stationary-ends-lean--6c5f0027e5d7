module

public import StationaryEnds.RiemannianAppendix.SpinEstimate

/-!
# Geodesic curvature estimates along a transverse level intersection
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

open Blowdown MetricConnection

variable {g : E3 → Bil3}

theorem derivative_bound (C : MetricConnection g) {u : E3 → ℝ} {x P : E3}
    (hP : g x P P = 1) :
    |fderiv ℝ u x P| ≤ √(C.gradientSq u x) := by
  apply Real.abs_le_sqrt
  simpa only [C.gradient_pair,hP,mul_one,C.gradientPair_self] using
    C.cauchy x (C.gradient u x) P

private theorem resolution (C : MetricConnection g) {x M P K : E3}
    (hM : g x M M = 1) (hP : g x P P = 1) (hK : g x K K = 1)
    (hPM : g x P M = 0) (hKM : g x K M = 0) (hKP : g x K P = 0) (A : E3) :
    A = g x M A • M + g x P A • P + g x K A • K := by
  let W : E3 →L[ℝ] E3 := (EuclideanSpace.proj 0).smulRight M +
    (EuclideanSpace.proj 1).smulRight P + (EuclideanSpace.proj 2).smulRight K
  have ho : OrthonormalAt (g x) W := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    change g x (W u) (W v) = ⟪u,v⟫
    simp [W,dot,map_add,map_smul,hM,hP,hK,hPM,hKM,hKP,
      C.symm x M P,C.symm x M K,C.symm x P K]
    ring
  simpa [Fin.sum_univ_three,W,axes] using (frame_resolution ho A).symm

private theorem rotation_unit (C : MetricConnection g) {x M P K N : E3}
    (hM : g x M M = 1) (hP : g x P P = 1) (hK : g x K K = 1)
    (hPM : g x P M = 0) (hKM : g x K M = 0) (hKP : g x K P = 0)
    (hN : g x N N = 1) (hNM : g x N M = 0) :
    let V := g x N K • P - g x N P • K
    g x V V = 1 := by
  have hh := congrArg (g x N) (resolution C hM hP hK hPM hKM hKP N)
  simp only [map_add,map_smul,smul_eq_mul,hN,hNM,mul_zero,zero_add,C.symm x P N,
    C.symm x K N] at hh
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hP,hK,
    C.symm x P K,hKP]
  linarith

/-- The determinant of the two normal equations controls the component
of the acceleration in any unit direction perpendicular to the tangent. -/
theorem geodesic_cost (C : MetricConnection g) {u k : E3 → ℝ} {x M P N A : E3}
    (hM : g x M M = 1) (huM : fderiv ℝ u x M = 0) (hkM : fderiv ℝ k x M = 0)
    (hk : fderiv ℝ k x ≠ 0)
    (huA : fderiv ℝ u x A = -C.hessian u x M M)
    (hkA : fderiv ℝ k x A = -C.hessian k x M M)
    (hP : g x P P = 1) (hPM : g x P M = 0) (hkP : fderiv ℝ k x P = 0)
    (hN : g x N N = 1) (hNM : g x N M = 0) :
    |fderiv ℝ u x P| * |g x N A| ≤ boundaryCost C u k x M := by
  let K := C.axis k x 2
  have hK : g x K K = 1 := by simp [K,C.axis_pair]
  have hpos : 0 < C.gradientSq k x :=
    C.pos x _ (fun h => hk (by ext v; rw [← C.gradient_pair,h,map_zero]))
  have hp := sqrt_pos.mpr hpos
  have hpair (v : E3) : g x K v = fderiv ℝ k x v / √(C.gradientSq k x) := by
    rw [← C.gradient_pair,C.normal,map_smul,smul_apply,smul_eq_mul]
    exact (mul_div_cancel_left₀ _ hp.ne').symm
  have hKM : g x K M = 0 := by rw [hpair,hkM,zero_div]
  have hKP : g x K P = 0 := by rw [hpair,hkP,zero_div]
  let V := g x N K • P - g x N P • K
  have hv : g x V V = 1 := rotation_unit C hM hP hK hPM hKM hKP hN hNM
  have h₀ := resolution C hM hP hK hPM hKM hKP A
  have e₁ := congrArg (g x N) h₀
  have e₂ := congrArg (fderiv ℝ u x) h₀
  simp only [map_add,map_smul,smul_eq_mul,hNM,huM,mul_zero,zero_add] at e₁ e₂
  have ht : fderiv ℝ u x P * g x N A =
      fderiv ℝ u x A * g x N P + fderiv ℝ u x V * g x K A := by
    rw [e₁,e₂]
    simp only [V,map_sub,map_smul,smul_eq_mul]
    ring
  have hNP : |g x N P| ≤ 1 := by
    simpa [hN,hP] using Real.abs_le_sqrt (C.cauchy x N P)
  rw [← abs_mul,ht]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,huA,abs_neg,hpair,hkA,abs_div,abs_neg,abs_of_pos hp]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hNP)
    (mul_le_mul_of_nonneg_right (derivative_bound C hv) (by positivity))

end StationaryEnds.RiemannianAppendix.Cut.Spin
