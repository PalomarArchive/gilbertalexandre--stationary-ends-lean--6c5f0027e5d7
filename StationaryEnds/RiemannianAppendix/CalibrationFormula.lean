module

public import StationaryEnds.RiemannianAppendix.CalibrationGraph

/-!
# The endpoint-scaled kernel in a normal lift

Apply the two Jacobian formulas before taking derivatives. The
differential of the normal chart maps tangent vectors between the
charts. The local logarithm then identifies the endpoint with the
integration variable on one lifted disk.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown MetricConnection

namespace VariableKernel

variable {X : Type*} [MetricSpace X] {S : Set X} {Φ : E3 ≃ₜ X} {o p : X}
    {g : E3 → Bil3} {C : MetricConnection g} {ε δ D M R : ℝ} {x v : E3}
    {P : Endpoint C} {f : E3 → Circle}

open Kernel

variable {ψ : E3 → E3} {z : E3} (he : 0 < ε) (A : Transition P R (4*ε) ψ)

def velocity (A : Transition P R (4*ε) ψ) (x z : E3) := fderiv ℝ ψ x (A.τ (x,z))

def normalizedRadius (Φ : E3 ≃ₜ X) (o : X) (ψ : E3 → E3) (R : ℝ) (z : E3) :=
  dist (Φ (ψ z)) o / R

theorem linear_change {L : E3 →L[ℝ] E3} (hi : Function.Injective L) (f : E3 → ℝ) :
    (∫ v, f v) = ∫ w, |L.det| * f (L w) := by
  have hs : Function.Surjective L := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := L) (f' := fun _ => L) (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) hi.injOn f
  rwa [Set.image_univ,hs.range_eq,setIntegral_univ,setIntegral_univ] at h

theorem log_change (hx : x ∈ centers) (u : E3 → ℝ)
    (hz : ∀ v, (4*ε)^2 ≤ scaledPullback g R ψ x v v → u v = 0) :
    (∫ v, u v) = ∫ z in Kernel.region,
      (fderiv ℝ (fun z => A.τ (x,z)) z).det * u (A.τ (x,z)) := by
  have hv (v : E3) (hv : v ∉ (fun z => A.τ (x,z)) '' Kernel.region) : u v = 0 :=
    hz v (le_of_not_gt fun h => hv (A.covers x hx v h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hv,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
      (f' := fderiv ℝ (fun y => A.τ (x,y)))
      (fun z h => (A.diff hx z h).hasFDerivAt.hasFDerivWithinAt) (A.inj x hx)]
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz' => ?_
  rw [abs_of_nonneg (A.orient x hx z hz'),smul_eq_mul]

theorem norm_formula (C : MetricConnection g) (R : ℝ) (ψ : E3 → E3) (x v : E3) :
    scaledPullback g R ψ x v v = normAt g (ψ x,fderiv ℝ ψ x v)^2 / R^2 := by
  rw [scaledPullback_apply,tangent_sq C]
  ring

theorem density_formula (hR : 0 < R) (g : E3 → Bil3) (ψ : E3 → E3) (x : E3) :
    |(fderiv ℝ ψ x).det| * density (g (ψ x)) = R^3 * density (scaledPullback g R ψ x) :=
  (density_pull (g (ψ x)) hR (fderiv ℝ ψ x)).symm

theorem formula_at (hR : 0 < R) (hx : x ∈ centers) (hz : z ∈ Kernel.region)
    (hs : dist (Φ (ψ x)) o ≤ 2*R) (hr : R/2 ≤ dist (Φ (ψ z)) o) (b : ℝ) :
    (fderiv ℝ (fun y => A.τ (x,y)) z).det *
        (|(fderiv ℝ ψ x).det| * (b * weight he P Φ o (ψ x) (velocity A x z))) =
      R^3 * render he (A.parameters (x,z),normalizedRadius Φ o ψ R z,b) := by
  have hsc : scale P Φ o (ψ x) (velocity A x z) = dist (Φ (ψ z)) o := by
    rw [scale,velocity,A.lift x hx z hz,max_eq_left (by linarith)]
  have h₁ : g (ψ x) (velocity A x z) (velocity A x z) /
      scale P Φ o (ψ x) (velocity A x z) ^ 2 =
      scaledPullback g R ψ x (A.τ (x,z)) (A.τ (x,z)) / normalizedRadius Φ o ψ R z ^ 2 := by
    rw [hsc,velocity,normalizedRadius,scaledPullback_apply,div_pow]
    have hd : 0 < dist (Φ (ψ z)) o := by linarith
    field_simp
  simp only [weight,render,Transition.parameters,h₁]
  linear_combination (b * (fderiv ℝ (fun y => A.τ (x,y)) z).det *
    cutoff he (scaledPullback g R ψ x (A.τ (x,z)) (A.τ (x,z)) /
      normalizedRadius Φ o ψ R z ^ 2)) * density_formula hR g ψ x

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g) (hε : ε ≤ 1/4)

include h hε in
theorem formula (hR : 0 < R) (hx : x ∈ centers) (hr : 0 < dist (Φ (ψ x)) o)
    (hs : dist (Φ (ψ x)) o ≤ 2*R)
    (hz : ∀ z ∈ Kernel.region, R/2 ≤ dist (Φ (ψ z)) o) (H : E3 → ℝ) :
    (∫ v, H v * weight he P Φ o (ψ x) v) =
      R^3 * ∫ z in Kernel.region, render he
        (A.parameters (x,z),normalizedRadius Φ o ψ R z,H (velocity A x z)) := by
  rw [linear_change (A.full x hx),log_change A hx,← integral_const_mul]
  · refine setIntegral_congr_fun measurableSet_closedBall fun z he' => ?_
    exact formula_at he A hR hx he' hs (hz z he') _
  intro v hv
  have hw : weight he P Φ o (ψ x) (fderiv ℝ ψ x v) = 0 := by
    by_contra hn
    have hd : normAt g (ψ x,fderiv ℝ ψ x v) < 4*ε*R := by
      linarith [support he h hε hr hn,mul_le_mul_of_nonneg_left hs he.le]
    rw [norm_formula C,le_div_iff₀ (by positivity)] at hv
    exact (pow_lt_pow_left₀ hd (show 0 ≤ normAt g (ψ x,fderiv ℝ ψ x v) from
      Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)).not_ge
      (by rw [mul_pow]; exact hv)
  rw [hw,mul_zero,mul_zero]

include h hε in
theorem mass_formula (hR : 0 < R) (hx : x ∈ centers) (hr : 0 < dist (Φ (ψ x)) o)
    (hs : dist (Φ (ψ x)) o ≤ 2*R)
    (hz : ∀ z ∈ Kernel.region, R/2 ≤ dist (Φ (ψ z)) o) :
    mass he P Φ o (ψ x) / R^3 =
      ∫ z in Kernel.region, render he (A.parameters (x,z),normalizedRadius Φ o ψ R z,1) := by
  rw [div_eq_iff (pow_pos hR 3).ne',mul_comm]
  simpa only [mass,one_mul] using formula he A h hε hR hx hr hs hz (fun _ => 1)

include h hε in
theorem mean_formula (I : Increment P Φ S o δ M f) (hp : p ∈ S)
    (hR : 0 < R) (hx : x ∈ centers) (hr : 0 < dist (Φ (ψ x)) o)
    (hs : dist (Φ (ψ x)) o ≤ 2*R)
    (hz : ∀ z ∈ Kernel.region, R/2 ≤ dist (Φ (ψ z)) o)
    (hd : dist (Φ (ψ x)) p + 2*ε * dist (Φ (ψ x)) o < δ*dist p o)
    (c r : ℝ) (V : E3 → ℝ)
    (hv : ∀ z ∈ Kernel.region, c + I.w (ψ x,velocity A x z) = V z) :
    (c + mean he P Φ o I.w (ψ x))/r * (mass he P Φ o (ψ x)/R^3) =
      ∫ z in Kernel.region, render he (A.parameters (x,z),normalizedRadius Φ o ψ R z,V z/r) := by
  have hm := (mul_pos (lower_pos he) (pow_pos hr 3)).trans_le (mass_lower he h hε P hr)
  have hu := formula he A h hε hR hx hr hs hz (fun v => (c + I.w (ψ x,v))/r)
  have h₁ : (∫ v, (c + I.w (ψ x,v))/r * weight he P Φ o (ψ x) v) =
      (c * mass he P Φ o (ψ x) + numerator he P Φ o I.w (ψ x))/r := by
    rw [mass,numerator,← integral_const_mul,← integral_add
      ((weight_integrable he h hε P hr).const_mul c) (numerator_integrable he h hε I hp hr hd),
      ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  rw [h₁] at hu
  rw [mean,show (c + numerator he P Φ o I.w (ψ x)/mass he P Φ o (ψ x))/r *
      (mass he P Φ o (ψ x)/R^3) =
      ((c*mass he P Φ o (ψ x)+numerator he P Φ o I.w (ψ x))/r) / R^3 from by
        rw [div_mul_div_comm,add_mul,div_mul_cancel₀ _ hm.ne',div_div],hu,
    mul_div_cancel_left₀ _ (pow_pos hR 3).ne']
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz' => ?_
  rw [hv z hz']
end VariableKernel

end StationaryEnds.RiemannianAppendix.Cut.Calibration
