module

public import StationaryEnds.RiemannianAppendix.SpinMeeting

/-!
# Exact angular terms on a period square
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


namespace Ramp

variable (R : Ramp) {F θ : Plane → ℝ} {a b : ℤ}

open PeriodicLift

private theorem exact_flux_smooth (hF : PeriodicLift F a b)
    (h : ∀ z, R.active (F z) → ContDiffAt ℝ 1 θ z) (v : Plane) :
    ContDiff ℝ 1 (flux θ (R.degree ∘ F) v) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  rcases R.support (hF.smooth.continuous.continuousAt (x := z)) with ha|he
  · have hd := (periodic_degree R hF).smooth.fderiv_right (m := 1) (by norm_num)
    exact (h z ha).mul (hd.contDiffAt.clm_apply contDiffAt_const)
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [he] with w hw
  simp [flux,hw]

private theorem exact_divergence (hF : PeriodicLift F a b)
    (h : ∀ z, R.active (F z) → ContDiffAt ℝ 1 θ z) (z : Plane) :
    fderiv ℝ (-flux θ (R.degree ∘ F) (0,1)) z (1,0) +
      fderiv ℝ (flux θ (R.degree ∘ F) (1,0)) z (0,1) =
        Cut.wedge (R.degree ∘ F) θ z := by
  rcases R.support (hF.smooth.continuous.continuousAt (x := z)) with ha|he
  · let G := R.degree ∘ F
    have hg : ContDiff ℝ 2 G := (periodic_degree R hF).smooth
    have hd (v : Plane) :
        HasFDerivAt (flux θ G v)
          (θ z • (fderiv ℝ (fderiv ℝ G) z).flip v + (fderiv ℝ G z v) • fderiv ℝ θ z) z := by
      have hc := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z)
      have hh := ((h z ha).differentiableAt one_ne_zero).hasFDerivAt.mul
        (hc.hasFDerivAt.clm_apply (hasFDerivAt_const v z))
      simpa only [ContinuousLinearMap.comp_zero,zero_add] using! hh
    have hs := (hg.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
    rw [fderiv_neg,(hd _).fderiv,(hd _).fderiv]
    simp only [add_apply,neg_apply,
      smul_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,
      Cut.wedge,hs.eq (1,0) (0,1),G]
    ring
  have hz (v : Plane) : flux θ (R.degree ∘ F) v =ᶠ[𝓝 z] Function.const Plane (0:ℝ) := by
    filter_upwards [he] with w hw
    simp [flux,hw]
  rw [fderiv_neg,(hz _).fderiv_eq,(hz _).fderiv_eq,fderiv_const]
  simp [Cut.wedge,he.self_of_nhds]

theorem exact_continuous (hF : PeriodicLift F a b)
    (h : ∀ z, R.active (F z) → ContDiffAt ℝ 1 θ z) :
    Continuous (Cut.wedge (R.degree ∘ F) θ) := by
  rw [← funext (R.exact_divergence hF h)]
  exact (((R.exact_flux_smooth hF h _).neg.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).add (((R.exact_flux_smooth hF h _).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)

private theorem exact_pair (hF : PeriodicLift F a b) (hθ : TorusMap θ)
    (h : ∀ z, R.active (F z) → ContDiffAt ℝ 1 θ z) :
    IntegrableOn (Cut.wedge (R.degree ∘ F) θ) square ∧
      (∫ z in square, Cut.wedge (R.degree ∘ F) θ z) = 0 := by
  have hi : IntegrableOn (Cut.wedge (R.degree ∘ F) θ) square :=
    (R.exact_continuous hF h).integrableOn_Icc
  refine ⟨hi,?_⟩
  let V := -flux θ (R.degree ∘ F) (0,1)
  let W := flux θ (R.degree ∘ F) (1,0)
  have hV : Differentiable ℝ V :=
    (R.exact_flux_smooth hF h _).neg.differentiable one_ne_zero
  have hW : Differentiable ℝ W :=
    (R.exact_flux_smooth hF h _).differentiable one_ne_zero
  have e : (fun z => fderiv ℝ V z (1,0) + fderiv ℝ W z (0,1)) =
      Cut.wedge (R.degree ∘ F) θ := funext (R.exact_divergence hF h)
  have ht := integral_divergence_prod_Icc_of_hasFDerivAt_of_le V W (fderiv ℝ V) (fderiv ℝ W)
    (0,0) (1,1) ⟨zero_le_one,zero_le_one⟩ hV.continuous.continuousOn
    hW.continuous.continuousOn (fun z _ => (hV z).hasFDerivAt) (fun z _ => (hW z).hasFDerivAt)
    (by rw [e]; exact hi)
  have hp : Function.Periodic V (1,0) := by
    intro z
    simp only [V,Pi.neg_apply,flux,hθ.1 z,derivative_shift (periodic_degree R hF).first z]
  have hq : Function.Periodic W (0,1) := by
    intro z
    simp only [W,flux,hθ.2 z,derivative_shift (periodic_degree R hF).second z]
  have h₁ (t : ℝ) : V (1,t) = V (0,t) := by simpa using hp (0,t)
  have h₂ (t : ℝ) : W (t,1) = W (t,0) := by simpa using hq (t,0)
  rw [e] at ht
  simpa [square,h₁,h₂] using! ht

theorem exact_integrable (hF : PeriodicLift F a b) (hθ : TorusMap θ)
    (h : ∀ z, R.active (F z) → ContDiffAt ℝ 1 θ z) :
    IntegrableOn (Cut.wedge (R.degree ∘ F) θ) square :=
  (R.exact_pair hF hθ h).1

theorem exact_integral (hF : PeriodicLift F a b) (hθ : TorusMap θ)
    (h : ∀ z, R.active (F z) → ContDiffAt ℝ 1 θ z) :
    (∫ z in square, Cut.wedge (R.degree ∘ F) θ z) = 0 :=
  (R.exact_pair hF hθ h).2

end Ramp

end StationaryEnds.RiemannianAppendix.Cut.Spin
