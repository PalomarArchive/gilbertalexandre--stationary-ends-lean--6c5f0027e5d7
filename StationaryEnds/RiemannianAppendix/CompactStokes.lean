module

public import StationaryEnds.RiemannianAppendix.PlanarPeriods

/-!
# Compactly supported Stokes identity for two closed one-forms

Use the three scalar integrations by parts for a cut-off two-form.
Symmetry of the two derivatives cancels all terms except the one
containing the differential of the cutoff. No regularity of either
one-form is needed away from the support.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Stokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E → E →L[ℝ] ℝ

def ClosedAt (A : Form E) (x : E) : Prop :=
  ContDiffAt ℝ 1 A x ∧ ∀ v w, fderiv ℝ A x v w = fderiv ℝ A x w v

def skew (a b : E →L[ℝ] ℝ) (v w : E) : ℝ := a v * b w - a w * b v

def triple (a b c : E →L[ℝ] ℝ) (u v w : E) : ℝ :=
  a u * skew b c v w + a v * skew b c w u + a w * skew b c u v

def flux (χ : E → ℝ) (A B : Form E) (v w x : E) := χ x * skew (A x) (B x) v w

variable {A B : Form E} {χ : E → ℝ}

theorem flux_support (hχ : HasCompactSupport χ) (A B : Form E) (v w : E) :
    HasCompactSupport (flux χ A B v w) :=
  hχ.mul_right (f' := fun x => skew (A x) (B x) v w)

theorem flux_eq_zero {x : E} (hx : x ∉ tsupport χ) (A B : Form E) (v w : E) :
    flux χ A B v w =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp [flux,hy]

theorem flux_smooth (hχ : ContDiff ℝ 1 χ)
    (hA : ∀ x ∈ tsupport χ, ClosedAt A x) (hB : ∀ x ∈ tsupport χ, ClosedAt B x)
    (v w : E) : ContDiff ℝ 1 (flux χ A B v w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ tsupport χ
  · have ha := (hA _ h).1
    have hb := (hB _ h).1
    unfold flux skew
    exact hχ.contDiffAt.mul (((ha.clm_apply contDiffAt_const).mul
      (hb.clm_apply contDiffAt_const)).sub ((ha.clm_apply contDiffAt_const).mul
      (hb.clm_apply contDiffAt_const)))
  exact contDiffAt_const.congr_of_eventuallyEq (flux_eq_zero h A B v w)

theorem eval_deriv {x : E} (ha : ClosedAt A x) (v : E) :
    HasFDerivAt (fun y => A y v) ((fderiv ℝ A x).flip v) x := by
  have hh := (ha.1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  simpa only [ContinuousLinearMap.comp_zero,zero_add] using hh

theorem flux_deriv {x : E} (hχ : ContDiff ℝ 1 χ) (ha : ClosedAt A x) (hb : ClosedAt B x)
    (u v w : E) :
    fderiv ℝ (flux χ A B v w) x u =
      fderiv ℝ χ x u * skew (A x) (B x) v w +
      χ x * (skew (fderiv ℝ A x u) (B x) v w + skew (A x) (fderiv ℝ B x u) v w) := by
  have hh := (hχ.differentiable one_ne_zero x).hasFDerivAt.mul
    (((eval_deriv ha v).mul (eval_deriv hb w)).sub ((eval_deriv ha w).mul (eval_deriv hb v)))
  unfold flux skew
  erw [hh.fderiv]
  simp only [Pi.mul_apply,Pi.sub_apply,add_apply,sub_apply,smul_apply,ContinuousLinearMap.flip_apply,smul_eq_mul]
  ring

theorem divergence (hχ : ContDiff ℝ 1 χ)
    (hA : ∀ x ∈ tsupport χ, ClosedAt A x) (hB : ∀ x ∈ tsupport χ, ClosedAt B x)
    (u v w x : E) :
    fderiv ℝ (flux χ A B v w) x u + fderiv ℝ (flux χ A B w u) x v +
      fderiv ℝ (flux χ A B u v) x w =
        triple (fderiv ℝ χ x) (A x) (B x) u v w := by
  by_cases h : x ∈ tsupport χ
  · have ha := hA _ h
    have hb := hB _ h
    simp only [flux_deriv hχ ha hb,triple,skew,ha.2 v u,ha.2 w u,ha.2 w v,
      hb.2 v u,hb.2 w u,hb.2 w v]
    ring
  simp [triple,fderiv_of_notMem_tsupport ℝ h,(flux_eq_zero h A B v w).fderiv_eq,
    (flux_eq_zero h A B w u).fderiv_eq,(flux_eq_zero h A B u v).fderiv_eq]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
theorem integrable_deriv {f : E → ℝ} (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (u : E) : Integrable (fun x => fderiv ℝ f x u) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (hc.fderiv ℝ).comp_left (g := fun a => a u) rfl

theorem scalar {f : E → ℝ} (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (u : E) : (∫ x, fderiv ℝ f x u ∂μ) = 0 := by
  have hi := integrable_deriv μ h hc u
  have hj := h.continuous.integrable_of_hasCompactSupport (μ := μ) hc
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
    (f := fun _ => (1:ℝ)) (g := f) (v := u)
    (by simp) (by simpa using hi) (by simpa using hj)
    (fun _ _ => differentiableAt_const _) (fun _ _ => h.differentiable one_ne_zero _)
  simpa using hh

theorem zero (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hA : ∀ x ∈ tsupport χ, ClosedAt A x) (hB : ∀ x ∈ tsupport χ, ClosedAt B x)
    (u v w : E) :
    (∫ x, triple (fderiv ℝ χ x) (A x) (B x) u v w ∂μ) = 0 := by
  have hi (a b c : E) := integrable_deriv μ (flux_smooth hχ hA hB b c)
    (flux_support hc A B b c) a
  have hz (a b c : E) := scalar μ (flux_smooth hχ hA hB b c) (flux_support hc A B b c) a
  simp_rw [← divergence hχ hA hB]
  erw [integral_add ((hi u v w).add (hi v w u)) (hi w u v),
    integral_add (hi _ _ _) (hi _ _ _),hz,hz,hz,zero_add,zero_add]

omit [FiniteDimensional ℝ E] in
theorem integrable (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hA : ∀ x ∈ tsupport χ, ClosedAt A x) (hB : ∀ x ∈ tsupport χ, ClosedAt B x)
    (u v w : E) :
    Integrable (fun x => triple (fderiv ℝ χ x) (A x) (B x) u v w) μ := by
  have hi (a b c : E) := integrable_deriv μ (flux_smooth hχ hA hB b c)
    (flux_support hc A B b c) a
  simp_rw [← divergence hχ hA hB]
  exact ((hi _ _ _).add (hi _ _ _)).add (hi _ _ _)

end Cut.Stokes

end StationaryEnds.RiemannianAppendix
