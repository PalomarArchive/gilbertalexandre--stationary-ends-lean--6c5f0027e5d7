module

public import StationaryEnds.RiemannianAppendix.BlowdownDivergence
public import StationaryEnds.RiemannianAppendix.OrbitLaplacian

/-!
# A bounded physical test for concentration of the Ernst energy

The multiplier −a/(a+V) is bounded independently of a>0. Its product
with the logarithmic lapse gradient detects the full energy wherever
V is comparable with a. The integration by parts takes place before
rescaling, with no convergence assumptions on the potentials.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open Evolutions MetricConnection Completion.Coupled.Ernst

variable {g : E3 → Bil3} (C : MetricConnection g) {x : E3}
  {v w f : E3 → ℝ} {a : ℝ}

def weight (a : ℝ) (v : E3 → ℝ) (x : E3) := -a / (a+v x)

def field (a : ℝ) (v : E3 → ℝ) (x : E3) :=
  weight a v x • C.gradient (logLapse v) x

lemma weight_abs (ha : 0 < a) (hv : 0 < v x) : |weight a v x| ≤ 1 := by
  rw [weight,abs_div,abs_neg,abs_of_pos ha,abs_of_pos (add_pos ha hv)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hv.le)

lemma weight_smooth (ha : 0 < a) (hp : 0 < v x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (weight a v) x :=
  contDiffAt_const.div (contDiffAt_const.add hv) (add_pos ha hp).ne'

lemma field_smooth (ha : 0 < a) (hp : 0 < v x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (field C a v) x :=
  (weight_smooth ha hp hv).smul (C.gradient_smooth (logLapse_smooth hv hp))

lemma weight_deriv (ha : 0 < a) (hp : 0 < v x) (hv : ContDiffAt ℝ ∞ v x) (z : E3) :
    fderiv ℝ (weight a v) x z = a * fderiv ℝ v x z / (a+v x)^2 := by
  have h := MetricConnection.along_at (hv.differentiableAt (by simp)) z
  have hn : a + v (x + (0:ℝ) • z) ≠ 0 := by simpa using (add_pos ha hp).ne'
  have h₁ := (hasDerivAt_const (0:ℝ) (-a)).div (h.const_add a) hn
  have h₂ := MetricConnection.along_at ((weight_smooth ha hp hv).differentiableAt (by simp)) z
  have hh := h₂.unique h₁
  simpa [weight] using hh

lemma lapse_gradient (hp : 0 < v x) (hv : ContDiffAt ℝ ∞ v x) :
    fderiv ℝ v x (C.gradient (logLapse v) x) = C.gradientSq v x / (2 * v x) := by
  rw [← C.gradient_pair,C.symm,C.gradient_pair,logLapse_deriv hv hp,C.gradientPair_self]

lemma div_field (ha : 0 < a)
    (h : ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y) :
    metricDiv C (field C a v) x =
      a * v x / (a+v x)^2 * C.ernstEnergy v w x +
      a^2 * C.gradientSq w x / ((a+v x)^2 * (2 * v x^2)) := by
  have hp := h.self_of_nhds.lapse
  have hv := h.self_of_nhds.norm
  unfold field
  rw [div_mul C ((weight_smooth ha hp hv).differentiableAt (by simp))
    ((C.gradient_smooth (logLapse_smooth hv hp)).differentiableAt (by simp)),
    weight_deriv ha hp hv,lapse_gradient C hp hv,weight,
    show metricDiv C (C.gradient (logLapse v)) x = _ from C.laplace_logLapse h,
    ernstEnergy]
  field_simp
  ring

theorem bound_field (ha : 0 < a)
    (h : ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y) :
    a * v x / (a+v x)^2 * C.ernstEnergy v w x ≤ metricDiv C (field C a v) x := by
  rw [div_field C ha h]
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (sq_nonneg _) (C.gradientSq_nonneg _ _)) (by positivity))

def tested (a : ℝ) (v f : E3 → ℝ) := f • field C a v

lemma tested_compact (v : E3 → ℝ) (a : ℝ) (hc : HasCompactSupport f) :
    HasCompactSupport (tested C a v f) :=
  hc.smul_right

lemma tested_outside (h : x ∉ tsupport f) (a : ℝ) (v : E3 → ℝ) :
    tested C a v f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_tsupport f |>.isOpen_compl |>.mem_nhds h] with y hy
  exact (show f y • field C a v y = 0 by rw [image_eq_zero_of_notMem_tsupport hy,zero_smul])

lemma tested_smooth (ha : 0 < a) (hf : ContDiff ℝ ∞ f)
    (h : ∀ x ∈ tsupport f, StationaryAt (chartMetric g) v w x) :
    ContDiff ℝ ∞ (tested C a v f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt.smul (field_smooth C ha (h x hx).lapse (h x hx).norm)
  exact contDiffAt_const.congr_of_eventuallyEq (tested_outside C hx _ _)

lemma tested_zero (h : x ∉ tsupport f) (a : ℝ) (v : E3 → ℝ) :
    metricDiv C (tested C a v f) x = 0 := by
  have he := tested_outside C h a v
  rw [metricDiv,covD,he.eq_of_nhds,he.fderiv_eq]
  simp

lemma field_flux (ha : 0 < a) {B : ℝ} (hB : 0 ≤ B)
    (h : StationaryAt (chartMetric g) v w x)
    (hr : C.ricci x (C.gradient f x) ≤ B^2) :
    |fderiv ℝ f x (field C a v x)| ≤ B := by
  have h₀ := (C.ricci_bound h (C.gradient f x)).trans hr
  have h₁ : |fderiv ℝ (logLapse v) x (C.gradient f x)| ≤ B :=
    (sq_le_sq₀ (abs_nonneg _) hB).mp (by rw [sq_abs]; nlinarith [sq_nonneg B])
  rw [field,map_smul,smul_eq_mul,abs_mul,← C.gradient_pair,C.symm,C.gradient_pair]
  exact (mul_le_mul_of_nonneg_right (weight_abs ha h.lapse) (abs_nonneg _)).trans
    (by rwa [one_mul])

theorem test_lower (ha : 0 < a) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y)
    (hf : ContDiff ℝ ∞ f) (hn : 0 ≤ f x)
    (hr : C.ricci x (C.gradient f x) ≤ B^2) :
    f x * (a * v x / (a+v x)^2 * C.ernstEnergy v w x) - B ≤
      metricDiv C (tested C a v f) x := by
  have hv := h.self_of_nhds
  rw [show tested C a v f = fun y => f y • field C a v y from rfl,
    div_mul C (hf.differentiable (by simp) x)
      ((field_smooth C ha hv.lapse hv.norm).differentiableAt (by simp)),sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left (bound_field C ha h) hn)
    (neg_le_of_abs_le (field_flux C ha hB hv hr))

end StationaryEnds.RiemannianAppendix.Blowdown
