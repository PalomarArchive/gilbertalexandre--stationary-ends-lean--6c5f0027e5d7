module

public import StationaryEnds.RiemannianAppendix.SpinMeeting
public import StationaryEnds.RiemannianAppendix.SpinCorrection
public import StationaryEnds.RiemannianAppendix.SpinCritical

/-!
# The phase on the physical domain

Resolve circle values on small neighborhoods. The suspended map and
its volume form are independent of the choice of lift.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Degree hiding triple det3
open Surface

variable {S : Set E3} {R : Ramp} {f : E3 → ℝ} {D : Stokes.Form E3} {n : E3 → E3}

structure Axis (S : Set E3) (R : Ramp) (f : E3 → ℝ) (n : E3 → E3) : Prop where
  smooth : ∀ x ∈ S, R.active (f x) → ContDiffAt ℝ 2 n x
  unit : ∀ x ∈ S, R.active (f x) → ∀ᶠ y in 𝓝 x, ‖n y‖ = 1

def Ramp.sectionMap (R : Ramp) (f : E3 → ℝ) (n : E3 → E3) (x : E3) :=
  R.code (f x) (n x)

def Ramp.bulk (R : Ramp) (f : E3 → ℝ) (n : E3 → E3) (x : E3) :=
  (2/π) * chartJac3 (R.sectionMap f n) x

lemma int_shift_of_circle {s t : ℝ} (h : (s : Circle) = (t : Circle)) :
    ∃ k : ℤ, s = t + k := by
  have h₀ : ((s-t : ℝ) : Circle) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h₀
  have he : (k:ℝ) = s - t := by simpa using hk
  exact ⟨k,by linarith⟩

lemma Ramp.active_of_circle (R : Ramp) {s t : ℝ} (h : (s : Circle) = (t : Circle)) :
    R.active s ↔ R.active t := by
  obtain ⟨k,rfl⟩ := int_shift_of_circle h
  exact R.active_shift _ _

lemma Ramp.code_of_circle (R : Ramp) {s t : ℝ} (h : (s : Circle) = (t : Circle)) (v : E3) :
    R.code s v = R.code t v := by
  obtain ⟨k,rfl⟩ := int_shift_of_circle h
  exact R.code_shift _ _ _

lemma Ramp.deriv_of_circle (R : Ramp) {s t : ℝ} (h : (s : Circle) = (t : Circle)) :
    deriv R.degree s = deriv R.degree t := by
  obtain ⟨k,rfl⟩ := int_shift_of_circle h
  simp [R.degree_derivative]

lemma Axis.section_smooth (h : Axis S R f n) (hf : SmoothPhase S f D)
    (x : E3) (hx : x ∈ S) : ContDiffAt ℝ 2 (R.sectionMap f n) x := by
  obtain ⟨u,hu,he⟩ := hf x hx
  have hh := R.code_smooth (hu.of_le (by simp)) (n := n)
    (fun ha => h.smooth _ hx ((R.active_of_circle he.self_of_nhds.1).mpr ha))
  exact hh.congr_of_eventuallyEq (he.mono fun _ h => R.code_of_circle h.1 _)

lemma Axis.section_unit (h : Axis S R f n) (hf : SmoothPhase S f D)
    (x : E3) (hx : x ∈ S) : ∀ᶠ y in 𝓝 x, Degree.unit (R.sectionMap f n y) := by
  obtain ⟨u,hu,he⟩ := hf x hx
  rcases R.cases (u x) with ⟨_,_,ha,_⟩ | ⟨θ,_,ht⟩
  · have hh := h.unit _ hx ((R.active_of_circle he.self_of_nhds.1).mpr ha.self_of_nhds.1)
    exact hh.mono fun y hy => R.code_unit _ _ fun _ => hy
  filter_upwards [he,hu.continuousAt.eventually ht] with y hy hh
  rw [Ramp.sectionMap,R.code_of_circle hy.1,hh.2]
  exact suspension_unit _ north_unit

def Ramp.weight (R : Ramp) (f : E3 → ℝ) (D : Stokes.Form E3) (x : E3) :=
  deriv R.degree (f x) • D x

lemma Ramp.weight_germ {x : E3} {u : E3 → ℝ} (R : Ramp) (hu : ContDiffAt ℝ ∞ u x)
    (he : ∀ᶠ y in 𝓝 x, (f y : Circle) = (u y : Circle) ∧ fderiv ℝ u y = D y) :
    R.weight f D =ᶠ[𝓝 x] fderiv ℝ (R.degree ∘ u) := by
  have hd := (hu.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [he,hd] with y hy hd
  have ht := (R.degree_smooth.differentiable (by simp) (u y)).hasDerivAt
  rw [weight,R.deriv_of_circle hy.1,← hy.2,
    (ht.comp_hasFDerivAt y (hd.differentiableAt (by simp)).hasFDerivAt).fderiv]

lemma Axis.bulk_germ (h : Axis S R f n) {x : E3} (hx : x ∈ S)
    {u : E3 → ℝ} (hu : DifferentiableAt ℝ u x)
    (he : ∀ᶠ y in 𝓝 x, (f y : Circle) = (u y : Circle)) :
    R.bulk f n x = wedgeArea (R.degree ∘ u) n x (ev 0) (ev 1) (ev 2) := by
  have hh : R.sectionMap f n =ᶠ[𝓝 x] fun y => R.code (u y) (n y) :=
    he.mono fun _ h => R.code_of_circle h _
  have ha := (R.active_of_circle he.self_of_nhds).mpr
  change 2/π * jacAt (R.sectionMap f n) x (ev 0) (ev 1) (ev 2) = _
  rw [Ramp.jac_germ hh,R.code_jac hu
    (fun t => (h.smooth x hx (ha t)).differentiableAt (by norm_num))
      (fun t => h.unit x hx (ha t)),← mul_assoc]
  field_simp

lemma Ramp.integral_bulk (R : Ramp) (S : Set E3) (f : E3 → ℝ) (n : E3 → E3) :
    (∫ x in S, chartJac3 (R.sectionMap f n) x) = (π/2) * ∫ x in S, R.bulk f n x := by
  unfold bulk
  rw [integral_const_mul,← mul_assoc]
  field_simp

lemma Axis.bulk_integrable (h : Axis S R f n) (hf : SmoothPhase S f D)
    (hS : IsCompact S) : IntegrableOn (R.bulk f n) S := by
  have hc : ContinuousOn (R.bulk f n) S := fun x hx =>
    (continuousAt_const.mul (chartJac3_cont
      ((h.section_smooth hf x hx).of_le (by norm_num)))).continuousWithinAt
  exact hc.integrableOn_compact hS

end Spin

end StationaryEnds.RiemannianAppendix.Cut
