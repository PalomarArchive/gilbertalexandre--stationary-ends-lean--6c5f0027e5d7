module

public import StationaryEnds.RiemannianAppendix.SpinRamp

/-!
# Local normal forms of the calibrated map

The support away from critical points carries the polar area term.
The complement carries at most a rank-one return, whose Jacobian
vanishes.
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

namespace Ramp

variable (R : Ramp) {s : ℝ}

/-- The moving axis is sampled only where the phase is regular. -/
def Forward (s : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ᶠ t in 𝓝 s, R.active t ∧ ∀ n, R.code t n = suspension (θ t) n) ∧
    (π/2) * deriv R.degree s = sin (θ s)^2 * deriv θ s

/-- A locally constant degree function and a suspended constant axis. -/
def Return (s : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ᶠ t in 𝓝 s, R.degree t = R.degree s ∧
      ∀ n, R.code t n = suspension (θ t) north)

lemma low_return (h : Int.fract s ≤ R.a) : R.Return s := by
  have hs : s - ⌊s⌋ < R.lo := by
    rw [Int.self_sub_floor]
    unfold lo
    linarith [R.width_pos]
  have hc : ContinuousAt (fun t => t - (⌊s⌋:ℝ)) s := by fun_prop
  refine ⟨fun _ => 0,contDiff_const,?_⟩
  filter_upwards [hc (gt_mem_nhds hs),R.degree_germ s] with t ht hg
  have h₀ := (R.degree_germ s).self_of_nhds
  exact ⟨by rw [hg.1,h₀.1,(R.early _ ht.le).1,(R.early _ hs.le).1],
    fun n => (hg.2 n).trans ((R.early _ ht.le).2 n)⟩

lemma high_return (h : R.mid ≤ Int.fract s) : R.Return s := by
  have hs : R.lo + R.width/4 < s - ⌊s⌋ := by
    rw [Int.self_sub_floor]
    exact R.low_mid.trans_le h
  have hc : ContinuousAt (fun t => t - (⌊s⌋:ℝ)) s := by fun_prop
  refine ⟨fun t => R.back (t-⌊s⌋),R.smooth_back.comp (by fun_prop),?_⟩
  filter_upwards [hc (lt_mem_nhds hs),R.degree_germ s] with t ht hg
  have h₀ := (R.degree_germ s).self_of_nhds
  exact ⟨by rw [hg.1,h₀.1,R.late_value _ ht.le,R.late_value _ hs.le],
    fun n => (hg.2 n).trans (R.raw_back _ ht.le n)⟩

lemma forward_case (h : R.a < Int.fract s) (h' : Int.fract s < R.mid) : R.Forward s := by
  have hs : R.a < s - ⌊s⌋ := by rw [Int.self_sub_floor]; exact h
  have hs' : s - ⌊s⌋ < R.mid := by rw [Int.self_sub_floor]; exact h'
  have hc : ContinuousAt (fun t => t - (⌊s⌋:ℝ)) s := by fun_prop
  refine ⟨fun t => R.forward (t-⌊s⌋),R.smooth_forward.comp (by fun_prop),?_,?_⟩
  · filter_upwards [hc (lt_mem_nhds hs),hc (gt_mem_nhds hs'),R.degree_germ s] with t hl hu hg
    change R.a < t - ⌊s⌋ at hl
    change t - ⌊s⌋ < R.mid at hu
    refine ⟨?_,fun n => (hg.2 n).trans (R.raw_forward _ hu.le n)⟩
    have h₀ : (⌊s⌋:ℝ) ≤ t := by linarith [R.lower]
    have hm : R.mid < R.b := by unfold mid; linarith [R.ordered]
    have ht : ⌊t⌋ = ⌊s⌋ := Int.floor_eq_iff.mpr ⟨h₀,by linarith [R.upper]⟩
    rw [active,← Int.self_sub_floor,ht]
    exact ⟨hl,hu.trans hm⟩
  have hd := (R.smooth_forward.differentiable (by simp) (s-⌊s⌋)).hasDerivAt
  have he : deriv (fun t => R.forward (t-⌊s⌋)) s = deriv R.forward (s-⌊s⌋) := by
    simpa [Function.comp_def] using (hd.comp s ((hasDerivAt_id' s).sub_const (⌊s⌋:ℝ))).deriv
  rw [he,R.degree_derivative,R.raw_derivative]

theorem cases (s : ℝ) : R.Forward s ∨ R.Return s := by
  rcases le_or_gt (Int.fract s) R.a with h|h
  · exact .inr (R.low_return h)
  rcases le_or_gt R.mid (Int.fract s) with h'|h'
  · exact .inr (R.high_return h')
  exact .inl (R.forward_case h h')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : E → E3} {f : E → ℝ} {x : E}

lemma code_smooth (hf : ContDiffAt ℝ 2 f x)
    (hn : R.active (f x) → ContDiffAt ℝ 2 n x) :
    ContDiffAt ℝ 2 (fun y => R.code (f y) (n y)) x := by
  rcases R.cases (f x) with ⟨θ,hθ,ha,_⟩ | ⟨θ,hθ,hr⟩
  · exact (suspension_smooth ((hθ.contDiffAt.of_le (by simp)).comp x hf)
      (hn ha.self_of_nhds.1)).congr_of_eventuallyEq
        ((hf.continuousAt.eventually ha).mono fun y h => h.2 (n y))
  exact (suspension_smooth ((hθ.contDiffAt.of_le (by simp)).comp x hf)
      (contDiffAt_const (c := north))).congr_of_eventuallyEq
        ((hf.continuousAt.eventually hr).mono fun y h => h.2 (n y))

lemma code_unit (s : ℝ) (v : E3) (hv : R.active s → ‖v‖ = 1) :
    Degree.unit (R.code s v) := by
  rcases R.cases s with ⟨θ,_,ha,_⟩ | ⟨θ,_,hr⟩
  · rw [ha.self_of_nhds.2]
    exact suspension_unit _ (hv ha.self_of_nhds.1)
  rw [hr.self_of_nhds.2]
  exact suspension_unit _ north_unit

lemma jac_germ {U V : E → Quat} (hu : U =ᶠ[𝓝 x] V) (u v w : E) :
    jacAt U x u v w = jacAt V x u v w := by
  rw [jacAt,jacAt,hu.self_of_nhds,hu.fderiv_eq]

lemma wedgeArea_comp {θ : ℝ → ℝ} (hf : DifferentiableAt ℝ f x)
    (ht : DifferentiableAt ℝ θ (f x)) (u v w : E) :
    wedgeArea (θ ∘ f) n x u v w = deriv θ (f x) * wedgeArea f n x u v w := by
  unfold wedgeArea
  rw [(ht.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  simp only [smul_apply,smul_eq_mul]
  ring

lemma return_zero (hr : R.Return s) : deriv R.degree s = 0 := by
  obtain ⟨θ,_,h⟩ := hr
  have he : R.degree =ᶠ[𝓝 s] fun _ => R.degree s := h.mono fun _ h => h.1
  rw [he.deriv_eq]
  simp

theorem code_jac (hf : DifferentiableAt ℝ f x)
    (hn : R.active (f x) → DifferentiableAt ℝ n x)
    (hu : R.active (f x) → ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (u v w : E) :
    jacAt (fun y => R.code (f y) (n y)) x u v w =
      (π/2) * wedgeArea (R.degree ∘ f) n x u v w := by
  have hd := R.degree_smooth.differentiable (by simp) (f x)
  rw [wedgeArea_comp hf hd]
  rcases R.cases (f x) with ⟨θ,hθ,ha,he⟩ | hr
  · have ht := hθ.differentiable (by simp) (f x)
    have hx := ha.self_of_nhds.1
    have hh : (fun y => R.code (f y) (n y)) =ᶠ[𝓝 x]
        fun y => suspension ((θ ∘ f) y) (n y) :=
      (hf.continuousAt.eventually ha).mono fun _ h => h.2 _
    rw [jac_germ hh,suspension_jac (ht.comp x hf) (hn hx) (hu hx),
      wedgeArea_comp hf ht,Function.comp_apply,← mul_assoc,← he]
    ring

  rw [R.return_zero hr,zero_mul,mul_zero]
  obtain ⟨θ,hθ,ha⟩ := hr
  have hh : (fun y => R.code (f y) (n y)) =ᶠ[𝓝 x]
      fun y => suspension ((θ ∘ f) y) north :=
    (hf.continuousAt.eventually ha).mono fun _ h => h.2 _
  rw [jac_germ hh,suspension_const north_unit
    ((hθ.differentiable (by simp) _).comp x hf)]

end Ramp

end Spin

end StationaryEnds.RiemannianAppendix.Cut
