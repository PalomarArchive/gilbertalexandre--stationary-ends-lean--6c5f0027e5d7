module

public import StationaryEnds.RiemannianAppendix.BlowdownVolume

/-!
# From pullback convergence to the metric and volume tests

The distance estimate is by length of the image of a short straight
segment. The density estimate uses continuity at the flat metric and
the exact volume formula in the original coordinates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

def chord (u v : E3) (t : ℝ) := u + t • (v-u)

lemma chord_speed (u v : E3) (t : ℝ) : HasDerivAt (chord u v) (v-u) t := by
  have h := ((hasDerivAt_id' t).smul_const (v-u)).const_add u
  rw [one_smul] at h
  exact h

lemma chord_bound {u v : E3} (hl : 1/2 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) (hd : dist v u ≤ 1/10)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1/8 < ‖chord u v t‖ ∧ ‖chord u v t‖ < 16 := by
  have ht' : ‖chord u v t - u‖ ≤ 1/10 := by
    rw [chord, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hd
  have h := abs_le.mp ((abs_norm_sub_norm_le (chord u v t) u).trans ht')
  constructor <;> linarith

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {S ε : ℝ}

theorem quad_estimate {B : Bil3} (hB : ‖B - flatMetric‖ ≤ ε) (v : E3) :
    |B v v - ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2 := by
  have h₀ := ((B - flatMetric) v).le_opNorm v
  have h₁ := (B - flatMetric).le_opNorm v
  simp only [sub_apply,flatMetric_apply,real_inner_self_eq_norm_sq,Real.norm_eq_abs] at h₀
  rw [sq ‖v‖] at h₀ ⊢
  rw [← mul_assoc]
  exact h₀.trans (mul_le_mul_of_nonneg_right
    (h₁.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _))

lemma speed_bound {F : E3 → E3} {x : E3} (hS : 0 < S)
    (h : ‖scaledPullback g S F x - flatMetric‖ ≤ 1 / 1000) (w : E3) :
    √(g (F x) (fderiv ℝ F x w) (fderiv ℝ F x w)) ≤ (21 / 20) * S * ‖w‖ := by
  have hquad := (abs_le.mp (quad_estimate h w)).2
  rw [scaledPullback_apply] at hquad
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have he : (S ^ 2)⁻¹ * g (F x) (fderiv ℝ F x w) (fderiv ℝ F x w) ≤
      (21/20)^2 * ‖w‖^2 := by linarith [sq_nonneg ‖w‖]
  rw [inv_mul_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

theorem Physical.displacement (h : Physical μ Φ g) {γ : ℝ → E3}
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t) {C : ℝ}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, √(g (γ t) (deriv γ t) (deriv γ t)) ≤ C) :
    dist (Φ (γ 1)) (Φ (γ 0)) ≤ C := by
  have hc : ContinuousOn (fun t => √(g (γ t) (deriv γ t) (deriv γ t))) (Icc (0:ℝ) 1) := by
    intro t ht
    have hd : ContinuousAt (deriv γ) t :=
      ((hs t ht).continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := 1))
    have hg := h.smooth.continuous.continuousAt.comp (hs t ht).continuousAt
    exact ((hg.clm_apply hd).clm_apply hd).sqrt.continuousWithinAt
  refine (h.length γ hs).trans ?_
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (intervalIntegrable_const (c := C)) hb
  simpa using hh

theorem Physical.chord_bound (h : Physical μ Φ g) (hS : 0 < S)
    (e : ShellChart) (hs : ∀ u ∈ e.F.source, ContDiffAt ℝ ∞ e.F u)
    (hb : ∀ u ∈ e.F.source, ‖scaledPullback g S e.F u - flatMetric‖ ≤ 1 / 1000)
    (u v : E3) (hl : 1/2 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) (hd : dist v u ≤ 1/10) :
    dist (Φ (e.F v)) (Φ (e.F u)) ≤ (21/20) * S * dist v u := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : chord u v t ∈ e.F.source :=
    e.source _ (Blowdown.chord_bound hl hu hd ht).1 (Blowdown.chord_bound hl hu hd ht).2
  have hγ (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 (e.F ∘ chord u v) t :=
    ((hs _ (hp t ht)).of_le (by simp)).comp _ (by unfold chord; fun_prop)
  have h' := h.displacement hγ (C := (21 / 20) * S * dist v u) (by
    intro t ht
    have hf := (hs _ (hp t ht)).differentiableAt (by simp)
    rw [(hf.hasFDerivAt.comp_hasDerivAt t (chord_speed u v t)).deriv, dist_eq_norm]
    exact speed_bound hS (hb _ (hp t ht)) _)
  simpa [chord, add_comm u] using h'

theorem Physical.rescaled (h : Physical μ Φ g) (o : X) (hS : 0 < S)
    (e : ShellChart) (hs : ∀ u ∈ e.F.source, ContDiffAt ℝ ∞ e.F u)
    (hr : e.Radial (fun x => dist (Φ x) o) S ε)
    (hc : ContinuousOn (scaledPullback g S e.F) e.F.source)
    (hb : ∀ u ∈ e.F.source, ‖scaledPullback g S e.F u - flatMetric‖ ≤ 1 / 1000)
    (hd : ∀ u ∈ e.F.source, 9/10 ≤ density (scaledPullback g S e.F u)) :
    RescaledShell μ Φ o S ε e := by
  refine ⟨hr,h.chord_bound hS e hs hb,fun u => S^3 * density (scaledPullback g S e.F u),
    continuousOn_const.mul (density_continuous.comp_continuousOn hc),?_,?_⟩
  · intro u hu
    rw [mul_comm (9/10)]
    exact mul_le_mul_of_nonneg_left (hd u hu) (by positivity)
  · intro K hK hk
    exact h.volume_pull hS e.F hs hK hk

theorem smooth_pullback (hg : ContDiff ℝ ∞ g)
    {F : E3 → E3} {x : E3} (hF : ContDiffAt ℝ ∞ F x) :
    ContDiffAt ℝ ∞ (scaledPullback g S F) x := by
  let rev : Bil3 ≃ₗᵢ[ℝ] Bil3 := ContinuousLinearMap.flipₗᵢ ℝ E3 E3 ℝ
  have hr : ContDiff ℝ ∞ rev := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Bil3) (F := Bil3)
      (n := ∞) rev.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) x := hF.fderiv_right (by simp)
  have hc := (hg.contDiffAt.comp x hF).clm_comp hd
  have hc' := (hr.contDiffAt.comp x hc).clm_comp hd
  exact (hr.contDiffAt.comp x hc').const_smul (S^2)⁻¹

end StationaryEnds.RiemannianAppendix.Blowdown
