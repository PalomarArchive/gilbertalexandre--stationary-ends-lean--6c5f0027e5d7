module

public import StationaryEnds.RiemannianAppendix.EnergyDensity
public import StationaryEnds.RiemannianAppendix.EnergyParameter

/-!
# The segment action and its first two derivatives

For piecewise C¹ variations it suffices to differentiate separately on
the two parameter intervals, retaining the boundary terms at the join.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)
abbrev Integrand := E3 → E3 → E3 → E3 → ℝ

def Regular (F : Integrand) : Prop :=
  Continuous (fun p : E3 × E3 × E3 × E3 => F p.1 p.2.1 p.2.2.1 p.2.2.2)

def kinetic (g : E3 → Bil3) : Integrand := fun x u _ _ => energy g x u

include C in
theorem kinetic_regular : Regular (kinetic g) := by
  unfold Regular kinetic energy
  have hg := C.smooth.continuous
  fun_prop

theorem first_regular : Regular C.first := by
  unfold Regular first
  have hg := C.smooth.continuous
  let Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3 := C.Γ
  have hΓ : Continuous Γ := C.smoothΓ.continuous
  change Continuous (fun p : E3 × E3 × E3 × E3 => g p.1 p.2.1 (p.2.2.2 + Γ p.1 p.2.2.1 p.2.1))
  fun_prop

theorem second_regular : Regular C.second := by
  unfold Regular second
  have hg := C.smooth.continuous
  let Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3 := C.Γ
  have hΓ : Continuous Γ := C.smoothΓ.continuous
  have hΓ' : Continuous (fun p : E3 × E3 => fderiv ℝ Γ p.1 p.2) :=
    C.smoothΓ.continuous_fderiv_apply (by simp)
  have hc₁ : Continuous (fun p : E3 × E3 × E3 × E3 => fderiv ℝ Γ p.1 p.2.2.1) :=
    hΓ'.comp (continuous_fst.prodMk continuous_snd.snd.fst)
  rw [show C.Γ = Γ from rfl]
  fun_prop

theorem index_regular : Regular C.indexDensity := by
  unfold Regular indexDensity curvature
  have hg := C.smooth.continuous
  let Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3 := C.Γ
  have hΓ : Continuous Γ := C.smoothΓ.continuous
  have hΓ' : Continuous (fun p : E3 × E3 => fderiv ℝ Γ p.1 p.2) :=
    C.smoothΓ.continuous_fderiv_apply (by simp)
  have hc₁ : Continuous (fun p : E3 × E3 × E3 × E3 => fderiv ℝ Γ p.1 p.2.2.1) :=
    hΓ'.comp (continuous_fst.prodMk continuous_snd.snd.fst)
  have hc₂ : Continuous (fun p : E3 × E3 × E3 × E3 => fderiv ℝ Γ p.1 p.2.1) :=
    hΓ'.comp (continuous_fst.prodMk continuous_snd.fst)
  rw [show C.Γ = Γ from rfl]
  fun_prop

def varied (F : Integrand) (q u v w : ℝ → E3) (r t : ℝ) :=
  F (q t + r • v t) (u t + r • w t) (v t) (w t)

def action (F : Integrand) (a b : ℝ) (q u v w : ℝ → E3) (r : ℝ) :=
  ∫ t in a..b, varied F q u v w r t

variable {a b : ℝ} {q u v w : ℝ → E3} {F : Integrand}

theorem Regular.joint (h : Regular F) (hq : IndexForm.Admissible a b q u)
    (hv : IndexForm.Admissible a b v w) :
    ContinuousOn (Function.uncurry (varied F q u v w)) (univ ×ˢ Icc a b) := by
  have hq' : ContinuousOn q (Icc a b) := fun t ht =>
    (hq.1 t ht).continuousAt.continuousWithinAt
  have hv' : ContinuousOn v (Icc a b) := fun t ht =>
    (hv.1 t ht).continuousAt.continuousWithinAt
  let P (z : ℝ × ℝ) :=
    (q z.2 + z.1 • v z.2, u z.2 + z.1 • w z.2,v z.2,w z.2)
  have hs : MapsTo Prod.snd (univ ×ˢ Icc a b : Set (ℝ × ℝ)) (Icc a b) :=
    fun _ hz => hz.2
  have hc : ContinuousOn P (univ ×ˢ Icc a b) := by
    have hc₁ := hq'.comp continuous_snd.continuousOn hs
    have hc₂ := hq.2.comp continuous_snd.continuousOn hs
    have hc₃ := hv'.comp continuous_snd.continuousOn hs
    have hc₄ := hv.2.comp continuous_snd.continuousOn hs
    exact (hc₁.add (continuous_fst.continuousOn.smul hc₃)).prodMk
      ((hc₂.add (continuous_fst.continuousOn.smul hc₄)).prodMk (hc₃.prodMk hc₄))
  exact Continuous.comp_continuousOn h hc

theorem Regular.integrable (h : Regular F) (hab : a ≤ b) (hq : IndexForm.Admissible a b q u)
    (hv : IndexForm.Admissible a b v w) :
    IntervalIntegrable (fun t => F (q t) (u t) (v t) (w t)) volume a b := by
  have hc := (IndexForm.slice (h.joint hq hv) 0).intervalIntegrable_of_Icc (μ := volume) hab
  unfold varied at hc
  simpa only [zero_smul,add_zero] using hc

theorem action_zero (F : Integrand) :
    action F a b q u v w 0 = ∫ t in a..b, F (q t) (u t) (v t) (w t) := by
  simp [action,varied]

namespace Geodesic
variable {C} (h : C.Geodesic a b q u) (hv : IndexForm.Admissible a b v w)
include h hv

theorem first_deriv (hab : a ≤ b) (r : ℝ) :
    HasDerivAt (action (kinetic g) a b q u v w) (action C.first a b q u v w r) r :=
  IndexForm.parametric hab ((C.kinetic_regular).joint h.admissible hv)
    (C.first_regular.joint h.admissible hv)
    (fun x t _ => C.first_variation (q t) (u t) (v t) (w t) x) r

theorem second_deriv (hab : a ≤ b) (r : ℝ) :
    HasDerivAt (action C.first a b q u v w) (action C.second a b q u v w r) r :=
  IndexForm.parametric hab (C.first_regular.joint h.admissible hv)
    (C.second_regular.joint h.admissible hv)
    (fun x t _ => C.second_variation (q t) (u t) (v t) (w t) x) r

theorem first_boundary (hab : a ≤ b) :
    action C.first a b q u v w 0 = g (q b) (u b) (v b) - g (q a) (u a) (v a) := by
  rw [action_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (q t) (u t) (v t))
    (by
      rw [uIcc_of_le hab]
      exact fun t ht => h.linear_boundary ht (hv.1 t ht))
    (C.first_regular.integrable hab h.admissible hv)

theorem second_boundary (hab : a ≤ b) :
    action C.second a b q u v w 0 - action C.indexDensity a b q u v w 0 =
      C.correction (q b) (u b) (v b) - C.correction (q a) (u a) (v a) := by
  have hi := C.second_regular.integrable hab h.admissible hv
  have hj := C.index_regular.integrable hab h.admissible hv
  rw [action_zero,action_zero,← intervalIntegral.integral_sub hi hj]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => C.correction (q t) (u t) (v t))
    (by
      rw [uIcc_of_le hab]
      exact fun t ht => h.quadratic_boundary ht (hv.1 t ht))
    (hi.sub hj)

end Geodesic
end MetricConnection
end StationaryEnds.RiemannianAppendix
