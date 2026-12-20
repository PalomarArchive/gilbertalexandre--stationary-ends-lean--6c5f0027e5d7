module

public import StationaryEnds.Completeness.ProductTransition

/-!
# Covariance of the affine equation

The differentiated metric pullback introduces the Hessian of the
coordinate change. Its mixed partials cancel against the derivative
of the moving test vector in the Euler equation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


open Spacetime

variable {B B' : Event → Bil} {H : Event → Event} {z : Event}
  {q u q' u' : ℝ → Event} {t : ℝ}

lemma pulls_derivative (h : ∀ᶠ y in 𝓝 z, Pulls B B' H y) (hs : ContDiffAt ℝ ∞ H z)
    (hb : ContDiffAt ℝ ∞ B z) (hb' : ContDiffAt ℝ ∞ B' (H z))
    (hsym : ∀ v w, B' (H z) v w = B' (H z) w v) (v w : Event) :
    fderiv ℝ B z w v v / 2 =
      fderiv ℝ B' (H z) (fderiv ℝ H z w) (fderiv ℝ H z v) (fderiv ℝ H z v) / 2 +
        B' (H z) (fderiv ℝ H z v) (fderiv ℝ (fderiv ℝ H) z v w) := by
  let p : ℝ → Event := fun r => z + r • w
  have h0 : p 0 = z := by simp [p]
  have hp : HasDerivAt p w 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  rw [← h0] at hb hb' hs
  have hd := ((hb.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp)
  have hH := ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp)
  have he := ((hb'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hH)
  have hdH := ((((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    ).comp_hasDerivAt 0 hp).clm_apply (hasDerivAt_const 0 v)
  have hl := (hd.clm_apply (hasDerivAt_const 0 v)).clm_apply (hasDerivAt_const 0 v)
  have hr := (he.clm_apply hdH).clm_apply hdH
  have heq := hl.unique (hr.congr_of_eventuallyEq (by
    rw [← h0] at h
    filter_upwards [hp.continuousAt.eventually h] with r hr'
    exact hr' _ _))
  simp only [Function.comp_apply,map_zero,add_zero,h0,add_apply] at heq
  have hh := hs.isSymmSndFDerivAt (by simp) w v
  rw [h0] at hh
  rw [hh,hsym (fderiv ℝ (fderiv ℝ H) z v w) _] at heq
  linarith

lemma affine_congr (h : AffineAt B q u t) (hb : B =ᶠ[𝓝 (q t)] B')
    (hq : q =ᶠ[𝓝 t] q') (hu : u =ᶠ[𝓝 t] u') : AffineAt B' q' u' t := by
  have ht := hu.self_of_nhds
  refine ⟨ht ▸ h.tangent.congr_of_eventuallyEq hq.symm,
    h.velocity.congr_of_eventuallyEq hu.symm,fun w => ?_⟩
  rw [← ht,← hq.self_of_nhds,← hb.fderiv_eq]
  apply (h.euler w).congr_of_eventuallyEq
  filter_upwards [hq,hu,h.tangent.continuousAt.eventually hb] with s hs hv hb'
  rw [← hs,← hv,hb']

def pushVelocity (H : Event → Event) (q u : ℝ → Event) (s : ℝ) :=
  fderiv ℝ H (q s) (u s)

set_option maxHeartbeats 600000 in
lemma push_affine (a : AffineAt B q u t)
    (h : ∀ᶠ y in 𝓝 (q t), Pulls B B' H y) (hs : ContDiffAt ℝ ∞ H (q t))
    (hb : ContDiffAt ℝ ∞ B (q t)) (hb' : ContDiffAt ℝ ∞ B' (H (q t)))
    (hsym : ∀ v w, B' (H (q t)) v w = B' (H (q t)) w v)
    (hi : Function.Surjective (fderiv ℝ H (q t))) :
    AffineAt B' (H ∘ q) (pushVelocity H q u) t := by
  have hx := ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t a.tangent)
  have hd := (((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    ).comp_hasDerivAt t a.tangent
  have hv := hd.clm_apply a.velocity.hasDerivAt
  refine ⟨hx,hv.differentiableAt,?_⟩
  intro w'
  obtain ⟨w,rfl⟩ := hi w'
  have hc := ((hb'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hx).clm_apply hv
  have hw := hd.clm_apply (hasDerivAt_const t w)
  have heq := (a.euler w).unique ((hc.clm_apply hw).congr_of_eventuallyEq (by
    filter_upwards [a.tangent.continuousAt.eventually h] with s hs'
    exact hs' _ _))
  have hh := hc.clm_apply (hasDerivAt_const t (fderiv ℝ H (q t) w))
  simp only [Function.comp_apply,map_zero,add_zero] at heq hh
  rw [pulls_derivative h hs hb hb' hsym] at heq
  simp only [pushVelocity, Function.comp_apply]
  rw [add_right_cancel heq]
  exact hh

end StationaryEnds.Completeness.Full
