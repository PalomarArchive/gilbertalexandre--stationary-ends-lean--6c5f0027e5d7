module

public import StationaryEnds.Completeness.StationarySpray

/-!
# Affine geodesics in the stationary product

The coordinate Euler–Lagrange equation for one half the metric
quadratic form is equivalent to the smooth affine geodesic spray.
Completeness quantifies over all initial events and velocities.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Spacetime

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open ContinuousLinearMap

variable {g : E3 → Bil3} {v : E3 → ℝ} {A : Form} (S : Field g v A)


variable {B : Event → Bil} {X U : ℝ → Event} {t : ℝ}

structure AffineAt (B : Event → Bil) (X U : ℝ → Event) (t : ℝ) : Prop where
  tangent : HasDerivAt X (U t) t
  velocity : DifferentiableAt ℝ U t
  euler : ∀ w : Event, HasDerivAt (fun s => B (X s) (U s) w)
    (fderiv ℝ B (X t) w (U t) (U t) / 2) t

def AffineComplete (B : Event → Bil) : Prop :=
  ∀ x u : Event, ∃ X U : ℝ → Event, X 0 = x ∧ U 0 = u ∧ ∀ t, AffineAt B X U t

theorem AffineAt.pairing (h : AffineAt B X U t) (hs : ContDiff ℝ ∞ B) :
    B (X t) (deriv U t) = force B (X t) (U t) := by
  have hb := ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h.tangent)
  apply ContinuousLinearMap.ext
  intro w
  have hd := ((hb.clm_apply h.velocity.hasDerivAt).clm_apply (hasDerivAt_const t w)).unique
    (h.euler w)
  simp only [Function.comp_apply,map_zero,add_zero,add_apply] at hd
  rw [force_apply]
  linarith

theorem AffineAt.spray_curve (h : AffineAt B X U t) (hs : ContDiff ℝ ∞ B)
    (hi : (B (X t)).IsInvertible) :
    HasDerivAt (fun s => (X s,U s)) (spray B (X t,U t)) t := by
  change HasDerivAt _ (U t,(B (X t)).inverse (force B (X t) (U t))) _
  rw [← h.pairing hs,hi.inverse_apply_self]
  exact h.tangent.prodMk h.velocity.hasDerivAt

theorem of_spray_curve {z : ℝ → State} (hz : HasDerivAt z (spray B (z t)) t)
    (hs : ContDiff ℝ ∞ B) (hi : (B (z t).1).IsInvertible) :
    AffineAt B (fun s => (z s).1) (fun s => (z s).2) t := by
  have hx := (fst ℝ Event Event).hasFDerivAt.comp_hasDerivAt t hz
  have hu := (snd ℝ Event Event).hasFDerivAt.comp_hasDerivAt t hz
  change HasDerivAt (fun s => (z s).1) (z t).2 t at hx
  change HasDerivAt (fun s => (z s).2) ((B (z t).1).inverse (force B (z t).1 (z t).2)) t at hu
  refine ⟨hx,hu.differentiableAt,fun w => ?_⟩
  have hb := (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hx
  have hh := (hb.clm_apply hu).clm_apply (hasDerivAt_const t w)
  simp only [Function.comp_apply,map_zero,add_zero,hi.self_apply_inverse,
    add_apply,force_apply] at hh
  convert hh using 1
  ring

end StationaryEnds.Completeness.Spacetime
