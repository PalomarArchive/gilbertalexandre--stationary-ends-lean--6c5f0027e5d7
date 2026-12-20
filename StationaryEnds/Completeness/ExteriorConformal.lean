module

public import StationaryEnds.Completeness.ExteriorDistance

/-!
# Stationary completeness stated in exterior distance

The rest-space, orbit, and lapse-weighted exterior distance tests
are related under the spacetime vacuum equations outside a compact
set. The rescaled metric itself defines the distance in each case.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open Completion.Coupled.Ernst
variable {g : E3 → Bil3} {v ℓ : E3 → ℝ} {α : Coords → Coords} {p : ℝ}

def rescaledConnection (C : MetricConnection g)
    (hl : ContDiff ℝ ∞ ℓ) (p : ℝ) : MetricConnection (conformal g ℓ p) :=
  leviCivita (by
    rw [contDiff_clm_apply_iff]
    intro u
    rw [contDiff_clm_apply_iff]
    intro w
    exact ((Real.contDiff_exp.comp (contDiff_const.mul hl)).pow 2).mul
      ((C.smooth.clm_apply contDiff_const).clm_apply contDiff_const))
    (fun x a b => by simp only [conformal,smul_apply,C.symm x a b])
    (fun x a ha => mul_pos (sq_pos_of_pos (Real.exp_pos _)) (C.pos x a ha))

theorem exterior_weight (C : MetricConnection g) (hl : ContDiff ℝ ∞ ℓ) (p : ℝ) :
    Complete (conformal g ℓ p) ↔ ADM.CompleteTowardInfinity
      (fun x => exp (-p * ℓ x) ^ 2 • chartMetric g x) :=
  complete_iff_exterior (rescaledConnection C hl p)

lemma smooth_logLapse (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) :
    ContDiff ℝ ∞ (logLapse v) :=
  contDiff_iff_contDiffAt.mpr (fun x => logLapse_smooth hv.contDiffAt (hpos x))

theorem exterior_rest (C : MetricConnection g)
    (hr : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) :
    ADM.CompleteTowardInfinity (fun x => (v x)⁻¹ • chartMetric g x) ↔
      ADM.CompleteTowardInfinity (chartMetric g) := by
  have D := rescaledConnection C (smooth_logLapse hv hpos) 1
  rw [Completion.Geometry.rest_eq g hpos] at D
  exact (complete_iff_exterior D).symm.trans
    ((vacuum_rest_iff C hr hv.continuous hpos).trans (complete_iff_exterior C))

theorem exterior_rpow (C : MetricConnection g) (hv : ContDiff ℝ ∞ v)
    (hpos : ∀ x, 0 < v x) (p : ℝ) :
    Complete (conformal g (logLapse v) p) ↔ ADM.CompleteTowardInfinity
      (fun x => (v x)^(-p) • chartMetric g x) := by
  have he (x : E3) : (v x)^(-p) = exp (-p * logLapse v x) ^ 2 := by
    rw [Real.rpow_def_of_pos (hpos x),sq,← Real.exp_add,logLapse]
    congr 1
    ring
  simp_rw [he]
  exact exterior_weight C (smooth_logLapse hv hpos) p

theorem exterior_conformal (C : MetricConnection g)
    (hr : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) (hp : |p| < 2) :
    ADM.CompleteTowardInfinity (fun x => (v x)^(-p) • chartMetric g x) ↔
      ADM.CompleteTowardInfinity (chartMetric g) :=
  (exterior_rpow C hv hpos p).symm.trans
    ((vacuum_conformal_iff C hr hv.continuous hpos hp).trans (complete_iff_exterior C))

theorem exterior_endpoint (C : MetricConnection g)
    (hr : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) (hp : |p| ≤ 2)
    (hg : ADM.CompleteTowardInfinity (chartMetric g)) :
    ADM.CompleteTowardInfinity (fun x => (v x)^(-p) • chartMetric g x) :=
  (exterior_rpow C hv hpos p).mp (vacuum_conformal_endpoint C hr hv.continuous hpos hp
    ((complete_iff_exterior C).mpr hg))

end StationaryEnds.Completeness
