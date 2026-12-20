module

public import StationaryEnds.RiemannianAppendix.SlabIntegration
public import StationaryEnds.RiemannianAppendix.CalibrationTubeMass

/-!
# Two-sided weighted comparison of slab volume and face area
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X} {d : ℝ}

variable (F : GradientFlow C Φ T)

namespace FaceAtlas

open Calibration

variable {L : ℝ} (A : FaceAtlas Φ P)
  (hR : 0 < R) (hw : 0 < w) (hD : 0 < D) (hL : 0 < L)
  (B : Collars μ T L) (hJ : B.J = F.J)

include hR hw hD hL hJ

theorem avg_bounds (hd : 0 ≤ d) (ht : d ≤ width w)
    {x : X} (hx : x ∈ frontier T.core) :
    2*d*volumeDensity D w L ≤ F.avg d x ∧ F.avg d x ≤ tubeFactor D w L := by
  let I := Icc (-d) d
  let M := cost D w * exp (divBound D w L * width w)
  have hM : 0 ≤ M := mul_nonneg (cost_pos hD hw).le (exp_pos _).le
  have hI : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr
    isCompact_Icc.measure_lt_top.ne
  have hi : IntegrableOn (B.J x) I :=
    (show ContinuousOn (B.J x) I from fun t hh =>
      (B.evolve x hx t ((abs_le.mpr hh).trans ht)).continuousAt.continuousWithinAt).integrableOn_compact
      isCompact_Icc
  have hlo := setIntegral_mono_on (integrable_const (μ := volume.restrict I) (volumeDensity D w L))
    hi measurableSet_Icc (fun _ hh => B.density hw hD hL hR hx ((abs_le.mpr hh).trans ht))
  have hup := setIntegral_mono_on hi (integrable_const (μ := volume.restrict I) M)
    measurableSet_Icc (fun _ hh => density_upper B hw hD hL hR hx ((abs_le.mpr hh).trans ht))
  have he : volume.real I = 2*d := by
    rw [show I = Icc (-d) d from rfl,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  rw [setIntegral_const,he,smul_eq_mul] at hlo hup
  rw [GradientFlow.avg,← hJ]
  exact ⟨hlo,hup.trans (mul_le_mul_of_nonneg_right (by linarith : 2*d ≤ 2*width w) hM)⟩

variable [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

theorem slab_bounds (h : Physical μ Φ g) (hd : 0 ≤ d) (ht : d ≤ width w)
    {f : E3 → ℝ} (hf : ContinuousOn f (face Φ P)) (hn : ∀ x ∈ face Φ P, 0 ≤ f x) :
    2*d*volumeDensity D w L * (∫ y : face Φ P, f y.val ∂A.area g) ≤
      (∫ x in F.slab P d, f (Φ.symm (F.foot x)) ∂μ) / R^3 ∧
    (∫ x in F.slab P d, f (Φ.symm (F.foot x)) ∂μ) / R^3 ≤
      tubeFactor D w L * (∫ y : face Φ P, f y.val ∂A.area g) := by
  have hc : CompactSpace (face Φ P) := isCompact_iff_compactSpace.mp (compact hR _ _)
  have ht' := A.finite_area C.smooth.continuous
  have hi : Integrable (fun y : face Φ P => f y.val) (A.area g) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh := A.avg_integrable F hR hw d hf
  have ha (y : face Φ P) := avg_bounds F hR hw hD hL B hJ hd ht
    (P.frontier_subset (T.closed hR) y.property)
  rw [A.slab_formula F hR hw h ht hf hn,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hi.const_mul _) hh
      (fun y => mul_le_mul_of_nonneg_right (ha y).1 (hn _ y.property)),
    integral_mono hh (hi.const_mul _)
      (fun y => mul_le_mul_of_nonneg_right (ha y).2 (hn _ y.property))⟩

end FaceAtlas

end Cut

end StationaryEnds.RiemannianAppendix
