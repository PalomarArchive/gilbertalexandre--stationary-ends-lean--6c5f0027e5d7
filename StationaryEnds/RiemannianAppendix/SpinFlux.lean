module

public import StationaryEnds.RiemannianAppendix.SpinEstimate
public import StationaryEnds.RiemannianAppendix.BlowdownDivergence
public import StationaryEnds.RiemannianAppendix.MetricLaplacian

/-!
# Boundary flux of the metric Laplacian

Contract the coordinate volume form with the density-weighted
gradient. The determinant of its three-column Gram matrix controls
the resulting flux by the intrinsic boundary area.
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

open Blowdown MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g)
    {S : Set E3} {Y : Plane → E3} {s : ℤ} {u : E3 → ℝ} {L : ℝ}

private def basisMap (V a b : E3) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj 0).smulRight V + (EuclideanSpace.proj 1).smulRight a +
    (EuclideanSpace.proj 2).smulRight b

private lemma basisMap_det (V a b : E3) :
    (basisMap V a b).det = Surface.volumeForm V a b := by
  rw [Degree.det3]
  simp [basisMap,Surface.volumeForm_apply,StationaryEnds.triple,Degree.triple]
  ring

include C in
private lemma gram_le (x V a b : E3) :
    (gram ((g x).bilinearComp (basisMap V a b) (basisMap V a b))).det ≤
      g x V V * determinant2 (g x) a b := by
  let w := g x V b • a - g x V a • b
  have hw : 0 ≤ g x w w := by
    by_cases h : w = 0
    · simp [h]
    exact (C.pos x w h).le
  simp only [w,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,C.symm x b a] at hw
  rw [Matrix.det_fin_three]
  simp [gram,axes,basisMap,determinant2,C.symm x a V,C.symm x b V,C.symm x b a]
  linarith

include C in
lemma metric_flux_area (x V a b : E3) :
    |Surface.volumeForm (density (g x) • V) a b| ≤
      normAt g (x,V) * √(determinant2 (g x) a b) := by
  have hp : 0 ≤ g x V V := by
    by_cases h : V = 0
    · simp [h]
    exact (C.pos _ _ h).le
  have he := density_pull (g x) zero_lt_one (basisMap V a b)
  simp only [one_pow,inv_one,one_smul,one_mul,basisMap_det] at he
  rw [map_smul,smul_apply,smul_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ density (g x) from sqrt_nonneg _),mul_comm,← he]
  change √(_) ≤ √(g x V V) * _
  rw [← sqrt_mul hp]
  exact Real.sqrt_le_sqrt (gram_le C x V a b)

lemma metric_gradient_le {x : E3} (hL : ∀ v, |fderiv ℝ u x v| ≤ L * normAt g (x,v)) :
    normAt g (x,C.gradient u x) ≤ L := by
  have he : Surface.ev 0 ≠ 0 := fun h => by
    have hh := Surface.ev_norm 0
    simp [h] at hh
  have hp : 0 < normAt g (x,Surface.ev 0) := sqrt_pos.mpr (C.pos _ _ he)
  have ho := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hL (Surface.ev 0))) hp
  have hn : 0 ≤ normAt g (x,C.gradient u x) := sqrt_nonneg _
  rcases hn.eq_or_lt with h|h
  · exact h ▸ ho
  apply le_of_mul_le_mul_right _ h
  rw [← pow_two]
  have hh : (normAt g (x,C.gradient u x))^2 = C.gradientSq u x :=
    sq_sqrt (C.gradientSq_nonneg u _)
  rw [hh]
  exact (le_abs_self _).trans (by simpa only [C.gradientPair_self] using hL (C.gradient u x))

def discharge (C : MetricConnection g) (u : E3 → ℝ) (x : E3) :=
  density (g x) • C.gradient u x

lemma discharge_smooth {x : E3} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ 1 (discharge C u) x :=
  ((density_smooth C).contDiffAt.smul (C.gradient_smooth hu)).of_le (by simp)

private lemma cyclic_volume {V : E3 → E3} {x : E3}
    (hV : DifferentiableAt ℝ V x) :
    (fderiv ℝ (fun y => Surface.volumeForm (V y) (Surface.ev 1) (Surface.ev 2)) x (Surface.ev 0) +
    fderiv ℝ (fun y => Surface.volumeForm (V y) (Surface.ev 2) (Surface.ev 0)) x (Surface.ev 1) +
    fderiv ℝ (fun y => Surface.volumeForm (V y) (Surface.ev 0) (Surface.ev 1)) x (Surface.ev 2)) =
      eucDiv V x := by
  rw [eucDiv_axes hV,Fin.sum_univ_three]
  simp [Surface.volumeForm_apply,StationaryEnds.triple,Surface.ev,axes]

include C in
lemma areaElement_integrable (hY : ContDiff ℝ 2 Y) :
    IntegrableOn (areaElement g Y) square := by
  have hc : Continuous (areaElement g Y) := by
    have hd := hY.continuous_fderiv (by norm_num)
    have hg := C.smooth.continuous
    unfold areaElement determinant2
    fun_prop
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

private lemma traceFlux_integrable (hY : ContDiff ℝ 2 Y) (hy : ∀ z, Y z ∈ S)
    (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) :
    IntegrableOn (fun z => Surface.volumeForm (discharge C u (Y z))
      (fderiv ℝ Y z (1,0)) (fderiv ℝ Y z (0,1))) square := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro z _
  apply ContinuousAt.continuousWithinAt
  have hd := hY.continuous_fderiv (by norm_num)
  have hc := (discharge_smooth C (hu _ (hy z))).continuousAt.comp
    (x := z) hY.continuous.continuousAt
  exact ((Surface.volumeForm.continuous.continuousAt.comp hc).clm_apply
    (hd.continuousAt.clm_apply continuousAt_const)).clm_apply
    (hd.continuousAt.clm_apply continuousAt_const)

lemma laplace_stokes (hS : IsCompact S)
    (hSt : BoundaryStokes S (fun _ : Fin 1 => Y) (fun _ => s))
    (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) :
    (∫ x in S, density (g x) * C.laplace u x) = (s:ℝ) * ∫ z in square,
      Surface.volumeForm (discharge C u (Y z)) (fderiv ℝ Y z (1,0)) (fderiv ℝ Y z (0,1)) := by
  have h := hSt (fun y a b => Surface.volumeForm (discharge C u y) a b)
    (fun x hx a b => by
      have h := discharge_smooth C (hu x hx)
      exact ((contDiffAt_const.clm_apply h).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
    (fun x _ => ⟨Surface.volumeForm (discharge C u x), fun v w =>
      ⟨rfl, by simp only [Surface.volumeForm_apply,StationaryEnds.triple]; ring⟩⟩)
  rw [Fin.sum_univ_one] at h
  refine Eq.trans ?_ h
  apply setIntegral_congr_fun hS.measurableSet
  intro x hx
  have hV := (discharge_smooth C (hu x hx)).differentiableAt (by simp)
  exact ((cyclic_volume hV).trans (div_weighted C
    ((C.gradient_smooth (hu x hx)).differentiableAt (by simp)))).symm

theorem laplace_flux (hS : IsCompact S) (hY : ContDiff ℝ 2 Y) (hy : ∀ z, Y z ∈ S)
    (hs : |s| = 1) (hSt : BoundaryStokes S (fun _ : Fin 1 => Y) (fun _ => s))
    (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x)
    (hd : ∀ z v, |fderiv ℝ u (Y z) v| ≤ L * normAt g (Y z,v)) :
    (∫ x in S, density (g x) * C.laplace u x) ≤ L * ∫ z in square, areaElement g Y z := by
  rw [laplace_stokes C hS hSt hu]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,show |(s:ℝ)| = 1 by exact_mod_cast hs,one_mul,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply setIntegral_mono_on (traceFlux_integrable C hY hy hu).abs
    ((areaElement_integrable C hY).const_mul L) measurableSet_Icc
  intro z _
  exact (metric_flux_area C (Y z) (C.gradient u (Y z)) _ _).trans
    (mul_le_mul_of_nonneg_right (metric_gradient_le C (hd z)) (sqrt_nonneg _))

end Spin

end StationaryEnds.RiemannianAppendix.Cut
