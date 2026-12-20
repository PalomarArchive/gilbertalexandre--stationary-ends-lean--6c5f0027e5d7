module

public import StationaryEnds.RiemannianAppendix.DegreeGauss
public import StationaryEnds.RiemannianAppendix.DegreeQuantization

/-!
# Signed curvature quantization for compact regular surfaces
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

open Degree

variable {S : Set E3} {N : E3 → E3} {σ : Measure S}

private theorem Embedded.cap_charts (B : Embedded S N) (hc : NormalCharts S N σ) :
    ∀ᵐ v : E2, ∀ d : E3, ‖d‖ = 1 → 0 < d 2 → plane d = v →
      ∀ p : S, height2 d (N p.val) = 1 →
        CapChart univ σ (fun y => height2 d (N y.val)) (fun y => gauss N y.val)
          (fun y => proj2 d (N y.val)) p := by
  classical
  let _ := isCompact_iff_compactSpace.mp B.compact
  choose φ hφ hs hj using hc
  let U (i : S) (u : E2) := N ((φ i).symm u).val
  have hu (i : S) (u : E2) (hu : u ∈ (φ i).target) :
      ContDiffAt ℝ 1 (U i) u := hs i u hu
  have hreg (i : S) : ∀ᵐ v : E2, ∀ u ∈ (φ i).target, (planeL ∘ U i) u = v →
      (fderiv ℝ (planeL ∘ U i) u).det ≠ 0 :=
    regular_ae fun u hu' => planeL.differentiableAt.comp u
      ((hu i u hu').differentiableAt one_ne_zero)
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover (fun i : S => (φ i).source)
    (fun i => (φ i).open_source) (fun y _ => mem_iUnion.mpr ⟨y,hφ y⟩)
  have hr := (eventually_all_finite s.finite_toSet).mpr
    (fun i _ => hreg i)
  filter_upwards [hr] with v hv d hd hd' hv' p hp
  obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hcov (mem_univ p))
  have hpt := (φ i).map_source hpi
  have hep : U i (φ i p) = N p.val := by simp [U,(φ i).left_inv hpi]
  have hn : (fderiv ℝ (planeL ∘ U i) (φ i p)).det ≠ 0 := by
    apply hv i hi _ hpt
    rw [Function.comp_apply,planeL_apply,hep,pole2_eq hd (B.unit p.property) hp,hv']
  have hdU : (fderiv ℝ (proj2 d ∘ U i) (φ i p)).det ≠ 0 :=
    proj2_regular hd hd' ((hu i _ hpt).differentiableAt one_ne_zero)
      (Eventually.of_forall fun y => B.unit ((φ i).symm y).property)
      (by rwa [hep]) hn
  have h₀ : proj2 d (N p.val) = 0 := by
    have h := proj2_norm hd hd' (N p.val)
    rw [hp,B.unit p.property] at h
    exact norm_eq_zero.mp (by nlinarith)
  obtain ⟨Q,hQ⟩ := proj2_isometry hd hd'
  obtain ⟨e,he⟩ := hj i Q
  refine cap_of_chart univ_mem h₀ (φ i) hpi
    ((proj2 d).contDiff.contDiffAt.comp _ (hu i _ hpt)) hdU e ?_
  intro K hK _ hKφ r
  have hN : Continuous (fun y : S => N y.val) :=
    continuous_iff_continuousAt.mpr fun y =>
      (B.smooth y.property).continuousAt.comp continuous_subtype_val.continuousAt
  have hW : Continuous (fun y : S => r^2 - ‖proj2 d (N y.val)‖^2) :=
    continuous_const.sub (((proj2 d).continuous.comp hN).norm.pow _)
  have hF : (fun u => plane (Q (N ((φ i).symm u).val))) = proj2 d ∘ U i :=
    funext fun _ => (hQ _).1
  have he' := he K hK hKφ _ hW
  rw [hF] at he'
  simp only [fun y => (hQ y).2] at he'
  exact he'

/-- The Gaussian curvature has integral in `4πℤ`, with either orientation
of the chosen regular level normal. -/
theorem Embedded.quantized [IsFiniteMeasure σ] (B : Embedded S N)
    (hc : NormalCharts S N σ)
    (hs : ∀ W : E3 → (E3 →L[ℝ] ℝ), (∀ p ∈ S, ContDiffAt ℝ 1 W p) →
      (∫ x : S, curl N W x.val ∂σ) = 0) :
    ∃ m : ℤ, (∫ x : S, gauss N x.val ∂σ) = (m:ℝ) * (4 * π) := by
  let _ := isCompact_iff_compactSpace.mp B.compact
  obtain ⟨d,hd,hd',h⟩ := upper_pole (B.cap_charts hc)
  let z : S → ℝ := fun y => height2 d (N y.val)
  let J : S → ℝ := fun y => gauss N y.val
  have hz : ContinuousOn z univ := fun y _ =>
    ((innerSL ℝ d).continuous.continuousAt.comp
      ((B.smooth y.property).continuousAt.comp continuous_subtype_val.continuousAt)).continuousWithinAt
  have hJ : ContinuousOn J univ := fun y _ =>
    ((B.gauss_smooth y.property).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  have hF (y : S) (_ : y ∈ (univ : Set S)) :
      (z y)^2 + ‖proj2 d (N y.val)‖^2 = 1 := by
    rw [show z y = height2 d (N y.val) from rfl,proj2_norm hd hd',B.unit y.property,one_pow]
  obtain ⟨m,hm⟩ := cap_count (μ := σ) isCompact_univ hz hJ
    (F := fun y => proj2 d (N y.val)) hF (fun p _ => h d hd hd' rfl p)
  obtain ⟨a,ha,ha',he⟩ := choose_cap hm
  have h₁ (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) :
      (∫ y in univ, multiplier 2 b (z y) * J y ∂σ) = 0 := by
    rw [setIntegral_univ]
    refine Eq.trans ?_ (hs (oneForm d b N)
      (fun p hp => oneForm_smooth d hb ((B.smooth hp).of_le (by simp))))
    exact integral_congr_ae (ae_of_all _ fun p => (B.curl_oneForm p.property hd hb).symm)
  exact ⟨m,by simpa [J] using
    quantized_two (add_weight (μ := σ) isCompact_univ hz hJ) h₁ ha ha' he⟩

end StationaryEnds.RiemannianAppendix.Cut.Surface
