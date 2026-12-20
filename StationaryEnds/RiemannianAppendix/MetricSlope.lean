module

public import StationaryEnds.RiemannianAppendix.DistanceSmoothing
public import StationaryEnds.RiemannianAppendix.GeodesicExponential
public import StationaryEnds.RiemannianAppendix.ParallelFrame
public import StationaryEnds.RiemannianAppendix.MetricGradient

/-!
# Pointwise slope in exponential coordinates

A minimizing vector realizes the distance to the center. The local
differential of a scalar function at the origin of the tangent space
therefore computes its metric slope, with no injectivity radius estimate.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Blowdown
open scoped ContDiff RealInnerProductSpace

variable {X : Type*} [MetricSpace X] {x : X}

theorem RadialMap.slope (A : RadialMap x) {f : X → ℝ}
    (hd : DifferentiableAt ℝ (f ∘ A.exp) 0) :
    Cut.SlopeAt (fun y => (f y : Cut.Circle)) univ x ‖fderiv ℝ (f ∘ A.exp) 0‖ := by
  let F := f ∘ A.exp
  let L := fderiv ℝ F 0
  have he : F 0 = f x := by simp [F, A.center]
  have hc : ∀ᶠ v in 𝓝 (0:E3), dist ((F v : ℝ) : Cut.Circle) (f x) = ‖F v - F 0‖ := by
    have hs : ∀ᶠ v in 𝓝 (0:E3), |F v - F 0| < |(1:ℝ)|/2 :=
      ((show ContinuousAt F 0 from hd.continuousAt).sub continuousAt_const).abs
        (gt_mem_nhds (by simp [F]))
    filter_upwards [hs] with v hv
    rw [← he, dist_eq_norm, ← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr hv.le, Real.norm_eq_abs]
  change Cut.SlopeAt _ _ _ ‖L‖
  refine ⟨norm_nonneg _,fun ε hε => ?_, fun D hD hb => ?_⟩
  · have hs : ∀ᶠ v in 𝓝 (0:E3), ‖F v - F 0 - L v‖ ≤ ε * ‖v‖ := by
      simpa only [sub_zero] using hd.hasFDerivAt.isLittleO.def hε
    obtain ⟨δ, hδ, hk⟩ := Metric.mem_nhds_iff.mp (hc.and hs)
    rw [nhdsWithin_univ]
    filter_upwards [ball_mem_nhds x hδ] with y hy
    obtain ⟨v,hv,ht⟩ := A.minimizing y
    obtain ⟨ha,hb⟩ := hk (show v ∈ ball 0 δ by simpa [mem_ball, ← ht] using hy)
    change dist ((f (A.exp v) : ℝ) : Cut.Circle) (f x) = _ at ha
    rw [hv] at ha
    rw [ha, ht, add_mul, add_comm (‖L‖ * ‖v‖)]
    exact (norm_le_norm_sub_add _ (L v)).trans (add_le_add hb (L.le_opNorm v))
  · rw [nhdsWithin_univ] at hb
    apply hd.hasFDerivAt.le_of_lip' hD
    have ht : Tendsto A.exp (𝓝 0) (𝓝 x) := by simpa [A.center] using A.cont.tendsto 0
    filter_upwards [hc,ht.eventually hb] with v hv hv'
    have hl : dist (A.exp v) x ≤ ‖v‖ := by
      simpa [A.center] using A.length v 0 le_rfl zero_le_one
    change ‖F v - F 0‖ ≤ _
    rw [← hv, sub_zero]
    exact hv'.trans (mul_le_mul_of_nonneg_left hl hD)

namespace MetricConnection

variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}

theorem frame_gradient (C : MetricConnection g) (f : E3 → ℝ) (x : E3)
    {W : Frame} (hW : OrthonormalAt (g x) W) :
    ‖(fderiv ℝ f x).comp W‖ = Real.sqrt (C.gradientSq f x) := by
  obtain ⟨v,hv⟩ := frame_onto hW (C.gradient f x)
  have he : (fderiv ℝ f x).comp W = InnerProductSpace.toDual ℝ E3 v := by
    ext w : 1
    rw [ContinuousLinearMap.comp_apply, ← C.gradient_pair, ← hv,
      frame_pairing hW, InnerProductSpace.toDual_apply_apply]
  rw [he, LinearIsometryEquiv.norm_map, gradientSq, ← hv, frame_pairing hW,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

variable [MeasurableSpace X] {μ : Measure X}

theorem Exponential.slope (A : C.Exponential Φ x) (h : Physical μ Φ g) (hr : A.Reaches)
    {f : X → ℝ} (hd : DifferentiableAt ℝ (f ∘ Φ) (Φ.symm x)) (a b : ℝ) :
    Cut.SlopeAt (fun y => ((a * f y + b : ℝ) : Cut.Circle)) univ x
      (|a| * Real.sqrt (C.gradientSq (f ∘ Φ) (Φ.symm x))) := by
  have h₀ : Φ.symm x = A.F 0 := (congrArg Φ.symm A.base.symm).trans (Φ.symm_apply_apply _)
  rw [h₀] at hd ⊢
  let u := fun y => a * f y + b
  let L := (fderiv ℝ (f ∘ Φ) (A.F 0)).comp (fderiv ℝ A.F 0)
  have hy : HasFDerivAt (u ∘ (A.radialMap h hr).exp) (a • L) 0 :=
    ((hd.hasFDerivAt.comp 0 (A.smooth.differentiable (by simp) 0).hasFDerivAt).const_mul a).add_const b
  have hh := (A.radialMap h hr).slope (f := u) hy.differentiableAt
  rw [hy.fderiv, norm_smul, Real.norm_eq_abs, show ‖L‖ = _ from C.frame_gradient _ _ A.ortho] at hh
  exact hh

theorem average_slope (A : C.Exponential Φ x) (h : Physical μ Φ g) (hr : A.Reaches) {o : X} {R : ℝ}
    (hR : 0 < R) (B : Cut.Average X R)
    (hd : DifferentiableAt ℝ (B.f o ∘ Φ) (Φ.symm x)) :
    Cut.SlopeAt (fun y => (B.g o y : Cut.Circle)) univ x
      (10 * (R * Real.sqrt (C.gradientSq (B.f o ∘ Φ) (Φ.symm x))) / R) := by
  have he := A.slope h hr hd 10 (-11)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 10)] at he
  rw [show 10 * (R * Real.sqrt (C.gradientSq (B.f o ∘ Φ) (Φ.symm x))) / R =
      10 * Real.sqrt (C.gradientSq (B.f o ∘ Φ) (Φ.symm x)) by field_simp]
  simpa only [Cut.Average.g, sub_eq_add_neg] using he

end MetricConnection

end StationaryEnds.RiemannianAppendix
