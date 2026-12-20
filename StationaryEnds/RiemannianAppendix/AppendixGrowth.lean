module

public import StationaryEnds.RiemannianAppendix.AppendixSpheres
public import StationaryEnds.RiemannianAppendix.CalibrationDetection
public import StationaryEnds.RiemannianAppendix.VolumeFromFrames
public import StationaryEnds.RiemannianAppendix.SpinCost
public import StationaryEnds.RiemannianAppendix.SpinSurvival
public import StationaryEnds.RiemannianAppendix.ConformalGeometry

/-!
# Cubic volume growth from exterior curvature bounds

The only curvature input is nonnegative Ricci curvature and the
scale invariant bounds on covariant derivatives of curvature outside
a compact ball. Smoothing, the control of both sides of the boundary,
the spin estimate and the noncollapse argument apply to this metric.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Cut MetricConnection

namespace Blowdown.Physical

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {Φ : E3 ≃ₜ X} {g : E3 → Bil3}
variable {o : X} {r₀ : ℝ}

theorem limit_outerRatio {v : ℝ}
    (ht : Tendsto (fun R => μ.real (ball o R) / R^3) atTop (𝓝 v)) (r₀ : ℝ) :
    Tendsto (outerRatio μ o r₀) atTop (𝓝 v) := by
  have h₁ : Tendsto (fun R : ℝ => μ.real (ball o r₀) / R^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h₂ : Tendsto (fun R : ℝ => (1 - r₀ / R)^3) atTop (𝓝 1) := by
    have hh : Tendsto (fun R : ℝ => r₀ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hh).pow 3
  have h := (ht.sub h₁).div h₂ one_ne_zero
  rw [sub_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop r₀,eventually_gt_atTop 0] with R hR hR'
  rw [Pi.div_apply,outerRatio,measureReal_sdiff (ball_subset_ball hR.le) measurableSet_ball
    measure_ball_lt_top.ne,← sub_div,div_div,← mul_pow,mul_sub,mul_one,
    mul_div_cancel₀ _ hR'.ne']

variable [LocallyConnectedSpace X] [PreconnectedSpace X] [μ.IsOpenPosMeasure]
variable (h : Physical μ Φ g) (ha : LengthApprox Φ g) {C : MetricConnection g}
variable {J : C.CurvatureTower}

include h ha in
theorem cubic_growth (hd : J.Decay Φ o r₀) (hr : 0 ≤ r₀)
    (hric : ∀ y, r₀ < dist (Φ y) o → ∀ u, 0 ≤ C.ricci y u) :
    AntitoneOn (outerRatio μ o r₀) (Ioi r₀) ∧
    ∃ v, 0 < v ∧ Tendsto (fun R => μ.real (ball o R) / R^3) atTop (𝓝 v) ∧
      Tendsto (outerRatio μ o r₀) atTop (𝓝 v) ∧
      (∀ R, r₀ < R → v ≤ outerRatio μ o r₀ R) ∧
      ∀ᶠ R : ℝ in atTop, v/2 * R^3 ≤ μ.real (ball o R) ∧ μ.real (ball o R) ≤ 2*v*R^3 := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  have hvar : ∀ x : X, ∃ G : RadialMap x, G.GeodesicVariations Φ g o r₀ := by
    intro x
    obtain ⟨A⟩ := Exponential.nonempty h C x
    exact ⟨A.radialMap h (A.reaches h ha), A.variations h (A.reaches h ha) hric⟩
  obtain ⟨G,H⟩ := aligned_of_variations h hr hvar
  obtain ⟨κ,hκ,hK⟩ := Spin.physical_estimate
  obtain ⟨v,hv,ht⟩ := positive_of_frames hd h ha hr G H.endNormals hric
    (conformal_tori _ _ _ _) (Calibration.detection_intrinsic h ha hd hr hric)
    (fun σ => controlled_survival hd h hr G σ hκ (hK _))
  refine ⟨by rw [h.ratio_eq ha]; exact H.endNormals.ratio_antitone,
    v,hv,ht,limit_outerRatio ht _,?_,EndNormals.cubic_estimates hv ht⟩
  obtain ⟨u,_,hu,hl⟩ := H.endNormals.limit
  rw [h.ratio_eq ha,tendsto_nhds_unique ht hu]
  exact hl

end Blowdown.Physical

end StationaryEnds.RiemannianAppendix
