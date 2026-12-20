module

public import StationaryEnds.Completion.StationaryEntry

/-!
# Composing the smooth exterior charts

Both directions act on full neighborhoods of infinity. Passing to a
punctured chart or composing two physical chart changes preserves these
properties. The pullback formula uses the differential of the composite.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic
open ADM (infinity invert invert_tendsto invert_smooth)
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {X Y : R3 → R3}

/-- A smooth invertible chart on cofinal exterior neighborhoods. -/
structure SmoothExterior (Y : R3 → R3) : Prop where
  forward : Tendsto Y infinity infinity
  smooth : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ Y y
  inverse : ∃ Z : R3 → R3, Tendsto Z infinity infinity ∧
    (∀ᶠ y in infinity, ContDiffAt ℝ ∞ Z y) ∧
    Z ∘ Y =ᶠ[infinity] id ∧ Y ∘ Z =ᶠ[infinity] id

namespace SmoothExterior

theorem of_chart (e : OpenPartialHomeomorph R3 R3)
    (hs : ∀ᶠ x in infinity, x ∈ e.source) (ht : ∀ᶠ y in infinity, y ∈ e.target)
    (hf : Tendsto e infinity infinity) (hg : Tendsto e.symm infinity infinity)
    (hu : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ e x)
    (hv : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ e.symm y) : SmoothExterior e.symm :=
  ⟨hg,hv,e,hf,hu,ht.mono fun _ hy => e.right_inv hy,hs.mono fun _ hx => e.left_inv hx⟩

theorem comp (hy : SmoothExterior Y) (hx : SmoothExterior X) :
    SmoothExterior (Y ∘ X) := by
  obtain ⟨U,hu,hu',hul,hur⟩ := hy.inverse
  obtain ⟨V,hv,hv',hvl,hvr⟩ := hx.inverse
  refine ⟨hy.forward.comp hx.forward,?_,V ∘ U,hv.comp hu,?_,?_,?_⟩
  · filter_upwards [hx.forward.eventually hy.smooth,hx.smooth] with x hi hj using hi.comp x hj
  · filter_upwards [hu.eventually hv',hu'] with x hi hj using hi.comp x hj
  · filter_upwards [hx.forward.eventually hul,hvl] with x hi hj
    exact (congrArg V hi).trans hj
  · filter_upwards [hu.eventually hvr,hur] with x hi hj
    exact (congrArg Y hi).trans hj

theorem dilation {b : ℝ} (hb : 0 < b) : SmoothExterior (fun y => b • y) :=
  ⟨dilation_tendsto hb,Eventually.of_forall fun _ =>
      (b • ContinuousLinearMap.id ℝ R3).contDiff.contDiffAt,
    fun y => b⁻¹ • y,dilation_tendsto (inv_pos.mpr hb),Eventually.of_forall fun _ =>
      (b⁻¹ • ContinuousLinearMap.id ℝ R3).contDiff.contDiffAt,
    Eventually.of_forall (inv_smul_smul₀ hb.ne'),Eventually.of_forall (smul_inv_smul₀ hb.ne')⟩

theorem kelvin (hy : SmoothExterior Y) : Nonempty (KelvinDiffeo ∞ (Y ∘ invert)) := by
  obtain ⟨U,hu,hu',hul,hur⟩ := hy.inverse
  refine KelvinDiffeo.of_germs (by simp) (hy.forward.comp invert_tendsto)
    (invert_punctured.comp hu) ?_ ?_ ?_ ?_
  · filter_upwards [invert_tendsto.eventually hul] with x hx
    exact (congrArg invert hx).trans (invert_involutive x)
  · filter_upwards [hur] with x hx
    exact (congrArg Y (invert_involutive (U x))).trans hx
  · filter_upwards [invert_tendsto.eventually hy.smooth,self_mem_nhdsWithin] with x hx he
    exact hx.comp x (invert_smooth he)
  · filter_upwards [hu.eventually (ADM.eventually_gt 0),hu'] with x he hx
    exact ((invert_smooth (norm_pos_iff.mp he)).comp x hx).differentiableAt (by simp)

theorem of_kelvin (hk : Nonempty (KelvinDiffeo ∞ (Y ∘ invert))) : SmoothExterior Y := by
  obtain ⟨d⟩ := hk
  have hl : ∀ᶠ x in 𝓝[≠] (0:R3), x ∈ d.chart.source := by
    rw [d.source]
    exact Punctured.eventually_punct d.positive
  have hf : Tendsto (Y ∘ invert) (𝓝[≠] 0) infinity := d.forward.le
  have hb : Tendsto d.chart.symm infinity (𝓝[≠] 0) := d.backward.le
  have he : (Y ∘ invert) ∘ invert = Y := by ext x; simp only [Function.comp_apply,invert_involutive]
  refine ⟨he ▸ hf.comp invert_punctured,?_,invert ∘ d.chart.symm,invert_tendsto.comp hb,?_,?_,?_⟩
  · filter_upwards [invert_punctured.eventually hl,ADM.eventually_gt 0] with y hy hn
    rw [← he]
    exact (d.smooth _ hy).comp y (invert_smooth (norm_pos_iff.mp hn))
  · filter_upwards [hb.eventually self_mem_nhdsWithin,d.target] with y hn hy
    exact (invert_smooth hn).comp y (d.smooth_inverse _ hy)
  · filter_upwards [invert_punctured.eventually hl] with y hy
    have e := d.chart.left_inv hy
    rw [d.chart_eq,Function.comp_apply,invert_involutive] at e
    exact (congrArg invert e).trans (invert_involutive y)
  · filter_upwards [d.target] with y hy
    have e := d.chart.right_inv hy
    rw [d.chart_eq] at e
    exact e

theorem cofinal (hy : SmoothExterior Y) : Filter.map Y infinity = infinity := by
  simpa only [← Filter.map_map,invert_map] using hy.kelvin.some.forward

/-- The metric of a composite chart is the iterated pullback. -/
theorem pull (hy : SmoothExterior Y) (hx : SmoothExterior X) (g : R3 → SpatialForm) :
    pullForm g (Y ∘ X) =ᶠ[infinity] pullForm (pullForm g Y) X := by
  filter_upwards [hx.forward.eventually hy.smooth,hx.smooth] with x hi hj
  ext u v
  rw [pullForm_apply,pullForm_apply,pullForm_apply,
    fderiv_comp x (hi.differentiableAt (by simp)) (hj.differentiableAt (by simp))]
  rfl

end SmoothExterior

/-- The metric and both Hansen estimates in the actual radial coordinates. -/
structure EntryEstimates (Q : MetricField) (Z : Pair) (Y : R3 → R3) : Prop where
  chart : SmoothExterior Y
  metric : ∀ n, Completion.Estimate cartesian n (-(3/2))
    (fun y => pullForm (physicalForm Q) Y y - flatForm)
  radial : ∀ᶠ y in infinity, ∀ u, pullForm (physicalForm Q) Y y y u = ⟪y,u⟫
  potential : ∀ n k, Completion.Estimate cartesian n (-1) (Z k ∘ Y)

variable {P Q : MetricField} {W Z : Pair} {s d : ℝ} {v w : Scalar}
    {e : OpenPartialHomeomorph R3 R3} {u : R3 → R3}

theorem RadialEntry.estimates (h : RadialEntry Q Z u) : EntryEstimates Q Z (displaced u) :=
  ⟨SmoothExterior.of_kelvin h.analytic.chart,h.metric,h.radial,h.potential⟩

theorem EntryEstimates.change (h : EntryEstimates P W X) (hy : SmoothExterior Y)
    (hm : physicalForm P =ᶠ[infinity] pullForm (physicalForm Q) Y)
    (hz : ∀ k, W k =ᶠ[infinity] Z k ∘ Y) :
    EntryEstimates Q Z (Y ∘ X) := by
  have hp : pullForm (physicalForm P) X =ᶠ[infinity] pullForm (physicalForm Q) (Y ∘ X) := by
    apply EventuallyEq.trans _ (hy.pull h.chart (physicalForm Q)).symm
    filter_upwards [h.chart.forward.eventually hm] with x hx
    ext a b
    rw [pullForm_apply,pullForm_apply,hx]
  refine ⟨hy.comp h.chart,?_,?_,?_⟩
  · intro n
    exact (h.metric n).congr (hp.mono fun _ hx => congrArg (· - flatForm) hx)
  · filter_upwards [h.radial,hp] with y hr he
    rw [← he]
    exact hr
  · intro n k
    exact (h.potential n k).congr (h.chart.forward.eventually (hz k))

/-- Rescale the Killing field in the original spatial coordinates.
The spatial homothety is accounted for by the chart map. -/
noncomputable def timeNormalizedMetric (Q : MetricField) (s : ℝ) (x : R3) : Mat3 :=
  s⁻¹ • Q x

noncomputable def radialMap (s : ℝ) (e : OpenPartialHomeomorph R3 R3) (u : R3 → R3) :
    R3 → R3 := (fun x => Real.sqrt s • x) ∘ e.symm ∘ displaced u

theorem timeNormalizedMetric_pull (hs : 0 < s) (Q : MetricField) :
    physicalForm (scaledMetric Q s) =
      pullForm (physicalForm (timeNormalizedMetric Q s)) (fun y => Real.sqrt s • y) := by
  rw [scaled_metric_pull Q hs]
  ext x a b
  rw [smul_apply,smul_apply,pullForm_apply,pullForm_apply]
  simp only [physicalForm,timeNormalizedMetric,matBil_smul,smul_apply]

theorem StationaryEntry.estimates (h : StationaryEntry Q v w s d e u) :
    EntryEstimates (timeNormalizedMetric Q s) (normalized v w s d) (radialMap s e u) := by
  have he : SmoothExterior e.symm := SmoothExterior.of_chart e h.chart.source h.chart.target
    h.chart.forward h.chart.backward h.chart.smooth h.chart.smooth_inv
  have he' : physicalForm (changedMetric (scaledMetric Q s) e) =
      pullForm (physicalForm (scaledMetric Q s)) e.symm := chartMetric_field _
  have hg := h.radial.estimates.change (Z:=hansenPair (scaledLapse v s) (scaledTwist w s d))
    he (Eventually.of_forall fun x => congrFun he' x)
    (by intro k; fin_cases k <;> exact EventuallyEq.rfl)
  exact hg.change (SmoothExterior.dilation (Real.sqrt_pos.mpr h.normalization.positive))
    (Eventually.of_forall fun x => congrFun (timeNormalizedMetric_pull h.normalization.positive Q) x)
    (by intro k; fin_cases k <;> exact EventuallyEq.rfl)

/-- Carry the entry estimates back through an arbitrary first chart. -/
theorem EntryEstimates.raw
    (h : EntryEstimates (timeNormalizedMetric P s) (normalized (v ∘ Y) (w ∘ Y) s d) X)
    (hy : SmoothExterior Y) (he : physicalForm P = pullForm (physicalForm Q) Y) :
    EntryEstimates (timeNormalizedMetric Q s) (normalized v w s d) (Y ∘ X) := by
  apply h.change hy
  · filter_upwards with y
    ext a b
    have hf := congrArg (fun g : R3 → SpatialForm => g y a b) he
    change physicalForm P y a b = pullForm (physicalForm Q) Y y a b at hf
    rw [pullForm_apply] at hf
    rw [pullForm_apply]
    simp only [physicalForm,timeNormalizedMetric,matBil_smul,smul_apply]
    exact congrArg (s⁻¹ • ·) hf
  · intro k
    fin_cases k <;> exact EventuallyEq.rfl

end StationaryEnds.Completion.Coupled.Ernst
