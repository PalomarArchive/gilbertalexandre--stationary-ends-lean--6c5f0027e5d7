module

public import StationaryEnds.Completion.ClockNormalization
public import StationaryEnds.Completion.StationaryChange

/-!
# Spatial changes in the vacuum product

A smooth orientation-preserving exterior chart pulls back the spatial
metric and the shift. The determinant sign fixes the twist convention,
and the product map transports four-dimensional Ricci flatness.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


open Matrix
open SectionChange (slice spat_slice Event)
open StationaryEnds.Punctured (rise spat_rise rise_metric rise_smooth pullForm_smooth)

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {X : R3 → R3} {x : R3}
  {z : Coords}

noncomputable def spatialMetric (Q : MetricField) (X : R3 → R3) : MetricField :=
  chartMetric (pullForm (physicalForm Q) X)

noncomputable def spatialShift (α : Coords → Coords) (X : R3 → R3) : Coords → Coords :=
  StationaryEnds.Punctured.pullForm (ADM.inCoords X) α

theorem spatialMetric_pull (Q : MetricField) (h : DifferentiableAt ℝ X (coordMap z)) :
    pullMetric (ADM.inCoords X) (inCoords Q) z = inCoords (spatialMetric Q X) z := by
  refine ADM.pullMetric_coords (q:=inCoords (spatialMetric Q X)) h ?_
  intro u v
  change physicalForm (chartMetric (pullForm (physicalForm Q) X)) (coordMap z) u v = _
  rw [chartMetric_field]
  rfl

theorem spatialMetric_positive (h : (Q (X x)).PosDef)
    (hX : DifferentiableAt ℝ X x) (hp : 0 < (jacMat (ADM.inCoords X) (vec x)).det) :
    (spatialMetric Q X x).PosDef := by
  have he : (pullMetric (ADM.inCoords X) (inCoords Q) (vec x)).PosDef := by
    simpa only [pullMetric,Matrix.conjTranspose_eq_transpose_of_trivial] using!
      h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp.ne')))
  rw [spatialMetric_pull (z:=vec x) Q hX] at he
  exact he

theorem spatialMetric_smooth {m : WithTop ℕ∞} (hm : m ≤ ∞)
    (h : ∀ i j, ContDiffAt ℝ m (fun y => Q y i j) (X x)) (hX : ContDiffAt ℝ ∞ X x)
    (i j : Fin 3) : ContDiffAt ℝ m (fun y => spatialMetric Q X y i j) x := by
  have hd : ∀ᶠ z in 𝓝 (vec x), DifferentiableAt ℝ X (coordMap z) :=
    coordMap.continuous.continuousAt.eventually
      (((hX.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ hy => hy.differentiableAt one_ne_zero)
  have he : pullMetric (ADM.inCoords X) (inCoords Q) =ᶠ[𝓝 (vec x)] inCoords (spatialMetric Q X) :=
    hd.mono fun _ hz => spatialMetric_pull Q hz
  have hs := StationaryAt.pull_smooth (m:=m) (g:=inCoords Q) (Φ:=ADM.inCoords X)
    (z:=vec x) (g':=inCoords (spatialMetric Q X))
    (fun a b => (h a b).comp (f:=coordMap) (ADM.inCoords X (vec x)) coordMap.contDiff.contDiffAt)
    (ADM.smooth_inCoords (hX.of_le ((add_le_add_left hm 1).trans (by simp)))) he i j
  exact hs.comp x coordMap.symm.contDiff.contDiffAt

theorem spatial_pull (Q : MetricField) (v : Scalar) (α : Coords → Coords)
    {p : Event} (hX : ContDiffAt ℝ 1 X (coordMap (spat p)))
    (hv : 0 < v (X (coordMap (spat p)))) :
    pullMetric (rise (ADM.inCoords X)) (stat4 (inCoords v) α (inCoords Q)) p =
      stat4 (inCoords (v ∘ X)) (spatialShift α X) (inCoords (spatialMetric Q X)) p :=
  rise_metric (A:=exteriorFields (spatialMetric Q X) (v ∘ X) (v ∘ X))
    (B:=exteriorFields Q v v) (F:=ADM.inCoords X) (α:=spatialShift α X) (β:=α) (p:=p)
    ((ADM.smooth_inCoords hX).differentiableAt one_ne_zero)
    (spatialMetric_pull _ (hX.differentiableAt one_ne_zero)) rfl hv.ne' rfl

theorem VacuumAt.spatial_at
    (h : ∀ᶠ y in 𝓝 (X x), VacuumAt Q v w α y)
    (ha : ContDiffAt ℝ ∞ α (vec (X x))) (hx : ContDiffAt ℝ ∞ X x)
    (ho : 0 < (jacMat (ADM.inCoords X) (vec x)).det)
    (hp : ∀ᶠ y in 𝓝 x, (spatialMetric Q X y).PosDef) :
    VacuumAt (spatialMetric Q X) (v ∘ X) (w ∘ X) (spatialShift α X) x := by
  have h₀ := h.self_of_nhds
  let g := spatialMetric Q X
  let Y := ADM.inCoords X
  have hy : ContDiffAt ℝ ∞ Y (vec x) := ADM.smooth_inCoords hx
  have hα : ContDiffAt ℝ ∞ (spatialShift α X) (vec x) := pullForm_smooth hy ha
  have hm := spatialMetric_smooth (show (3:WithTop ℕ∞) ≤ ∞ by simp) h₀.metric hx
  have hf : ContDiffAt ℝ 3 (v ∘ X) x := h₀.norm.comp x (hx.of_le (by simp))
  have hg : MetricC3 (inCoords g) (inCoords (fun y => (g y)⁻¹)) (vec x) :=
    metricC3_inCoords hm (hp.mono fun _ he =>
      Matrix.mul_nonsing_inv _ he.det_pos.ne'.isUnit)
      (hp.mono fun _ he => by simpa using he.isHermitian.eq)
  have ht : StationaryEnds.Punctured.Transport (exteriorFields g (v ∘ X) (w ∘ X)) (exteriorFields Q v w)
      Y 1 (vec x) := by
    refine ⟨hy,spatialMetric_pull _ (hx.differentiableAt (by simp)),
      hg.metricNear.inv_mul,(VacuumAt.metricC3 h).metricNear,rfl,EventuallyEq.rfl,?_,?_⟩
    · exact (h₀.potential.differentiableAt (by norm_num)).comp (f:=coordMap) (Y (vec x)) coordMap.differentiableAt
    · rw [one_mul,abs_of_pos ho]
  refine ⟨hp.self_of_nhds,h₀.lapse,hm,hf,h₀.potential.comp x (hx.of_le (by simp)),
    hα.of_le (by simp),?_,?_⟩
  · have he : (exteriorFields Q v w).Primitive (-1) α (Y (vec x)) :=
      ⟨ha,fun i j => by rw [neg_one_mul]; exact h₀.twist i j⟩
    intro i j
    have hj := (ht.primitive he).2 i j
    rw [mul_one,neg_one_mul] at hj
    exact hj
  · let p := slice (vec x)
    have hs : spat p = vec x := spat_slice _
    have hr : rise Y p = slice (vec (X x)) := by
      rw [rise,hs]
      rfl
    have htgt := StationaryEnds.Punctured.Fields.metricC3
      (A:=exteriorFields g (v ∘ X) (w ∘ X)) (α:=spatialShift α X) (p:=p)
      (by rw [hs]; exact hg) (by rw [hs]; exact hα)
      (by rw [hs]; exact hf.comp (f:=coordMap) (vec x) coordMap.contDiff.contDiffAt) (by rw [hs]; exact h₀.lapse)
    have hsrc := StationaryEnds.Punctured.Fields.metricC3 (A:=exteriorFields Q v w) (α:=α)
      (p:=rise Y p) (by rw [hr,spat_slice]; exact VacuumAt.metricC3 h)
      (by rw [hr,spat_slice]; exact ha)
      (by rw [hr,spat_slice]; exact h₀.norm.comp (f:=coordMap) (vec (X x)) coordMap.contDiff.contDiffAt)
      (by rw [hr,spat_slice]; exact h₀.lapse)
    refine StationaryEnds.Punctured.vacuum_pullback (F:=rise Y) (z:=p) htgt hsrc
      (rise_smooth (by rw [hs]; exact hy.of_le (by simp))) ?_ (by rw [hr]; exact h₀.ricci)
    have hn : ∀ᶠ z in 𝓝 (spat p), ContDiffAt ℝ 1 X (coordMap z) ∧
        0 < v (X (coordMap z)) := by
      rw [hs]
      exact coordMap.continuous.continuousAt.eventually
        (((hx.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).and
          (hx.continuousAt.eventually (h.mono fun _ he => he.lapse)))
    exact (eventually_spat hn).mono fun _ he => spatial_pull Q v α he.1 he.2

theorem VacuumAt.spatial (h : ∀ᶠ x in infinity, VacuumAt Q v w α x)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x))
    (hx : SmoothExterior X)
    (ho : ∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords X) (vec x)).det) :
    ∀ᶠ y in infinity, VacuumAt (spatialMetric Q X) (v ∘ X) (w ∘ X) (spatialShift α X) y := by
  have hp : ∀ᶠ y in infinity, (spatialMetric Q X y).PosDef := by
    filter_upwards [hx.forward.eventually h,hx.smooth,ho] with y hy hf he
    exact spatialMetric_positive hy.positive (hf.differentiableAt (by simp)) he
  filter_upwards [hx.forward.eventually (ADM.eventually_local h),hx.forward.eventually ha,
    hx.smooth,ho,ADM.eventually_local hp] with y hy ha' hx' he hp'
  exact spatial_at hy ha' hx' he hp'

end StationaryEnds.Completion.Coupled.Ernst
