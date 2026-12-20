module

public import StationaryEnds.Completion.SpatialPullback
public import StationaryEnds.Completion.FlatGeometry

/-!
# Vacuum reconstruction after clock and chart normalization

The isometry uses the same time dilation that normalizes the lapse,
and the same spatial chart as the radial decay estimates. Positive
spatial Jacobian preserves the oriented twist equation.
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

noncomputable def entryMetric (Q : MetricField) (s : ℝ) (X : R3 → R3) : MetricField :=
  spatialMetric (timeNormalizedMetric Q s) X

noncomputable def entryNorm (v : Scalar) (s : ℝ) (X : R3 → R3) : Scalar := timeNorm v s ∘ X

noncomputable def entryTwist (w : Scalar) (s d : ℝ) (X : R3 → R3) : Scalar := timeTwist w s d ∘ X

noncomputable def entryShift (α : Coords → Coords) (s : ℝ) (X : R3 → R3) : Coords → Coords :=
  spatialShift (timeShift α s) X

noncomputable def entryMap (s : ℝ) (X : R3 → R3) : Event → Event :=
  timeChange s ∘ rise (ADM.inCoords X)

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {X : R3 → R3}
  {s d : ℝ} {Z : Pair}

theorem EntryEstimates.component_estimate
    (h : EntryEstimates (timeNormalizedMetric Q s) Z X) (n : ℕ) (i j : Fin 3) :
    Completion.Estimate cartesian n (-(3/2))
      (fun x => entryMetric Q s X x i j - (1:Mat3) i j) := by
  have he := ((h.metric n).map (ContinuousLinearMap.apply ℝ SpatialDual (ev i))).map
    (ContinuousLinearMap.apply ℝ ℝ (ev j))
  refine he.congr (Eventually.of_forall fun x => ?_)
  change pullForm (physicalForm (timeNormalizedMetric Q s)) X x (ev i) (ev j) -
    flatForm (ev i) (ev j) = _
  rw [flatForm_apply]
  rfl

theorem EntryEstimates.radial_matrix (h : EntryEstimates Q Z X)
    (hp : ∀ᶠ y in infinity, (spatialMetric Q X y).PosDef) :
    ∀ᶠ y in infinity, spatialMetric Q X y *ᵥ vec y = vec y := by
  filter_upwards [h.radial,hp] with y hy hy'
  have he : (spatialMetric Q X y)ᵀ = spatialMetric Q X y := by
    simpa using hy'.isHermitian.eq
  ext i
  have ht := hy (ev i)
  rw [Components.linear_expansion (pullForm (physicalForm Q) X y) y] at ht
  simp only [_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,inner_ev_right] at ht
  rw [Matrix.mulVec,dotProduct]
  refine Eq.trans ?_ ht
  exact Finset.sum_congr rfl fun j _ => by
    rw [symm_apply_of_transpose he i j,mul_comm]
    rfl

theorem EntryEstimates.vacuum
    (h : EntryEstimates (timeNormalizedMetric Q s) (normalized v w s d) X) (hs : 0 < s)
    (ho : ∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords X) (vec x)).det)
    (hv : ∀ᶠ x in infinity, VacuumAt Q v w α x)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) :
    (∀ n, VacuumExterior n (entryMetric Q s X) (entryNorm v s X)
      (entryTwist w s d X) (entryShift α s X)) ∧
    (∀ᶠ y in infinity, entryMetric Q s X y *ᵥ vec y = vec y) ∧
    (∀ᶠ y in infinity, ContDiffAt ℝ ∞ (entryShift α s X) (vec y)) := by
  have ht := (ADM.eventually_local hv).mono fun _ h => VacuumAt.time hs d h
  have hα := ha.mono fun _ hx => timeShift_smooth s hx
  have hp := VacuumAt.spatial ht hα h.chart ho
  refine ⟨fun n => ⟨hp,h.component_estimate n,?_⟩,
    h.radial_matrix (hp.mono fun _ hy => hy.positive),?_⟩
  · intro k
    apply (h.potential n k).congr
    fin_cases k <;> exact EventuallyEq.rfl
  · filter_upwards [h.chart.smooth,h.chart.forward.eventually hα] with y hy hh
    exact pullForm_smooth (ADM.smooth_inCoords hy) hh

theorem EntryEstimates.compactifies
    (h : EntryEstimates (timeNormalizedMetric Q s) (normalized v w s d) X) (hs : 0 < s)
    (ho : ∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords X) (vec x)).det)
    (hv : ∀ᶠ x in infinity, VacuumAt Q v w α x)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) :
    Compactifies (entryMetric Q s X) (entryNorm v s X)
      (entryTwist w s d X) (entryShift α s X) id := by
  obtain ⟨h₁,h₂,h₃⟩ := h.vacuum hs ho hv ha
  exact theorem2_radial_spacetime (h₁ 5) h₂ h₃

theorem entryMap_pull (hs : 0 < s) (Q : MetricField) (v : Scalar) (α : Coords → Coords)
    {p : Event} (hx : ContDiffAt ℝ 1 X (coordMap (spat p)))
    (hv : 0 < v (X (coordMap (spat p)))) :
    pullMetric (entryMap s X) (stat4 (inCoords v) α (inCoords Q)) p =
      stat4 (inCoords (entryNorm v s X)) (entryShift α s X) (inCoords (entryMetric Q s X)) p := by
  let F := ADM.inCoords X
  have hh : ContDiffAt ℝ 1 (rise F) p := rise_smooth (ADM.smooth_inCoords hx)
  have hn : inCoords v (spat (rise F p)) ≠ 0 := by rw [spat_rise]; exact hv.ne'
  rw [entryMap,StationaryEnds.Punctured.compose_metric _
    ((timeChange_smooth s).differentiable (by simp) _) (hh.differentiableAt one_ne_zero)]
  have he := spatial_pull (timeNormalizedMetric Q s) (timeNorm v s) (timeShift α s) hx
    (mul_pos (inv_pos.mpr hs) hv)
  apply Eq.trans _ he
  unfold pullMetric
  exact congrArg (fun M => (jacMat (rise F) p)ᵀ * M * jacMat (rise F) p)
    (timeChange_pull hs Q v α _ hn)

end StationaryEnds.Completion.Coupled.Ernst
