module

public import StationaryEnds.Completion.FramedCompletion
public import StationaryEnds.Completion.EntryClassification

/-!
# Smoothness in the original coordinates

Pulling the regular punctured fields back through the inverse radial
chart upgrades the finite differentiability of the original metric and
lapse on a single exterior. In particular each smooth-shift raw end
satisfies the smooth stationary vacuum conditions there.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


open StationaryEnds.Punctured Matrix

theorem smooth_pull_metric {q : Coords → Mat3} {F : Coords → Coords} {x : Coords}
    (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) (F x))
    (hf : ContDiffAt ℝ ∞ F x) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => pullMetric F q y i j) x := by
  have hd := contDiffAt_jacMat (m:=∞) hf (by simp)
  simp only [pullMetric,Matrix.mul_apply,transpose_apply]
  exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
    (hd l i).mul ((hq l k).comp x hf)).mul (hd k j)

variable {Y : R3 → R3} {Q : MetricField} {U : Pair} {r : ℝ} {v w : Scalar}
  {α : Coords → Coords} {n : ℕ}

theorem ExteriorCompletion.exterior_smooth
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) :
    ∀ᶠ x in infinity, ContDiffAt ℝ ∞ v x ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x := by
  let F := radialChange Y
  let G := ADM.inCoords d.chart.symm
  let A := (h.framed d hs hv ha).spacetime
  have ht : ∀ᶠ z in puncture, pullMetric F (inCoords Q) z = A.γ z :=
    (h.transport d hs hv).mono fun _ he => he.metric
  have he : ∀ᶠ z in beyond, inCoords Q z = pullMetric G A.γ z := by
    filter_upwards [beyond_stable (ChartChange.right d),
      (ChartChange.backward d).eventually (ChartChange.smooth d),ChartChange.smooth_inv d,
      (ChartChange.backward d).eventually ht] with z hz hf hg hm
    have hm' := ADM.pullMetric_comp (inCoords Q)
      (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
    rw [Comparison.pull_id_near _ hz] at hm'
    exact hm'.trans (congrArg (fun B : Mat3 => (jacMat G z)ᵀ * B * jacMat G z) hm)
  have hl : ∀ᶠ z in beyond, inCoords v z = A.V (G z) := by
    filter_upwards [ChartChange.right d] with z hz
    exact congrArg (inCoords v) hz.symm
  filter_upwards [vec_infinity.eventually (beyond_stable he),
    vec_infinity.eventually (beyond_stable hl),
    vec_infinity.eventually (ChartChange.smooth_inv d),
    vec_infinity.eventually ((ChartChange.backward d).eventually A.smooth)] with x he hl hg hh
  have hv' : ContDiffAt ℝ ∞ (inCoords v) (vec x) :=
    (hh.1.comp (vec x) hg).congr_of_eventuallyEq hl
  refine ⟨hv'.comp x coordMap.symm.contDiff.contDiffAt,fun i j => ?_⟩
  have hQ : ContDiffAt ℝ ∞ (fun z => inCoords Q z i j) (vec x) :=
    (smooth_pull_metric hh.2.2 hg i j).congr_of_eventuallyEq
      (he.mono fun _ hz => congrArg (fun B : Mat3 => B i j) hz)
  exact hQ.comp x coordMap.symm.contDiff.contDiffAt

theorem AnalyticEnd.exterior_smooth
    (h : AnalyticEnd Q (hansenPair v w) Y) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) :
    ∀ᶠ x in infinity, ContDiffAt ℝ ∞ v x ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x := by
  obtain ⟨d⟩ := h.chart
  obtain ⟨_,_,hc⟩ := h.fields
  exact hc.exterior_smooth d hs hv ha

theorem RawEnd.regular (A : RawEnd) :
    ∀ᶠ x in infinity, ContDiffAt ℝ ∞ A.v x ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun y => A.Q y i j) x := by
  rcases A.asymptotics with ⟨h,hr⟩ | ⟨h,hs⟩
  · obtain ⟨_,hw,he⟩ := h.radial hr
    exact he.exterior_smooth opposite_id hw A.smooth
  · obtain ⟨_,_,hw,hd,he⟩ := h.cartesian hs
    exact he.exterior_smooth (opposite_displaced hd) hw A.smooth

theorem RawEnd.raw (A : RawEnd) : ∀ᶠ x in infinity, RawVacuumAt A.Q A.v A.α x := by
  filter_upwards [A.vacuum,A.regular,A.smooth] with x hx hg ha
  exact ⟨hx.positive,hx.lapse,hx.metric,hg.1,ha,hx.ricci⟩

end StationaryEnds.Completion.Coupled.Ernst
