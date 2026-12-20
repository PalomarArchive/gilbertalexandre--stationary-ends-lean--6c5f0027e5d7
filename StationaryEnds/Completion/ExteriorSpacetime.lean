module

public import StationaryEnds.Completion.ExteriorOrientation

/-!
# Spacetime identification of the analytic completion

The compact metric and analytic potentials are those obtained from the
four-dimensional equations. The original time section pulls back through
the same orientation-reversing chart, giving a compact representative
and a stationary isometry of product ends.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Eikonal StationaryEnds.Punctured SectionChange
open scoped ContDiff

variable {Y : R3 → R3} {Q : MetricField} {U : Pair} {r : ℝ} {v w : Scalar}
  {α : Coords → Coords} {n : ℕ}

noncomputable def exteriorFields (Q : MetricField) (v w : Scalar) : StationaryEnds.Punctured.Fields :=
  ⟨inCoords Q,inCoords (fun t => (Q t)⁻¹),inCoords v,inCoords w⟩

noncomputable def completedFields (Q : MetricField) (Y : R3 → R3) (U : Pair) :
    StationaryEnds.Punctured.Fields :=
  orbitFields radS (inCoords (U 0)) (inCoords (U 1)) (inCoords (pulledG Q Y))

theorem VacuumExterior.near (h : VacuumExterior n Q v w α) :
    ∀ᶠ z in beyond, ∀ᶠ y in 𝓝 (coordMap z), VacuumAt Q v w α y :=
  coordMap_beyond.eventually (ADM.eventually_local h.vacuum)

theorem VacuumExterior.primitive (h : VacuumExterior n Q v w α)
    (ha : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ α (vec y)) :
    ∀ᶠ z in beyond, (exteriorFields Q v w).Primitive (-1) α z := by
  filter_upwards [h.near,coordMap_beyond.eventually ha] with z hz hs
  refine ⟨hs,fun i j => ?_⟩
  rw [neg_one_mul]
  exact hz.self_of_nhds.twist i j

theorem ExteriorCompletion.lapse_twist
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (hz : ∀ᶠ z in puncture, 0 < inCoords v (radialChange Y z)) :
    ∀ᶠ z in puncture,
      (completedFields Q Y U).V z = inCoords v (radialChange Y z) ∧
      (completedFields Q Y U).W z = inCoords w (radialChange Y z) := by
  filter_upwards [h.potentials,puncture_nonzero,hz] with z he hn hp
  have hk (k : Fin 2) : Real.sqrt (sqR z) * inCoords (U k) z =
      inCoords (hansenPair v w k) (radialChange Y z) := by
    rw [he,radS_eq_sqR,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (sqR_pos hn)).ne']
  simp only [completedFields,orbitFields,potentials_radS,ernstVf,ernstOmegaf,ernstY,
    Matrix.cons_val_zero,Matrix.cons_val_one,hk]
  exact hansen_inverse hp (inCoords w (radialChange Y z))

theorem ExteriorCompletion.transport
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α) :
    ∀ᶠ z in puncture, Transport (completedFields Q Y U) (exteriorFields Q v w)
      (radialChange Y) (-1) z := by
  have hn := (ChartChange.forward d).eventually hv.near
  have he := h.lapse_twist (hn.mono fun _ hx => hx.self_of_nhds.lapse)
  filter_upwards [h.metric,hn,puncture_nonzero,ChartChange.smooth d,hs,
    puncture_stable he,h.full.physical_c3] with z hm hx hz hf ho hp hg
  refine ⟨hf,?_,mul_eq_one_comm.mp hg.inv.self_of_nhds,
    (VacuumAt.metricC3 hx).metricNear,hp.self_of_nhds.1,hp.mono fun _ e => e.2,?_,ho⟩
  · change _ = StationaryEnds.confMetric (factor radS) (inCoords (pulledG Q Y)) z
    rw [StationaryEnds.confMetric,hm,factor,smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 (radS_pos hz).ne'),one_smul]
    rfl
  · exact (hx.self_of_nhds.potential.differentiableAt (by norm_num)).comp _
      coordMap.differentiableAt

theorem ExteriorCompletion.primitive
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ α (vec y)) :
    ∀ᶠ z in puncture, (completedFields Q Y U).Primitive 1
      (StationaryEnds.Punctured.pullForm (radialChange Y) α) z := by
  filter_upwards [h.transport d hs hv,(ChartChange.forward d).eventually (hv.primitive ha)]
    with z ht he
  simpa only [neg_mul_neg,one_mul] using ht.primitive he

theorem ExteriorCompletion.link
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α) :
    Link innerEnd Marked.atEnd
      ((completedFields Q Y U).metric (StationaryEnds.Punctured.pullForm (radialChange Y) α))
      ((exteriorFields Q v w).metric α)
      (rise (radialChange Y)) (rise (ADM.inCoords d.chart.symm)) := by
  rw [innerEnd,outer_eq]
  refine spatial_link (ChartChange.forward d) (ChartChange.backward d)
    (ChartChange.left d) (ChartChange.right d)
    (ChartChange.smooth d) (ChartChange.smooth_inv d) ?_
  refine (tendsto_comap.eventually (h.transport d hs hv)).mono fun p ht => ?_
  exact rise_metric (F := radialChange Y) (A := completedFields Q Y U)
    (B := exteriorFields Q v w) (α := StationaryEnds.Punctured.pullForm (radialChange Y) α)
    (β := α) (p := p) (ht.smooth.differentiableAt (by simp)) ht.metric ht.lapse
    (by rw [← ht.lapse]; exact (ernstV_pos _ _).ne') rfl

theorem VacuumExterior.metric_vacuum
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ α (vec y)) :
    let G := (exteriorFields Q v w).metric α
    ∀ᶠ z in beyond, MetricC3 G (fun p => (G p)⁻¹) (slice z) ∧
      ∀ i j, ricci G (fun p => (G p)⁻¹) i j (slice z) = 0 := by
  filter_upwards [hv.near,coordMap_beyond.eventually ha] with z hx hα
  have he := hx.self_of_nhds
  refine ⟨Fields.metricC3 ?_ ?_ ?_ ?_,he.ricci⟩
  · rw [spat_slice]
    exact VacuumAt.metricC3 hx
  · rw [spat_slice]
    exact hα
  · rw [spat_slice]
    exact he.norm.comp _ coordMap.contDiff.contDiffAt
  · rw [spat_slice]
    exact he.lapse

theorem ExteriorCompletion.vacuum
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ α (vec y)) :
    let G := (completedFields Q Y U).metric (StationaryEnds.Punctured.pullForm (radialChange Y) α)
    ∀ᶠ z in puncture, ∀ i j, ricci G (fun p => (G p)⁻¹) i j (slice z) = 0 := by
  have hg := compact_metricC3 h.full.toChart h.full.mass h.full.current
    ((h.primitive d hs hv ha).mono fun _ he => he.1)
  have hl := h.link d hs hv
  filter_upwards [hg,(ChartChange.forward d).eventually (hv.metric_vacuum ha),
    (slice_tendsto puncture).eventually hl.smooth,
    (slice_tendsto puncture).eventually (inner_stable hl.metric)] with z hm he hf hr
  have hp : rise (radialChange Y) (slice z) = slice (radialChange Y z) := by
    rw [rise,spat_slice]
    rfl
  rw [← hp] at he
  exact vacuum_pullback hm he.1 (hf.of_le (by simp)) hr he.2

/-- The analytic completion identifies the original vacuum spacetime
itself. The diffeomorphism, the shift and the metric use the same
exterior map and no change in the time coordinate. -/
def Compactifies (Q : MetricField) (v w : Scalar) (α : Coords → Coords)
    (Y : R3 → R3) : Prop :=
  ∃ (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (r : ℝ) (U : Pair) (B : Compact),
    ExteriorCompletion Q (hansenPair v w) Y r U ∧
    B.Ω = radS ∧ B.g = inCoords (pulledG Q Y) ∧
    B.M = inCoords (U 0) ∧ B.J = inCoords (U 1) ∧
    B.α = StationaryEnds.Punctured.pullForm (radialChange Y) α ∧
    Link innerEnd Marked.atEnd B.metric (stat4 (inCoords v) α (inCoords Q))
      (rise (radialChange Y)) (rise (ADM.inCoords d.chart.symm))

theorem AnalyticEnd.spacetime
    (h : AnalyticEnd Q (hansenPair v w) Y) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ α (vec y)) :
    Compactifies Q v w α Y := by
  obtain ⟨d⟩ := h.chart
  obtain ⟨t,u,he⟩ := h.fields
  let B : Compact :=
    ⟨radS,inCoords (pulledG Q Y),inCoords (u 0),inCoords (u 1),
      StationaryEnds.Punctured.pullForm (radialChange Y) α,
      he.full.toChart,he.full.mass,he.full.current,
      he.primitive d hs hv ha,he.vacuum d hs hv ha⟩
  exact ⟨d,t,u,B,he,rfl,rfl,rfl,rfl,rfl,he.link d hs hv⟩

theorem theorem2_radial_spacetime (h : VacuumExterior 5 Q v w α)
    (hr : ∀ᶠ y in ADM.infinity, Q y *ᵥ vec y = vec y)
    (ha : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ α (vec y)) :
    Compactifies Q v w α id :=
  (theorem2_radial h hr).spacetime opposite_id h ha

theorem theorem2_cartesian_spacetime (h : VacuumExterior 7 Q v w α)
    (hs : ∀ᶠ y in ADM.infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y)
    (ha : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ α (vec y)) :
    ∃ d, Straightens 6 (exteriorConnection (physicalForm Q)) d ∧
      Compactifies Q v w α (displaced d) := by
  obtain ⟨d,hd,he⟩ := theorem2_cartesian h hs
  exact ⟨d,hd,he.spacetime (opposite_displaced hd) h ha⟩

end Ernst

end StationaryEnds.Completion.Coupled
