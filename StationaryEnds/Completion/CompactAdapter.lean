module

public import StationaryEnds.KelvinProducts
public import StationaryEnds.MarkedVacuum
public import StationaryEnds.VacuumEnd.KelvinTransition

/-!
# Vacuum representatives in compact coordinates

The Kelvin inversion of the physical chart also pulls back the shift.
The Ricci pullback uses the literal inverse on both sides. The resulting
representative has the same metric germ, potential germs and moments.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal SectionChange Marked XSpace
open scoped ContDiff

theorem metricC3_literal {n : ℕ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {z : Fin n → ℝ} (h : MetricC3 g gi z) :
    MetricC3 g (fun x => (g x)⁻¹) z := by
  have he : (fun x => (g x)⁻¹) =ᶠ[𝓝 z] gi :=
    h.inv.mono fun _ hx => Matrix.inv_eq_right_inv hx
  refine ⟨h.smooth,fun i j => (h.smoothInv i j).congr_of_eventuallyEq
    (he.mono fun _ hx => congrArg (fun M => M i j) hx),?_,h.symm⟩
  filter_upwards [h.inv,he] with y hy hi
  exact hi.symm ▸ hy

theorem vacuum_pullback {n : ℕ} {g h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {F : (Fin n → ℝ) → Fin n → ℝ} {z : Fin n → ℝ}
    (hg : MetricC3 g (fun x => (g x)⁻¹) z)
    (hh : MetricC3 h (fun x => (h x)⁻¹) (F z))
    (hf : ContDiffAt ℝ 3 F z) (he : pullMetric F h =ᶠ[𝓝 z] g)
    (hv : ∀ i j, ricci h (fun x => (h x)⁻¹) i j (F z) = 0) (i j : Fin n) :
    ricci g (fun x => (g x)⁻¹) i j z = 0 := by
  have hi : ∀ᶠ y in 𝓝 z, (g y)⁻¹ * pullMetric F h y = 1 := by
    filter_upwards [he,hg.inv] with y hy hy'
    rw [hy]
    exact mul_eq_one_comm.mp hy'
  rw [← ricci_congr he (Filter.EventuallyEq.refl _ _) i j,
    ricci_pull hh hf (fun a b => (hg.smoothInv a b).differentiableAt (by norm_num)) hi]
  simp only [hv,mul_zero,Finset.sum_const_zero]

theorem Fields.metricC3 {A : Fields} {α : Form} {p : Event}
    (hg : MetricC3 A.γ A.γi (spat p))
    (ha : ContDiffAt ℝ ∞ α (spat p)) (hv : ContDiffAt ℝ 3 A.V (spat p))
    (hp : 0 < A.V (spat p)) :
    MetricC3 (A.metric α) (fun z => (A.metric α z)⁻¹) p :=
  metricC3_literal (metricC3_stat4 hv hp.ne'
    (fun i => (contDiffAt_pi.mp ha i).of_le (by simp)) hg)

theorem kelvin_chart_metricC3 {g : Point → Eikonal.Mat} {Ω : Point → ℝ}
    (h : Chart Ω g) :
    ∀ᶠ y in beyond, MetricC3 (kelvinMetric g) (kelvinInv (inverse g)) y := by
  have hc : ∀ᶠ y in beyond, MetricC3 g (inverse g) (kelvin y) :=
    tendsto_kelvin.eventually h.c3.eventually
  have hp : ∀ᶠ y in beyond, 0 < eucR y := eventually_eucR_gt 0
  filter_upwards [beyond_stable (hc.and hp)] with y hy
  obtain ⟨hg,hh⟩ := hy.self_of_nhds
  have h0 := radS_ne_zero_of_eucR_pos hh
  constructor
  · intro a b
    simp only [kelvinMetric, Matrix.mul_apply]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ => (contDiffAt_reflMat h0 a i).mul
      ((hg.smooth i j).comp y (contDiffAt_kelvin h0))).mul (contDiffAt_reflMat h0 j b)
  · intro a b
    simp only [kelvinInv, Matrix.mul_apply]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ => (contDiffAt_reflMat h0 a i).mul
      ((hg.smoothInv i j).comp y (contDiffAt_kelvin h0))).mul (contDiffAt_reflMat h0 j b)
  · filter_upwards [hy] with z hz
    exact mul_eq_one_comm.mp (kelvinInv_mul_kelvinMetric (radS_ne_zero_of_eucR_pos hz.2)
      (mul_eq_one_comm.mp hz.1.inv.self_of_nhds))
  · exact hy.mono fun _ hz => kelvinMetric_transpose hz.1.symm.self_of_nhds

theorem kelvin_chart_lapse (P : Orbit) :
    ∀ᶠ x in beyond, ContDiffAt ℝ 3 P.V x := by
  filter_upwards [eventually_eucR_gt 0, tendsto_kelvin.eventually (Metric.ball_mem_nhds 0 P.hr)]
    with x hx hm
  have hy : ContDiffAt ℝ 3 (kelvinErnstY P.M P.J) x :=
    (contDiffAt_ernstY_of (kelvin_ne_zero (eucR_pos_iff.mp hx))
      (P.sol.analytic_uM _ hm).contDiffAt (P.sol.analytic_uJ _ hm).contDiffAt).comp x
      (contDiffAt_kelvin (radS_ne_zero_of_eucR_pos hx))
  exact (contDiffAt_ernstVf hy).1

theorem compact_chart_lapse {Ω M J : Point → ℝ} {g : Point → Eikonal.Mat}
    (h : Chart Ω g) (hm : AnalyticAt ℝ M 0) (hj : AnalyticAt ℝ J 0) :
    ∀ᶠ x in puncture, ContDiffAt ℝ 3 (orbitFields Ω M J g).V x := by
  filter_upwards [h.pos,h.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hm.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hj.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hx ho hM hJ
  exact (contDiffAt_ernstVf (potentials_smooth ho hM hJ hx)).1

theorem compact_metricC3 {Ω M J : Point → ℝ} {g : Point → Eikonal.Mat} {α : Form}
    (h : Chart Ω g) (hm : AnalyticAt ℝ M 0) (hj : AnalyticAt ℝ J 0)
    (ha : ∀ᶠ x in puncture, ContDiffAt ℝ ∞ α x) :
    let G := (orbitFields Ω M J g).metric α
    ∀ᶠ x in puncture, MetricC3 G (fun p => (G p)⁻¹) (slice x) := by
  filter_upwards [h.physical_c3,ha,compact_chart_lapse h hm hj] with x hg hα hv
  refine Fields.metricC3 ?_ ?_ ?_ (ernstV_pos _ _)
  · rw [spat_slice]
    exact hg
  · rw [spat_slice]
    exact hα
  · rw [spat_slice]
    exact hv

theorem physical_metricC3 (A : Representative) (h : Chart radS A.orbit.g) :
    ∀ᶠ y in beyond, ∀ p : Event, spat p = y →
      MetricC3 A.metric (fun z => (A.metric z)⁻¹) p := by
  filter_upwards [kelvin_chart_metricC3 h,primitive_beyond A,kelvin_chart_lapse A.orbit]
    with y hg hα hv
  intro p hp
  refine Fields.metricC3 (A := physical A.orbit) (α := shiftComp A.α)
    ?_ ?_ ?_ (A.orbit.V_pos _)
  · rw [hp]
    exact hg
  · rw [hp]
    exact hα.1
  · rw [hp]
    exact hv

theorem physical_vacuum (A : Representative) :
    ∀ᶠ y in beyond, ∀ p : Event, spat p = y →
      ∀ i j, ricci A.metric (fun z => (A.metric z)⁻¹) i j p = 0 := by
  obtain ⟨s,_,hs⟩ := A.vacuum
  filter_upwards [eventually_eucR_gt s] with y hy
  intro p hp
  exact (hs p (show s < eucR (spat p) by rwa [hp])).1.1

theorem kelvin_transport_reverse (P : Orbit) :
    ∀ᶠ x in puncture, Transport (radial P) (physical P) kelvin (-1) x := by
  filter_upwards [puncture_nonzero, (radial_chart P).physical_c3,
    kelvin_out.eventually (kelvin_chart_metricC3 (radial_chart P)),
    kelvin_out.eventually P.W_diff] with x hx hg he hw
  refine ⟨contDiffAt_kelvin (radS_pos hx).ne',?_,mul_eq_one_comm.mp hg.inv.self_of_nhds,
    he.metricNear,?_,?_,hw,kelvin_sign x hx⟩
  · rw [radial,orbitFields,factor_radS]
    exact ADM.pullMetric_double P.g hx
  · change _ = P.V (kelvin x)
    rw [← radial_lapse,kelvin_twice hx]
  · filter_upwards [isOpen_compl_singleton.mem_nhds
      (show x ∈ ({0} : Set Point)ᶜ from hx)] with y hy
    change _ = P.W (kelvin y)
    rw [← radial_twist,kelvin_twice hy]

noncomputable def compactShift (A : Representative) : Form := pullForm kelvin (shiftComp A.α)

theorem compact_primitive (A : Representative) :
    ∀ᶠ x in puncture, (radial A.orbit).Primitive 1 (compactShift A) x := by
  filter_upwards [kelvin_transport_reverse A.orbit,kelvin_out.eventually (primitive_beyond A)]
    with x ht ha
  simpa only [neg_mul_neg,one_mul,compactShift] using ht.primitive ha

theorem compact_link (A : Representative) :
    Link innerEnd atEnd ((radial A.orbit).metric (compactShift A)) A.metric
      (rise kelvin) (rise kelvin) := by
  rw [innerEnd,outer_eq]
  refine spatial_link kelvin_out kelvin_into (puncture_nonzero.mono fun _ hx => kelvin_twice hx)
    (beyond_nonzero.mono fun _ hx => kelvin_twice hx)
    (puncture_nonzero.mono fun _ hx => contDiffAt_kelvin (radS_pos hx).ne')
    (beyond_nonzero.mono fun _ hx => contDiffAt_kelvin (radS_pos hx).ne') ?_
  refine (tendsto_comap.eventually (kelvin_transport_reverse A.orbit)).mono fun p h => ?_
  exact rise_metric (F := kelvin) (A := radial A.orbit) (B := physical A.orbit)
    (α := compactShift A) (β := shiftComp A.α) (p := p)
    (h.smooth.differentiableAt (by simp)) h.metric h.lapse
    (A.orbit.V_pos (kelvin (spat p))).ne' rfl

theorem compact_vacuum (A : Representative) :
    let G := (radial A.orbit).metric (compactShift A)
    ∀ᶠ x in puncture, ∀ μ ν, ricci G (fun p => (G p)⁻¹) μ ν (slice x) = 0 := by
  have hc := radial_chart A.orbit
  have hg := compact_metricC3 hc A.orbit.analytic_mass A.orbit.analytic_current
    ((compact_primitive A).mono fun _ he => he.1)
  have h := compact_link A
  filter_upwards [hg,(slice_tendsto puncture).eventually h.smooth,
    (slice_tendsto puncture).eventually (inner_stable h.metric),
    kelvin_out.eventually (physical_metricC3 A hc),kelvin_out.eventually (physical_vacuum A)]
    with x hm hf he hr hv
  have hs : spat (rise kelvin (slice x)) = kelvin x := by rw [spat_rise,spat_slice]
  exact vacuum_pullback hm (hr _ hs) (hf.of_le (by simp)) he (hv _ hs)

/-- Pull a marked end back to its compact chart. The physical shift is
pulled back with the same inversion, reversing the orientation. -/
noncomputable def compactRepresentative (A : Representative) : Compact where
  Ω := radS
  g := A.orbit.g
  M := A.orbit.M
  J := A.orbit.J
  α := compactShift A
  chart := radial_chart A.orbit
  mass := A.orbit.analytic_mass
  current := A.orbit.analytic_current
  primitive := compact_primitive A
  vacuum := compact_vacuum A

theorem compactRepresentative_link (A : Representative) :
    Link innerEnd atEnd (compactRepresentative A).metric A.metric
      (rise kelvin) (rise kelvin) :=
  compact_link A

theorem compact_adapter (A : Representative) :
    ∃ B : Compact, B.Ω = radS ∧ B.g = A.orbit.g ∧ B.M = A.orbit.M ∧
      B.J = A.orbit.J ∧ B.moments = A.moments :=
  ⟨compactRepresentative A,rfl,rfl,rfl,rfl,rfl⟩

end StationaryEnds.Punctured
