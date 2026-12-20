module

public import StationaryEnds.RiemannianAppendix.BlowdownFlatDisks
public import StationaryEnds.RiemannianAppendix.VacuumComparison
public import StationaryEnds.RiemannianAppendix.SimultaneousDisks
public import StationaryEnds.RiemannianAppendix.DiskGluing

/-!
# Pointed flat blowdowns from the vacuum equations

Take a positive-volume marked point at a sequence of large scales.
The limiting realization admits simultaneous flat disks. In particular
neither stationarity on a proposed limit nor radial normal coordinates
on that limit are input data.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open Completion.Coupled.Ernst

namespace Physical

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X}
  {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {v : E3 → ℝ} {α : Coords → Coords}

omit [ProperSpace X] [BorelSpace X] in
lemma volume_ball (h : Physical μ Φ g) (x : E3) {r : ℝ} (hr : 0 < r) :
    0 < μ (Φ '' closedBall x r) ∧ μ (Φ '' closedBall x r) < ⊤ := by
  rw [← ENNReal.toReal_pos_iff,← measureReal_def,h.vol _ (isCompact_closedBall _ _)]
  have hp (z : E3) : 0 < density (g z) :=
    Real.sqrt_pos_of_pos (h.connection.gram_positive z).det_pos
  have hs : ContinuousOn (fun z => density (g z)) (closedBall x r) := (density_continuous.comp h.smooth.continuous).continuousOn
  rw [integral_pos_iff_support_of_nonneg (fun z => (hp z).le)
    (hs.integrableOn_compact (isCompact_closedBall x r)),
    Function.support_eq_univ (fun z => (hp z).ne'),Measure.restrict_apply_univ]
  exact measure_closedBall_pos _ _ hr

omit [ProperSpace X] [BorelSpace X] in
lemma positive_open (h : Physical μ Φ g) : μ.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩
  have ht : Φ ⁻¹' U ∈ 𝓝 (Φ.symm x) :=
    Φ.continuous.continuousAt.preimage_mem_nhds (by rw [Φ.apply_symm_apply]; exact hU.mem_nhds hx)
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  exact ((h.volume_ball _ hr).1.trans_le (measure_mono (image_subset_iff.mpr hb))).ne'

omit [ProperSpace X] [BorelSpace X] in
lemma finite_compacts (h : Physical μ Φ g) : IsFiniteMeasureOnCompacts μ := by
  constructor
  intro K hK
  obtain ⟨r,hr⟩ := (Φ.isCompact_preimage.mpr hK).isBounded.subset_closedBall 0
  apply lt_of_le_of_lt _ (h.volume_ball 0 (show 0 < max r 1 from lt_max_of_lt_right one_pos)).2
  apply measure_mono
  intro y hy
  exact ⟨Φ.symm y,closedBall_subset_closedBall (le_max_left _ _)
    (hr (by rw [mem_preimage,Φ.apply_symm_apply]; exact hy)),Φ.apply_symm_apply y⟩

theorem flat_disks (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)
    (hv : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x)
    {b : ℝ} (hb : 0 < b) {S : ℕ → ℝ} {p : ℕ → E3} (hS : Tendsto S atTop atTop)
    (hp : ∀ n, Pass μ Φ o b (S n) (p n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : PointedGH Φ o (S ∘ σ) (p ∘ σ),
      Q.Thick μ ∧ ∃ D : Disks Q g, Nonempty (Glued D) ∧ D.FlatGeometry h.connection := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  let : IsFiniteMeasureOnCompacts μ := h.finite_compacts
  let : μ.IsOpenPosMeasure := h.positive_open
  obtain ⟨r,⟨hn,hal⟩,hr⟩ := ((h.comparison_of_vacuum o hv ha).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨w,hw⟩ := RawVacuumAt.stationary hv (chartMetric_smooth h.smooth)
  obtain ⟨σ,hσ,Q,ht,⟨D⟩⟩ := vacuum_disks h ha h.connection hn hr hv hb hS hp
  have hg := intrinsic_segments h.connection h ha
  have hs := hS.comp hσ.tendsto_atTop
  obtain ⟨G⟩ := D.glued h.connection hg hs
  exact ⟨σ,hσ,Q,ht,D,⟨G⟩,G.flat h.connection h hg hs ht hal (hw.mono fun _ h' => h'.2)⟩

end Physical

end StationaryEnds.RiemannianAppendix.Blowdown
