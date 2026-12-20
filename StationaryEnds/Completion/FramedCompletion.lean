module

public import StationaryEnds.Completion.ProductClassification

/-!
# The literal pullback as a framed physical representative

The punctured radial chart of Theorem 2 has negative Jacobian in both
regimes. For a smooth shift, using this chart in all the physical fields
gives exactly the input to the framed classification of Theorem 1.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


open Matrix Eikonal StationaryEnds.Punctured SectionChange

variable {Y : R3 → R3} {Q : MetricField} {U : Pair} {r : ℝ} {v w : Scalar}
  {α : Coords → Coords} {n : ℕ}

/-- One spatial inversion, with nondegeneracy from the inverse on the punctured germ. -/
theorem ExteriorCompletion.determinant
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α) :
    ∀ᶠ z in puncture, (jacMat (radialChange Y) z).det < 0 := by
  have ht := rise_opposite d hs (h.link d hs hv)
  filter_upwards [(slice_tendsto puncture).eventually ht, ChartChange.smooth d] with z hz hf
  rw [rise_jac (by rw [spat_slice]; exact hf.differentiableAt (by simp)),
    det_affA,one_mul,spat_slice] at hz
  exact hz

/-- Identify the physical fields with their literal pullbacks. The analytic fields
obtained by inverting the Hansen variables need agree with them only on the tail. -/
noncomputable def withPotentials (A : StationaryEnds.Punctured.PhysicalEnd)
    (V W : Coords → ℝ)
    (he : ∀ᶠ z in puncture, A.V z = V z ∧ A.W z = W z) :
    StationaryEnds.Punctured.PhysicalEnd where
  V := V
  W := W
  γ := A.γ
  α := A.α
  Ω := A.Ω
  h := A.h
  M := A.M
  J := A.J
  chart := A.chart
  mass := A.mass
  current := A.current
  positive := (he.and A.positive).mono fun _ h => h.1.1 ▸ h.2
  metric_extension := A.metric_extension
  mass_extension := by
    filter_upwards [he,A.mass_extension] with z hz hm
    rwa [← hz.1,← hz.2]
  current_extension := by
    filter_upwards [he,A.current_extension] with z hz hj
    rwa [← hz.1,← hz.2]
  shift := A.shift
  twist := by
    filter_upwards [puncture_stable he,A.twist] with z hz ht
    have hw : A.W =ᶠ[𝓝 z] W := hz.mono fun _ h => h.2
    intro i j
    simp only [ht,twistComp,hz.self_of_nhds.1,pd_congr hw]
  vacuum := by
    have hg : A.metric =ᶠ[innerEnd] stat4 V A.α A.γ := by
      filter_upwards [tendsto_comap.eventually he] with p hp
      rw [StationaryEnds.Punctured.PhysicalEnd.metric,stat4,stat4,hp.1]
    filter_upwards [A.vacuum,(slice_tendsto puncture).eventually (inner_stable hg)] with z hv hh
    have hi : (fun p => (A.metric p)⁻¹) =ᶠ[𝓝 (slice z)] fun p => (stat4 V A.α A.γ p)⁻¹ :=
      hh.mono fun _ h => congrArg Inv.inv h
    intro i j
    rw [← ricci_congr hh hi]
    exact hv i j

/-- The radial chart, standard frame and unmodified physical potentials of
the original end. The same pullback defines a representative for Theorem 1. -/
noncomputable def ExteriorCompletion.framed
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) : FramedEnd :=
  let B : Compact :=
    ⟨radS,inCoords (pulledG Q Y),inCoords (U 0),inCoords (U 1),
      StationaryEnds.Punctured.pullForm (radialChange Y) α,
      h.full.toChart,h.full.mass,h.full.current,
      h.primitive d hs hv ha,h.vacuum d hs hv ha⟩
  let A := withPotentials (StationaryEnds.Punctured.PhysicalEnd.ofCompact B)
    (inCoords v ∘ radialChange Y) (inCoords w ∘ radialChange Y)
    (h.lapse_twist ((ChartChange.forward d).eventually hv.near |>.mono
      fun _ hx => hx.self_of_nhds.lapse))
  ⟨A,Frame.standard B.chart.base⟩

/-- The same radial map pulls the actual four-dimensional metric back
to this representative, before any quotient by isometries. -/
theorem ExteriorCompletion.framed_link
    (h : ExteriorCompletion Q (hansenPair v w) Y r U)
    (d : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hv : VacuumExterior n Q v w α)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) :
    Link innerEnd Marked.atEnd (h.framed d hs hv ha).spacetime.metric
      (stat4 (inCoords v) α (inCoords Q))
      (rise (radialChange Y)) (rise (ADM.inCoords d.chart.symm)) := by
  have hl := h.link d hs hv
  have he := h.lapse_twist ((ChartChange.forward d).eventually hv.near |>.mono
    fun _ hx => hx.self_of_nhds.lapse)
  refine { hl with metric := ?_ }
  filter_upwards [hl.metric,tendsto_comap.eventually he] with p hp hx
  refine hp.trans ?_
  rw [Fields.metric,stat4,hx.1]
  rfl

end StationaryEnds.Completion.Coupled.Ernst
