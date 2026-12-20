module

public import StationaryEnds.Completion.SimultaneousAsymptotics
public import StationaryEnds.Completion.OrbitScaling
public import StationaryEnds.Completion.SectorFrames
public import StationaryEnds.Completion.FlatGeometry
public import StationaryEnds.Completion.FrameGluing
public import StationaryEnds.Completion.StationaryChange

/-!
# From weak metric asymptotics to the radial entry estimates

The time normalization is derived from the orbit equations. The
subcritical Hansen estimate controls curvature derivatives, which
in turn give the decaying coframe defect on overlapping sectors.
Correcting this coframe produces the chart where the reciprocal
radius barrier applies. Its critical rate is retained under the
outgoing geodesic change of coordinates.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6

variable {Q : MetricField} {v w : Scalar} {s d : ℝ} {e : OpenPartialHomeomorph R3 R3}

theorem Normalization.improve (h : Normalization Q v w s d) :
    ∃ e : OpenPartialHomeomorph R3 R3, ImprovedExterior (scaledMetric Q s) e := by
  obtain ⟨Γ,hg⟩ := h.flat.hansen_geometry h.rate
    (h.stationary.mono fun _ hx => hx.smooth_hansen)
    (h.stationary.mono fun _ hx => hx.physical_orbit)
  obtain ⟨F,G,hf,hk,he⟩ := hg.sectors
  exact h.flat.glue_frames hg hf hk he

noncomputable def improvedPair (v w : Scalar) (s d : ℝ)
    (e : OpenPartialHomeomorph R3 R3) : Pair :=
  hansenPair (scaledLapse v s ∘ e.symm) (scaledTwist w s d ∘ e.symm)

theorem Normalization.physical (h : Normalization Q v w s d)
    (he : ImprovedExterior (scaledMetric Q s) e) (n : ℕ) :
    PhysicalEnd n (changedMetric (scaledMetric Q s) e) (improvedPair v w s d e) := by
  have ho := StationaryAt.improved he h.flat h.stationary
  have ht (k : Fin 2) : Tendsto (improvedPair v w s d e k) infinity (𝓝 0) := by
    fin_cases k
    · exact ((h.rate 0).tendsToZero (by norm_num)).comp he.backward
    · exact ((h.rate 1).tendsToZero (by norm_num)).comp he.backward
  have hz (k : Fin 2) : Growth cartesian (-1) (improvedPair v w s d e k) :=
    weight.critical_decay he.flat (he.metric 1) (ho.mono fun _ hx => hx.absorbing k) (ht k)
  exact ⟨he.symmetric,he.metric n,
    he.flat.estimate_hansen (β:=1) hz (ho.mono fun _ hx => hx.smooth_hansen)
      (ho.mono fun _ hx => hx.physical_orbit) n,
    ho.mono fun _ hx => hx.physical_orbit⟩

/-- One normalization, a smooth improved exterior and a single
outgoing radial chart with analytic compactification. -/
structure StationaryEntry (Q : MetricField) (v w : Scalar) (s d : ℝ)
    (e : OpenPartialHomeomorph R3 R3) (u : R3 → R3) : Prop where
  normalization : Normalization Q v w s d
  chart : ImprovedExterior (scaledMetric Q s) e
  physical : ∀ n, PhysicalEnd n (changedMetric (scaledMetric Q s) e) (improvedPair v w s d e)
  radial : RadialEntry (changedMetric (scaledMetric Q s) e) (improvedPair v w s d e) u

theorem FlatChart.complete (h : FlatChart Q)
    (ho : ∀ᶠ x in infinity, StationaryAt Q v w x) :
    ∃ s d e u, StationaryEntry Q v w s d e u := by
  obtain ⟨s,d,hn⟩ := h.normalize ho
  obtain ⟨e,he⟩ := hn.improve
  obtain ⟨u,hu⟩ := all_order_entry (hn.physical he) he.regular
  exact ⟨s,d,e,u,hn,he,hn.physical he,hu⟩


end StationaryEnds.Completion.Coupled.Ernst
