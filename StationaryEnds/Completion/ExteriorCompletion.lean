module

public import StationaryEnds.Completion.VacuumExterior

/-!
# Exterior charts and analytic fields at infinity

In either exterior chart the conformal identities hold for the original
metric and potentials. The metric pullback includes the derivative of the
straightening map and the inversion.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Eikonal

variable {Y : R3 → R3} {Q : MetricField} {Z U : Pair} {r : ℝ}

theorem completeMetric_pulledG (Q : MetricField) (Y : R3 → R3) :
    completeMetric (pulledG Q Y) = pulledG Q Y := by
  funext x
  by_cases h : x = 0
  · simp only [h, completeMetric_zero, pulledG, compactMetric, ite_true]
  · have hx : x ∈ punct (‖x‖ + 1) :=
      ⟨mem_ball_zero_iff.mpr (by linarith),h⟩
    exact completeMetric_eq _ hx

theorem completed_pulledG_analytic (h : KelvinCompletion r (pulledG Q Y) (pulledU Z Y) U)
    (i j : Fin 3) : AnalyticAt ℝ (fun y => pulledG Q Y y i j) 0 := by
  have hm := h.fields.metric i j _ (mem_ball_self h.radius)
  rwa [completeMetric_pulledG] at hm

theorem completed_full (h : KelvinCompletion r (pulledG Q Y) (pulledU Z Y) U) :
    FullCompletion radS (inCoords (U 0)) (inCoords (U 1)) (inCoords (pulledG Q Y)) := by
  simpa only [completeMetric_pulledG] using h.orbit

theorem completed_gauge (h : KelvinCompletion r (pulledG Q Y) (pulledU Z Y) U) :
    ∀ᶠ z in 𝓝 (0:Coords), inCoords (pulledG Q Y) z *ᵥ z = z := by
  have hg := h.fields.radial
  rw [completeMetric_pulledG] at hg
  exact (coordMap_ball h.radius).mono fun _ hz => hg _ hz

theorem completed_metric (h : KelvinCompletion r (pulledG Q Y) (pulledU Z Y) U)
    (hy : ∀ᶠ x in ADM.infinity, ContDiffAt ℝ 1 Y x) :
    ∀ᶠ z in 𝓝[≠] (0 : Coords),
      inCoords (pulledG Q Y) z = (radS z)^2 • pullMetric (radialChange Y) (inCoords Q) z := by
  have hn : Tendsto coordMap (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hp := (coordMap.continuous.continuousAt (x := 0)).tendsto
    rw [map_zero] at hp
    exact tendsto_nhdsWithin_iff.mpr ⟨hp.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hz => coordMap_ne_zero hz⟩
  have hs := (completed_full h).symm
  filter_upwards [(completed_gauge h).filter_mono nhdsWithin_le_nhds,
    hs.filter_mono nhdsWithin_le_nhds, hn.eventually (ADM.invert_tendsto.eventually hy),
    self_mem_nhdsWithin] with z hG hS hY hz
  rw [pullMetric_radialChange hz hY hS hG, StationaryEnds.confMetric, smul_smul,
    radS_eq_sqR, invSq, mul_inv_cancel₀ (pow_ne_zero _ (sqR_pos hz).ne'), one_smul]

theorem completed_potentials (h : KelvinCompletion r (pulledG Q Y) (pulledU Z Y) U) :
    ∀ᶠ z in 𝓝[≠] (0 : Coords), ∀ k,
      inCoords (U k) z = inCoords (Z k) (radialChange Y z) / Real.sqrt (radS z) := by
  filter_upwards [coordMap_punct h.radius] with z hz
  intro k
  have hn := coord_ne_zero hz
  have he : inCoords (U k) z = inCoords (pulledU Z Y k) z := h.agrees k hz
  rw [he, radS_eq_sqR, ← pulledU_change Z Y hn k,
    eq_div_iff (Real.sqrt_pos.mpr (sqR_pos hn)).ne', mul_comm]

/-- Analytic conformal fields in a given physical chart after the indicated
change of exterior coordinates. The metric identity uses the Jacobian of
the full coordinate map, including the inversion. -/
structure ExteriorCompletion (Q : MetricField) (Z : Pair) (Y : R3 → R3)
    (r : ℝ) (U : Pair) : Prop where
  completion : KelvinCompletion r (pulledG Q Y) (pulledU Z Y) U
  metric : ∀ᶠ z in 𝓝[≠] (0 : Coords),
    inCoords (pulledG Q Y) z = (radS z)^2 • pullMetric (radialChange Y) (inCoords Q) z
  potentials : ∀ᶠ z in 𝓝[≠] (0 : Coords), ∀ k,
    inCoords (U k) z = inCoords (Z k) (radialChange Y z) / Real.sqrt (radS z)

theorem ExteriorCompletion.of_bounds
    (h : KelvinBounds r (pulledG Q Y) (pulledU Z Y))
    (ho : ∀ y ∈ punct r, CoordinateOrbit (pulledG Q Y) (fun t => (pulledG Q Y t)⁻¹)
      (pulledU Z Y) (vec y))
    (hy : ∀ᶠ x in ADM.infinity, ContDiffAt ℝ 1 Y x) :
    ∃ s : ℝ, ∃ U : Pair, ExteriorCompletion Q Z Y s U := by
  obtain ⟨s,_,u,he⟩ := h.analytic_completion ho
  exact ⟨s,u,he,completed_metric he hy,completed_potentials he⟩

theorem ExteriorCompletion.full (h : ExteriorCompletion Q Z Y r U) :
    FullCompletion radS (inCoords (U 0)) (inCoords (U 1)) (inCoords (pulledG Q Y)) :=
  completed_full h.completion

theorem ExteriorCompletion.gauge (h : ExteriorCompletion Q Z Y r U) :
    ∀ᶠ z in 𝓝 (0:Coords), inCoords (pulledG Q Y) z *ᵥ z = z :=
  completed_gauge h.completion

theorem ExteriorCompletion.metric_analytic (h : ExteriorCompletion Q Z Y r U) (i j : Fin 3) :
    AnalyticAt ℝ (fun y => pulledG Q Y y i j) 0 :=
  completed_pulledG_analytic h.completion i j

/-- Radial entry in the original inverted coordinates. -/
theorem PhysicalEnd.analytic_radial (h : PhysicalEnd 5 Q Z)
    (ha : ∀ᶠ y in ADM.infinity, Q y *ᵥ vec y = vec y) :
    ∃ r : ℝ, ∃ U : Pair, ExteriorCompletion Q Z id r U := by
  obtain ⟨r,hb,ho⟩ := h.radial ha
  rw [← pulledG_id] at hb ho
  exact ExteriorCompletion.of_bounds (Z := Z) (Y := id) hb ho
    (Eventually.of_forall fun _ => contDiffAt_id)

/-- Cartesian entry including construction of the outgoing geodesic chart. -/
theorem PhysicalEnd.analytic_cartesian (h : PhysicalEnd 7 Q Z) :
    ∃ d, Straightens 6 (exteriorConnection (physicalForm Q)) d ∧
      ∃ r : ℝ, ∃ U : Pair, ExteriorCompletion Q Z (displaced d) r U := by
  obtain ⟨d,r,hd,hb,ho⟩ := h.cartesian
  exact ⟨d,hd,ExteriorCompletion.of_bounds hb ho
    (hd.estimate_change.smooth.mono fun _ he => he.of_le (by norm_num))⟩

variable {v w : Scalar} {α : Coords → Coords}

/-- Stationary four-dimensional vacuum and the five-derivative radial
falloff suffice for analytic completion. -/
theorem VacuumExterior.analytic_radial (h : VacuumExterior 5 Q v w α)
    (ha : ∀ᶠ y in ADM.infinity, Q y *ᵥ vec y = vec y) :
    ∃ r : ℝ, ∃ U : Pair, ExteriorCompletion Q (hansenPair v w) id r U :=
  h.orbit.analytic_radial ha

/-- Stationary four-dimensional vacuum and the seven-derivative Cartesian
falloff suffice for analytic completion after straightening. -/
theorem VacuumExterior.analytic_cartesian (h : VacuumExterior 7 Q v w α) :
    ∃ d, Straightens 6 (exteriorConnection (physicalForm Q)) d ∧
      ∃ r : ℝ, ∃ U : Pair, ExteriorCompletion Q (hansenPair v w) (displaced d) r U :=
  h.orbit.analytic_cartesian

end Ernst

end StationaryEnds.Completion.Coupled
