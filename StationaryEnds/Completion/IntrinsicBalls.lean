module

public import StationaryEnds.Completeness.ExteriorDistance

/-!
# Intrinsic ball volumes in coordinates
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section



open Coupled.Ernst
variable {g : E3 → Bil3} (C : MetricConnection g)

/-- At radius zero the exterior distance is the full Riemannian distance. -/
theorem exterior_zero (x y : E3) :
    ADM.exteriorDistance (chartMetric g) 0 x y = distance C x y := by
  refine le_antisymm ?_ (by rw [← intrinsic_distance]; exact
    Completeness.intrinsic_le_exterior C.smooth.continuous x y)
  refine le_of_forall_gt fun r hr => ?_
  let : RiemannianBundle fiber := ⟨(riemannian C).toRiemannianMetric⟩
  obtain ⟨q,hx,hy,hc,hh,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hp : ADM.ExteriorPath 0 x y q := ⟨hc.contDiff,hx,hy,fun _ _ => norm_nonneg _⟩
  unfold ADM.exteriorDistance
  apply lt_of_le_of_lt (iInf₂_le _ hp)
  rw [hp.length_eq (Completeness.chart_continuous C.smooth.continuous 0),Completeness.chart_speed]
  unfold Completeness.speed
  rw [← length_eq C zero_le_one (fun _ _ => hp.1.contDiffAt)]
  exact hh

theorem ball_volume (o : E3) (R : ℝ) :
    measure C (ball (chart C o) R) =
      ∫⁻ x in {x | ADM.exteriorDistance (chartMetric g) 0 x o < ENNReal.ofReal R},
        ENNReal.ofReal (Real.sqrt ((chartMetric g x).det)) := by
  have hs : (chart C) ⁻¹' ball (chart C o) R =
      {x | ADM.exteriorDistance (chartMetric g) 0 x o < ENNReal.ofReal R} := by
    ext x
    rw [mem_preimage,mem_ball,mem_ofPred_eq,exterior_zero C,chart_dist]
    by_cases hp : 0 < R
    · rw [← ENNReal.ofReal_lt_ofReal_iff hp, ENNReal.ofReal_toReal (distance_finite C _ _)]
    · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt hp),
        not_lt.mpr ((le_of_not_gt hp).trans ENNReal.toReal_nonneg)]
  rw [measure, Completeness.chartVolume, Measure.map_apply (chart C).measurable
    measurableSet_ball,withDensity_apply _ ((chart C).measurable measurableSet_ball),hs]
  simp only [Blowdown.density,MetricConnection.chart_gram]

end

end StationaryEnds.Completion.Geometry
