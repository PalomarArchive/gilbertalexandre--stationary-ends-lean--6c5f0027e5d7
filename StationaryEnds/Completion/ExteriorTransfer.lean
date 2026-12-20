module

public import StationaryEnds.Completion.FullClassification
public import StationaryEnds.Completeness.ExteriorConformal

/-!
# The exterior completeness criterion depends only on the metric germ
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section

open SectionChange Coupled.Ernst StationaryEnds.Punctured Elliptic
open ADM (infinity)
open Marked (Transform atEnd Admissible)
open Matrix

variable {Q Q' : MetricField} {R T : ℝ}

/-- Restricting the path class to a smaller tail increases distance.
Only agreement on that tail is used. -/
theorem exterior_mono (h : R ≤ T) (he : ∀ x : E3, T ≤ ‖x‖ → Q x = Q' x) (x y : E3) :
    ADM.exteriorDistance Q R x y ≤ ADM.exteriorDistance Q' T x y := by
  refine le_iInf₂ fun c hc => ?_
  have hh : ADM.ExteriorPath R x y c :=
    ⟨hc.1,hc.2.1,hc.2.2.1,fun s hs => h.trans (hc.2.2.2 s hs)⟩
  refine iInf₂_le_of_le c hh ?_
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [ADM.speed,ADM.speed,he _ (hc.2.2.2 _ (Ioc_subset_Icc_self hs))]

theorem exterior_transfer (h : ADM.CompleteTowardInfinity Q) (he : Q =ᶠ[infinity] Q')
    (hc : ∀ᶠ x in infinity, ∀ i j, ContinuousAt (fun y => Q' y i j) x) :
    ADM.CompleteTowardInfinity Q' := by
  obtain ⟨R,hR,hh⟩ := h
  obtain ⟨r,_,hr⟩ := ADM.eventually_iff.mp (he.and hc)
  let T := max R (r+1)
  have hRT : R ≤ T := le_max_left _ _
  have hT := hR.trans_le hRT
  have ht (x : E3) (hx : T ≤ ‖x‖) := hr x ((lt_add_one r).trans_le
    ((le_max_right R (r+1)).trans hx))
  refine ⟨T,hT,fun x hx => ⟨fun y hy => ADM.exterior_distance_finite hT
    (fun i j z hz => ((ht z hz).2 i j).continuousWithinAt) hx hy,?_⟩⟩
  exact tendsto_nhds_top_mono' (hh x (hRT.trans hx)).2 (exterior_mono hRT
    (fun z hz => (ht z hz).1) x)

lemma exterior_chart {g : E3 → Bil3} (C : MetricConnection g)
    (he : Q =ᶠ[infinity] chartMetric g) (h : ADM.CompleteTowardInfinity Q) :
    Completeness.Complete g :=
  (Completeness.complete_iff_exterior C).mpr
    (exterior_transfer h he (Eventually.of_forall fun _ _ _ =>
      ((C.smooth.continuous.clm_apply continuous_const).clm_apply continuous_const).continuousAt))

end

end StationaryEnds.Completion.Geometry
