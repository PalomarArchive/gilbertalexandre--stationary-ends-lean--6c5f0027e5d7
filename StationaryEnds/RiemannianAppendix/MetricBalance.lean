module

public import StationaryEnds.RiemannianAppendix.RotatedDifferential

/-!
# Balance identities for physical metric levels

The regular cut component has its actual Euclidean area measure,
with the smooth density supplied by the positive change of frame.
This supplies the input identities for the surface Poisson problem.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff
open MetricConnection

namespace Cut.FaceAtlas

open Surface

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)
variable [ProperSpace X] [PreconnectedSpace X]
include B

theorem metricLevel : MetricLevel C (T.pull Φ) (face Φ P) where
  toEmbedded := embedded B
  smoothLevel _ hx := (defining B hx).1
  positive _ hx := B.F.positive _ (mem_of_mem_nhds (neighborhood B hx))
  levelEq := ⟨T.t,fun _ hx => (defining B hx).2.2⟩

theorem metricBalance :
    MetricBalance C (T.pull Φ) (face Φ P) A.euclidean
      (fun x => density (g x) (normal (T.pull Φ)) x) where
  toBalanced := A.balanced B
  density _ hx := by
    obtain ⟨hs,hp⟩ := density_smooth C (unit_near B hx)
    exact ⟨hs.of_le (by simp),hp⟩
  trace u hu := by
    let V := globalStar g (normal (T.pull Φ)) u
    have hv : ∀ x ∈ face Φ P, ContDiffAt ℝ 1 V x := fun x hx =>
      globalStar_smooth C (unit_near B hx) (hu x hx)
    refine Eq.trans ?_ (A.stokes B V hv)
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (globalStar_curl C (hu _ x.property) ((metricLevel B).smoothLevel _ x.property)
        ((metricLevel B).positive _ x.property) (unit_near B x.property)).symm)


omit [PreconnectedSpace X] in
theorem metricGauss_integral :
    (∫ x : face Φ P, density (g x.val) (normal (T.pull Φ)) x.val *
        metricGauss C (T.pull Φ) x.val ∂A.euclidean) =
      ∫ x : face Φ P, intrinsic T C Φ x.val ∂A.area g := by
  have hR := B.scale
  have h : ContinuousOn (intrinsic T C Φ) (face Φ P) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (curvature_continuous B.F B.scale B.regular)
  have hk : ContinuousOn (metricGauss C (T.pull Φ)) (face Φ P) := by
    refine (h.div_const (R^2)).congr fun x _ => ?_
    change _ = R^2 * metricGauss C (T.pull Φ) x / R^2
    rw [mul_div_cancel_left₀ _ (by positivity)]

  have hd : ContinuousOn (fun x => density (g x) (normal (T.pull Φ)) x) (face Φ P) :=
    fun _ hx => (density_smooth C (unit_near B hx)).1.continuousAt.continuousWithinAt
  refine A.transfer B (hd.mul hk) h ?_
  intro x _
  exact mul_left_comm _ _ _

omit [PreconnectedSpace X] in
theorem metricGauss_zero
    (hz : (∫ x : face Φ P, intrinsic T C Φ x.val ∂A.area g) = 0) :
    (∫ x : face Φ P, density (g x.val) (normal (T.pull Φ)) x.val *
        metricGauss C (T.pull Φ) x.val ∂A.euclidean) = 0 :=
  (A.metricGauss_integral B).trans hz

end Cut.FaceAtlas

end StationaryEnds.RiemannianAppendix
