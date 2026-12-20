module

public import StationaryEnds.RiemannianAppendix.AreaComparison
public import StationaryEnds.RiemannianAppendix.BlowdownColumnRound
public import StationaryEnds.Completion.SurfaceBasis

/-!
# Regular embedded surfaces underlying the physical cuts

The same level that defines the compact component provides its
Euclidean unit normal. The unscaled Euclidean area measure uses
the existing chart cells with the flat Gram determinant.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff RealInnerProductSpace
open Blowdown MetricConnection

namespace Cut.FaceAtlas

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)

def euclidean : Measure (face Φ P) :=
  ENNReal.ofReal (R^2) • A.area (fun _ => innerSL ℝ)

instance finite_euclidean : IsFiniteMeasure A.euclidean := by
  have := A.finite_area (g := fun _ => innerSL ℝ) continuous_const
  constructor
  rw [euclidean,smul_apply,smul_eq_mul]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne)

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem euclidean_eq (f : E3 → ℝ) :
    (∫ x : face Φ P, f x.val ∂A.euclidean) =
      R^2 * ∫ x : face Φ P, f x.val ∂A.area (fun _ => innerSL ℝ) := by
  rw [euclidean,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (sq_nonneg _)]

variable [ProperSpace X]

theorem integrable_on_face (hR : 0 < R)
    {f : E3 → ℝ} (hf : ContinuousOn f (face Φ P)) :
    Integrable (fun x : face Φ P => f x.val) A.euclidean := by
  have := isCompact_iff_compactSpace.mp (compact hR P Φ)
  exact (continuousOn_iff_continuous_domRestrict.mp hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integrable_total {m : E3 → Bil3} (hm : Continuous m) (hR : 0 < R)
    {f : E3 → ℝ} (hf : ContinuousOn f (face Φ P)) : Integrable f (A.total m) := by
  have := isCompact_iff_compactSpace.mp (compact hR P Φ)
  have := A.finite_area hm
  rw [← A.map_area,(MeasurableEmbedding.subtype_coe (face_closed Φ P).measurableSet).integrable_map_iff]
  exact (continuousOn_iff_continuous_domRestrict.mp hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include B

omit [ProperSpace X] in
theorem defining {x : E3} (hx : x ∈ face Φ P) :
    ContDiffAt ℝ ∞ (T.pull Φ) x ∧ fderiv ℝ (T.pull Φ) x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ face Φ P ↔ T.pull Φ y = T.t := by
  have h₀ := P.frontier_subset (T.closed B.scale) hx
  have hs : x ∈ T.strip Φ := by
    simpa using GradientFlow.face_strip (Φ := Φ) B.scale B.regular h₀
  have he := C.normalized_speed (B.F.positive _ hs)
  refine ⟨B.F.regular _ hs,fun h => ?_,?_⟩
  · rw [h] at he
    exact zero_ne_one he
  filter_upwards [Φ.continuous.continuousAt.eventually
    (B.F.toFlow.face_near B.regular B.scale hx)] with y hy
  exact ⟨fun hm => T.boundary B.scale (P.frontier_subset (T.closed B.scale) hm),hy⟩

theorem embedded [PreconnectedSpace X] :
    Surface.Embedded (face Φ P) (Surface.normal (T.pull Φ)) where
  compact := compact B.scale P Φ
  connected := Φ.isConnected_preimage.mpr
    (P.face_connected Φ (T.closed B.scale) (T.connected B.scale))
  level := ⟨T.pull Φ,T.t,rfl,fun _ hx => defining B hx⟩

end Cut.FaceAtlas

end StationaryEnds.RiemannianAppendix
