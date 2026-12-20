module

public import StationaryEnds.RiemannianAppendix.AngularMeasure
public import StationaryEnds.RiemannianAppendix.SurfaceEnergy

/-!
# Weighted integrals of surface functions in angular coordinates
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.Angles

open Stokes.Tube

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}

variable (A : Angles Φ P) (B : MetricFace C Φ μ P)


variable [BorelSpace X] [LocallyConnectedSpace X] (H : FaceAtlas Φ P)
include B

theorem angular_map :
    (H.area g).map Subtype.val =
    ((volume.restrict square).withDensity (fun z => ENNReal.ofReal (A.element g z))).map A.u := by
  ext U hU
  have hm := hU.preimage A.smooth.continuous.measurable
  have ht := A.angular_area H B (hU.preimage Φ.symm.continuous.measurable)
  have h₁ : {x : FaceAtlas.face Φ P | Φ x.val ∈ Φ.symm ⁻¹' U} = Subtype.val ⁻¹' U := by
    ext x
    simp
  have h₂ : ((Φ ∘ A.u) ⁻¹' (Φ.symm ⁻¹' U)) = A.u ⁻¹' U := by
    ext z
    simp
  rw [h₁,h₂] at ht
  have := H.finite_area C.smooth.continuous
  have hi : IntegrableOn (A.element g) (square ∩ A.u ⁻¹' U) :=
    ((A.regular C).continuousOn.integrableOn_compact (show IsCompact square from
      isCompact_Icc)).mono_set inter_subset_left
  rw [Measure.map_apply measurable_subtype_coe hU,Measure.map_apply A.smooth.continuous.measurable hU,
    withDensity_apply _ hm,Measure.restrict_restrict hm,inter_comm,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => div_nonneg (sqrt_nonneg _) (sq_nonneg _)),← ht,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable [ProperSpace X]

theorem angular_integral {f : E3 → ℝ} (hf : ContinuousOn f (FaceAtlas.face Φ P)) :
    (∫ x : FaceAtlas.face Φ P, f x.val ∂H.area g) =
      ∫ z in square, f (A.u z) * A.element g z := by
  have he := MeasurableEmbedding.subtype_coe (FaceAtlas.face_closed Φ P).measurableSet
  have hi := (he.integrable_map_iff (μ := H.area g) (g := f)).mpr (H.integrable_face B hf)
  rw [← he.integral_map (μ := H.area g) f,A.angular_map B H]
  rw [A.angular_map B H] at hi
  rw [integral_map A.smooth.continuous.measurable.aemeasurable hi.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (A.regular C).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ A.element g z from
      div_nonneg (sqrt_nonneg _) (sq_nonneg _)),smul_eq_mul,mul_comm])

end Cut.Angles

end StationaryEnds.RiemannianAppendix
