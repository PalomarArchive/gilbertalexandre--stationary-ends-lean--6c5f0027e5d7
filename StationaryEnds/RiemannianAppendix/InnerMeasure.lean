module

public import StationaryEnds.RiemannianAppendix.UnitTrace

/-!
# Physical volume on the rescaled compact inner metric

The intrinsic and subspace topologies agree, so the pullback
of volume is a finite Borel measure. Regular closedness supplies
positive measure to every nonempty relatively open set.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.LengthDomain

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {S : Set X} {R : ℝ}
variable (U : LengthDomain Φ S R) (μ : Measure X)

def volume : Measure U.Point := ENNReal.ofReal (R^3)⁻¹ • μ.comap U.e

omit [MeasurableSpace X] [BorelSpace X] in
theorem closed_embedding : Topology.IsClosedEmbedding U.e :=
  U.continuous.isClosedEmbedding U.inj

theorem measurable_embedding : MeasurableEmbedding U.e :=
  U.closed_embedding.measurableEmbedding

theorem volume_image (V : Set U.Point) :
    U.volume μ V = ENNReal.ofReal (R^3)⁻¹ * μ (U.e '' V) := by
  rw [volume,smul_apply,U.measurable_embedding.comap_apply]
  rfl

theorem preimage (V : Set X) :
    U.volume μ (U.e ⁻¹' V) = ENNReal.ofReal (R^3)⁻¹ * μ (V ∩ S) := by
  rw [U.volume_image,image_preimage_eq_inter_range,U.image]

theorem volume_eq (V : Set X) :
    (U.volume μ).real (U.e ⁻¹' V) = μ.real (V ∩ S) / R^3 := by
  have hr := U.scale
  rw [Measure.real_def,Measure.real_def,U.preimage,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),div_eq_inv_mul]

instance finite [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasure (U.volume μ) where
  measure_univ_lt_top := by
    rw [U.volume_image,image_univ,U.image]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      U.compact.measure_lt_top.ne)

theorem positive_volume [μ.IsOpenPosMeasure] (hs : S ⊆ closure (interior S)) :
    (U.volume μ).IsOpenPosMeasure := by
  constructor
  intro V hv hne
  obtain ⟨D,hd,rfl⟩ := U.embedding.isInducing.isOpen_iff.mp hv
  obtain ⟨p,hp⟩ := hne
  have ho := mem_closure_iff.mp (hs p.mem) D hd hp
  have hpos : 0 < μ (D ∩ S) := lt_of_lt_of_le
    ((hd.inter isOpen_interior).measure_pos μ ho) (measure_mono (inter_subset_inter_right _ interior_subset))
  rw [U.preimage]
  have hr := U.scale
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos.ne'

end Cut.LengthDomain

end StationaryEnds.RiemannianAppendix
