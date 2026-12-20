module

public import StationaryEnds.RiemannianAppendix.BlowdownMeasured

/-!
# Polar boxes in local normal coordinates

Split the three Euclidean parameter directions orthogonally into a
radial factor and a tangent plane. A Euclidean cylinder then represents
a polar box exactly even for an unspecified metric on the link.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Choose an orthonormal splitting. Orientations play no role in volumes. -/
def orthogonal : E3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Plane) := by
  have h : Module.finrank ℝ (WithLp 2 (ℝ × Plane)) = 3 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane).toLinearEquiv.finrank_eq]
    simp [Plane,Module.finrank_prod]
  exact ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × Plane))).reindex (finCongr h)).repr.symm

def split : E3 ≃L[ℝ] ℝ × Plane :=
  orthogonal.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane)

lemma split_norm (x : E3) : ‖x‖ ^ 2 = (split x).1 ^ 2 + ‖(split x).2‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (orthogonal x)
  rw [orthogonal.norm_map,Real.norm_eq_abs,sq_abs] at h
  exact h

lemma split_volume : MeasurePreserving split volume volume :=
  (WithLp.volume_preserving_ofLp ℝ Plane).comp orthogonal.measurePreserving

def slab (d : ℝ) := split ⁻¹' closedBall (0 : ℝ × Plane) d

lemma mem_slab {d : ℝ} {x : E3} :
    x ∈ slab d ↔ |(split x).1| ≤ d ∧ ‖(split x).2‖ ≤ d := by
  simp only [slab,mem_preimage,mem_closedBall,Prod.norm_def,max_le_iff,
    dist_zero_right,Real.norm_eq_abs]

lemma compact_slab (d : ℝ) : IsCompact (slab d) :=
  split.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

lemma slab_le {d : ℝ} (hd : 0 ≤ d) {x : E3} (hx : x ∈ slab d) : ‖x‖ ≤ 2 * d := by
  obtain ⟨h₁,h₂⟩ := mem_slab.mp hx
  have h := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h
  nlinarith [split_norm x,pow_le_pow_left₀ (norm_nonneg _) h₂ 2,norm_nonneg x]

lemma volume_slab {d : ℝ} (hd : 0 < d) : volume.real (slab d) = 2 * π * d^3 := by
  have he : closedBall (0 : ℝ × Plane) d =
      closedBall (0:ℝ) d ×ˢ closedBall (0:Plane) d := by
    ext z
    simp [Prod.norm_def,max_le_iff]
  rw [measureReal_def,slab,split_volume.measure_preimage measurableSet_closedBall.nullMeasurableSet,he]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod,Real.volume_closedBall,EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hd.le,ENNReal.toReal_ofReal pi_pos.le,
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma slab_subset {K : Set E3} (hK : K ∈ 𝓝 (0 : E3)) :
    ∀ᶠ p in mesh, slab p.1 ⊆ K := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hK
  filter_upwards [mesh_pos,mesh_fst.eventually (gt_mem_nhds (half_pos hr))] with p hp hd
  intro x hx
  exact h (mem_ball.mpr (by rw [dist_zero_right]; linarith [slab_le hp.le hx]))

lemma slab_mono {d e : ℝ} (h : d ≤ e) : slab d ⊆ slab e :=
  preimage_mono (closedBall_subset_closedBall h)

variable {Y : Type*} [MetricSpace Y] {t d : ℝ} {y : Y}

def normalMap (t : ℝ) (e : Plane → Y) (u : E3) :=
  (t * (1 + (split u).1),e (split u).2)

lemma normalMap_image (ht : 0 < t) {e : Plane → Y}
    (he : e '' closedBall 0 d = closedBall y d) :
    normalMap t e '' slab d = tube t y d := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_slab.mp hu
    refine ⟨?_,?_⟩
    · simpa [normalMap,mul_div_cancel_left₀ _ ht.ne'] using h₁
    · apply mem_closedBall.mp
      rw [← he]
      exact ⟨_,mem_closedBall.mpr (by rwa [dist_zero_right]),rfl⟩
  · rintro ⟨hr,hv⟩
    obtain ⟨w,hw,hwe⟩ := he.symm ▸ (mem_closedBall.mpr hv)
    refine ⟨split.symm (z.1 / t - 1,w),?_,?_⟩
    · rw [mem_slab,split.apply_symm_apply]
      exact ⟨hr,by simpa [mem_closedBall] using hw⟩
    · rw [normalMap,split.apply_symm_apply]
      simp [hwe,mul_div_cancel₀ _ ht.ne']

omit [MetricSpace Y] in
lemma normalMap_zero (t : ℝ) (e : Plane → Y) : normalMap t e 0 = (t,e 0) := by
  simp [normalMap]

end StationaryEnds.RiemannianAppendix.Blowdown
