module

public import StationaryEnds.RiemannianAppendix.SurfaceAlgebra

/-!
# Oriented surface densities on closed graph disks
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable [BorelSpace X] [LocallyConnectedSpace X]
variable (Y : Disk Φ P) (A : FaceAtlas Φ P) (B : MetricFace C Φ μ P)

namespace Disk

open Surface

def signed (N : E3 → E3) (z : Plane) : ℝ :=
  triple (N (Y.B z)) (Y.toFacePatch.du z) (Y.toFacePatch.dv z)

variable {z : Plane}

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem in_face (hz : z ∈ Y.K) : Y.B z ∈ FaceAtlas.face Φ P := Y.toFacePatch.face hz

include B

theorem unit (hz : z ∈ Y.K) : ‖normal (T.pull Φ) (Y.B z)‖ = 1 :=
  normal_unit (FaceAtlas.defining B (Y.in_face hz)).2.1

theorem tangent (hz : z ∈ Y.K) (v : Plane) :
    ⟪normal (T.pull Φ) (Y.B z),fderiv ℝ Y.B z v⟫ = 0 := by
  rw [normal_dot]
  exact mul_eq_zero_of_right _ (Y.params.tangent B hz v)

theorem signed_ne (hz : z ∈ Y.K) : Y.signed (normal (T.pull Φ)) z ≠ 0 := by
  have he := cross_tangent (Y.unit B hz) (Y.tangent B hz (1,0)) (Y.tangent B hz (0,1))
  intro h
  unfold signed FacePatch.du FacePatch.dv at h
  rw [h,zero_smul] at he
  exact nonzero Y.p (Y.immersion hz _) (Y.immersion hz _) he

theorem signed_continuous : ContinuousOn (Y.signed (normal (T.pull Φ))) Y.K := by
  intro z hz
  obtain ⟨hf,hne,_⟩ := FaceAtlas.defining B (Y.in_face hz)
  have hc := (normal_smooth hf hne).continuousAt.comp (Y.toFacePatch.smooth hz).continuousAt
  have hd := (Y.toFacePatch.smooth hz).continuousAt_fderiv one_ne_zero
  exact (((volumeForm.continuous.continuousAt.comp hc).clm_apply
    (hd.clm_apply continuousAt_const)).clm_apply (hd.clm_apply continuousAt_const)).continuousWithinAt

theorem orientation :
    ∃ e : ℤ, ∀ z ∈ Y.K,
      |Y.signed (normal (T.pull Φ)) z| = e * Y.signed (normal (T.pull Φ)) z := by
  let f := Y.signed (normal (T.pull Φ))
  by_cases h : ∀ z ∈ Y.K, 0 ≤ f z
  · exact ⟨1,fun z hz => by rw [abs_of_nonneg (h z hz),Int.cast_one,one_mul]⟩
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  refine ⟨-1,fun z hz => ?_⟩
  have ht : f z ≤ 0 := by
    by_contra! hp
    obtain ⟨u,hu,he⟩ := Y.conn.intermediate_value hx hz (Y.signed_continuous B)
      (show (0:ℝ) ∈ Icc (f x) (f z) from ⟨hx'.le,hp.le⟩)
    exact Y.signed_ne B hu he
  rw [abs_of_nonpos ht,Int.cast_neg,Int.cast_one,neg_one_mul]


theorem area_element (hz : z ∈ Y.K) :
    Y.params.element (fun _ => innerSL ℝ) z * R^2 =
      |Y.signed (normal (T.pull Φ)) z| := by
  have hR := B.scale
  change PlaneMetric.area (flatMetric) (fderiv ℝ Y.B z) R * _ = _
  rw [PlaneMetric.expansion Round.flatConn (Y.B z),div_mul_cancel₀ _ (by positivity)]
  let u := fderiv ℝ Y.B z (1,0)
  let v := fderiv ℝ Y.B z (0,1)
  change √(⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫^2) = _
  rw [← triple_sq (Y.unit B hz) (Y.tangent B hz (1,0)) (Y.tangent B hz (0,1)),sqrt_sq_eq_abs]
  rfl

variable [ProperSpace X]

theorem integral_signed {f : E3 → ℝ} (hf : ContinuousOn f (FaceAtlas.face Φ P))
    (hs : ∀ p ∈ FaceAtlas.face Φ P, p ∉ Y.params.support → f p = 0) :
    (∫ x : FaceAtlas.face Φ P, f x.val ∂A.euclidean) =
      ∫ z in Y.K, |Y.signed (normal (T.pull Φ)) z| * f (Y.B z) := by
  rw [A.euclidean_eq, Y.params.localized A B (show MetricConnection (fun _ => innerSL ℝ) from Round.flatConn) hf hs,← integral_const_mul]
  exact setIntegral_congr_fun Y.compact.measurableSet fun z hz => by
    rw [← Y.area_element B hz]
    change R^2 * (Y.params.element (fun _ => innerSL ℝ) z * f (Y.B z)) = _
    ring


theorem integral_restrict {V : Set (FaceAtlas.face Φ P)} (hv : MeasurableSet V)
    (hs : V ⊆ Y.region) {f : E3 → ℝ} (hf : ContinuousOn f (FaceAtlas.face Φ P)) :
    (∫ x in V, f x.val ∂A.euclidean) =
      ∫ z in Y.K ∩ Y.B ⁻¹' (Subtype.val '' V),
        |Y.signed (normal (T.pull Φ)) z| * f (Y.B z) := by
  have hm := Y.params.sub_measurable
    ((MeasurableEmbedding.subtype_coe (FaceAtlas.face_closed Φ P).measurableSet).measurableSet_image' hv)
  rw [FaceAtlas.euclidean,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (sq_nonneg _),
    Y.params.weighted_restrict A B (show MetricConnection (fun _ => innerSL ℝ) from Round.flatConn) hv (hs.trans Y.region_subset) hf,
    ← integral_const_mul]
  exact setIntegral_congr_fun hm fun z hz => by
    rw [← Y.area_element B hz.1]
    change R^2 * (Y.params.element (fun _ => innerSL ℝ) z * f (Y.B z)) = _
    ring

end Disk

namespace FaceAtlas

variable [ProperSpace X] [PreconnectedSpace X]
include B

theorem positive_euclidean : 0 < A.euclidean.real univ := by
  let m : E3 → Bil3 := fun _ => innerSL ℝ
  let M : MetricConnection m := Round.flatConn
  have := A.finite_area M.smooth.continuous
  obtain ⟨x,hx⟩ := (embedded B).connected.nonempty
  obtain ⟨Y,hY⟩ := B.F.disk B.scale B.regular hx
  obtain ⟨z,hz,_⟩ := hY
  have hh := Y.params.weighted A B M (f := fun _ => 1) continuousOn_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hh
  have hp (u : Plane) (hu : u ∈ Y.params.cell) : 0 < Y.params.element m u := by
    have h := Y.area_element B hu
    have hh := abs_pos.mpr (Y.signed_ne B hu)
    rw [← h] at hh
    exact pos_of_mul_pos_left hh (sq_nonneg R)
  have ht : 0 < (A.area m).real (Subtype.val ⁻¹' Y.params.support) := by
    rw [hh,setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem Y.params.measurable).mono fun u hu => (hp u hu).le)
      (Y.params.integrable M),inter_eq_self_of_subset_right]
    · exact volume.measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)
    exact fun u hu => (hp _ hu).ne'
  have hv := ht.trans_le (measureReal_mono (subset_univ _))
  have hR := B.scale
  rw [euclidean,Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  exact mul_pos (by positivity) hv

end FaceAtlas

end Cut

end StationaryEnds.RiemannianAppendix
