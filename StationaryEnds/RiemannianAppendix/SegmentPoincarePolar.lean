module

public import StationaryEnds.RiemannianAppendix.SegmentPoincareMidpoint

/-!
# Polar volume bound on a half ray

A minimizing ray to the ball extends slightly past an uncut endpoint
while remaining in the Ricci-controlled region. Jacobi comparison
then bounds the inverse contraction Jacobian by eight, uniformly for
parameters between one half and one.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.SegmentPoincare

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open Blowdown MetricConnection
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {x y z : X} {r t : ℝ}
  {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g} {f G : X → ℝ}
  {v : E3}


open RadialMap
variable {o : X} {r₀ : ℝ} {F : RadialMap y}


lemma jacobi_half (hv : v ∈ F.uncut) (hz : F.exp v ∈ ball x r) (hy : y ∈ ball x r)
    (hn : 0 < ‖v‖) (H : F.GeodesicVariations Φ g o r₀)
    (he : ∀ z ∈ ball x (4*r), r₀ < dist z o) :
    JacobiRay (F.spherical Φ g 0 v) := by
  have hl := norm_lt F hy (F.uncut_short hv) hz
  obtain ⟨T,hT,hT',hmin⟩ := F.extension hv hn (2*r) hl
  refine H.jacobi le_rfl hn hT hmin (fun s hs => he _ ?_)
  have hb := F.bound (s • ‖v‖⁻¹ • v)
  rw [norm_smul,Real.norm_of_nonneg hs.1.le,(unit_vector hn).1,mul_one] at hb
  rw [mem_ball]
  linarith [mem_ball.mp hy,hs.2,dist_triangle (F.exp (s • ‖v‖⁻¹ • v)) y x]

lemma between_half (ht : t ∈ Ioo (1/2:ℝ) 1) : t ∈ Ioo (0:ℝ) 1 :=
  ⟨(by norm_num : (0:ℝ) < 1/2).trans ht.1,ht.2⟩

lemma area_bound (hn : 0 < ‖v‖) (ht : t ∈ Ioo (1/2:ℝ) 1)
    (hJ : JacobiRay (F.spherical Φ g 0 v)) :
    ENNReal.ofReal (F.weight Φ g v) ≤ 8 *
      (ENNReal.ofReal |(fderiv ℝ (shrink t 0) v).det| *
        ENNReal.ofReal (F.weight Φ g (shrink t 0 v))) := by
  have hl := between_half ht
  let J := F.spherical Φ g 0 v
  have h₀ : 1 ≤ 8 * (t * J t / J 1) := by
    linarith [hJ.lower hl.1 hl.2.le,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ht.1.le 3]
  have h₁ : (1:ℝ≥0∞) ≤ 8 * ENNReal.ofReal (t * J t / J 1) := by
    have hh := ENNReal.ofReal_le_ofReal h₀
    rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)] at hh
    norm_num at hh
    exact hh
  rw [F.area_ratio le_rfl hl hn hJ,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) h₁

lemma shrink_zero (hn : 0 < ‖v‖) : shrink t 0 v = t • v := by
  simp [shrink,scale,radius,hn.ne']

variable [MeasurableSpace X] {μ : Measure X}

def directions (F : RadialMap y) (μ : Measure X) (x : X) (r : ℝ) :=
  F.uncut ∩ F.exp ⁻¹' (ball x r \ F.bad μ)

lemma measurable_directions [BorelSpace X] : MeasurableSet (directions F μ x r) :=
  F.measurable_uncut.inter ((measurableSet_ball.diff (measurableSet_toMeasurable _ _)).preimage
    F.cont.measurable)

lemma directions_image :
    F.exp '' directions F μ x r = ball x r \ F.bad μ := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv.2
  intro hz
  exact ⟨F.log z,⟨(F.regular hz.2).1,show F.exp (F.log z) ∈ ball x r \ F.bad μ by
    rwa [F.exp_log]⟩,F.exp_log z⟩

lemma direction_pos (hv : v ∈ directions F μ x r) : 0 < ‖v‖ := by
  have hn := (F.regular hv.2.2).2
  exact (dist_pos.mpr hn).trans_eq (F.uncut_short hv.1)

variable [BorelSpace X] [IsFiniteMeasureOnCompacts μ]

lemma integrate_directions (h : Physical μ Φ g) (H : F.GeodesicVariations Φ g o r₀)
    (M : X → ℝ≥0∞) :
    (∫⁻ z in ball x r, M z ∂μ) = ∫⁻ v in directions F μ x r,
      ENNReal.ofReal (F.weight Φ g v) * M (F.exp v) := by
  have hm := sdiff_null_ae_eq_self (s := ball x r) (F.bad_null h H.diff)
  rw [← Measure.restrict_congr_set hm,← directions_image]
  exact F.integrate h H.diff measurable_directions (H.injective.mono inter_subset_left) M

theorem contraction (h : Physical μ Φ g) (H : F.GeodesicVariations Φ g o r₀)
    (hy : y ∈ ball x r) (he : ∀ z ∈ ball x (4*r), r₀ < dist z o)
    (ht : t ∈ Ioo (1/2:ℝ) 1) (M : X → ℝ≥0∞) :
    (∫⁻ v in directions F μ x r, ENNReal.ofReal (F.weight Φ g v) * M (F.exp (t • v))) ≤
      8 * ∫⁻ z, M z ∂μ := by
  let U := directions F μ x r
  let V := shrink t 0 '' U
  have hl := between_half ht
  have hm : MeasurableSet U := measurable_directions
  have hi : InjOn (shrink t 0) U :=
    (shrink_inj le_rfl hl).mono (fun _ hv => direction_pos hv)
  have hd (v : E3) (hv : v ∈ U) : DifferentiableAt ℝ (shrink t 0) v :=
    shrink_diff _ _ (norm_pos_iff.mp (direction_pos hv))
  have hv : MeasurableSet V := hm.image_of_continuousOn_injOn
    (fun _ h' => (hd _ h').continuousAt.continuousWithinAt) hi
  have hu : InjOn F.exp V := by
    apply H.injective.mono
    rintro _ ⟨v,hv,rfl⟩
    rw [shrink_zero (direction_pos hv)]
    exact F.uncut_inward (F.uncut_short hv.1) hl
  refine le_trans (b := 8 * ∫⁻ z in F.exp '' V, M z ∂μ) ?_
    (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  rw [F.integrate h H.diff hv hu]
  unfold V
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm (f' := fderiv ℝ (shrink t 0))
    (fun v hv => (hd v hv).hasFDerivAt.hasFDerivWithinAt) hi,
    ← lintegral_const_mul' (8:ℝ≥0∞) _ (by norm_num)]
  refine setLIntegral_mono' hm fun v hv => ?_
  have hn := direction_pos hv
  have hJ := jacobi_half hv.1 hv.2.1 hy hn H he
  have hh := mul_le_mul_left (area_bound hn ht hJ) (M (F.exp (t • v)))
  rw [shrink_zero hn] at hh ⊢
  simpa only [mul_assoc] using hh

end StationaryEnds.RiemannianAppendix.SegmentPoincare
