module

public import StationaryEnds.RiemannianAppendix.GeodesicFlow
public import StationaryEnds.RiemannianAppendix.MetricSlope
public import StationaryEnds.RiemannianAppendix.TangentFrame

/-!
# Intrinsic radial averaging

The tangent measure has density ρ(g(v,v)) times the Riemannian volume
density. Its normalization is checked in an arbitrary orthonormal frame.
Its pushforward through the smooth endpoint gives a probability even at
centers where the exponential folds. All bounds use the intrinsic norm.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Blowdown MetricConnection
open scoped ContDiff RealInnerProductSpace ENNReal

structure Kernel (δ : ℝ) where
  ρ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ ρ
  nonneg : ∀ t, 0 ≤ ρ t
  zero : ∀ t, δ^2 ≤ t → ρ t = 0
  unit : (∫ v : E3, ρ (‖v‖^2)) = 1

namespace Kernel

variable {δ : ℝ}

theorem exists_kernel (hδ : 0 < δ) : Nonempty (Kernel δ) := by
  let b : ContDiffBump (0:ℝ) := ⟨δ^2 / 2,δ^2,by positivity,by nlinarith⟩
  let f := fun v : E3 => b (‖v‖^2)
  have hc : Continuous f := b.continuous.comp (continuous_norm.pow 2)
  have hz (t : ℝ) (ht : δ^2 ≤ t) : b t = 0 :=
    b.zero_of_le_dist (by simpa [b, Real.dist_eq, abs_of_nonneg ((sq_nonneg _).trans ht)])
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E3) δ) ?_
    intro v hv
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hv (hz _ (pow_le_pow_left₀ hδ.le h.le _))
  have hp : 0 < ∫ v, f v :=
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hs
      (fun _ => b.nonneg) (by simp [f, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)])
  refine ⟨⟨fun t => b t / ∫ v, f v, b.contDiff.div_const _,
    fun _ => div_nonneg b.nonneg hp.le, fun t ht => by rw [hz t ht,zero_div], ?_⟩⟩
  rw [integral_div, div_self hp.ne']

variable (K : Kernel δ)

def weight (G : Bil3) (v : E3) := K.ρ (G v v) * density G

theorem continuous_weight : Continuous (fun z : Bil3 × E3 => K.weight z.1 z.2) :=
  (K.smooth.continuous.comp ((continuous_fst.clm_apply continuous_snd).clm_apply
    continuous_snd)).mul (density_continuous.comp continuous_fst)

theorem nonneg_weight (G : Bil3) (v : E3) : 0 ≤ K.weight G v :=
  mul_nonneg (K.nonneg _) (Real.sqrt_nonneg _)

theorem norm_bound (hδ : 0 < δ) {g : E3 → Bil3} {x v : E3}
    (h : K.weight (g x) v ≠ 0) : normAt g (x,v) < δ := by
  refine (Real.sqrt_lt' hδ).mpr ?_
  exact lt_of_not_ge fun h' => h (by rw [weight, K.zero _ h',zero_mul])

theorem frame_integral {G : Bil3} {W : Frame} (hW : OrthonormalAt G W) (f : E3 → ℝ) :
    (∫ v, K.weight G v * f v) = ∫ v : E3, K.ρ (‖v‖^2) * f (W v) := by
  have hs := frame_onto hW
  have hi := (LinearMap.injective_iff_surjective (f := W.toLinearMap)).mpr hs
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := W) (f' := fun _ => W) (fun x _ => W.hasFDerivAt.hasFDerivWithinAt)
    hi.injOn (fun v => K.weight G v * f v)
  rw [Set.image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ] at he
  rw [he]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, weight, frame_pairing hW, real_inner_self_eq_norm_sq]
  conv_rhs => rw [← one_mul (K.ρ _), ← hW.density_eq]
  ring

theorem weight_unit {G : Bil3} {W : Frame} (hW : OrthonormalAt G W) :
    (∫ v, K.weight G v) = 1 := by
  simpa [K.unit] using K.frame_integral hW (fun _ => 1)

def tangent (G : Bil3) : Measure E3 :=
  volume.withDensity (fun v => ENNReal.ofReal (K.weight G v))

theorem weight_cont (G : Bil3) : Continuous (K.weight G) :=
  K.continuous_weight.comp (continuous_const.prodMk continuous_id)

theorem tangent_prob {G : Bil3} {W : Frame} (hW : OrthonormalAt G W) :
    IsProbabilityMeasure (K.tangent G) := by
  have hi : Integrable (K.weight G) :=
    Integrable.of_integral_ne_zero ((K.weight_unit hW).trans_ne one_ne_zero)
  refine ⟨?_⟩
  rw [tangent,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (K.nonneg_weight G)),
    K.weight_unit hW, ENNReal.ofReal_one]

theorem tangent_support (G : Bil3) : ∀ᵐ v ∂K.tangent G, K.weight G v ≠ 0 := by
  refine (ae_withDensity_iff (K.weight_cont G).measurable.ennreal_ofReal).mpr
    (Eventually.of_forall fun v hv => fun h => ?_)
  exact hv (by simp [h])

theorem tangent_integral (G : Bil3) (f : E3 → ℝ) :
    (∫ v, f v ∂K.tangent G) = ∫ v, K.weight G v * f v := by
  rw [tangent, integral_withDensity_eq_integral_toReal_smul
    (K.weight_cont G).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (K.nonneg_weight _ _),smul_eq_mul]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {C : MetricConnection g} {R : ℝ}

def transfer (P : Endpoint C) (Φ : E3 ≃ₜ X) (R : ℝ) (x v : E3) : X :=
  Φ (P.point (x,R • v))

omit [MeasurableSpace X] [BorelSpace X] in
theorem transfer_cont (P : Endpoint C) (Φ : E3 ≃ₜ X) (R : ℝ) :
    Continuous (fun z : E3 × E3 => transfer P Φ R z.1 z.2) :=
  Φ.continuous.comp (P.smooth.continuous.comp (continuous_fst.prodMk (continuous_snd.const_smul R)))

omit [BorelSpace X] in
theorem transfer_distance (P : Endpoint C) (h : Physical μ Φ g) (hR : 0 < R)
    (x v : E3) : dist (transfer P Φ R x v) (Φ x) ≤ R * normAt g (x,v) := by
  obtain ⟨q,u,hq,h₀,hv,h₁⟩ := P.segment x (R • v)
  have ht := C.spray_distance h zero_le_one hq.spray_curve
  simpa only [h₀,hv,h₁,one_mul,normAt_smul hR.le,transfer] using ht

def average (P : Endpoint C) (h : Physical μ Φ g) (hR : 0 < R)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) : Average X R where
  σ := fun x => (K.tangent (g (Φ.symm x))).map (transfer P Φ R (Φ.symm x))
  prob := by
    intro x
    obtain ⟨W,hW⟩ := C.exists_orthonormal (Φ.symm x)
    have hp := K.tangent_prob hW
    have hc : Continuous (transfer P Φ R (Φ.symm x)) :=
      (transfer_cont P Φ R).comp (continuous_const.prodMk continuous_id)
    exact ⟨by rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  support := by
    intro x
    have hc : Continuous (transfer P Φ R (Φ.symm x)) :=
      (transfer_cont P Φ R).comp (continuous_const.prodMk continuous_id)
    refine (ae_map_iff hc.measurable.aemeasurable measurableSet_closedBall).mpr ?_
    filter_upwards [K.tangent_support (g (Φ.symm x))] with v hv
    have he := transfer_distance P h hR (Φ.symm x) v
    rw [Φ.apply_symm_apply] at he
    exact he.trans ((mul_le_mul_of_nonneg_left ((K.norm_bound hδ hv).le.trans hd) hR.le).trans
      (le_of_eq (by ring)))

theorem average_formula (P : Endpoint C) (h : Physical μ Φ g) (hR : 0 < R)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (o : X) (x : E3) :
    (K.average P h hR hδ hd).f o (Φ x) =
      ∫ v, K.weight (g x) v * (dist (transfer P Φ R x v) o / R) := by
  have hc : Continuous (transfer P Φ R x) :=
    (transfer_cont P Φ R).comp (continuous_const.prodMk continuous_id)
  have hm : Continuous (fun y => dist y o / R) := by fun_prop
  simp only [Average.f,average,Φ.symm_apply_apply]
  rw [integral_map hc.measurable.aemeasurable hm.aestronglyMeasurable, tangent_integral]

theorem average_frame (P : Endpoint C) (h : Physical μ Φ g) (hR : 0 < R)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (o : X) (x : E3)
    {W : Frame} (hW : OrthonormalAt (g x) W) :
    (K.average P h hR hδ hd).f o (Φ x) =
      ∫ v : E3, K.ρ (‖v‖^2) * (dist (transfer P Φ R x (W v)) o / R) := by
  rw [K.average_formula, K.frame_integral hW]

theorem average_continuous (P : Endpoint C) (h : Physical μ Φ g) (hR : 0 < R)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (o : X) :
    Continuous ((K.average P h hR hδ hd).f o) := by
  let F := fun x v : E3 => K.weight (g x) v * (dist (transfer P Φ R x v) o / R)
  have hc : Continuous (Function.uncurry F) :=
    (K.continuous_weight.comp ((h.smooth.continuous.comp continuous_fst).prodMk
      continuous_snd)).mul (((transfer_cont P Φ R).dist continuous_const).div_const _)
  suffices hh : Continuous (fun x => ∫ v, F x v) by
    have he : (K.average P h hR hδ hd).f o = (fun x => ∫ v, F x v) ∘ Φ.symm := by
      ext y
      obtain ⟨x,rfl⟩ := Φ.surjective y
      rw [Function.comp_apply, Φ.symm_apply_apply, K.average_formula]
    exact he ▸ hh.comp Φ.symm.continuous
  rw [continuous_iff_continuousAt]
  intro x
  let A := closedBall x 1
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨M,hM,hv⟩ := C.velocity_bound hA
  let B := closedBall (0:E3) (M*δ)
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨D,hD⟩ := (hA.prod hB).exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (B.indicator fun _ => D) :=
    (integrable_indicator_iff hB.measurableSet).mpr (integrableOn_const hB.measure_lt_top.ne)
  refine continuousAt_of_dominated (F := F) (Eventually.of_forall fun y => ?_) ?_ hi
    (Eventually.of_forall fun v => ?_)
  · exact (show Continuous (F y) from hc.comp (continuous_const.prodMk
      continuous_id)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
    refine Eventually.of_forall fun v => ?_
    by_cases hv' : v ∈ B
    · rw [indicator_of_mem hv']
      exact hD (y,v) ⟨hy,hv'⟩
    have hz : K.weight (g y) v = 0 := by
      by_contra h₀
      apply hv'
      rw [mem_closedBall, dist_zero_right]
      exact (hv y hy v).trans (mul_le_mul_of_nonneg_left (K.norm_bound hδ h₀).le hM)
    simp [F,hz,indicator_of_notMem hv']
  · exact (hc.comp (continuous_id.prodMk (continuous_const (y := v)))).continuousAt

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
