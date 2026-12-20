module

public import StationaryEnds.RiemannianAppendix.LeviCivita
public import StationaryEnds.RiemannianAppendix.MinimizingReach

/-!
# A complete auxiliary metric at a chosen compact set

Add a nonnegative multiple of the Euclidean metric that vanishes
in a neighborhood of the compact set and equals one near infinity.
Its connection agrees with the original connection there, and its
norm bounds the Euclidean norm everywhere by a single constant.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


def Coercive (g : E3 → Bil3) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x v, ‖v‖ ≤ M * normAt g (x,v)

lemma connection_agrees {g' : E3 → Bil3} (C : MetricConnection g)
    (D : MetricConnection g') {x : E3} (he : g' =ᶠ[𝓝 x] g) : D.Γ x = C.Γ x := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  apply C.ext_vec
  intro w
  have hh := D.koszul x u v w
  rw [he.fderiv_eq (𝕜 := ℝ),he.self_of_nhds] at hh
  linarith [C.koszul x u v w]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem auxiliary_metric (C : MetricConnection g) {K : Set E3} (hK : IsCompact K) :
    ∃ (g' : E3 → Bil3) (_ : MetricConnection g'), Coercive g' ∧
      (∀ x v, g x v v ≤ g' x v v) ∧ ∀ x ∈ K, g' =ᶠ[𝓝 x] g := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:E3)
  obtain ⟨χ, hs, _, hc, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_ball (x := (0:E3)) (ε := R+1+1)) isClosed_closedBall
    (closedBall_subset_ball (lt_add_one (R+1)))
  let g' := fun x => g x + (1 - χ x)^2 • flatMetric
  have he' (x v w : E3) : g' x v w = g x v w + (1 - χ x)^2 * ⟪v,w⟫ := rfl
  have hd : ContDiff ℝ ∞ g' := by
    rw [contDiff_clm_apply_iff]
    intro v
    rw [contDiff_clm_apply_iff]
    intro w
    simp_rw [he']
    exact ((C.smooth.clm_apply contDiff_const).clm_apply contDiff_const).add
      (((contDiff_const.sub hs).pow 2).mul contDiff_const)
  have hy (x u v : E3) : g' x u v = g' x v u := by
    rw [he',he',C.symm,real_inner_comm]
  have hm (x v : E3) : g x v v ≤ g' x v v := by
    rw [he',real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hp (x v : E3) (hv : v ≠ 0) := (C.pos x v hv).trans_le (hm x v)
  let D := leviCivita hd hy hp
  refine ⟨g',D,?_,hm,?_⟩
  · obtain ⟨M,_,hM⟩ := D.velocity_bound (isCompact_closedBall 0 (R+1+1))
    refine ⟨max M 1,zero_le_one.trans (le_max_right _ _),fun x v => ?_⟩
    by_cases hx : x ∈ closedBall (0:E3) (R+1+1)
    · exact (hM x hx v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    have hz : χ x = 0 := by
      apply Function.notMem_support.mp
      rw [hc]
      exact fun h => hx (ball_subset_closedBall h)
    have hv : 0 ≤ g x v v := by
      by_cases he : v = 0
      · simp [he]
      exact (C.pos x v he).le
    have hl : ‖v‖ ≤ normAt g' (x,v) := by
      simp only [normAt,he',hz,sub_zero,one_pow,one_mul,real_inner_self_eq_norm_sq]
      exact (Real.sqrt_sq (norm_nonneg v)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left hv))
    exact hl.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_right _ _))
  intro x hx
  have ht : x ∈ ball (0:E3) (R+1) := closedBall_subset_ball (lt_add_one R) (hR hx)
  filter_upwards [isOpen_ball.mem_nhds ht] with y hy
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    by simp only [he',(he y).mp (ball_subset_closedBall hy),sub_self,zero_pow
      (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero]

def chartVolume (Φ : E3 ≃ₜ X) (g : E3 → Bil3) : Measure X :=
  ((volume : Measure E3).withDensity fun x => ENNReal.ofReal (density (g x))).map Φ

lemma volume_formula [BorelSpace X] (Φ : E3 ≃ₜ X) (hg : Continuous g)
    {K : Set E3} (hc : IsCompact K) :
    (chartVolume Φ g).real (Φ '' K) = ∫ x in K, density (g x) := by
  have hi : IntegrableOn (fun x => density (g x)) K :=
    (density_continuous.comp hg).continuousOn.integrableOn_compact hc
  have hn : ∀ᵐ x ∂volume.restrict K, 0 ≤ density (g x) := ae_of_all _ fun _ => sqrt_nonneg _
  rw [Measure.real,chartVolume, Measure.map_apply Φ.continuous.measurable
    (hc.image Φ.continuous).measurableSet,Set.preimage_image_eq _ Φ.injective,
    withDensity_apply _ hc.measurableSet,← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]

lemma admissible_of_smooth {q : ℝ → E3} (hd : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 q x) :
    IndexForm.Admissible a b q (deriv q) := by
  refine ⟨fun t ht => ((hd t ht).differentiableAt (by simp)).hasDerivAt,fun t ht => ?_⟩
  exact (((hd t ht).continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := (1:ℝ)))).continuousWithinAt

lemma larger_physical [BorelSpace X] {g' : E3 → Bil3} (h : Physical μ Φ g)
    (D : MetricConnection g') (hm : ∀ x v, g x v v ≤ g' x v v) :
    Physical (chartVolume Φ g') Φ g' := by
  refine ⟨D.smooth,D.symm,D.pos,?_,fun K hK => volume_formula Φ D.smooth.continuous hK⟩
  intro q hq
  have hd := admissible_of_smooth hq
  exact (h.length q hq).trans (intervalIntegral.integral_mono_on zero_le_one
    ((Physical.speed_cont h.smooth.continuous hd).intervalIntegrable_of_Icc zero_le_one)
    ((Physical.speed_cont D.smooth.continuous hd).intervalIntegrable_of_Icc zero_le_one)
    (fun t _ => Real.sqrt_le_sqrt (hm _ _)))

end StationaryEnds.Completeness
