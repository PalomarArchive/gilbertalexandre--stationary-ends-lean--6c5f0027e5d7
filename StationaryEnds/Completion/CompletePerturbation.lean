module

public import StationaryEnds.Completion.IntrinsicCorollary

/-!
# Completeness is unchanged by compact modifications

The distance of every connector controls escape of continuous curves.
Uniform coercivity on a full exterior gives completeness, and smooth
positive fillings of the same end are interchangeable.
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section

open Completeness MetricConnection
open ADM (infinity)

variable {g h : E3 → Bil3}

/-- Any proper distance bounded by the length of every connector
prevents finite length escape to infinity. -/
theorem complete_of_control {X : Type*} [MetricSpace X] [ProperSpace X]
    (Φ : E3 ≃ₜ X) (hg : Continuous g)
    {L : ℝ} (hL : 0 < L)
    (hd : ∀ {a b : ℝ} {q u : ℝ → E3}, a ≤ b → IndexForm.Admissible a b q u →
      dist (Φ (q b)) (Φ (q a)) ≤ L * ∫ t in a..b, speed g q u t) :
    Complete g := by
  refine ⟨intrinsic_finite hg,fun b hb q _ hq => length_eq_top ?_⟩
  intro M
  have ht := (tendsto_dist_right_cocompact_atTop (Φ (q b))).comp
    (Φ.isClosedEmbedding.tendsto_cocompact.comp hq)
  obtain ⟨a,ha,hm⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).and
    (ht.eventually (eventually_ge_atTop (L*M)))).exists
  refine ⟨a,ha,?_⟩
  unfold intrinsic
  refine le_iInf fun s => le_iInf fun t => le_iInf fun hs => le_iInf fun p =>
    le_iInf fun u => le_iInf fun hp => le_iInf fun hx => le_iInf fun hy => le_iInf fun _ => ?_
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_iff_right₀ hL).mp
  refine le_trans ?_ (hd hs hp)
  rw [hx,hy,dist_comm]
  exact hm

theorem complete_of_coercive (hg : Continuous g) (h : Coercive g) : Complete g := by
  obtain ⟨L,hL,hu⟩ := h
  refine complete_of_control (Homeomorph.refl E3) hg (add_pos_of_nonneg_of_pos hL one_pos) ?_
  intro a b q u hab hq
  have hi : IntervalIntegrable u volume a b := hq.2.intervalIntegrable_of_Icc hab
  change dist (q b) (q a) ≤ _
  rw [dist_eq_norm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rw [uIcc_of_le hab]; exact hq.1) hi,← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  apply intervalIntegral.integral_mono_on hab hi.norm
    ((speed_integrable hg hab hq).const_mul _)
  exact fun t _ => (hu _ _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))

theorem coercive_of_tail (C : MetricConnection g) {L : ℝ}
    (hv : ∀ᶠ x in infinity, ∀ u : E3, ‖u‖ ≤ L * normAt g (x,u)) : Coercive g := by
  rw [infinity_eq_cocompact] at hv
  obtain ⟨K,hK,hv⟩ := mem_cocompact.mp hv
  obtain ⟨M,hM,h⟩ := C.velocity_bound hK
  refine ⟨max M L,hM.trans (le_max_left _ _),?_⟩
  intro x u
  by_cases hx : x ∈ K
  · exact (h _ hx _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  exact (hv hx u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

theorem complete_of_limit (C : MetricConnection g)
    (hf : Tendsto g infinity (𝓝 flatMetric)) : Complete g := by
  apply complete_of_coercive C.smooth.continuous
  apply coercive_of_tail C (L:=2)
  filter_upwards [hf.eventually (ball_mem_nhds _ (show (0:ℝ)<1/2 by norm_num))] with x hx
  intro u
  have he := ((g x - flatMetric) u).le_opNorm u
  have hh := ((g x - flatMetric).le_opNorm u)
  have hi : ‖g x - flatMetric‖ ≤ 1/2 := by simpa only [dist_eq_norm] using hx.le
  have hm := (neg_le_abs ((g x - flatMetric) u u)).trans
    (he.trans (mul_le_mul_of_nonneg_right
      (hh.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _)))
  change -(g x u u - ⟪u,u⟫) ≤ _ at hm
  rw [real_inner_self_eq_norm_sq] at hm
  rw [normAt]
  dsimp
  nlinarith [Real.sqrt_nonneg (g x u u),Real.sq_sqrt (show 0 ≤ g x u u by nlinarith)]

theorem compact_bound (C : MetricConnection g) {S : Set E3} (hs : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ u : E3, normAt g (x,u) ≤ M * ‖u‖ := by
  obtain ⟨M,hM⟩ := (hs.prod (isCompact_sphere (0:E3) 1)).exists_bound_of_continuousOn
    C.continuous_normAt.continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro x hx u
  by_cases hu : u = 0
  · simp [hu,normAt]
  let w := ‖u‖⁻¹ • u
  have hn := norm_pos_iff.mpr hu
  have hw : w ∈ sphere (0:E3) 1 := by simp [w,norm_smul,hn.ne']
  have hv : normAt g (x,w) ≤ max 0 M :=
    (le_abs_self _).trans ((hM (x,w) ⟨hx,hw⟩).trans (le_max_right _ _))
  have he : ‖u‖ • w = u := smul_inv_smul₀ hn.ne' _
  rw [mul_comm,← he, normAt_smul hn.le, he]
  exact mul_le_mul_of_nonneg_left hv hn.le

theorem complete_of_eq (C : MetricConnection g) (D : MetricConnection h)
    (he : g =ᶠ[infinity] h) (hc : Complete h) : Complete g := by
  have : ProperSpace (Space D) := proper_of_complete (physical D) (approximates D) D hc
  rw [infinity_eq_cocompact] at he
  obtain ⟨K,hK,he⟩ := mem_cocompact.mp he
  obtain ⟨M,_,hm⟩ := C.velocity_bound hK
  obtain ⟨N,hn,hb⟩ := compact_bound D hK
  let L := max 1 (N*M)
  have hl : 1 ≤ L := le_max_left _ _
  have hv (x u : E3) : normAt h (x,u) ≤ L * normAt g (x,u) := by
    by_cases hx : x ∈ K
    · refine (hb x hx u).trans ((mul_le_mul_of_nonneg_left (hm x hx u) hn).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    have hi : g x = h x := he hx
    simp only [normAt,hi]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hl
  refine complete_of_control (chart D) C.smooth.continuous (zero_lt_one.trans_le hl) ?_
  intro a b q u hab hq
  rw [← intervalIntegral.integral_const_mul]
  exact ((physical D).segment_length hab hq).trans
    (intervalIntegral.integral_mono_on hab (speed_integrable D.smooth.continuous hab hq)
      ((speed_integrable C.smooth.continuous hab hq).const_mul L) (fun _ _ => hv _ _))

/-- Filling a compact interior does not affect completeness toward infinity. -/
theorem complete_iff_on_tail (C : MetricConnection g) (D : MetricConnection h)
    (he : g =ᶠ[infinity] h) : Complete g ↔ Complete h :=
  ⟨complete_of_eq D C he.symm, complete_of_eq C D he⟩

end

end StationaryEnds.Completion.Geometry
