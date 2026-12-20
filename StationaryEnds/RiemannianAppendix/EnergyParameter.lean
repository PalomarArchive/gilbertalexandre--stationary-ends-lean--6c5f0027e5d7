module

public import StationaryEnds.RiemannianAppendix.MetricTransition

/-!
# Differentiating the energy of a varied segment

These scalar lemmas are used for the first and second variations of
broken geodesics. The derivative bound is obtained on a compact parameter
rectangle, so no domination hypothesis is needed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace

namespace IndexForm

variable {a b : ℝ} {F D : ℝ → ℝ → ℝ}

theorem slice (h : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc a b)) (x : ℝ) :
    ContinuousOn (F x) (Icc a b) :=
  h.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨mem_univ _,ht⟩)

theorem parametric (hab : a ≤ b) (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc a b))
    (hD : ContinuousOn (Function.uncurry D) (univ ×ˢ Icc a b))
    (hd : ∀ x : ℝ, ∀ t ∈ Icc a b, HasDerivAt (fun y => F y t) (D x t) x) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..b, F y t) (∫ t in a..b, D x t) x := by
  have hc := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := a) (b := b)))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn (hD.mono (Set.prod_mono (subset_univ _) Subset.rfl))
  have hm (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
      AEStronglyMeasurable f (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab]
    exact (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => K) (closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun y => hm _ (slice hF y))
    ((slice hF x).intervalIntegrable_of_Icc hab) (hm _ (slice hD x))
    (ae_of_all _ fun t ht y hy => ?_) intervalIntegrable_const
    (ae_of_all _ fun t ht y _ => hd y t ?_)).2
  · rw [uIoc_of_le hab] at ht
    exact hK (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · rw [uIoc_of_le hab] at ht
    exact Ioc_subset_Icc_self ht

theorem second_nonnegative {f d : ℝ → ℝ} {w : ℝ}
    (hm : ∀ t, f 0 ≤ f t) (h : ∀ t, HasDerivAt f (d t) t)
    (hd : HasDerivAt d w 0) : 0 ≤ w := by
  have hmin : IsLocalMin f 0 := Eventually.of_forall hm
  have hz := hmin.hasDerivAt_eq_zero (h _)
  by_contra! hw
  have hneg := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hw)
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f d hε
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  have hh : t⁻¹ • (d (0+t) - d 0) < (0:ℝ) := he ht
  rw [zero_add,hz,sub_zero,smul_eq_mul,ht'] at hh
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht.1.le)
    (div_nonneg (sub_nonneg.mpr (hm ε)) (sub_nonneg.mpr hε.le)))) hh

end IndexForm
end StationaryEnds.RiemannianAppendix
