module

public import StationaryEnds.RiemannianAppendix.Degree

/-!
# Smooth southern primitive for the three-sphere

A rational interval integral is regular at the south pole, including
its first two derivatives. The multiplier identity follows by one
integration by parts in the interval parameter.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

private theorem slice {f : ℝ → ℝ → ℝ}
    (h : ContinuousOn (Function.uncurry f) (Iio 1 ×ˢ Icc 0 1)) {x : ℝ} (hx : x < 1) :
    ContinuousOn (f x) (Icc 0 1) :=
  h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx,ht⟩)

private theorem parameter {F D : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Iio 1 ×ˢ Icc 0 1))
    (hD : ContinuousOn (Function.uncurry D) (Iio 1 ×ˢ Icc 0 1))
    (hd : ∀ x : ℝ, x < 1 → ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun y => F y t) (D x t) x)
    {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..1, F y t) (∫ t in (0:ℝ)..1, D x t) x := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (gt_mem_nhds hx)
  have hc := ((isCompact_closedBall x r).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn (hD.mono (Set.prod_mono hs Subset.rfl))
  have hm (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
      AEStronglyMeasurable f (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => K) (closedBall_mem_nhds x hr)
    (Eventually.mono (gt_mem_nhds hx) fun y hy => hm _ (slice hF hy))
    ((slice hF hx).intervalIntegrable_of_Icc (μ := volume) zero_le_one) (hm _ (slice hD hx))
    (ae_of_all _ fun t ht y hy => ?_) intervalIntegrable_const
    (ae_of_all _ fun t ht y hy => hd y (hs hy) t ?_)).2
  · rw [uIoc_of_le zero_le_one] at ht
    exact hK (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht

private def den (z t : ℝ) := (1-z) + (1+z) * t^2

private theorem den_pos {z t : ℝ} (hz : z < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < den z t := by
  unfold den
  by_cases h : t = 0
  · simpa [h] using sub_pos.mpr hz
  have h' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hz.le), sq_pos_of_ne_zero h]

private def kern (z t : ℝ) := -8*t^2/(den z t)^3

private def kernD (z t : ℝ) := -24*t^2*(1-t^2)/(den z t)^4

private def kernDD (z t : ℝ) := -96*t^2*(1-t^2)^2/(den z t)^5

private def south3 (z : ℝ) := ∫ t in (0:ℝ)..1, kern z t

private theorem cont_kern :
    ContinuousOn (Function.uncurry kern) (Iio 1 ×ˢ Icc 0 1) := by
  unfold Function.uncurry kern
  exact ContinuousOn.div (by fun_prop) (by unfold den; fun_prop)
    (fun _ h => pow_ne_zero _ (den_pos h.1 h.2).ne')

private theorem cont_kernD :
    ContinuousOn (Function.uncurry kernD) (Iio 1 ×ˢ Icc 0 1) := by
  unfold Function.uncurry kernD
  exact ContinuousOn.div (by fun_prop) (by unfold den; fun_prop)
    (fun _ h => pow_ne_zero _ (den_pos h.1 h.2).ne')

private theorem cont_kernDD :
    ContinuousOn (Function.uncurry kernDD) (Iio 1 ×ˢ Icc 0 1) := by
  unfold Function.uncurry kernDD
  exact ContinuousOn.div (by fun_prop) (by unfold den; fun_prop)
    (fun _ h => pow_ne_zero _ (den_pos h.1 h.2).ne')

private theorem hd_den (z t : ℝ) :
    HasDerivAt (fun y => den y t) (-1+t^2) z := by
  simpa [den, Pi.add_def] using (((hasDerivAt_id' z).const_sub 1).add
    (((hasDerivAt_id' z).const_add 1).mul_const (t^2)))

private theorem hasD_south3 {z : ℝ} (hz : z < 1) :
    HasDerivAt south3 (∫ t in (0:ℝ)..1, kernD z t) z := by
  refine parameter cont_kern cont_kernD ?_ hz
  intro y hy t ht
  have h := (den_pos hy ht).ne'
  convert (hasDerivAt_const y (-8*t^2)).div ((hd_den y t).pow 3)
    (pow_ne_zero _ h) using 1
  · rfl
  · unfold kernD
    simp only [Pi.pow_apply]
    field_simp
    ring

private theorem hasDD_south3 {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..1, kernD y t) (∫ t in (0:ℝ)..1, kernDD z t) z := by
  refine parameter cont_kernD cont_kernDD ?_ hz
  intro y hy t ht
  have h := (den_pos hy ht).ne'
  convert (hasDerivAt_const y (-24*t^2*(1-t^2))).div ((hd_den y t).pow 4)
    (pow_ne_zero _ h) using 1
  · rfl
  · unfold kernDD
    simp only [Pi.pow_apply]
    field_simp
    ring

private theorem multiplier_south3 {z : ℝ} (hz : z < 1) :
    multiplier 3 south3 z = 1 := by
  have hi := (slice cont_kern hz).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hj := (slice cont_kernD hz).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  unfold multiplier
  rw [(hasD_south3 hz).deriv]
  unfold south3
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _)]
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => 8 * u^3 / (den z u)^3)
        ((3:ℕ) * z * kern z t - (1 - z^2) * kernD z t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h := (den_pos hz ht).ne'
    have hden : HasDerivAt (den z) ((1+z)*(2*t)) t := by
      unfold den
      simpa [Pi.pow_def] using
        ((((hasDerivAt_id' t).pow 2).const_mul (1+z)).const_add (1-z))
    convert (((hasDerivAt_id' t).pow 3).const_mul 8).div (hden.pow 3)
      (pow_ne_zero _ h) using 1
    · unfold kern kernD
      simp only [Pi.pow_apply]
      field_simp
      unfold den
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hi.const_mul _).sub (hj.const_mul _))]
  norm_num [den]

private theorem south3_zero : south3 0 = -π/4 := by
  have hd (t : ℝ) (_ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => -(arctan u + u*(u^2-1)/(1+u^2)^2)) (kern 0 t) t := by
    have hid := hasDerivAt_id' t
    have hp : 0 < 1+t^2 := by positivity
    convert ((hasDerivAt_arctan t).add
      ((hid.mul ((hid.pow 2).sub_const 1)).div (((hid.pow 2).const_add 1).pow 2)
        (pow_ne_zero _ hp.ne'))).neg using 1
    · unfold kern den
      simp only [Pi.pow_apply, Pi.mul_apply, add_zero, sub_zero, one_mul]
      field_simp
      ring
  unfold south3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((slice cont_kern zero_lt_one).intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
  norm_num [arctan_one]
  ring

/-- A solution of the multiplier equation regular through the south pole. -/
structure Southern (n : ℕ) (b : ℝ → ℝ) : Prop where
  diff : ∀ z : ℝ, z < 1 → DifferentiableAt ℝ b z
  cont : ∀ z : ℝ, z < 1 → ContinuousAt (deriv b) z
  mult : ∀ z : ℝ, z < 1 → multiplier n b z = 1

theorem southern_three : ∃ b, Southern 3 b ∧ b 0 = -π/4 := by
  refine ⟨south3,⟨fun _ h => (hasD_south3 h).differentiableAt,?_,
    fun _ h => multiplier_south3 h⟩,south3_zero⟩
  intro z hz
  apply (hasDD_south3 hz).continuousAt.congr
  filter_upwards [gt_mem_nhds hz] with y hy
  exact (hasD_south3 hy).deriv.symm

theorem southern_two : ∃ b, Southern 2 b ∧ b 0 = -1 := by
  let b : ℝ → ℝ := fun z => -1 / (1-z)
  have hd (z : ℝ) (hz : z < 1) : HasDerivAt b (-1 / (1-z)^2) z := by
    convert (hasDerivAt_const z (-1:ℝ)).div ((hasDerivAt_id' z).const_sub 1)
      (sub_pos.mpr hz).ne' using 1
    · ring
  refine ⟨b,⟨fun _ h => (hd _ h).differentiableAt,?_,?_⟩,by norm_num [b]⟩
  · intro z hz
    have hc : ContinuousAt (fun y : ℝ => -1 / (1-y)^2) z :=
      continuousAt_const.div (by fun_prop) (pow_ne_zero _ (sub_pos.mpr hz).ne')
    apply hc.congr
    filter_upwards [gt_mem_nhds hz] with y hy
    exact (hd _ hy).deriv.symm
  · intro z hz
    unfold multiplier
    rw [(hd _ hz).deriv]
    dsimp [b]
    have h := (sub_pos.mpr hz).ne'
    field_simp
    ring

end StationaryEnds.RiemannianAppendix.Cut.Degree
