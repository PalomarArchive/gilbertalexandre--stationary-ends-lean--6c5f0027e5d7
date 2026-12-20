module

public import StationaryEnds.VacuumEnd.RadialRigidity

/-!
# Filling a missing first derivative at the origin

The real mean value theorem on radial segments identifies the derivative at
the missing point. In particular a continuous function whose partial
derivatives extend as Cⁿ functions is Cⁿ⁺¹ across the point.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix Set
open scoped ContDiff

set_option maxSynthPendingDepth 6

theorem removable_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {d : X → X →L[ℝ] ℝ}
    (hf : ContinuousAt f 0) (hd : ContinuousAt d 0)
    (h : ∀ᶠ x in 𝓝[≠] 0, HasFDerivAt f (d x) x) :
    HasFDerivAt f (d 0) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp h).and (hd.eventually (Metric.ball_mem_nhds _ hε)))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx => ?_⟩
  simp only [sub_zero]
  by_cases hx0 : x = 0
  · simp [hx0]
  have hinside {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist (t • x) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt (by simpa using hx)
  have hseg (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  have hc : ContinuousOn (fun s : ℝ => f (s • x)) (Icc 0 1) := by
    intro t ht
    have hct : ContinuousAt f (t • x) := by
      by_cases ht0 : t = 0
      · simpa [ht0] using hf
      exact ((hδ' (hinside ht)).1 (smul_ne_zero ht0 hx0)).continuousAt
    exact (hct.comp (f := fun s : ℝ => s • x) (hseg t).continuousAt).continuousWithinAt
  have hg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (s • x)) (d (t • x) x) t :=
    ((hδ' (hinside (Ioo_subset_Icc_self ht))).1
      (smul_ne_zero ht.1.ne' hx0)).comp_hasDerivAt t (hseg t)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun s => f (s • x)) (fun s => d (s • x) x) zero_lt_one hc hg
  simp only [one_smul, zero_smul, sub_zero, div_one] at he
  have hbound : ‖d (t • x) - d 0‖ < ε := by
    rw [← dist_eq_norm]
    exact (hδ' (hinside (Ioo_subset_Icc_self ht))).2
  rw [← he]
  exact ((d (t • x) - d 0).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _))

theorem regularize_partials {n : ℕ} {f : Coord → ℝ} {a : Fin 3 → Coord → ℝ}
    (hc : ContinuousAt f 0)
    (hd : ∀ᶠ x in 𝓝[≠] 0, DifferentiableAt ℝ f x)
    (he : ∀ i, ∀ᶠ x in 𝓝[≠] 0, pd i f x = a i x)
    (ha : ∀ i, ContDiffAt ℝ n (a i) 0) : ContDiffAt ℝ (↑n + 1) f 0 := by
  let d := fun x => ∑ i, a i x • (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ)
  have hs : ContDiffAt ℝ n d 0 := ContDiffAt.sum fun i _ => (ha i).smul contDiffAt_const
  have hh : ∀ᶠ x in 𝓝[≠] 0, HasFDerivAt f (d x) x := by
    filter_upwards [hd, eventually_all.mpr he] with x hx hpd
    have hde : d x = fderiv ℝ f x := by
      ext v
      rw [fderiv_apply_eq_sum_pd]
      simp [d, hpd, mul_comm]
    rw [hde]
    exact hx.hasFDerivAt
  have hall : ∀ᶠ x in 𝓝 0, HasFDerivAt f (d x) x := by
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with x hx
    by_cases h0 : x = 0
    · subst x
      exact removable_derivative hc hs.continuousAt hh
    exact hx h0
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨d, ⟨_, hall, fun _ h => h⟩, hs⟩

end StationaryEnds.ADM
