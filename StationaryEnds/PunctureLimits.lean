module

public import StationaryEnds.VacuumEnd.PuncturedCalculus

/-!
# Limits from bounded coordinate derivatives on a punctured three-ball

Any two points can be joined by two segments in the ball, avoiding the
origin, by taking their common endpoint on a third coordinate axis. No
limit or a priori value of the function at the origin is assumed.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM
open scoped ContDiff

noncomputable section

def axis (i : Fin 3) : Coord := Pi.single i 1

theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis, Pi.norm_single]

theorem has_radius {P : Coord → Prop} (h : ∀ᶠ x in 𝓝[≠] 0, P x) :
    ∃ r > 0, ∀ x, x ≠ 0 → ‖x‖ < r → P x := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨r, hr, fun x hx hx' => hr' ⟨by simpa using hx', hx⟩⟩

theorem partial_bound {x : Coord} {f : Coord → ℝ} {K : ℝ}
    (h : ∀ i, |pd i f x| ≤ K) (v : Coord) :
    ‖fderiv ℝ f x v‖ ≤ 3 * ‖v‖ * K := by
  rw [fderiv_apply_eq_sum_pd]
  calc
    _ ≤ ∑ i, ‖v i * pd i f x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖v‖ * K := Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Real.norm_eq_abs (pd _ _ _)]
      exact mul_le_mul (norm_le_pi_norm v i) (h i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem segment_bound {x z : Coord} {f : Coord → ℝ} {K r : ℝ} (hK : 0 < K)
    (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r)
    (hd : ∀ y, y ≠ 0 → ‖y‖ ≤ r → DifferentiableAt ℝ f y ∧ ∀ i, |pd i f y| ≤ K)
    (hz0 : z ≠ 0) {i : Fin 3} (hi : x i ≠ 0) (hzi : z i = 0) :
    dist (f x) (f z) ≤ 6 * K * r := by
  let u := fun t : ℝ => x + t • (z - x)
  have du (t : ℝ) : HasDerivAt u (z - x) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (z - x)).const_add x
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ f (u t) ∧ ∀ j, |pd j f (u t)| ≤ K := by
    have he : u t = (1 - t) • x + t • z := by unfold u; module
    rw [he]
    apply hd
    · rcases ht.2.eq_or_lt with ht1 | ht1
      · simpa [ht1] using hz0
      intro hf
      have hv := congrFun hf i
      simp only [Pi.add_apply, Pi.smul_apply, hzi, smul_eq_mul, mul_zero, add_zero,
        Pi.zero_apply] at hv
      exact mul_ne_zero (sub_pos.mpr ht1).ne' hi hv
    · calc
        _ ≤ ‖(1 - t) • x‖ + ‖t • z‖ := norm_add_le _ _
        _ ≤ (1 - t) * r + t * r := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
            Real.norm_of_nonneg ht.1]
          exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left hz ht.1)
        _ = r := by ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (f ∘ u)
    (fun t => fderiv ℝ f (u t) (z - x)) zero_lt_one
    (fun t ht => ((hu t ht).1.continuousAt.comp (du t).continuousAt).continuousWithinAt)
    (fun t ht => (hu t (Ioo_subset_Icc_self ht)).1.hasFDerivAt.comp_hasDerivAt t (du t))
  have he' : fderiv ℝ f (u t) (z - x) = f z - f x := by
    simpa [u] using he
  rw [dist_comm, dist_eq_norm, ← he']
  have hh := partial_bound (hu t (Ioo_subset_Icc_self ht)).2 (z - x)
  exact hh.trans (by
    have h := (norm_sub_le z x).trans (add_le_add hz hx)
    nlinarith [mul_le_mul_of_nonneg_right h hK.le])


theorem limit_of_bounded_partials {f : Coord → ℝ} {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ x in 𝓝[≠] 0, DifferentiableAt ℝ f x ∧ ∀ i, |pd i f x| ≤ K) :
    ∃ a : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨r, hr, h⟩ := has_radius h
  apply CompleteSpace.complete (f := Filter.map f (𝓝[≠] 0))
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, ?_⟩
  intro ε hε
  let δ := min (r / 2) (ε / (24 * K))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδε : 12 * K * δ < ε := by
    have h' := (le_div_iff₀ (by positivity : 0 < 24 * K)).mp (min_le_right (r / 2) (ε / (24 * K)))
    change δ * (24 * K) ≤ ε at h'
    linarith
  refine ⟨f '' (Metric.ball (0 : Coord) δ ∩ {0}ᶜ),
    image_mem_map (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩), ?_⟩
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩ _ ⟨y, ⟨hy, hy0⟩, rfl⟩
  have hdx : ‖x‖ ≤ δ := by simpa using (Metric.mem_ball.mp hx).le
  have hdy : ‖y‖ ≤ δ := by simpa using (Metric.mem_ball.mp hy).le
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show x ≠ 0 from hx0)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (show y ≠ 0 from hy0)
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin 3, i ≠ j ∧ k ≠ j := by
    exact (by decide : ∀ a b : Fin 3, ∃ j : Fin 3, a ≠ j ∧ b ≠ j) i k
  let z := δ • axis j
  have hz : ‖z‖ = δ := by
    unfold z
    rw [norm_smul, axis_norm, mul_one, Real.norm_of_nonneg hδ.le]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rwa [hz])
  have hd (v : Coord) (hv : v ≠ 0) (h' : ‖v‖ ≤ δ) := h v hv (h'.trans_lt hδr)
  refine (dist_triangle _ (f z) _).trans_lt ?_
  rw [dist_comm (f z) (f y)]
  have ha := segment_bound hK hdx hz.le hd hz0 hi (by simp [z, axis, hj])
  have hb := segment_bound hK hdy hz.le hd hz0 hk (by simp [z, axis, hj'])
  linarith


theorem fill_zero {f : Coord → ℝ} {a : ℝ} (ha : Tendsto f (𝓝[≠] 0) (𝓝 a))
    (h : ∀ᶠ x in 𝓝[≠] 0, ContinuousAt f x) :
    ContDiffAt ℝ 0 (Function.update f 0 a) 0 := by
  have hc : ∀ᶠ x in 𝓝 0, ContinuousAt (Function.update f 0 a) x := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with x hx
    by_cases hx0 : x = 0
    · subst x
      exact continuousAt_update_same.mpr ha
    refine (hx hx0).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
    exact (Function.update_of_ne hy a f).symm
  exact contDiffAt_zero.mpr ⟨_, hc, fun _ hx => ContinuousAt.continuousWithinAt hx⟩

theorem fill_one {f : Coord → ℝ} {K : ℝ} (hK : 0 < K) (hc : ContinuousAt f 0)
    (h : ∀ᶠ x in 𝓝[≠] 0, DifferentiableAt ℝ f x ∧ ∀ i, DifferentiableAt ℝ (pd i f) x ∧
      ∀ j, |pd j (pd i f) x| ≤ K) :
    ContDiffAt ℝ 1 f 0 := by
  choose a ha using fun i => limit_of_bounded_partials hK (h.mono fun _ hx => hx.2 i)
  have hd (i : Fin 3) : ContDiffAt ℝ 0 (Function.update (pd i f) 0 (a i)) 0 :=
    fill_zero (ha i) (h.mono fun _ hx => (hx.2 i).1.continuousAt)
  have h₀ := regularize_partials (n := 0) hc (h.mono fun _ hx => hx.1)
    (fun i => ?_) hd
  · simpa using h₀
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Function.update_of_ne hx _ _).symm

end

end StationaryEnds.Comparison
