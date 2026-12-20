module

public import StationaryEnds.PunctureLimits

/-!
# A one-sided Hessian bound across an isolated puncture

For a nonnegative function satisfying ∂ᵢ²u ≥ −K(1+u), compare values on
coordinate lines with a quadratic barrier. Endpoints on a compact annulus
control both the maximum and the first derivatives on a smaller punctured
ball. Parallel lines avoiding the puncture suffice by continuity.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM
open scoped ContDiff

noncomputable section

private theorem tangent {a b : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x) (hm : MonotoneOn d (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x + d x * (y - x) ≤ f y := by
  have hsl {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
      d u * (v - u) ≤ f v - f u ∧ f v - f u ≤ d v * (v - u) := by
    have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d huv
      (fun s hs' => (hd s (hs hs')).continuousAt.continuousWithinAt)
      (fun s hs' => hd s (hs (Ioo_subset_Icc_self hs')))
    have ht' := hs (Ioo_subset_Icc_self ht)
    exact ⟨(le_div_iff₀ (sub_pos.mpr huv)).mp (he ▸ hm hu ht' ht.1.le),
      (div_le_iff₀ (sub_pos.mpr huv)).mp (he ▸ hm ht' hv ht.2.le)⟩
  rcases lt_trichotomy x y with h | h | h
  · linarith [(hsl hx hy h).1]
  · simp [h]
  · linarith [(hsl hy hx h).2]

theorem line_barrier {d K M : ℝ} (hd : 0 < d) (hK : 0 < K) (hdK : K * d ^ 2 ≤ 1)
    {u v w : ℝ → ℝ}
    (h : ∀ t ∈ Icc (-d) d, 0 ≤ u t ∧ HasDerivAt u (v t) t ∧ HasDerivAt v (w t) t ∧
      -(K * (1 + u t)) ≤ w t)
    (hl : u (-d) ≤ M) (hr : u d ≤ M) :
    u 0 ≤ 2 * M + 1 ∧ |v 0| ≤ (2 * M + 1) / d := by
  have h0 : 0 ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  have ha : -d ∈ Icc (-d) d := left_mem_Icc.mpr (by linarith)
  have hb : d ∈ Icc (-d) d := right_mem_Icc.mpr (by linarith)
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩
    (f := u) (fun t ht => (h t ht).2.1.continuousAt.continuousWithinAt)
  let L := K * (1 + u s)
  have hL : 0 ≤ L := mul_nonneg hK.le (add_nonneg zero_le_one (h s hs).1)
  let f := fun t => u t + L * t ^ 2 / 2
  let g := fun t => v t + L * t
  have hf (t : ℝ) (ht : t ∈ Icc (-d) d) : HasDerivAt f (g t) t := by
    convert (h t ht).2.1.add ((((hasDerivAt_id' t).pow 2).const_mul L).div_const 2) using 1
    unfold g
    ring
  have hg (t : ℝ) (ht : t ∈ Icc (-d) d) : HasDerivAt g (w t + L) t := by
    have hh := (h t ht).2.2.1.add ((hasDerivAt_id' t).const_mul L)
    rw [mul_one] at hh
    exact hh
  have hmono : MonotoneOn g (Icc (-d) d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hv := mul_le_mul_of_nonneg_left (add_le_add_right (hm (interior_subset ht)) 1) hK.le
    unfold L
    linarith [(h t (interior_subset ht)).2.2.2]
  have hmax : f s ≤ M + L * d ^ 2 / 2 := by
    rcases le_total 0 (g s) with hgs | hgs
    · have he := tangent hf hmono hs hb
      have hu : f d ≤ M + L * d ^ 2 / 2 := by unfold f; linarith
      linarith [mul_nonneg hgs (sub_nonneg.mpr hs.2)]
    · have he := tangent hf hmono hs ha
      have hu : f (-d) ≤ M + L * d ^ 2 / 2 := by unfold f; linarith
      linarith [mul_nonneg_of_nonpos_of_nonpos hgs (sub_nonpos.mpr hs.1)]
  have hlin : L * d ^ 2 ≤ 1 + u s := by
    unfold L
    nlinarith [mul_le_mul_of_nonneg_left hdK (add_nonneg zero_le_one (h s hs).1)]
  have hU : u s ≤ 2 * M + 1 := by
    unfold f at hmax
    linarith [mul_nonneg hL (sq_nonneg s)]
  have hleft := tangent hf hmono h0 ha
  have hright := tangent hf hmono h0 hb
  unfold f g at hleft hright
  refine ⟨(hm h0).trans hU, (le_div_iff₀ hd).mpr ?_⟩
  rw [← abs_of_pos hd, ← abs_mul, abs_le]
  constructor <;> linarith [(h 0 h0).1]


/-- The hypotheses used in the line estimate, including differentiability
of the coordinate derivatives. -/
def LowerHessian (u : Coord → ℝ) (K : ℝ) (x : Coord) : Prop :=
  0 ≤ u x ∧ DifferentiableAt ℝ u x ∧
    ∀ i, DifferentiableAt ℝ (pd i u) x ∧ -(K * (1 + u x)) ≤ pd i (pd i u) x

theorem coordinate_barrier {d K M : ℝ} (hd : 0 < d) (hK : 0 < K) (hdK : K * d ^ 2 ≤ 1)
    {u : Coord → ℝ} (hu : ∀ x, x ≠ 0 → ‖x‖ ≤ 2 * d → LowerHessian u K x)
    (hb : ∀ x, d / 2 ≤ ‖x‖ → ‖x‖ ≤ 2 * d → u x ≤ M)
    (i : Fin 3) {x : Coord} (hx : ‖x‖ < d / 2)
    {j : Fin 3} (hj : j ≠ i) (hn : x j ≠ 0) :
    u x ≤ 2 * M + 1 ∧ |pd i u x| ≤ (2 * M + 1) / d := by
  let y := fun t : ℝ => x + t • axis i
  have hy (t : ℝ) (ht : t ∈ Icc (-d) d) : ‖y t‖ ≤ 2 * d := by
    have he := norm_add_le x (t • axis i)
    rw [norm_smul, axis_norm, mul_one, Real.norm_eq_abs] at he
    unfold y
    linarith [abs_le.mpr ht]
  have hb' (t : ℝ) (ht : |t| = d) : u (y t) ≤ M := by
    have he : t • axis i = y t - x := by unfold y; abel
    have hh := norm_sub_le (y t) x
    rw [← he, norm_smul, axis_norm, mul_one, Real.norm_eq_abs, ht] at hh
    exact hb _ (by linarith) (hy t (abs_le.mp ht.le))
  have he := line_barrier hd hK hdK (u := u ∘ y) (v := pd i u ∘ y)
    (w := pd i (pd i u) ∘ y) (fun t ht => ?_) (hb' _ (by simp [hd.le])) (hb' _ (abs_of_pos hd))
  · simpa [y] using he
  · have hz : y t ≠ 0 := by
      intro he
      have hh := congrFun he j
      simp [y, axis, hj, hn] at hh
    obtain ⟨hp, hu, hd⟩ := hu _ hz (hy _ ht)
    have dy : HasDerivAt y (axis i) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (axis i)).const_add x
    exact ⟨hp, hu.hasFDerivAt.comp_hasDerivAt t dy,
      (hd i).1.hasFDerivAt.comp_hasDerivAt t dy, (hd i).2⟩

theorem coordinate_barrier_all {d K M : ℝ} (hd : 0 < d) (hK : 0 < K) (hdK : K * d ^ 2 ≤ 1)
    {u : Coord → ℝ} (hu : ∀ x, x ≠ 0 → ‖x‖ ≤ 2 * d → LowerHessian u K x)
    (hb : ∀ x, d / 2 ≤ ‖x‖ → ‖x‖ ≤ 2 * d → u x ≤ M)
    (i : Fin 3) {x : Coord} (hx : ‖x‖ < d / 2) (hx0 : x ≠ 0) :
    u x ≤ 2 * M + 1 ∧ |pd i u x| ≤ (2 * M + 1) / d := by
  obtain ⟨j, hj⟩ := exists_ne i
  by_cases hn : x j = 0
  · let y := fun t : ℝ => x + t • axis j
    have hy : Tendsto y (𝓝[>] 0) (𝓝 x) := by
      have hh : Continuous y := by unfold y; fun_prop
      simpa [y] using ((hh.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
    have he : ∀ᶠ t in 𝓝[>] 0, u (y t) ≤ 2 * M + 1 ∧
        |pd i u (y t)| ≤ (2 * M + 1) / d := by
      filter_upwards [self_mem_nhdsWithin, hy.norm.eventually (gt_mem_nhds hx)] with t ht hy'
      exact coordinate_barrier hd hK hdK hu hb _ hy' hj (by simp [y, axis, hn, (show 0 < t from ht).ne'])
    obtain ⟨-, hu, hp⟩ := hu x hx0 (by linarith)
    exact ⟨le_of_tendsto (hu.continuousAt.tendsto.comp hy) (he.mono fun _ h => h.1),
      le_of_tendsto ((hp i).1.continuousAt.tendsto.comp hy).abs (he.mono fun _ h => h.2)⟩
  · exact coordinate_barrier hd hK hdK hu hb _ hx hj hn


theorem bounded_of_lower_hessian {u : Coord → ℝ} {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ x in 𝓝[≠] 0, LowerHessian u K x) :
    ∃ C > 0, ∀ᶠ x in 𝓝[≠] 0, |u x| ≤ C ∧ ∀ i, |pd i u x| ≤ C := by
  obtain ⟨r, hr, hu⟩ := has_radius h
  let d := min (r / 4) (min K⁻¹ 1)
  have hd : 0 < d := by unfold d; positivity
  have hrd : 2 * d < r := by
    have := (min_le_left (r / 4) (min K⁻¹ 1))
    unfold d
    linarith
  have hdK : K * d ^ 2 ≤ 1 := by
    have h1 : d ≤ 1 := min_le_of_right_le (min_le_right _ _)
    have h2 : d ≤ K⁻¹ := min_le_of_right_le (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left (by nlinarith : d ^ 2 ≤ d) hK.le).trans
      ((mul_le_mul_of_nonneg_left h2 hK.le).trans (mul_inv_cancel₀ hK.ne').le)
  have hu' (x : Coord) (hx : x ≠ 0) (hx' : ‖x‖ ≤ 2 * d) := hu x hx (hx'.trans_lt hrd)
  let S := Metric.closedBall (0 : Coord) (2 * d) ∩ {x : Coord | d / 2 ≤ ‖x‖}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
    continuous_norm)
  have hc : ContinuousOn u S := by
    rintro x ⟨hx, hx'⟩
    have hv : x ≠ 0 := norm_pos_iff.mp ((half_pos hd).trans_le hx')
    exact (hu' x hv (by simpa using hx)).2.1.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hc
  have hb (x : Coord) (hx : d / 2 ≤ ‖x‖) (hx' : ‖x‖ ≤ 2 * d) : u x ≤ M :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM x ⟨by simpa using hx', hx⟩)
  let C := max 1 (max (2 * M + 1) ((2 * M + 1) / d))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : Coord) (half_pos hd))] with x hx hx'
  have hv : ‖x‖ < d / 2 := by simpa using hx'
  have he (i : Fin 3) := coordinate_barrier_all hd hK hdK hu' hb i hv hx
  rw [abs_of_nonneg (hu' x hx (by linarith)).1]
  exact ⟨(he 0).1.trans (le_max_of_le_right (le_max_left _ _)),
    fun i => (he i).2.trans (le_max_of_le_right (le_max_right _ _))⟩

end

end StationaryEnds.Comparison
