module

public import StationaryEnds.VacuumEnd.SliceGeometry

/-!
# Completeness of the end toward infinity

On each sufficiently far closed exterior the rest metric and the induced slice
metric are bounded below by half the Euclidean quadratic form. The distance
defined by lengths of connecting paths is finite there and tends to infinity
when the other endpoint escapes. This also treats escaping curves that are
only continuous, using their length as the supremum of sums over partitions.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix Set MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace

set_option maxSynthPendingDepth 6

abbrev SpatialField := E3 → Matrix (Fin 3) (Fin 3) ℝ

/-- Speed measured by the coordinate quadratic form. -/
noncomputable def speed (q : SpatialField) (c : ℝ → E3) (s : ℝ) : ℝ :=
  √(WithLp.ofLp (deriv c s) ⬝ᵥ (q (c s) *ᵥ WithLp.ofLp (deriv c s)))

/-- A smooth connecting path in the closed exterior of radius `R`. -/
def ExteriorPath (R : ℝ) (x y : E3) (c : ℝ → E3) : Prop :=
  ContDiff ℝ 1 c ∧ c 0 = x ∧ c 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, R ≤ ‖c s‖

/-- Intrinsic length distance, using `C¹` paths parametrized on the unit interval. -/
noncomputable def exteriorDistance (q : SpatialField) (R : ℝ) (x y : E3) : ℝ≥0∞ :=
  ⨅ c : ℝ → E3, ⨅ _ : ExteriorPath R x y c,
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (speed q c s)

/-- Finite intrinsic distance on the closed tail diverging along every escape. -/
def CompleteTowardInfinity (q : SpatialField) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : E3, R ≤ ‖x‖ →
    (∀ y : E3, R ≤ ‖y‖ → exteriorDistance q R x y < ⊤) ∧
    Tendsto (exteriorDistance q R x) infinity (𝓝 ⊤)

section Path

open Submodule Module

/-- An auxiliary direction for joining two points, including antipodal ones. -/
private theorem perpendicular (x y : E3) :
    ∃ w : E3, ⟪x, w⟫_ℝ = 0 ∧ ⟪y, w⟫_ℝ = 0 ∧ ‖w‖ = ‖x - y‖ := by
  classical
  let V := Submodule.span ℝ ({x, y} : Set E3)
  have hd : finrank ℝ V ≤ 2 := by
    refine (finrank_span_le_card ({x, y} : Set E3)).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hne : Vᗮ ≠ ⊥ := by
    intro he
    rw [Submodule.orthogonal_eq_bot_iff.mp he, finrank_top] at hd
    norm_num [E3, finrank_euclideanSpace] at hd
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let w := (‖x - y‖ / ‖v‖) • v
  have hw : w ∈ Vᗮ := Vᗮ.smul_mem _ hv
  have horth := (V.mem_orthogonal w).mp hw
  refine ⟨w, horth _ (subset_span (by simp)), horth _ (subset_span (by simp)), ?_⟩
  rw [show w = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)]

private theorem arc_norm {x y w : E3}
    (hx : ⟪x, w⟫_ℝ = 0) (hy : ⟪y, w⟫_ℝ = 0) (hw : ‖w‖ = ‖x - y‖)
    {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖a ^ 2 • x + b ^ 2 • y + (a * b) • w‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := by
  simp only [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    hx, hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw, norm_sub_sq_real]
  linear_combination (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) * h

/-- The squared radius on this smooth arc is a convex combination of the
squared endpoint radii. In particular, the exterior distance is finite. -/
theorem exterior_path {R : ℝ} {x y : E3} (hR : 0 < R) (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) :
    ∃ c, ExteriorPath R x y c := by
  obtain ⟨w, hwx, hwy, hw⟩ := perpendicular x y
  let a := fun s : ℝ => Real.cos (s * (Real.pi / 2))
  let b := fun s : ℝ => Real.sin (s * (Real.pi / 2))
  refine ⟨fun s => a s ^ 2 • x + b s ^ 2 • y + (a s * b s) • w,
    by unfold a b; fun_prop, by simp [a, b], by simp [a, b], fun s _ => ?_⟩
  have h : a s ^ 2 + b s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [arc_norm hwx hwy hw h]
  calc
    R ^ 2 = a s ^ 2 * R ^ 2 + b s ^ 2 * R ^ 2 := by rw [← add_mul, h, one_mul]
    _ ≤ _ := by gcongr

end Path

section Estimates

variable {R : ℝ} {q : SpatialField} {x y : E3} {c : ℝ → E3}

/-- The length integral exists for every admissible connecting path in a continuous metric. -/
theorem ExteriorPath.integrable (hc : ExteriorPath R x y c)
    (hq : ∀ i j, ContinuousOn (fun z => q z i j) {z | R ≤ ‖z‖}) :
    IntervalIntegrable (speed q c) volume 0 1 := by
  have hv (i : Fin 3) : ContinuousOn (fun s => WithLp.ofLp (deriv c s) i) (Icc (0 : ℝ) 1) :=
    ((EuclideanSpace.proj i).continuous.comp (hc.1.continuous_deriv le_rfl)).continuousOn
  have hg (i j : Fin 3) : ContinuousOn (fun s => q (c s) i j) (Icc (0 : ℝ) 1) :=
    (hq i j).comp hc.1.continuous.continuousOn hc.2.2.2
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  unfold speed
  simp only [Matrix.mulVec, dotProduct]
  exact (continuousOn_finsetSum _ fun i _ =>
    (hv i).mul (continuousOn_finsetSum _ fun j _ => (hg i j).mul (hv j))).sqrt

theorem ExteriorPath.length_eq (hc : ExteriorPath R x y c)
    (hq : ∀ i j, ContinuousOn (fun z => q z i j) {z | R ≤ ‖z‖}) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (speed q c s) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..1, speed q c s) := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal (hc.integrable hq).1
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)]

theorem exterior_distance_finite (hR : 0 < R)
    (hq : ∀ i j, ContinuousOn (fun z => q z i j) {z | R ≤ ‖z‖})
    (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) : exteriorDistance q R x y < ⊤ := by
  obtain ⟨c, hc⟩ := exterior_path hR hx hy
  refine lt_of_le_of_lt (iInf₂_le c hc) ?_
  rw [hc.length_eq hq]
  exact ENNReal.ofReal_lt_top

theorem speed_lower {s : ℝ}
    (h : ∀ i j, |q (c s) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6) :
    ‖deriv c s‖ / 2 ≤ speed q c s := by
  let v := deriv c s
  have hv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three, norm_sq_e3]
    ring
  have h0 := quad_ge_of_near_one h (WithLp.ofLp v)
  rw [hv] at h0
  have h1 : 0 ≤ WithLp.ofLp v ⬝ᵥ (q (c s) *ᵥ WithLp.ofLp v) := (by positivity : (0 : ℝ) ≤ (1 / 2) * ‖v‖ ^ 2).trans h0
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h1]
  change (‖v‖ / 2) ^ 2 ≤ _
  nlinarith [sq_nonneg ‖v‖]

/-- An endpoint estimate for the integral of the metric speed. -/
theorem ExteriorPath.displacement (hc : ExteriorPath R x y c)
    (hq : ∀ i j, ContinuousOn (fun z => q z i j) {z | R ≤ ‖z‖})
    (hclose : ∀ z : E3, R ≤ ‖z‖ → ∀ i j,
      |q z i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6) :
    ‖y - x‖ / 2 ≤ ∫ s in (0 : ℝ)..1, speed q c s := by
  have hd := hc.1.continuous_deriv le_rfl
  have hint : IntervalIntegrable (deriv c) volume 0 1 := hd.intervalIntegrable _ _
  have hf := intervalIntegral.integral_deriv_eq_sub (fun t _ => hc.1.differentiable one_ne_zero t) hint
  rw [hc.2.2.1, hc.2.1] at hf
  rw [← hf, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one hint.norm ((hc.integrable hq).const_mul _)
    (fun s hs => ?_)
  have hs' := speed_lower (c := c) (s := s) (hclose _ (hc.2.2.2 _ hs))
  linarith

/-- Intrinsic distance bounds Euclidean distance from below on a geometrically controlled tail. -/
theorem exterior_distance_lower
    (hq : ∀ i j, ContinuousOn (fun z => q z i j) {z | R ≤ ‖z‖})
    (hclose : ∀ z : E3, R ≤ ‖z‖ → ∀ i j,
      |q z i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6) (x y : E3) :
    ENNReal.ofReal (‖y - x‖ / 2) ≤ exteriorDistance q R x y := by
  refine le_iInf₂ fun c hc => ?_
  rw [hc.length_eq hq]
  exact ENNReal.ofReal_le_ofReal (hc.displacement hq hclose)

end Estimates

/-- Uniform convergence to the identity suffices. No sign restriction on a mass
coefficient is needed. -/
theorem complete_of_limit {q : SpatialField} (ht : Tendsto q infinity (𝓝 1))
    (hc : ∀ i j, ∀ᶠ y in infinity, ContinuousAt (fun z => q z i j) y) :
    CompleteTowardInfinity q := by
  have htail : ∀ᶠ y in infinity, ∀ i j,
      ContinuousAt (fun z => q z i j) y ∧
      |q y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hlim := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht i) j
    filter_upwards [hc i j, Metric.tendsto_nhds.mp hlim (1 / 6) (by norm_num)] with y hy hyl
    exact ⟨hy, Real.dist_eq _ _ ▸ hyl.le⟩
  obtain ⟨r, hr, htail'⟩ := eventually_iff.mp htail
  let R := r + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hh (z : E3) (hz : R ≤ ‖z‖) := htail' z ((show r < R by dsimp [R]; linarith).trans_le hz)
  have hq : ∀ i j, ContinuousOn (fun z => q z i j) {z | R ≤ ‖z‖} :=
    fun i j z hz => (hh z hz i j).1.continuousWithinAt
  refine ⟨R, hR, fun x hx => ⟨fun _ hy => exterior_distance_finite hR hq hx hy, ?_⟩⟩
  have ht' : Tendsto (fun y : E3 => (‖y‖ - ‖x‖) / 2) infinity atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_gt (2 * b + ‖x‖)] with y hy
    linarith
  refine tendsto_nhds_top_mono' (ENNReal.tendsto_ofReal_atTop.comp ht') fun y => ?_
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (norm_sub_norm_le y x)
    (by norm_num : (0 : ℝ) ≤ 2))).trans
      (exterior_distance_lower hq (fun z hz i j => (hh z hz i j).2) x y)

/-- Length in the intrinsic distance, with no differentiability of the curve required. -/
noncomputable def curveLength (q : SpatialField) (R : ℝ) (c : ℝ → E3) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ τ : ℕ → ℝ, ⨆ _ : Monotone τ ∧ 0 ≤ τ 0,
    ∑ i ∈ Finset.range n, exteriorDistance q R (c (τ i)) (c (τ (i + 1)))

/-- Any curve in the exterior escaping compact sets has infinite length. -/
theorem CompleteTowardInfinity.escaping {q : SpatialField} (h : CompleteTowardInfinity q) :
    ∃ R : ℝ, 0 < R ∧ ∀ c : ℝ → E3,
      (∀ s, 0 ≤ s → R ≤ ‖c s‖) → Tendsto c atTop (cocompact E3) →
      curveLength q R c = ⊤ := by
  obtain ⟨R, hR, he⟩ := h
  refine ⟨R, hR, fun c hc ht => ?_⟩
  have hi : Tendsto c atTop infinity := by
    rw [infinity, tendsto_comap_iff]
    simpa only [dist_zero_right] using (tendsto_dist_right_cocompact_atTop (0 : E3)).comp ht
  have hd := (he (c 0) (hc 0 le_rfl)).2.comp hi
  apply top_unique
  refine le_of_tendsto hd ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  let τ : ℕ → ℝ := fun i => i * s
  have hτ : Monotone τ ∧ 0 ≤ τ 0 := by
    refine ⟨fun i j hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hs, by simp [τ]⟩
  have hsub : (∑ i ∈ Finset.range 1, exteriorDistance q R (c (τ i)) (c (τ (i + 1)))) ≤
      curveLength q R c := le_iSup_of_le 1 (le_iSup_of_le τ (le_iSup_of_le hτ le_rfl))
  simpa [τ] using hsub

theorem StationaryFalloff.complete_slice {m t : ℝ} {g : SpaceTime}
    (h : StationaryFalloff m g t) : CompleteTowardInfinity (slice g t) :=
  complete_of_limit h.slice_limit fun i j =>
    (h.slice_scaled i j).smooth.mono fun _ hy => hy.continuousAt

open XSpace

/-- Rest spaces are complete on the same end as the vacuum spacetime. -/
theorem complete_rest {U : Pot2} {ρ m r₀ : ℝ}
    (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r₀)
    (hr : r₀ ≤ 1 / 4) (hρ : 0 < ρ) (hm : evalX U.1 0 = ρ * m) :
    CompleteTowardInfinity (fun y => Matrix.of fun i j => restMetric ρ U i j y) := by
  have hd := scaled_rest_remainder hD hr hρ hm
  refine complete_of_limit (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
    (fun i j => ?_)
  · have hc := (scaled_coulomb (2 * m)).decays.tendsToZero one_pos
    have hs := (hd i j).decays.tendsToZero (by decide)
    simpa using hs.add ((hc.const_add 1).mul_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
  · have hc := ((Scaled.const (1 : ℝ)).add ((scaled_coulomb (2 * m)).weaken (Nat.zero_le _))).mul
      (Scaled.const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
    have hs : Scaled 0 (restMetric ρ U i j) := by
      simpa using ((hd i j).weaken (Nat.zero_le _)).add hc
    exact hs.smooth.mono fun _ hy => hy.continuousAt

end StationaryEnds.ADM
