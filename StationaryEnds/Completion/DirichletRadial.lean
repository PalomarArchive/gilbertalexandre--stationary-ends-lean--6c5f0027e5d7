module

public import StationaryEnds.Completion.DirichletProblem

/-!
# Radial Laplacian estimates

For a radial regularization of the potential of constant density, integrate the
radial ODE to recover Hessian bounds from a bound on the Laplacian.
-/

@[expose] public section

namespace StationaryEnds.Completion.Green

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


/-- A radial function is identified by its restriction to the positive first axis. -/
def Radial (u : R3 → ℝ) : Prop := ∀ x, u x = u (‖x‖ • ev 0)

theorem radial_of_invariance {u : R3 → ℝ}
    (hu : ∀ R : R3 ≃ₗᵢ[ℝ] R3, ∀ x, u (R x) = u x) : Radial u := by
  intro x
  have h : ‖x‖ = ‖‖x‖ • ev 0‖ := by rw [norm_smul, norm_ev, mul_one, Real.norm_of_nonneg (by positivity)]
  rw [← Submodule.reflection_sub h, hu]

theorem hasFDerivAt_radius {x : R3} (hx : x ≠ 0) :
    HasFDerivAt (fun z : R3 => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by simp [hx])
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext v
  simp [two_smul]
  have hn := norm_pos_iff.2 hx
  field_simp; ring

section Radial

variable {u : R3 → ℝ}

noncomputable def slopeR (u : R3 → ℝ) (t : ℝ) : ℝ := dir (ev 0) u (t • ev 0)
noncomputable def curvR (u : R3 → ℝ) (t : ℝ) : ℝ := d2 (ev 0) u (t • ev 0)

theorem hasDerivAt_axis (hu : ContDiff ℝ (⊤ : ℕ∞) u) (t : ℝ) :
    HasDerivAt (fun t : ℝ => u (t • ev 0)) (slopeR u t) t := by
  have he : HasDerivAt (fun t : ℝ => t • ev 0) (ev 0) t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const (ev 0)
  exact (differentiable_smooth hu _).hasFDerivAt.comp_hasDerivAt t he

theorem hasDerivAt_slopeR (hu : ContDiff ℝ (⊤ : ℕ∞) u) (t : ℝ) :
    HasDerivAt (slopeR u) (curvR u t) t :=
  hasDerivAt_axis (contDiff_dir hu _) t

theorem radial_dir (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hr : Radial u) {x : R3}
    (hx : x ≠ 0) (v : R3) : dir v u x = (slopeR u ‖x‖ / ‖x‖) * inner ℝ x v := by
  have h := (hasDerivAt_axis hu ‖x‖).comp_hasFDerivAt x (hasFDerivAt_radius hx)
  have h' : HasFDerivAt u _ x := h.congr_of_eventuallyEq (Eventually.of_forall hr)
  rw [dir, h'.fderiv]
  simp [div_eq_mul_inv, mul_assoc]

/-- Directional Hessian of a smooth radial function away from the origin. -/
theorem radial_d2 (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hr : Radial u) {x : R3}
    (hx : x ≠ 0) (v : R3) :
    d2 v u x =
      ((curvR u ‖x‖ * ‖x‖ - slopeR u ‖x‖) / ‖x‖ ^ 2 / ‖x‖) * inner ℝ x v ^ 2 +
      (slopeR u ‖x‖ / ‖x‖) * ‖v‖ ^ 2 := by
  have h := (((hasDerivAt_slopeR hu ‖x‖).div (hasDerivAt_id' ‖x‖)
    (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x (hasFDerivAt_radius hx)).mul
    (hasFDerivAt_inner_left v x)
  have h' := h.congr_of_eventuallyEq (show dir v u =ᶠ[𝓝 x] _ from
    (eventually_ne_nhds hx).mono fun _ hz => radial_dir hu hr hz v)
  change fderiv ℝ (dir v u) x v = _
  rw [h'.fderiv]
  simp
  ring

theorem radial_lap (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hr : Radial u) {x : R3}
    (hx : x ≠ 0) : Δ u x = curvR u ‖x‖ + 2 * slopeR u ‖x‖ / ‖x‖ := by
  have h := norm_pos_iff.2 hx
  rw [lap_eq_sum_d2 hu]
  simp only [radial_d2 hu hr hx, Finset.sum_add_distrib, ← Finset.mul_sum, sum_inner_bON_sq,
    OrthonormalBasis.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_R3, nsmul_eq_mul]
  field_simp
  ring

/-- Integrating `(r² u')' = r² Δu` from the centre controls the tangential
second derivative, with no negative powers in the estimate. -/
theorem radial_slope_bound (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hr : Radial u)
    {R k M : ℝ} (hΔ : ∀ z ∈ ball (0:R3) R, |Δ u z - 3 * k| ≤ M)
    {r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    |slopeR u r / r - k| ≤ M / 3 := by
  let p := fun t : ℝ => t ^ 2 * (slopeR u t - k * t)
  let q := fun t : ℝ => 2 * t * (slopeR u t - k * t) + t ^ 2 * (curvR u t - k)
  let b := fun t : ℝ => M / 3 * t ^ 3
  have hp : ∀ t, HasDerivAt p (q t) t := fun t => by
    convert (hasDerivAt_pow 2 t).mul
      ((hasDerivAt_slopeR hu t).sub ((hasDerivAt_id' t).const_mul k)) using 1
    simp [q]
  have hb : ∀ t, HasDerivAt b (t ^ 2 * M) t := fun t => by
    refine ((hasDerivAt_pow 3 t).const_mul (M / 3)).congr_deriv ?_
    norm_num; ring
  have hq : ∀ t ∈ Ico (0:ℝ) r, |q t| ≤ t ^ 2 * M := by
    intro t ht
    rcases ht.1.eq_or_lt with h0|ht0
    · rw [← h0]; simp [q]
    have he : ‖t • ev 0‖ = t := by rw [norm_smul, norm_ev, mul_one, Real.norm_of_nonneg ht0.le]
    have hm : t • ev 0 ∈ ball (0:R3) R := mem_ball_zero_iff.2 (he.trans_lt (ht.2.trans hrR))
    have h := hΔ _ hm
    rw [radial_lap hu hr (by rw [← norm_ne_zero_iff, he]; exact ht0.ne'), he] at h
    have e : q t = t^2 * (curvR u t + 2 * slopeR u t / t - 3 * k) := by
      unfold q; field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hpc : ContinuousOn p (Icc 0 r) := fun t _ => (hp t).continuousAt.continuousWithinAt
  have hbc : ContinuousOn b (Icc 0 r) := fun t _ => (hb t).continuousAt.continuousWithinAt
  have h1 := image_le_of_deriv_right_le_deriv_boundary (f' := q) hpc
    (fun t _ => (hp t).hasDerivWithinAt) (by simp [p,b]) hbc
    (fun t _ => (hb t).hasDerivWithinAt)
    (fun t ht => (le_abs_self _).trans (hq t ht)) (right_mem_Icc.2 hr0.le)
  have h2 := image_le_of_deriv_right_le_deriv_boundary (f' := fun t => -q t) hpc.neg
    (fun t _ => (hp t).neg.hasDerivWithinAt) (by simp [p,b]) hbc
    (fun t _ => (hb t).hasDerivWithinAt)
    (fun t ht => (neg_le_abs _).trans (hq t ht)) (right_mem_Icc.2 hr0.le)
  have e : p r = r ^ 3 * (slopeR u r / r - k) := by unfold p; field_simp
  have h : |p r| ≤ b r := abs_le.2 ⟨neg_le.mp h2, h1⟩
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < r ^ 3)] at h
  exact le_of_mul_le_mul_left ((h.trans_eq (mul_comm _ _ : b r = _))) (by positivity)

/-- Isotropy replaces a boundary singular integral for the constant part of a source.
A uniform error bound on the radial Laplacian gives the corresponding directional
Hessian bound, independent of the distance to the boundary. -/
theorem radial_d2_bound (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hr : Radial u)
    {R k M : ℝ} (hΔ : ∀ z ∈ ball (0:R3) R, |Δ u z - 3 * k| ≤ M)
    {x : R3} (hx : x ∈ ball (0:R3) R) (v : R3) :
    |d2 v u x - k * ‖v‖ ^ 2| ≤ 3 * M * ‖v‖ ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΔ x hx)
  have h : ∀ y ∈ ball (0:R3) R, y ≠ 0 →
      |d2 v u y - k * ‖v‖ ^ 2| ≤ 3 * M * ‖v‖ ^ 2 := by
    intro y hy hy0
    have hpos := norm_pos_iff.2 hy0
    have hb := radial_slope_bound hu hr hΔ hpos (mem_ball_zero_iff.1 hy)
    let A := (curvR u ‖y‖ * ‖y‖ - slopeR u ‖y‖) / ‖y‖ ^ 2 / ‖y‖
    have hA : A * ‖y‖ ^ 2 = (Δ u y - 3 * k) - 3 * (slopeR u ‖y‖ / ‖y‖ - k) := by
      rw [radial_lap hu hr hy0]
      unfold A; field_simp; ring
    have hA' : |A| * ‖y‖ ^ 2 ≤ 2 * M := by
      rw [← abs_of_nonneg (sq_nonneg ‖y‖), ← abs_mul, hA]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith [hΔ y hy]
    have hi : inner ℝ y v ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    rw [radial_d2 hu hr hy0, add_sub_assoc, ← sub_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (inner ℝ y v)), abs_of_nonneg (sq_nonneg ‖v‖)]
    calc |A| * inner ℝ y v ^ 2 + |slopeR u ‖y‖ / ‖y‖ - k| * ‖v‖ ^ 2
        ≤ |A| * (‖y‖ ^ 2 * ‖v‖ ^ 2) + M * ‖v‖ ^ 2 := by
          exact add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      _ ≤ 3 * M * ‖v‖ ^ 2 := by
        rw [← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  by_cases h0 : x = 0
  · subst x
    refine le_of_tendsto ((((contDiff_d2 hu v).continuous.continuousAt.sub
      continuousAt_const).abs.tendsto).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds hx)] with y hy hym using h y hym hy
  exact h x hx h0

end Radial

end StationaryEnds.Completion.Green
