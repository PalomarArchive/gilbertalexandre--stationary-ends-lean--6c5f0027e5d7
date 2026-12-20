module

public import StationaryEnds.Completion.DilationNorm

/-!
# Covariance and local analytic completion of the Einstein–Ernst system

The dilation Uₜ(x) = t U(tx), gₜ(x) = g(tx) preserves both radial equations
and the physical Laplace–Beltrami equation. Applying the small-data result
and undoing this dilation gives local analyticity for finite C²,μ data at
arbitrary size. The Euler bound follows from normalized C² metric data.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix

variable {U : Pair} {G I Z : MetricField} {R t : ℝ} {y : R3}

theorem norm_sq_smul (t : ℝ) (y : R3) : ‖t • y‖^2 = t^2 * ‖y‖^2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem energy_scale (t : ℝ) (U : Pair) (y : R3) :
    energy (dilateU t U) y = t^2 * energy U (t • y) := by
  simp only [energy, dilateU, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem density_scale (t : ℝ) (U : Pair) (y : R3) :
    density (dilateU t U) y = density U (t • y) := by
  rw [density,density,energy_scale,norm_sq_smul]
  ring

theorem dpot_scale (ht : 0 < t) (hr : t < R)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) (hy : y ∈ B) (k : Fin 2) (i : Fin 3) :
    dd i (dilateU t U k) y = t^2 * dd i (U k) (t • y) := by
  rw [sq]
  exact dd_scale (((hu k).differentiableOn (by norm_num)).differentiableAt
    (isOpen_ball.mem_nhds (dilate_mem ht hr (ball_subset_closedBall hy)))) t i

theorem ddpot_scale (ht : 0 < t) (hr : t < R)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) (hy : y ∈ B) (k : Fin 2) (i j : Fin 3) :
    dd i (dd j (dilateU t U k)) y = t^3 * dd i (dd j (U k)) (t • y) := by
  have h : ContDiffOn ℝ ((2:ℕ) : WithTop ℕ∞) (U k) (ball 0 R) := by
    simpa only [Nat.cast_ofNat] using hu k
  rw [show t^3 = t*t^([i,j].length) by simp; ring]
  exact ddl_scale ht hr h t [i,j] le_rfl hy

theorem current_scale (ht : 0 < t) (hr : t < R)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) (hy : y ∈ B) (i : Fin 3) :
    current (dilateU t U) y i = t^3 * current U (t • y) i := by
  simp only [current, dpot_scale ht hr hu hy, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [dilateU]; ring)

theorem matterP_scale (ht : 0 < t) (hr : t < R)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) (hy : y ∈ B) :
    matterP (dilateU t U) y = t^2 * matterP U (t • y) := by
  simp only [matterP, density_scale, energy_scale, current_scale ht hr hu hy,
    PiLp.smul_apply, smul_eq_mul]
  have hv : ∑ i, y i * (t^3 * current U (t • y) i) =
      t^2 * ∑ i, t * y i * current U (t • y) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hv]
  ring

theorem matterH_scale (ht : 0 < t) (hr : t < R)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) (hy : y ∈ B) :
    matterH (dilateU t U) y = t^4 • matterH U (t • y) := by
  ext i j
  simp only [matterH, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, density_scale,
    current_scale ht hr hu hy, dpot_scale ht hr hu hy, norm_sq_smul]
  have hv : ∑ k, t^2 * dd i (U k) (t • y) * (t^2 * dd j (U k) (t • y)) =
      t^4 * ∑ k, dd i (U k) (t • y) * dd j (U k) (t • y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hv]
  ring

theorem K_scale (t s : ℝ) (X : Fin 3 → ℝ) (G I D : Mat3) :
    KopR s X G I (t^4 • D) = t^2 • KopR (t^2*s) (t • X) G I D := by
  ext i j
  simp only [KopR, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mul_smul,
    Matrix.trace_smul, smul_dotProduct, dotProduct_smul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem rhsW_scale (t s P : ℝ) (X : Fin 3 → ℝ) (G I D Z : Mat3) :
    rhsW s (t^2*P) X G I (t^4 • D) Z = rhsW (t^2*s) P (t • X) G I D Z := by
  rw [rhsW, rhsW, K_scale]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem drive_scale (ht : 0 < t) (hr : t < R)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) (hy : y ∈ B) :
    drive (matterP (dilateU t U)) (matterH (dilateU t U)) (dilateG t G)
      (dilateG t I) (dilateG t Z) y = drive (matterP U) (matterH U) G I Z (t • y) := by
  rw [drive, drive, matterP_scale ht hr hu hy, matterH_scale ht hr hu hy,
    norm_sq_smul, vec_smul, rhsW_scale]
  rfl

theorem fderiv_scale {f : Scalar} (hf : DifferentiableAt ℝ f (t • y)) (v : R3) :
    fderiv ℝ (fun x => f (t • x)) y v = fderiv ℝ f (t • y) (t • v) := by
  have hl : HasFDerivAt (fun x : R3 => t • x) (t • ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_id y).const_smul t
  have h : HasFDerivAt (fun x => f (t • x))
      ((fderiv ℝ f (t • y)).comp (t • ContinuousLinearMap.id ℝ R3)) y :=
    hf.hasFDerivAt.comp y hl
  rw [h.fderiv]
  rfl

theorem RadialODE.dilation (he : RadialODE R (matterP U) (matterH U) G I Z)
    (ht : 0 < t) (hr : t < R) (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) :
    RadialODE 1 (matterP (dilateU t U)) (matterH (dilateU t U))
      (dilateG t G) (dilateG t I) (dilateG t Z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dilateG, smul_zero, he.origin]
  · intro i j
    have h₀ : ContinuousAt (fun y => G y i j) (t • (0:R3)) := by
      rw [smul_zero]
      exact he.continuous i j
    exact h₀.comp (continuous_id.const_smul t).continuousAt
  · intro y hy
    exact he.inverse _ (dilate_mem ht hr (ball_subset_closedBall hy))
  · intro i j
    exact (he.gDiff i j).comp
      (differentiable_id.const_smul t).differentiableOn (fun _ hy => dilate_punct ht hr hy)
  · intro i j
    exact (he.wDiff i j).comp
      (contDiff_id.const_smul t).contDiffOn (fun _ hy => dilate_punct ht hr hy)
  · intro y hy i j
    have hd := (he.gDiff i j).differentiableAt
      ((isOpen_punct _).mem_nhds (dilate_punct ht hr hy))
    exact (fderiv_scale hd y).trans (he.metric _ (dilate_punct ht hr hy) i j)
  · intro y hy i j
    have hd := ((he.wDiff i j).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_punct _).mem_nhds (dilate_punct ht hr hy))
    rw [drive_scale ht hr hu hy.1]
    exact (congrArg (· - Z (t • y) i j) (fderiv_scale hd y)).trans
      (he.radial _ (dilate_punct ht hr hy) i j)

theorem metricD_scale (he : RadialODE R (matterP U) (matterH U) G I Z)
    (ht : 0 < t) (hr : t < R) (hy : y ∈ punct 1) (k i j : Fin 3) :
    metricD (dilateG t G) k i j y = t * metricD G k i j (t • y) := by
  have hd := (he.gDiff i j).differentiableAt
    ((isOpen_punct _).mem_nhds (dilate_punct ht hr hy))
  exact (fderiv_scale hd (ev k)).trans (map_smul _ _ _)

theorem connection_scale (he : RadialODE R (matterP U) (matterH U) G I Z)
    (ht : 0 < t) (hr : t < R) (hy : y ∈ punct 1) (k i j : Fin 3) :
    connection (dilateG t G) (dilateG t I) k i j y = t * connection G I k i j (t • y) := by
  simp only [connection, metricD_scale he ht hr hy]
  simp only [dilateG, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by ring)

theorem metricLapl_scale (he : RadialODE R (matterP U) (matterH U) G I Z)
    (ht : 0 < t) (hr : t < R) (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R))
    (hy : y ∈ punct 1) (k : Fin 2) :
    metricLapl (dilateG t G) (dilateG t I) (dilateU t U k) y =
      t^3 * metricLapl G I (U k) (t • y) := by
  simp only [metricLapl, ddpot_scale ht hr hu hy.1, dpot_scale ht hr hu hy.1,
    connection_scale he ht hr hy, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have h1 : ∑ a, (t * connection G I a i j (t • y)) * (t^2 * dd a (U k) (t • y)) =
      t^3 * ∑ a, connection G I a i j (t • y) * dd a (U k) (t • y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [dilateG, h1]
  ring

theorem stressTrace_scale (ht : 0 < t) (hr : t < R)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) (hy : y ∈ B) :
    stressTrace (dilateU t U) (dilateG t I) y = t^2 * stressTrace U I (t • y) := by
  rw [stressTrace, stressTrace, matterP_scale ht hr hu hy, matterH_scale ht hr hu hy,
    norm_sq_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, dilateG]
  ring

theorem PotentialEquation.dilation (hp : PotentialEquation R U G I Z)
    (he : RadialODE R (matterP U) (matterH U) G I Z)
    (ht : 0 < t) (hr : t < R) (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R)) :
    PotentialEquation 1 (dilateU t U) (dilateG t G) (dilateG t I) (dilateG t Z) := by
  intro k y hy
  have h0 := (mem_punct.mp hy).1
  rw [metricLapl_scale he ht hr hu hy k, hp k _ (dilate_punct ht hr hy),
    stressTrace_scale ht hr hu hy.1, norm_sq_smul, dilateU, dilateG, dilateG]
  field_simp

/-- A common analytic neighborhood for the physical fields, with the
normalization and radial gauge expressed there in the original coordinates. -/
structure LocalCompletion (r : ℝ) (U : Pair) (G I Z : MetricField) : Prop where
  potentials : ∀ k, AnalyticOnNhd ℝ (U k) (ball 0 r)
  metric : ∀ i j, AnalyticOnNhd ℝ (fun y => G y i j) (ball 0 r)
  inverse : ∀ i j, AnalyticOnNhd ℝ (fun y => I y i j) (ball 0 r)
  euler : ∀ i j, AnalyticOnNhd ℝ (fun y => Z y i j) (ball 0 r)
  origin : G 0 = 1
  radial : ∀ y ∈ ball (0:R3) r, G y *ᵥ vec y = vec y
  symmetric : ∀ y ∈ ball (0:R3) r, (G y)ᵀ = G y

theorem AnalyticCompletion.unscale (ht : 0 < t)
    (ha : AnalyticCompletion (dilateU t U) (dilateG t G) (dilateG t I) (dilateG t Z)) :
    LocalCompletion (t/2) U G I Z := by
  have hs (y : R3) (hy : y ∈ ball (0:R3) (t/2)) : t⁻¹ • y ∈ B := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht]
    rw [mem_ball_zero_iff] at hy
    linarith
  refine ⟨fun i => unscale_analytic ht.ne' ht (ha.potentials i), unscale_metric ht ha.metric,
    unscale_metric ht ha.inverse, unscale_metric ht ha.euler, ?_, ?_, ?_⟩
  · simpa only [dilateG, smul_zero] using ha.origin
  · intro y hy
    have h := ha.radial _ (hs y hy)
    rw [dilateG, smul_inv_smul₀ ht.ne', vec_smul, Matrix.mulVec_smul] at h
    exact smul_right_injective _ (inv_ne_zero ht.ne') h
  · intro y hy
    simpa only [dilateG, smul_inv_smul₀ ht.ne'] using ha.symmetric _ (hs y hy)

/-- Local analyticity in the radial gauge from finite C²,μ for the physical
potential pair and quadratic decay of the Euler derivative of the metric.
All smallness conditions are discharged by rescaling. -/
theorem local_completion {μ : ℝ} (lo : 0 < μ) (hi : μ < 1) (hr : 0 < R)
    (he : RadialODE R (matterP U) (matterH U) G I Z)
    (hp : PotentialEquation R U G I Z)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R))
    (hn : ∀ k, cjNorm μ 2 (ball 0 R) (U k) ≠ ⊤)
    (hz : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:R3), Entries (Z x) (C*‖x‖^2)) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ LocalCompletion r U G I Z := by
  obtain ⟨δ,hd,h⟩ := analytic_physical_small lo hi
  obtain ⟨t,ht,htR,hs,hc,hg,hi',hz'⟩ := small_radius lo hi hd hr he hu hn hz
  have ha := h _ _ _ _ hs hc hg hi' hz' (he.dilation ht htR hu) (hp.dilation he ht htR hu)
  exact ⟨t/2,by positivity,by linarith,ha.unscale ht⟩

theorem local_completion_C2 {μ : ℝ} (lo : 0 < μ) (hi : μ < 1) (hr : 0 < R)
    (he : RadialODE R (matterP U) (matterH U) G I (metricEuler G))
    (hp : PotentialEquation R U G I (metricEuler G))
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R))
    (hn : ∀ k, cjNorm μ 2 (ball 0 R) (U k) ≠ ⊤)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => G x i j) 0)
    (h0 : ∀ i j, fderiv ℝ (fun x => G x i j) 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ LocalCompletion r U G I (metricEuler G) :=
  local_completion lo hi hr he hp hu hn (metricEuler_quadratic hg h0)

end Ernst

end StationaryEnds.Completion.Coupled
