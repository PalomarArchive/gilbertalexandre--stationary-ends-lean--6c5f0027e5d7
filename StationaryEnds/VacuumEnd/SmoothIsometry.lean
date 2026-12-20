module

public import StationaryEnds.VacuumEnd.SchoutenExtension

/-!
# Regularity of a local isometry

Once the two chart metrics are smooth, their connection transformation law
raises a C² local isometry to a smooth map. Smoothness of the two inverse
metrics follows by the cofactor formula.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix Set
open scoped ContDiff

set_option maxSynthPendingDepth 6

variable {q q' : Coefficients} {F : Coord → Coord} {x : Coord}

theorem metric_det_smooth (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (q y).det) x := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => hq (σ i) i)

theorem metric_inv_smooth (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hu : IsUnit (q x).det) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => (q y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((metric_det_smooth hq).inv hu.ne_zero).mul (metric_det_smooth ?_)
  intro k l
  by_cases hk : k = j
  · simp only [hk, Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hk]; exact hq k l

theorem smooth_metric_of_posdef (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) 0)
    (hp : ∀ᶠ y in 𝓝 0, (q y).PosDef) : SmoothMetric q (fun y => (q y)⁻¹) where
  smooth := hq
  smoothInv := metric_inv_smooth hq
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.self_of_nhds.isUnit)
  inv := hp.mono fun y hy => Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hy.isUnit)
  symm := hp.mono fun y hy => by simpa using hy.isHermitian.eq

theorem regular_partials_at {n : ℕ} {f : Coord → ℝ}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (ha : ∀ i, ContDiffAt ℝ n (pd i f) x) : ContDiffAt ℝ (↑n + 1) f x := by
  let d := fun y => ∑ i, pd i f y • (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ)
  have hs : ContDiffAt ℝ n d x := ContDiffAt.sum fun i _ => (ha i).smul contDiffAt_const
  have hh : ∀ᶠ y in 𝓝 x, HasFDerivAt f (d y) y := by
    filter_upwards [hd] with y hy
    have hde : d y = fderiv ℝ f y := by
      ext v
      rw [fderiv_apply_eq_sum_pd]
      simp [d, mul_comm]
    rw [hde]
    exact hy.hasFDerivAt
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨d, ⟨_, hh, fun _ h => h⟩, hs⟩

theorem smooth_connection_at (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hu : IsUnit (q x).det) (k i j : Fin 3) :
    ContDiffAt ℝ ∞ (christoffel q (fun y => (q y)⁻¹) k i j) x := by
  rw [christoffel_eq]
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ => (metric_inv_smooth hq hu k l).mul
    (((contDiffAt_pd' (hq l j) top_add_one_le i).add
      (contDiffAt_pd' (hq l i) top_add_one_le j)).sub
        (contDiffAt_pd' (hq i j) top_add_one_le l)))

theorem metricC3_of_smooth_at (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hp : ∀ᶠ y in 𝓝 x, (q y).PosDef) : MetricC3 q (fun y => (q y)⁻¹) x where
  smooth i j := (hq i j).of_le (by norm_num)
  smoothInv i j := (metric_inv_smooth hq
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.self_of_nhds.isUnit) i j).of_le (by norm_num)
  inv := hp.mono fun y hy => Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hy.isUnit)
  symm := hp.mono fun y hy => by simpa using hy.isHermitian.eq

private theorem isometry_jacobian (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hq' : ∀ i j, ContDiffAt ℝ ∞ (fun y => q' y i j) (F x))
    (hp : ∀ᶠ y in 𝓝 x, (q y).PosDef) (hp' : ∀ᶠ y in 𝓝 (F x), (q' y).PosDef)
    (hF : ContDiffAt ℝ 2 F x) (he : pullMetric F q' =ᶠ[𝓝 x] q)
    {n : ℕ} (h : ContDiffAt ℝ (↑n + 1) F x) (a j : Fin 3) :
    ContDiffAt ℝ (↑n + 1) (fun y => jacMat F y a j) x := by
  have hG (k i j : Fin 3) := contDiffAt_infty.mp (smooth_connection_at hq
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.self_of_nhds.isUnit) k i j) n
  have hG' (k i j : Fin 3) := (contDiffAt_infty.mp (smooth_connection_at hq'
    ((Matrix.isUnit_iff_isUnit_det _).mp hp'.self_of_nhds.isUnit) k i j) n).comp x
      (h.of_le (by simp))
  have hJ := contDiffAt_jacMat (m := n) h le_rfl
  refine regular_partials_at ?_ fun i => ?_
  · filter_upwards [hF.eventually (by norm_num)] with y hy
    exact (contDiffAt_jacMat hy (m := 1) (by norm_num) a j).differentiableAt one_ne_zero
  have hs := (ContDiffAt.sum (s := Finset.univ) fun k _ => (hJ a k).mul (hG k i j)).sub
    (ContDiffAt.sum (s := Finset.univ) fun m _ =>
      ContDiffAt.sum (s := Finset.univ) fun p _ =>
        (((hG' a m p).mul (hJ m i)).mul (hJ p j)))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [(metricC3_of_smooth_at hq hp).eventually,
    hF.continuousAt.eventually (metricC3_of_smooth_at hq' hp').eventually,
    hF.eventually (by norm_num), he.eventuallyEq_nhds] with y hy hy' hFy hey
  have hpull : pullMetric F q' =ᶠ[𝓝 y] confMetric (fun _ => 1) q := by
    filter_upwards [hey] with z hz
    rw [hz, confMetric, one_smul]
  have e := transition_equation hy.metricNear hy'.metricNear hFy (differentiableAt_const _)
    one_ne_zero hpull a j i
  simpa [transitionRHS, confB, confPhi, pd, Matrix.mulVec, dotProduct] using e

/-- A C² change between two smooth Riemannian charts is smooth as soon
as it pulls the target metric back to the source metric. -/
theorem smooth_local_isometry (hq : ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x)
    (hq' : ∀ i j, ContDiffAt ℝ ∞ (fun y => q' y i j) (F x))
    (hp : ∀ᶠ y in 𝓝 x, (q y).PosDef) (hp' : ∀ᶠ y in 𝓝 (F x), (q' y).PosDef)
    (hF : ContDiffAt ℝ 2 F x) (he : pullMetric F q' =ᶠ[𝓝 x] q) :
    ContDiffAt ℝ ∞ F x := by
  have hstep (n : ℕ) : ContDiffAt ℝ (↑n + 1) F x := by
    induction n with
    | zero => exact hF.of_le (by norm_num)
    | succ n ih =>
      refine contDiffAt_pi.mpr fun a => regular_partials_at ?_ fun j => ?_
      · filter_upwards [hF.eventually (by norm_num)] with y hy
        exact (contDiffAt_pi.mp hy a).differentiableAt (by norm_num)
      · rw [Nat.cast_succ]
        exact isometry_jacobian hq hq' hp hp' hF he ih a j
  exact contDiffAt_infty.mpr fun n => (hstep n).of_le (by simp)

end StationaryEnds.ADM
