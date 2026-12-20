module

public import StationaryEnds.Completion.EinsteinErnstPhysical

/-!
# Dilation of finite norms and control of the Euler derivative

The rescaled potential pair is small in C²,μ at any finite initial norm.
Continuity at the identity controls both metric and inverse, and ordinary
C² regularity with zero first derivative gives the quadratic bound on E G.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


open ContinuousLinearMap

variable {R t μ A : ℝ} {y : R3} {u : Scalar} {j : ℕ}

theorem dilate_mem (ht : 0 < t) (hr : t < R) (hy : y ∈ closedBall (0:R3) 1) :
    t • y ∈ ball (0:R3) R := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
  exact lt_of_le_of_lt (mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp hy)) hr

theorem dilate_punct (ht : 0 < t) (hr : t < R) (hy : y ∈ punct 1) :
    t • y ∈ punct R :=
  ⟨dilate_mem ht hr (ball_subset_closedBall hy.1), smul_ne_zero ht.ne' hy.2⟩

theorem ddl_regular_on {S : Set R3} (hs : IsOpen S) {n : ℕ} (hu : ContDiffOn ℝ n u S)
    (l : List (Fin 3)) (hl : j + l.length ≤ n) : ContDiffOn ℝ j (ddl l u) S := by
  induction l generalizing j with
  | nil => exact hu.of_le (by simpa using hl)
  | cons i l ih =>
    exact ((ih (j := j+1) (by simp at hl; omega)).fderiv_of_isOpen hs (m := j)
      (by simp)).clm_apply contDiffOn_const

theorem dd_scale (hu : DifferentiableAt ℝ u (t • y)) (a : ℝ) (i : Fin 3) :
    dd i (fun x => a * u (t • x)) y = a * t * dd i u (t • y) := by
  have hl : HasFDerivAt (fun x : R3 => t • x) (t • ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_id y).const_smul t
  have h : HasFDerivAt (fun x => a * u (t • x))
      (a • (fderiv ℝ u (t • y)).comp (t • ContinuousLinearMap.id ℝ R3)) y :=
    (hu.hasFDerivAt.comp y hl).const_mul a
  rw [dd, h.fderiv, dd]
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, map_smul,
    smul_eq_mul, ContinuousLinearMap.id_apply, mul_assoc]

theorem ddl_scale (ht : 0 < t) (hr : t < R) (hu : ContDiffOn ℝ j u (ball 0 R))
    (a : ℝ) (l : List (Fin 3)) (hl : l.length ≤ j) :
    EqOn (ddl l (fun x => a * u (t • x))) (fun y => a * t^l.length * ddl l u (t • y)) B := by
  induction l with
  | nil => intro x _; simp
  | cons i l ih =>
    intro y hy
    simp only [List.length_cons] at hl
    have hf := ddl_regular_on isOpen_ball hu l (j := 1) (by omega)
    have h0 := (hf.contDiffAt (isOpen_ball.mem_nhds
      (dilate_mem ht hr (ball_subset_closedBall hy)))).differentiableAt (by simp)
    simp only [ddl_cons, List.length_cons, pow_succ]
    rw [dd_eqOn isOpen_ball (ih (by omega)) i hy, dd_scale h0]
    ring

theorem c0N_scale (hμ : 0 < μ) (ht : 0 < t) (ht1 : t ≤ 1) (hr : t < R) :
    c0N μ B (fun x => u (t • x)) ≤ c0N μ (ball 0 R) u := by
  have hm (x : R3) (hx : x ∈ B) := dilate_mem ht hr (ball_subset_closedBall hx)
  unfold c0N
  refine add_le_add (supN_le fun x hx => le_supN (hm x hx)) ?_
  refine holN_le fun x hx y hy hxy => ?_
  have hne : t • x ≠ t • y := fun h => hxy (smul_right_injective R3 ht.ne' h)
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le_holN (hm x hx) (hm y hy) hne)
  have h1 : dist (t • x) (t • y) ≤ dist x y := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos (dist_pos.mpr hne) _)
    (Real.rpow_le_rpow dist_nonneg h1 hμ.le)

theorem scaled_bound (lo : 0 < μ) (hi : μ < 1) (ht : 0 < t) (ht1 : t ≤ 1) (hr : t < R)
    (hu : ContDiffOn ℝ j u (ball 0 R)) (ha : 0 ≤ A)
    (hn : cjNorm μ j (ball 0 R) u ≤ ENNReal.ofReal A) :
    Bound (.finite lo hi) j (t*A) (fun x => t * u (t • x)) := by
  refine ⟨mul_nonneg ht.le ha, ?_, ?_⟩
  · exact contDiffOn_const.mul (hu.comp (s := B)
      ((contDiff_id.const_smul t).contDiffOn) (fun _ hx => dilate_mem ht hr (ball_subset_closedBall hx)))
  change cjNorm μ j B _ ≤ _
  refine cjNorm_le ?_
  intro l hl
  rw [c0N_congr (ddl_scale ht hr hu t l hl), c0N_const_mul, ENNReal.ofReal_mul ht.le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
    ((c0N_scale lo ht ht1 hr).trans ((c0N_le_cjNorm hl).trans hn))
  rw [abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right ht.le (pow_le_one₀ ht.le ht1)

theorem unscale_analytic {u : Scalar} {c : ℝ} (hc : c ≠ 0) (ht : 0 < t)
    (ha : AnalyticOnNhd ℝ (fun x => c * u (t • x)) (ball 0 (1/2))) :
    AnalyticOnNhd ℝ u (ball 0 (t/2)) := by
  intro x hx
  have hs : t⁻¹ • x ∈ ball (0:R3) (1/2) := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht]
    rw [mem_ball_zero_iff] at hx
    linarith
  have hb : AnalyticAt ℝ (fun y : R3 => t⁻¹ • y) x :=
    (t⁻¹ • ContinuousLinearMap.id ℝ R3).analyticAt x
  have h : AnalyticAt ℝ (fun y : R3 => c⁻¹ * (c * u (t • t⁻¹ • y))) x :=
    analyticAt_const.mul ((ha _ hs).comp hb)
  simpa only [smul_inv_smul₀ ht.ne', inv_mul_cancel_left₀ hc] using h

namespace Ernst

open Matrix

theorem inverse_near_identity {G I : Mat3} (he : G*I = 1)
    (hg : Entries (G-1) (1/6)) : Entries G 2 ∧ Entries I 2 := by
  have h0 := (hg.add Entries.one).mono (b := 2) (by norm_num)
  rw [sub_add_cancel] at h0
  refine ⟨h0,?_⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 3 × Fin 3)) (fun i => |I i.1 i.2|) Finset.univ_nonempty
  have hi : Entries I |I p.1 p.2| :=
    ⟨abs_nonneg _,fun i j => hp (i,j) (Finset.mem_univ _)⟩
  have h1 := Entries.one.sub (hg.mul hi)
  rw [sub_mul, he, one_mul, sub_sub_cancel] at h1
  exact hi.mono (by linarith [h1.le p.1 p.2])

theorem RadialODE.eventually_bounded {P : Scalar} {D G I Z : MetricField} (hr : 0 < R)
    (he : RadialODE R P D G I Z) :
    ∀ᶠ x in 𝓝 (0:R3), Entries (G x) 2 ∧ Entries (I x) 2 := by
  have hg : ∀ᶠ x in 𝓝 (0:R3), ∀ i j, |G x i j - (1:Mat3) i j| ≤ 1/6 := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    have h := (he.continuous i j).tendsto
    rw [he.origin] at h
    exact (h.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/6))).mono
      (fun _ hx => by simpa only [mem_ball, Real.dist_eq] using le_of_lt (mem_ball.mp hx))
  filter_upwards [hg, ball_mem_nhds (0:R3) hr] with x hx hrx
  exact inverse_near_identity (he.inverse _ hrx) ⟨by norm_num,hx⟩

/-- A C² metric normalized through first order has E G = O(r²). -/
theorem euler_quadratic {f : Scalar}
    (hf : ContDiffAt ℝ 2 f 0) (h0 : fderiv ℝ f 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:R3), |fderiv ℝ f x x| ≤ C * ‖x‖^2 := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨C,hC,h⟩ := hd.isBigO_sub.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h.bound] with x hx
  rw [h0, sub_zero, sub_zero] at hx
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact ((fderiv ℝ f x).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

noncomputable def metricEuler (G : MetricField) (y : R3) : Mat3 :=
  Matrix.of fun i j => fderiv ℝ (fun x => G x i j) y y

theorem metricEuler_quadratic {G : MetricField}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => G x i j) 0)
    (h0 : ∀ i j, fderiv ℝ (fun x => G x i j) 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:R3), Entries (metricEuler G x) (C*‖x‖^2) := by
  choose c hc he using fun i j => euler_quadratic (hg i j) (h0 i j)
  let C := ∑ i, ∑ j, c i j
  have hc' : ∀ i j, c i j ≤ C := by
    intro i j
    exact (Finset.single_le_sum (f := c i) (fun k _ => (hc i k).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun i _ => Finset.sum_nonneg fun k _ => (hc i k).le) (Finset.mem_univ i))
  have hC := (hc 0 0).trans_le (hc' 0 0)
  refine ⟨C,hC,?_⟩
  have hh : ∀ᶠ x in 𝓝 (0:R3), ∀ i j, |metricEuler G x i j| ≤ c i j*‖x‖^2 :=
    eventually_all.mpr (fun i => eventually_all.mpr (he i))
  filter_upwards [hh] with x hx
  exact ⟨by positivity,fun i j => (hx i j).trans
    (mul_le_mul_of_nonneg_right (hc' i j) (sq_nonneg _))⟩

/-- The potential and metric dilations have different tensor weights. -/
noncomputable def dilateU (t : ℝ) (U : Pair) : Pair := fun k y => t * U k (t • y)
noncomputable def dilateG (t : ℝ) (G : MetricField) : MetricField := fun y => G (t • y)

theorem unscale_metric {G : MetricField} (ht : 0 < t) (ha : AnalyticMetric (dilateG t G))
    (i j : Fin 3) : AnalyticOnNhd ℝ (fun y => G y i j) (ball 0 (t/2)) := by
  apply unscale_analytic one_ne_zero ht
  simpa only [one_mul,dilateG] using ha i j

theorem small_radius {P : Scalar} {D G I Z : MetricField} {U : Pair} {δ : ℝ}
    (lo : 0 < μ) (hi : μ < 1) (hd : 0 < δ) (hr : 0 < R)
    (he : RadialODE R P D G I Z)
    (hu : ∀ k, ContDiffOn ℝ 2 (U k) (ball 0 R))
    (hn : ∀ k, cjNorm μ 2 (ball 0 R) (U k) ≠ ⊤)
    (hz : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:R3), Entries (Z x) (C*‖x‖^2)) :
    ∃ t : ℝ, 0 < t ∧ t < R ∧
      (∀ k, Bound (.finite lo hi) 2 δ (dilateU t U k)) ∧
      (∀ k, ContinuousOn (dilateU t U k) (closedBall 0 1)) ∧
      (∀ y ∈ punct 1, Entries (dilateG t G y) 2) ∧
      (∀ y ∈ punct 1, Entries (dilateG t I y) 2) ∧
      (∀ y ∈ B, Entries (dilateG t Z y) (δ*‖y‖^2)) := by
  obtain ⟨C,hC,hZ⟩ := hz
  obtain ⟨r,hr0,hb⟩ := Metric.mem_nhds_iff.mp ((he.eventually_bounded hr).and hZ)
  let A (i : Fin 2) := (cjNorm μ 2 (ball 0 R) (U i)).toReal
  have hA (i : Fin 2) : 0 ≤ A i := ENNReal.toReal_nonneg
  let M := C + ∑ i, A i
  have hs : 0 ≤ ∑ i, A i := Finset.sum_nonneg (fun i _ => hA i)
  have hm : C ≤ M := le_add_of_nonneg_right hs
  have hm' (i : Fin 2) : A i ≤ M :=
    (Finset.single_le_sum (f := A) (fun i _ => hA i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hC.le)
  have hM := hC.trans_le hm
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (lt_min hr hr0)
    (lt_min zero_lt_one (div_pos hd hM)))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht'
  obtain ⟨htR,htr⟩ := lt_min_iff.mp h1
  obtain ⟨ht1,htM⟩ := lt_min_iff.mp h2
  have hsmall := ((lt_div_iff₀ hM).mp htM).le
  refine ⟨t,ht,htR,?_,?_,?_,?_,?_⟩
  · intro k
    have h0 : ContDiffOn ℝ ((2:ℕ) : WithTop ℕ∞) (U k) (ball 0 R) := by
      simpa only [Nat.cast_ofNat] using hu k
    exact (scaled_bound lo hi ht ht1.le htR h0 (hA k) (ENNReal.ofReal_toReal (hn k)).symm.le).mono
      ((mul_le_mul_of_nonneg_left (hm' k) ht.le).trans hsmall)
  · intro k
    exact continuousOn_const.mul ((hu k).continuousOn.comp
      (continuous_id.const_smul t).continuousOn (fun _ hy => dilate_mem ht htR hy))
  · intro y hy
    exact (hb (dilate_mem ht htr (ball_subset_closedBall hy.1))).1.1
  · intro y hy
    exact (hb (dilate_mem ht htr (ball_subset_closedBall hy.1))).1.2
  · intro y hy
    refine (hb (dilate_mem ht htr (ball_subset_closedBall hy))).2.mono ?_
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hC' := (mul_le_mul_of_nonneg_left hm ht.le).trans hsmall
    rw [show C*t^2 = t*C*t by ring]
    exact (mul_le_of_le_one_right (by positivity) ht1.le).trans hC'

end Ernst

end StationaryEnds.Completion.Coupled
