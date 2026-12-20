module

public import StationaryEnds.ChartDistance

/-!
# Metric gradients and barriers for the distance problem

We work with the coordinate pairing between covectors and tangent vectors.
The gradient is obtained by raising an index with the actual inverse matrix.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Matrix Unrestricted

noncomputable section

variable {g H : Point → Mat} {K : Set Point} {x : Point} {f : Point → ℝ}

def covector (f : Point → ℝ) (x : Point) : Point := fun i => pd i f x

def gradient (f : Point → ℝ) (H : Point → Mat) (x : Point) : Point :=
  H x *ᵥ covector f x

theorem fderiv_dot (f : Point → ℝ) (x v : Point) :
    fderiv ℝ f x v = v ⬝ᵥ covector f x := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Point) := by
    funext i; simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, covector, pd]

theorem energy_dot (f : Point → ℝ) (H : Point → Mat) (x : Point) :
    energy f H x = covector f x ⬝ᵥ gradient f H x := by
  simp only [energy, gradient, covector, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem energy_scale {u : Point → ℝ} {c : ℝ}
    (h : ∀ i, pd i u x = c * pd i f x) : energy u H x = c ^ 2 * energy f H x := by
  simp only [energy, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem energy_sqrt {u : Point → ℝ} (ha : DifferentiableAt ℝ u x) (hp : 0 < u x) :
    energy (fun y => √(u y)) H x = energy u H x / (4 * u x) := by
  have hs (i : Fin 3) : pd i (fun y => √(u y)) x = (2 * √(u x))⁻¹ * pd i u x := by
    rw [pd_of_hasFDerivAt (ha.hasFDerivAt.sqrt hp.ne')]
    simp only [pd, _root_.smul_apply, smul_eq_mul]
    ring
  rw [energy_scale hs, inv_pow, mul_pow, Real.sq_sqrt hp.le]
  ring

theorem d_grad (f : Point → ℝ) (H : Point → Mat) (x : Point) :
    fderiv ℝ f x (-(gradient f H x)) = -energy f H x := by
  rw [map_neg, fderiv_dot, dotProduct_comm, energy_dot]

theorem speed_grad_sq (h : g x * H x = 1) (f : Point → ℝ) :
    speed g x (-(gradient f H x)) = √(energy f H x) := by
  rw [speed, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, energy_dot, dotProduct_comm]
  simp only [gradient, mulVec_mulVec, h, one_mulVec]

theorem slope (hpos : ∀ v, 0 ≤ v ⬝ᵥ g x *ᵥ v) (hi : g x * H x = 1) (hs : (g x)ᵀ = g x)
    (he : energy f H x ≤ 1) (v : Point) : -(fderiv ℝ f x v) ≤ speed g x v := by
  let u := gradient f H x
  let a := fderiv ℝ f x v
  have hu : g x *ᵥ u = covector f x := by
    simp [u, gradient, mulVec_mulVec, hi]
  have h1 : u ⬝ᵥ g x *ᵥ v = a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hu, dotProduct_comm, ← fderiv_dot]
  have h2 : u ⬝ᵥ covector f x = energy f H x := by rw [energy_dot, dotProduct_comm]
  have h3 : v ⬝ᵥ covector f x = a := (fderiv_dot f x v).symm
  have hh := hpos (v - a • u)
  rw [mulVec_sub, mulVec_smul, hu, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, dotProduct_sub, dotProduct_smul, h1, h2, h3] at hh
  simp only [smul_eq_mul] at hh
  have hle : a ^ 2 ≤ v ⬝ᵥ g x *ᵥ v := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr he)]
  exact (neg_le_abs a).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle)

theorem energy_continuousAt (hf : ContDiffAt ℝ 2 f x)
    (hH : ∀ i j, ContinuousAt (fun y => H y i j) x) : ContinuousAt (energy f H) x :=
  by
    have hp (i : Fin 3) : ContinuousAt (pd i f) x :=
      (contDiffAt_pd hf (show 0 + 1 ≤ (2 : WithTop ℕ∞) by norm_num) i).continuousAt
    unfold energy
    fun_prop

private theorem quadratic_bound {A : Mat} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, |A i j| ≤ c) (v : Point) : |v ⬝ᵥ A *ᵥ v| ≤ 9 * c * ‖v‖ ^ 2 := by
  have hv (i : Fin 3) : |v i| ≤ ‖v‖ := by simpa using norm_le_pi_norm v i
  simp only [dotProduct, mulVec, Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖v‖ * (c * ‖v‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hv i) (mul_le_mul (hA i j) (hv j) (abs_nonneg _) hc)
        (by positivity) (norm_nonneg _)
    _ = _ := by simp; ring

theorem sq_norm_le_radS (v : Point) : ‖v‖ ^ 2 ≤ radS v := by
  have h : ‖v‖ ≤ √(radS v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, radS_eq_sum]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j))
      (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (radS_nonneg _))

theorem near_identity (g : Point → Mat) (x : Point)
    (h : ∀ i j, |g x i j - (1 : Mat) i j| ≤ 1 / 18) (v : Point) :
    ‖v‖ ^ 2 / 2 ≤ v ⬝ᵥ g x *ᵥ v ∧ speed g x v ≤ 6 * ‖v‖ := by
  have hu : ∀ i j, |g x i j| ≤ 2 := by
    intro i j
    have h1 : |(1 : Mat) i j| ≤ 1 := by rw [Matrix.one_apply]; split <;> norm_num
    linarith [abs_sub_abs_le_abs_sub (g x i j) ((1 : Mat) i j), h i j]
  have hd := quadratic_bound (A := g x - 1) (c := 1 / 18) (by norm_num) h v
  rw [sub_mulVec, one_mulVec, dotProduct_sub] at hd
  have hs : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
    simpa [radS_eq_sum, dotProduct, sq] using sq_norm_le_radS v
  constructor
  · linarith [(abs_le.mp hd).1]
  · unfold speed
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [(abs_le.mp (quadratic_bound (by norm_num) hu v)).2]⟩

/-- Uniform positivity and speed bounds on a sufficiently small chart ball. -/
theorem exists_region (h0 : g 0 = 1)
    (h : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Region g (Metric.closedBall 0 r) := by
  have hc : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, ContinuousAt (fun y => g y i j) x ∧
      |g x i j - (1 : Mat) i j| ≤ 1 / 18 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hs := ((h i j).continuousAt.sub (continuousAt_const (y := (1 : Mat) i j))).abs
    filter_upwards [(h i j).eventually_analyticAt, hs.eventually (ge_mem_nhds
      (show |g 0 i j - (1 : Mat) i j| < 1 / 18 by rw [h0]; norm_num))] with x hx he
    exact ⟨hx.continuousAt, he⟩
  obtain ⟨ε, hε, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hc
  filter_upwards [eventually_mem_nhdsWithin, (ge_mem_nhds hε).filter_mono nhdsWithin_le_nhds]
    with r hr hle
  have hh (x) (hx : x ∈ Metric.closedBall (0 : Point) r) :=
    hK (Metric.closedBall_subset_closedBall hle hx)
  have hh' (x) (hx : x ∈ Metric.closedBall (0 : Point) r) :=
    near_identity g x (fun i j => (hh x hx i j).2)
  exact ⟨convex_closedBall _ _, Metric.mem_closedBall_self (le_of_lt hr),
    fun i j x hx => (hh x hx i j).1.continuousWithinAt,
    fun x hx v => (show 0 ≤ ‖v‖ ^ 2 / 2 by positivity).trans (hh' x hx v).1,
    fun x hx v => (hh' x hx v).2⟩

/-- A compact neighbourhood carrying a metric and inverse. -/
structure Patch (g H : Point → Mat) (K : Set Point) : Prop extends Region g K where
  compact : IsCompact K
  center : (0 : Point) ∈ interior K
  inv : ∀ x ∈ K, g x * H x = 1
  symm : ∀ x ∈ K, (g x)ᵀ = g x
  hinv : ∀ i j, ContinuousOn (fun x => H x i j) K

namespace Patch

/-- At a smooth interior point of distance, the metric gradient has norm at most one.
Otherwise there is a strict improvement along the negative gradient. -/
theorem distance_energy_le (P : Patch g H K) (hx : x ∈ interior K)
    (hf : DifferentiableAt ℝ f x) (he : f =ᶠ[𝓝 x] distance g K) : energy f H x ≤ 1 := by
  by_contra! hgt
  have hlt : √(energy f H x) < energy f H x := by
    have hp : 0 < energy f H x := zero_lt_one.trans hgt
    exact (Real.sqrt_lt hp.le hp.le).mpr (by nlinarith)
  have hv : fderiv ℝ f x (-(gradient f H x)) + speed g x (-(gradient f H x)) < 0 := by
    rw [d_grad, speed_grad_sq (P.inv x (interior_subset hx))]
    linarith
  have hU : {y | f y = distance g K y} ∈ 𝓝 x := he
  obtain ⟨y, _, hy, _, h⟩ := P.improve hU hx hf hv
  rw [he.eq_of_nhds, show f y = _ from hy] at h
  simp at h

/-- At a smooth interior point away from the source, the metric gradient of
distance has norm at least one. If not, subtract a quadratic penalty tangent
to zero at the point and raise the result a little. The barrier inequality
for paths would put this strictly larger value below the distance. -/
theorem le_distance_energy (P : Patch g H K) (hx : x ∈ interior K) (hne : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) (he : f =ᶠ[𝓝 x] distance g K) : 1 ≤ energy f H x := by
  classical
  by_contra! hlt
  let b (y : Point) := radS (y - x)
  have hshift : HasFDerivAt (fun y => y - x) (ContinuousLinearMap.id ℝ Point) x :=
    (hasFDerivAt_id _).sub_const _
  have hb : HasFDerivAt b (0 : Point →L[ℝ] ℝ) x := by
    have h0 : HasFDerivAt radS (0 : Point →L[ℝ] ℝ) (x - x) := by rw [sub_self]; exact hasFDerivAt_radS_zero
    simpa using! h0.comp (f := fun y => y - x) x hshift
  have hb' : ContDiffAt ℝ 2 b x := by
    have h0 : ContDiffAt ℝ 2 radS (x - x) := by rw [sub_self]; exact analyticAt_radS.contDiffAt
    exact h0.comp (f := fun y => y - x) x (contDiffAt_id.sub contDiffAt_const)
  let w (y : Point) := f y - b y
  have hw : ContDiffAt ℝ 2 w x := hf.sub hb'
  have hd : fderiv ℝ w x = fderiv ℝ f x := by
    simpa using ((hf.differentiableAt (by norm_num)).hasFDerivAt.fun_sub hb).fderiv
  have hw' : energy w H x < 1 := by simpa only [energy, pd, hd] using hlt
  have hct := energy_continuousAt hw fun i j => (P.hinv i j).continuousAt
    (mem_interior_iff_mem_nhds.mp hx)
  have hnb : ∀ᶠ y in 𝓝 x, y ∈ K ∧ y ≠ 0 ∧ f y = distance g K y ∧
      DifferentiableAt ℝ w y ∧ energy w H y < 1 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx, isOpen_ne.mem_nhds hne, he,
      hw.eventually (by norm_num), hct.eventually (gt_mem_nhds hw')] with y hy hn hy' hd he'
    exact ⟨hy, hn, hy', hd.differentiableAt (by norm_num), he'⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnb
  let F (y : Point) := if y ∈ Metric.closedBall x r then w y + r ^ 2 / 4 else distance g K y
  have h0 : (0 : Point) ∉ Metric.ball x (r / 2) := by
    intro h
    exact (hs (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show r / 2 ≤ r by linarith) h))).2.1 rfl
  have hext (y : Point) (_ : y ∈ K) (ho : y ∉ Metric.ball x (r / 2)) :
      F y ≤ distance g K y := by
    unfold F
    split
    next hy =>
      have hnorm : r / 2 ≤ ‖y - x‖ := by
        simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using ho
      have hv : (r / 2) ^ 2 ≤ radS (y - x) :=
        (pow_le_pow_left₀ (by positivity) hnorm 2).trans (sq_norm_le_radS _)
      simp only [w, b, (hs hy).2.2.1]
      linarith
    next => exact le_rfl
  have hloc (y : Point) (hy : y ∈ Metric.closedBall x (r / 2)) :
      DifferentiableAt ℝ F y ∧ energy F H y ≤ 1 ∧ y ∈ K := by
    have hm : y ∈ Metric.ball x r :=
      Metric.closedBall_subset_ball (show r / 2 < r by linarith) hy
    obtain ⟨hyK, _, _, hwD, hwE⟩ := hs (Metric.ball_subset_closedBall hm)
    have hEq : F =ᶠ[𝓝 y] fun z => w z + r ^ 2 / 4 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hm] with z hz
      exact ite_eq_left (Metric.ball_subset_closedBall hz)
    have hd' : fderiv ℝ F y = fderiv ℝ w y := by
      rw [hEq.fderiv_eq, fderiv_add_const]
    exact ⟨(hwD.add_const _).congr_of_eventuallyEq hEq,
      by simpa only [energy, pd, hd'] using hwE.le, hyK⟩
  have hres := P.barrier h0 hext (fun y hy => (hloc y hy).1)
    (fun y hy => slope (P.positive y (hloc y hy).2.2) (P.inv y (hloc y hy).2.2)
      (P.symm y (hloc y hy).2.2) (hloc y hy).2.1) (interior_subset hx)
  simp [F, hr.le, w, b, he.eq_of_nhds, radS] at hres
  nlinarith

end Patch

end

end StationaryEnds.Eikonal
