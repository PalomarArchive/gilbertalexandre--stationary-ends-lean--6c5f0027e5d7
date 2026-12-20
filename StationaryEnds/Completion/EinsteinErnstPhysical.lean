module

public import StationaryEnds.Completion.EinsteinErnstComparison

/-!
# The physical equations and finite-regularity coincidence

The potential pair and metric enter through the coordinate Laplace–Beltrami
equation with the singular trace quotient and the two unfactored radial
Euler equations. The inner and outer fixed points, their coincidence with
the physical fields, and the passage through the puncture in the potential
equation are all derived.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix

abbrev Pair := Fields (Fin 2)

/-- Metric projections of the physical matter fields. They are defined
directly on the potential pair, without the auxiliary unknowns. -/
noncomputable def energy (U : Pair) (y : R3) : ℝ := ∑ k, U k y * U k y

noncomputable def current (U : Pair) (y : R3) (i : Fin 3) : ℝ :=
  ∑ k, U k y * dd i (U k) y

noncomputable def density (U : Pair) (y : R3) : ℝ := 1 + 4*‖y‖^2 * energy U y

noncomputable def matterP (U : Pair) (y : R3) : ℝ :=
  (energy U y + 2 * ∑ i, y i * current U y i) / density U y

noncomputable def matterH (U : Pair) (y : R3) : Mat3 := Matrix.of fun i j =>
  (∑ k, dd i (U k) y * dd j (U k) y) -
    4 * ‖y‖^2 / density U y * (current U y i * current U y j)

noncomputable def metricD (G : MetricField) (k i j : Fin 3) (y : R3) : ℝ :=
  dd k (fun x => G x i j) y

noncomputable def connection (G I : MetricField) (k i j : Fin 3) (y : R3) : ℝ :=
  (1/2:ℝ) * ∑ a, I y k a * (metricD G i a j y + metricD G j a i y - metricD G a i j y)

noncomputable def metricLapl (G I : MetricField) (f : Scalar) (y : R3) : ℝ :=
  ∑ i, ∑ j, I y i j *
    (dd i (dd j f) y - ∑ a, connection G I a i j y * dd a f y)

noncomputable def stressTrace (U : Pair) (I : MetricField) (y : R3) : ℝ :=
  2 * (matterP U y + ‖y‖^2 * (I y * matterH U y).trace)

/-- The physical Ernst equations with the singular quotient Σ/(2s), only
required away from the puncture. -/
def PotentialEquation (R : ℝ) (U : Pair) (G I Z : MetricField) : Prop :=
  ∀ k, ∀ y ∈ punct R, metricLapl G I (U k) y =
    (2 * stressTrace U I y - (I y * Z y).trace / (2*‖y‖^2)) * U k y

variable {U : Pair} {V : State} {y : R3} {G I Z : MetricField}

theorem energy_model (he : MetricSolution U V) (hy : y ∈ B) :
    energy U y = p V y := by
  simp only [energy, p, Finset.sum_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [he.potentials i hy])

theorem current_model (he : MetricSolution U V) (hy : y ∈ B) (i : Fin 3) :
    current U y i = v i V y := by
  simp only [current, v, deriv, Finset.sum_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl (fun k _ => by rw [dd_eqOn isOpen_ball (he.potentials k) i hy,
    he.potentials k hy])

theorem density_model (he : MetricSolution U V) (hy : y ∈ B) :
    (density U y)⁻¹ = invD V y := by
  rw [density, he.invD hy, s_norm, energy_model he hy]

theorem P_model (he : MetricSolution U V) : EqOn (matterP U) (PiE V) B := by
  intro y hy
  simp only [matterP, PiE, Pi.add_apply, Pi.mul_apply, num, Finset.sum_apply, x,
    cproj_apply, energy_model he hy, current_model he hy, div_eq_mul_inv, density_model he hy]

theorem H_model (he : MetricSolution U V) : EqOn (matterH U) (atPoint H V) B := by
  intro y hy
  ext i j
  simp only [matterH, atPoint_apply, H, Matrix.of_apply, deriv, num, Finset.sum_apply,
    Pi.sub_apply, Pi.mul_apply, current_model he hy, div_eq_mul_inv, density_model he hy, s_norm]
  refine congrArg (· - _) (Finset.sum_congr rfl (fun k _ => ?_))
  rw [dd_eqOn isOpen_ball (he.potentials k) i hy, dd_eqOn isOpen_ball (he.potentials k) j hy]

theorem metric_ray_solution {S : Scale} {δ : ℝ}
    (hv : InBall S level δ V) (hd : 0 < δ) (hle : δ ≤ 1)
    (he : MetricSolution U V) (hg : Gauge V) :
    RaySolution (matterP U) (matterH U) (atPoint g V) (atPoint gi V) (W V) := by
  have h := metric_rays hv hd hle he hg
  have hc (y : R3) (hy : y ∈ punct 1) (i j : Fin 3) :
      EqOn (fun t : ℝ => (t^2)⁻¹ * drive (PiE V) (atPoint H V) (atPoint g V)
        (atPoint gi V) (W V) (t • y) i j)
        (fun t : ℝ => (t^2)⁻¹ * drive (matterP U) (matterH U) (atPoint g V)
          (atPoint gi V) (W V) (t • y) i j) (Ioo 0 1) := by
    intro t ht
    simp only [drive, P_model he (ray_mem hy.1 ht), H_model he (ray_mem hy.1 ht)]
  refine ⟨h.origin, h.inverse, h.metric, ⟨?_,?_⟩⟩
  · intro y hy i j
    exact (h.radial.integrable y hy i j).congr_uIoo
      (by rw [uIoo_of_le zero_le_one]; exact hc y hy i j)
  · intro y hy i j
    exact (h.radial.value y hy i j).trans
      (intervalIntegral.integral_congr_Ioo_of_le zero_le_one (hc y hy i j))

theorem metricD_model (hg : EqOn G (atPoint g V) B) (hy : y ∈ B) (k i j : Fin 3) :
    metricD G k i j y = deriv k (h i j) V y := by
  have h0 : EqOn (h i j V) (fun x => G x i j - (1:Mat3) i j) B := by
    intro x hx
    change _ = G x i j - (1:Mat3) i j
    rw [hg hx, at_g, Matrix.add_apply, add_sub_cancel_left]
    rfl
  rw [metricD, deriv, dd_eqOn isOpen_ball h0 k hy, dd, dd, fderiv_sub_const]

theorem gi_model (hi : EqOn I (atPoint gi V) B) (hy : y ∈ B) (i j : Fin 3) :
    gi i j V y = I y i j := by rw [hi hy]; rfl

theorem invH_model (hi : EqOn I (atPoint gi V) B) (hy : y ∈ B) (i j : Fin 3) :
    invH i j V y = I y i j - (1:Mat3) i j := by
  rw [hi hy]
  simp only [atPoint_apply, gi, Pi.add_apply, eye, num, Matrix.one_apply, add_sub_cancel_left]

theorem connection_model (hg : EqOn G (atPoint g V) B) (hi : EqOn I (atPoint gi V) B)
    (hy : y ∈ B) (k i j : Fin 3) : connection G I k i j y = christoffel k i j V y := by
  simp only [connection, christoffel, num, Pi.mul_apply, Pi.sub_apply, Pi.add_apply,
    Finset.sum_apply, metricD_model hg hy, gi_model hi hy]

theorem lapl_model (he : MetricSolution U V) (hg : EqOn G (atPoint g V) B)
    (hi : EqOn I (atPoint gi V) B) (hy : y ∈ B) (k : Fin 2) :
    lapDiff k V y = lapl (U k) y - metricLapl G I (U k) y := by
  have h1 (i : Fin 3) : deriv i (pot k) V y = dd i (U k) y :=
    dd_eqOn isOpen_ball (he.potentials k) i hy
  have h2 (i j : Fin 3) : deriv i (deriv j (pot k)) V y = dd i (dd j (U k)) y :=
    dd_eqOn isOpen_ball (dd_eqOn isOpen_ball (he.potentials k) j) i hy
  have h3 : lapl (U k) y = ∑ i, ∑ j, (1:Mat3) i j * dd i (dd j (U k)) y := by
    simp [lapl, Matrix.one_apply]
  rw [h3, metricLapl]
  simp only [lapDiff, Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, h2, h1,
    gi_model hi hy, invH_model hi hy, connection_model hg hi hy, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem trace_model (he : MetricSolution U V) (hi : EqOn I (atPoint gi V) B)
    (hy : y ∈ B) : stressTrace U I y = tau V y := by
  rw [stressTrace, P_model he hy, H_model he hy, hi hy]
  simp only [tau, Pi.mul_apply, Pi.add_apply, num, s_norm, tr_eval]

theorem potential_model {S : Scale} {δ : ℝ} (hv : InBall S level δ V) (hf : Gauge V)
    (he : MetricSolution U V) (hg : EqOn G (atPoint g V) B)
    (hi : EqOn I (atPoint gi V) B) (hz : EqOn Z (W V) (punct 1))
    (hp : PotentialEquation 1 U G I Z) (k : Fin 2) :
    EqOn (lapl (U k)) (nextPot k V) (punct 1) := by
  intro y hy
  have h0 := (mem_punct.mp hy).1
  have h1 := hp k y hy
  rw [trace_model he hi hy.1, hi hy.1, hz hy, sigma_eval V y (hf.gi_radial hv hy.1),
    s_norm, show ‖y‖^2 * sigma V y / (2*‖y‖^2) = (1/2)*sigma V y by field_simp] at h1
  simp only [nextPot, num, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    he.potentials k hy.1, lapl_model he hg hi hy.1, h1]
  ring

theorem eqOn_ball_of_punct {R : ℝ} (hR : 0 < R) {f g : Scalar}
    (hf : ContinuousOn f (ball 0 R)) (hg : ContinuousOn g (ball 0 R)) (he : EqOn f g (punct R)) :
    EqOn f g (ball 0 R) := by
  intro y hy
  by_cases h0 : y = 0
  · subst y
    have h := ball_mem_nhds (0:R3) hR
    have : NeBot (𝓝[punct R] (0:R3)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_punct hR)
    exact tendsto_nhds_unique ((hf.continuousAt h).tendsto.mono_left nhdsWithin_le_nhds)
      (((hg.continuousAt h).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (he.symm.eventuallyEq_nhdsWithin (a := 0)))
  exact he ⟨hy,h0⟩

variable {S : Scale} {δ : ℝ}

theorem agree_formula {V' : State} (hv : InBall S level δ V) (hv' : InBall S level δ V')
    (hd : 0 < δ) (hle : δ ≤ 1) (he : Agree V V') {j k : ℕ} {F : Expr} (hF : Est j k F) :
    EqOn (F V) (F V') B := by
  have hz : InBall S level 0 (V-V') := by
    refine (InBall.zero S level le_rfl).congr ?_
    intro i y hy
    change V i y - V' i y = 0
    rw [he i hy, sub_self]
  obtain ⟨C,hC⟩ := hF
  have hh := (hC.diff _ _ hd hle _ _ hv hv' _ le_rfl hz).size
  rw [mul_zero, ENNReal.ofReal_zero] at hh
  exact Scale.eq_of_zero (s := S) (j := j) (le_antisymm hh zero_le)

/-- Give the potential representatives their physical values also on the
boundary. All operators, including radial averages, are local to the ball
in the sense needed for this replacement. -/
noncomputable def attach (U : Pair) (V : State) : State
  | .inl i => U i
  | .inr i => V (.inr i)

theorem MetricSolution.agree (he : MetricSolution U V) : Agree V (attach U V)
  | .inl i => he.potentials i
  | .inr _ => fun _ _ => rfl

theorem physical_equations (hv : InBall S level δ V) (hd : 0 < δ) (hle : δ ≤ 1)
    (hf : Gauge V) (he : MetricSolution U V) (hg : EqOn G (atPoint g V) B)
    (hi : EqOn I (atPoint gi V) B) (hz : EqOn Z (W V) (punct 1))
    (hp : PotentialEquation 1 U G I Z)
    (hc : ∀ i, ContinuousOn (U i) (closedBall 0 1)) :
    Equations system U (attach U V) := by
  have hv' := hv.congr he.agree.symm
  have h0 (i : Index) := agree_formula hv hv' hd hle he.agree (system_est i)
  refine ⟨fun i => ?_, fun i => (h0 (.inr i)).symm.trans (he.auxiliary i)⟩
  have hu : Bound S 2 δ (U i) := hv' (.inl i)
  have hreg : ContDiffOn ℝ 2 (U i) B := by simpa only [Nat.cast_ofNat] using hu.contDiff
  refine ⟨hreg, hc i, ?_, fun _ _ => rfl⟩
  have hl : ContinuousOn (lapl (U i)) B :=
    continuousOn_finsetSum _ (fun j _ => ((hu.deriv j).deriv j).cont)
  exact (eqOn_ball_of_punct zero_lt_one hl (est_cont hv hd hle (nextPot_est i))
    (potential_model hv hf he hg hi hz hp i)).trans (h0 (.inl i))

/-- Componentwise analytic metric on the smaller ball. -/
def AnalyticMetric (G : MetricField) : Prop :=
  ∀ i j, AnalyticOnNhd ℝ (fun y => G y i j) (ball 0 (1/2))

structure AnalyticCompletion (U : Pair) (G I Z : MetricField) : Prop where
  potentials : AnalyticFields U
  metric : AnalyticMetric G
  inverse : AnalyticMetric I
  euler : AnalyticMetric Z
  origin : G 0 = 1
  radial : ∀ y ∈ B, G y *ᵥ vec y = vec y
  symmetric : ∀ y ∈ B, (G y)ᵀ = G y

theorem analytic_models (hv : InBall S level δ V) (hd : 0 < δ) (hle : δ ≤ 1)
    (hf : Gauge V) (he : MetricSolution U V)
    (hg : EqOn G (atPoint g V) B) (hi : EqOn I (atPoint gi V) B)
    (hz : EqOn Z (W V) B) (h0 : G 0 = 1)
    (ha : ∀ j k F, Est j k F → AnalyticOnNhd ℝ (F (attach U V)) (ball 0 (1/2))) :
    AnalyticCompletion U G I Z := by
  have hv' := hv.congr he.agree.symm
  have hs : ball (0:R3) (1/2) ⊆ B := ball_subset_ball (by norm_num)
  have ha' {j k : ℕ} {F : Expr} (hF : Est j k F) : AnalyticOnNhd ℝ (F V) (ball 0 (1/2)) :=
    (ha j k F hF).congr isOpen_ball ((agree_formula hv hv' hd hle he.agree hF).symm.mono hs)
  refine ⟨fun i => ha _ _ _ (pot_est i), ?_, ?_, ?_, h0, ?_, ?_⟩
  · intro i j
    exact (ha' (g_est i j)).congr isOpen_ball
      (fun y hy => congrArg (fun M : Mat3 => M i j) (hg (hs hy)).symm)
  · intro i j
    exact (ha' (gi_est i j)).congr isOpen_ball
      (fun y hy => congrArg (fun M : Mat3 => M i j) (hi (hs hy)).symm)
  · intro i j
    refine (ha' ((s_est.mul (A_est i j)).add (z_est.mul
      ((x_est i).mul (x_est j))))).congr isOpen_ball ?_
    intro y hy
    simp only [hz (hs hy), W, factoredW, radXXT, atPoint_apply, Matrix.add_apply,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
      s_rad, x, cproj_apply, vec]
  · intro y hy
    rw [hg hy, hf.g_radial hv hy]
  · intro y hy
    rw [hg hy, hf.g_symm hv hy]

/-- The physical finite-regularity comparison, including the punctured
potential PDE and the two Euler equations. There is no factored metric,
Schauder solver or nonlinear estimate in the hypotheses. -/
theorem analytic_physical_small {μ : ℝ} (lo : 0 < μ) (hi : μ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Pair) (G I Z : MetricField),
      (∀ k, Bound (.finite lo hi) 2 δ (U k)) →
      (∀ k, ContinuousOn (U k) (closedBall 0 1)) →
      (∀ y ∈ punct 1, Entries (G y) 2) → (∀ y ∈ punct 1, Entries (I y) 2) →
      (∀ y ∈ B, Entries (Z y) (δ*‖y‖^2)) →
      RadialODE 1 (matterP U) (matterH U) G I Z → PotentialEquation 1 U G I Z →
      AnalyticCompletion U G I Z := by
  obtain ⟨δ₁,h₁,ha⟩ := analytic_formulas lo hi
  obtain ⟨δ₂,h₂,h₂',hmetric⟩ := metric_radius
  obtain ⟨δ₃,h₃,hmat⟩ := matter_radius
  let δ := min (min δ₁ δ₂) (min δ₃ (1/8192))
  have hd : 0 < δ := lt_min (lt_min h₁ h₂) (lt_min h₃ (by norm_num))
  have hδ : δ ≤ δ₁ ∧ δ ≤ δ₂ := le_min_iff.mp (min_le_left _ _)
  have hδ' : δ ≤ δ₃ ∧ δ ≤ 1/8192 := le_min_iff.mp (min_le_right _ _)
  have hle : δ ≤ 1 := by linarith [hδ'.2]
  have hd2 := hδ.2.trans h₂'
  refine ⟨δ, hd, ?_⟩
  intro U G I Z hu hc hg hi' hz hr hp
  obtain ⟨V,hv,he,hf,-⟩ := hmetric (.finite lo hi) δ hd hδ.2 U hu
  have hm := hmat (.finite lo hi) δ hd hδ'.1 V hv
  have hP (y : R3) (hy : y ∈ punct 1) : |matterP U y| ≤ 2*δ := by
    rw [P_model he hy.1]
    exact (hm _ hy.1).1.trans (by linarith)
  have hH (y : R3) (hy : y ∈ punct 1) : Entries (matterH U y) (2*δ) := by
    rw [H_model he hy.1]
    exact (hm _ hy.1).2.mono (by linarith)
  have hZ (y : R3) (hy : y ∈ punct 1) : Entries (Z y) (2*δ*‖y‖^2) :=
    (hz _ hy.1).mono (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hphys := hr.rays hP hH hg hi' hZ
  have hmod := metric_ray_solution hv hd hle he hf
  obtain ⟨hG,hI,hZ'⟩ := hphys.compare hmod (by positivity) (by linarith [hδ'.2]) hP hH hg hi'
    (fun _ hy => gi_le hv hd2 hy.1) hZ (fun _ hy => W_le hv hy.1)
  have hZ0 : EqOn Z (W V) B := by
    intro y hy
    by_cases h0 : y = 0
    · subst y
      ext i j
      have e1 : Z 0 i j = 0 := abs_nonpos_iff.mp (by simpa using (hz 0 hy).le i j)
      have e2 : W V 0 i j = 0 := abs_nonpos_iff.mp (by simpa using (W_le hv hy).le i j)
      exact e1.trans e2.symm
    exact hZ' ⟨hy,h0⟩
  have eq := physical_equations hv hd hle hf he hG hI hZ' hp hc
  exact analytic_models hv hd hle hf he hG hI hZ0 hr.origin
    (ha _ ((hv.congr he.agree.symm).mono hδ.1) _ eq)

end Ernst

end StationaryEnds.Completion.Coupled
