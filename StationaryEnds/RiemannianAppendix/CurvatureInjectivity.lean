module

public import StationaryEnds.RiemannianAppendix.CurvatureCharts
public import StationaryEnds.RiemannianAppendix.SheetVolume

/-!
# A uniform normal radius from ball noncollapse

Two sufficiently close vectors with the same exponential image would
generate more lifts of every point of the test ball than allowed by
the volume bound. The argument takes place on the original end and
requires neither a compact double nor a global injectivity minimum.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.CurvatureTower

open Set Filter Topology MeasureTheory Metric Blowdown Cut Cut.Kernel
open _root_.StationaryEnds.RiemannianAppendix.Lift
open scoped ContDiff

variable {g : E3 → Bil3} {C : MetricConnection g} {J : CurvatureTower C}
  {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}
  {o p : X} {r₀ σ ν ε a R c : ℝ}

private theorem density_upper :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ G : Bil3, ‖G - flatMetric‖ ≤ 1/2 → density G ≤ D := by
  have : ProperSpace Bil3 := FiniteDimensional.proper_real Bil3
  have hK : IsCompact (closedBall flatMetric (1/2)) := isCompact_closedBall _ _
  obtain ⟨D,hD⟩ := hK.bddAbove_image density_continuous.continuousOn
  refine ⟨max D 0,le_max_right _ _,fun G hG => ?_⟩
  exact (hD (mem_image_of_mem density (show G ∈ closedBall flatMetric (1/2) by
    exact mem_closedBall.mpr ((dist_eq_norm G flatMetric).le.trans hG)))).trans (le_max_left _ _)

omit [MeasurableSpace X] in
private theorem short_reach (A : C.Exponential Φ p) (hr : A.Reaches)
    (ha : 0 < a) (hR : 0 < R) {q : X} (hq : q ∈ ball p (a*R/100)) :
    ∃ z : E3, ‖z‖ ≤ 1/10 ∧ Φ (chart A a R z) = q := by
  obtain ⟨v,hv,hd⟩ := A.reach hr q
  have hp := mul_pos ha hR
  refine ⟨(a*R)⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,←hd]
    linarith [mem_ball.mp hq]
  · rw [chart,smul_inv_smul₀ hp.ne',hv]

omit [MeasurableSpace X] in
private theorem unscale (A : C.Exponential Φ p) (ha : 0 < a) (hR : 0 < R)
    (hi : InjOn (chart A a R) (closedBall (0:E3) c)) :
    InjOn A.F (closedBall (0:E3) (c*a*R)) := by
  have hp := mul_pos ha hR
  have hm (x : E3) (hx : x ∈ closedBall (0:E3) (c*a*R)) :
      (a*R)⁻¹ • x ∈ closedBall (0:E3) c := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp]
    rw [mem_closedBall,dist_zero_right] at hx
    linarith
  intro x hx y hy hxy
  have he := hi (hm x hx) (hm y hy) (by simpa only [chart,smul_inv_smul₀ hp.ne'] using hxy)
  simpa only [smul_inv_smul₀ hp.ne'] using congrArg (fun z => (a*R) • z) he

variable [ProperSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ]

private theorem injectivity_at (h : Physical μ Φ g) (hlen : LengthApprox Φ g)
    (he : Threshold ε) (ha : 0 < a) (hR : 0 < R)
    (hv : ν * (a*R)^3 ≤ μ.real (ball p (a*R/100))) (hν : 0 < ν)
    (A : C.Exponential Φ p) (hj : Near (chartMetric A a R) ε)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ G : Bil3, ‖G - flatMetric‖ ≤ 1/2 → density G ≤ D)
    {n : ℕ} (hn : D * volume.real (closedBall (0:E3) 1) < (n:ℝ) * ν) :
    InjOn A.F (closedBall (0:E3) (((1/10)/32^n)*a*R)) := by
  apply unscale A ha hR
  intro x hx u hu heq
  rw [mem_closedBall,dist_zero_right] at hx hu
  by_contra hne
  obtain ⟨P⟩ := C.exists_endpoint h
  obtain ⟨F⟩ := exists_family he hj
  have hs := chart_smooth A a R
  obtain ⟨s,hsn,hb',hq⟩ := many_lifts P hR ha hs he hj F heq hne n
    (by norm_num : (0:ℝ) < 1/10) le_rfl hx hu
  have hx' := hx.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  let K := closedBall (0:E3) 1
  have hi (v) (hv : v ∈ K) := near_full he hj v
    (centers_sub (closedBall_subset_closedBall (by norm_num) hv))
  have hd (v) (hv : v ∈ K) : density (chartMetric A a R v) ≤ D :=
    hb _ ((hj v (closedBall_subset_closedBall (by norm_num) hv)).value.trans he.2.1)
  have ht : (s.card : ℝ) * μ.real (ball p (a*R/100)) ≤ (a*R)^3 * D * volume.real K := by
    apply sheet_volume h (mul_pos ha hR) hs (isCompact_closedBall _ _) hi hd hD measurableSet_ball
    intro q hq'
    obtain ⟨z,hz,hz'⟩ := short_reach A (A.reaches h hlen) ha hR hq'
    obtain ⟨W,hw,hw'⟩ := lift_fiber P hR ha hs he hj F hx' hz hb' hq
    exact ⟨W,hw,fun w => ⟨by simpa [K,mem_closedBall] using (hw' w).1,
      (congrArg Φ (hw' w).2).trans hz'⟩⟩
  apply (not_lt_of_ge ht)
  calc
    _ = D * volume.real K * (a*R)^3 := by ring
    _ < (s.card : ℝ) * ν * (a*R)^3 := mul_lt_mul_of_pos_right
      (hn.trans (mul_lt_mul_of_pos_right (by exact_mod_cast hsn) hν)) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by positivity)

/-- A single normal radius, relative to the test scale, works for every
frame at every noncollapsed centre in the outer region. -/
theorem Decay.injectivity (hd : J.Decay Φ o r₀) (h : Physical μ Φ g)
    (hlen : LengthApprox Φ g) (hσ : 0 < σ) (hν : 0 < ν) :
    ∃ a₀ c : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ᶠ R : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ a₀ →
        ∀ p : X, σ * R ≤ dist p o →
          ν * (a*R)^3 ≤ μ.real (ball p (a*R/100)) →
            ∀ A : C.Exponential Φ p, InjOn A.F (closedBall (0:E3) (c*a*R)) := by
  obtain ⟨ε,he⟩ := threshold
  obtain ⟨a₀,ha₀,ha₁,_,_,hj⟩ := hd.charts h (B := 10) (by norm_num) hσ he.1
  obtain ⟨D,hD,hb⟩ := density_upper
  obtain ⟨n,hn⟩ := exists_nat_gt (D * volume.real (closedBall (0:E3) 1) / ν)
  refine ⟨a₀,(1/10)/32^n,ha₀,ha₁,by positivity,?_,?_⟩
  · exact (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans (by norm_num)
  filter_upwards [hj,eventually_gt_atTop (0:ℝ)] with R hJ hR a ha ha' p hp hv A
  exact injectivity_at h hlen he ha hR hv hν A (fun v hv' => (hJ a ha ha' p hp A v hv').1)
    hD hb ((div_lt_iff₀ hν).mp hn)

end StationaryEnds.RiemannianAppendix.MetricConnection.CurvatureTower
