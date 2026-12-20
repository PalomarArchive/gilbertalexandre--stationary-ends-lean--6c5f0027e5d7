module

public import StationaryEnds.RiemannianAppendix.CalibrationKernelLift
public import StationaryEnds.RiemannianAppendix.CurvatureCharts

/-!
# Normal lifts adapted to the retraction radius

Scale the normal disks after obtaining a uniform bound on their
logarithms. Every geodesic used to identify endpoint increments then
stays inside a single retraction ball.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open Blowdown MetricConnection

namespace VariableKernel

variable {X : Type*} [MetricSpace X] {S : Set X} {Φ : E3 ≃ₜ X} {o p : X}
    {g : E3 → Bil3} {C : MetricConnection g} {ε δ D M R : ℝ} {x v : E3}
    {P : Endpoint C} {f : E3 → Circle}

open Kernel _root_.StationaryEnds.RiemannianAppendix.Lift

variable {ψ : E3 → E3} {a c η : ℝ} {k : ℕ}
  {A : Transition P R (4*ε) ψ} {z : E3}

theorem speed (hr : 0 < R) (ha : 0 < a)
    (he : Threshold η) (hg : Near (scaledPullback g (a*R) ψ) η)
    (h : A.Control k c D) (hx : x ∈ centers) (hz : z ∈ Kernel.region) :
    normAt g (ψ x, velocity A x z) ≤ 2*(a*R)*D := by
  let v := A.τ (x,z)
  have hv : ‖v‖ ≤ D := (h.inverse (x,z) ⟨hx,region_sub hz⟩).value
  have hD := (norm_nonneg _).trans hv
  have h₁ := (abs_le.mp (quad_estimate ((hg _ (centers_inside hx)).value.trans he.2.1) v)).2
  have h₂ : scaledPullback g (a*R) ψ x v v ≤ 4*D^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  rw [norm_formula C,div_le_iff₀ (by positivity)] at h₂
  apply le_of_sq_le_sq _ (by positivity)
  change normAt g (ψ x,fderiv ℝ ψ x v) ^ 2 ≤ _
  exact h₂.trans_eq (by ring)

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g) {B : C.Exponential Φ p}

include h in
theorem fit (hr : 0 < R) (hp : R = dist p o)
    (ha : 0 < a) (ha' : a ≤ 1/8) (hD : 1 ≤ D) (hd : 4*a*(D+1) ≤ δ)
    (he : Tolerance η) (hg : Near (chartMetric B a R) η)
    {A : Transition P R (4*(a/100)) (chart B a R)} (hA : A.Control k c D) :
    Fit A Φ o p δ := by
  have hq (z : E3) (hz : z ∈ Kernel.region) :
      dist (Φ (chart B a R z)) p ≤ 3*(a*R) := by
    have hl : ‖z‖ ≤ 3 := by simpa [Kernel.region,mem_closedBall] using hz
    exact (chart_distance B h ha hr z).trans (by
      rw [mul_comm (3:ℝ)]
      exact mul_le_mul_of_nonneg_left hl (mul_pos ha hr).le)
  have hu (z : E3) (hz : z ∈ Kernel.region) :
      dist (Φ (chart B a R z)) o ∈ Icc (R/2) (2*R) := by
    have h₁ := abs_le.mp (abs_dist_sub_le (Φ (chart B a R z)) p o)
    have h₂ := mul_le_mul_of_nonneg_right ha' hr.le
    constructor <;> linarith [hq z hz]
  refine ⟨hr,chart_zero B a R,hp,chart_smooth B a R,hu,?_,?_⟩
  · intro x hx
    have ht := (hu x (centers_region hx)).2
    rw [← hp]
    have hm : 8*a ≤ δ := by nlinarith
    linarith [hq x (centers_region hx),mul_pos ha hr,mul_le_mul_of_nonneg_left ht ha.le,
      mul_le_mul_of_nonneg_right hm hr.le]
  intro x hx z hz
  rw [← hp]
  have hh := speed hr ha he.1 hg hA hx hz
  have h₁ := mul_le_mul_of_nonneg_right hd hr.le
  have h₂ := mul_le_mul_of_nonneg_right hD (mul_pos ha hr).le
  linarith [hq x (centers_region hx),mul_pos ha hr]

include h in
theorem fits [ProperSpace X] {J : C.CurvatureTower} {r₀ : ℝ} (hd : J.Decay Φ o r₀)
    (hδ : 0 < δ) (P : Endpoint C) (k : ℕ) :
    ∃ a, 0 < a ∧ a ≤ 1/8 ∧ ∃ c, 0 < c ∧ ∃ D, 1 ≤ D ∧
      ∀ᶠ R : ℝ in atTop, ∀ p : X, R = dist p o → ∀ B : C.Exponential Φ p,
        ∃ A : Transition P R (4*(a/100)) (chart B a R),
          A.Control k c D ∧ Fit A Φ o p δ := by
  obtain ⟨η,hη⟩ := tolerance
  obtain ⟨a₀,ha₀,_,D,_,hj⟩ :=
    hd.charts h (B := 10) (σ := 1) (by norm_num) zero_lt_one hη.1.1
  obtain ⟨M,hM,hm⟩ := uniform_inverse hη k (D (k+2))
  let a := min a₀ (min (1/8) (δ/(4*(M+1))))
  have hp : 0 < M := zero_lt_one.trans_le hM
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hl : a ≤ δ/(4*(M+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hh : 4*a*(M+1) ≤ δ := by linarith [(le_div_iff₀ (by positivity)).mp hl]
  refine ⟨a,ha,ha',(a^2)^3*(9/10),by positivity,M,hM,?_⟩
  filter_upwards [hj,eventually_gt_atTop (0:ℝ)] with R h₁ hr p he B
  have hh' := h₁ a ha (min_le_left _ _) p (by linarith) B
  have hg : Near (chartMetric B a R) η := fun x hx => (hh' _ hx).1
  obtain ⟨A,hA⟩ := hm P hr ha (by linarith) (by positivity : 0 < 4*(a/100))
    (by linarith) (chart B a R) (chart_smooth B a R) hg (fun _ hx => (hh' _ hx).2 _)
  exact ⟨A,hA,fit h hr he ha ha' hM hh hη hg hA⟩
end VariableKernel

end StationaryEnds.RiemannianAppendix.Cut.Calibration
