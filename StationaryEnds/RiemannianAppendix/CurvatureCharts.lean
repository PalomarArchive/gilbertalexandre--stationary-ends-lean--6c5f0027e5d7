module

public import StationaryEnds.RiemannianAppendix.CartanBounds

/-!
# Normal charts under intrinsic curvature decay

At distance at least σR, the exponential on a tangent ball of radius
aR stays in the region of curvature control. The scaled pullback
metric differs from the Euclidean metric by O(a²) with every fixed
number of derivatives, uniformly in the centre and frame. The ball
in scaled coordinates can be prescribed before the choice of a.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.CurvatureTower

open Set Filter Topology MeasureTheory Metric Blowdown Cut Cut.Kernel
open scoped ContDiff

variable {g : E3 → Bil3} {C : MetricConnection g} {J : CurvatureTower C}
  {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}
  {o : X} {r₀ B σ a R : ℝ}

/-- Distance from the compact core throughout the rescaled ball. -/
theorem chart_lower (h : Physical μ Φ g) (hR : 0 < R) (ha : 0 < a)
    (haB : a * B ≤ σ/2) {p : X} (hp : σ*R ≤ dist p o) (A : C.Exponential Φ p)
    {x : E3} (hx : x ∈ closedBall (0:E3) B) :
    (σ/2)*R ≤ dist (Φ (chart A a R x)) o := by
  rw [mem_closedBall,dist_zero_right] at hx
  have hd := chart_distance A h ha hR x
  have ht := dist_triangle p (Φ (chart A a R x)) o
  rw [dist_comm p (Φ (chart A a R x))] at ht
  linarith [mul_le_mul_of_nonneg_left hx (mul_pos ha hR).le,
    mul_le_mul_of_nonneg_right haB hR.le]

private theorem scaled_power {d L : ℝ} (hσ : 0 < σ) (hR : 0 < R) (ha : 0 < a)
    (ha' : a ≤ 1) (hd : σ * R ≤ d) (hL : 0 < L) (k : ℕ) :
    (a^2)⁻¹ * (a*R)^(k+2) * (L / d^(k+2)) ≤ L / σ^(k+2) := by
  have hd' := (mul_pos hσ hR).trans_le hd
  calc
    _ ≤ (a^2)⁻¹ * (a*R)^(k+2) * (L / (σ*R)^(k+2)) := by gcongr
    _ = a^k * (L / σ^(k+2)) := by
      rw [mul_pow,mul_pow,pow_add a]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha.le ha')

omit [MeasurableSpace X] in
theorem Decay.rescaled (hd : J.Decay Φ o r₀) (hσ : 0 < σ) :
    ∃ M : ℕ → ℝ, (∀ k, 1 ≤ M k) ∧
      ∀ {a R : ℝ}, 0 < a → a ≤ 1 → 0 < R → r₀ < σ * R →
        ∀ N : C.NormalFrame (a*R), ∀ x, σ * R ≤ dist (Φ (N.F x)) o →
          ∀ k, ‖N.r J (a^2) k x‖ ≤ M k := by
  choose L hL hl using hd
  refine ⟨fun k => max 1 (L k / σ^(k+2)), fun _ => le_max_left _ _, ?_⟩
  intro a R ha ha' hR hr N x hx k
  have hd' := (mul_pos hσ hR).trans_le hx
  have hh := hl k (N.F x) (hr.trans_le hx)
  have hn : 0 ≤ L k / dist (Φ (N.F x)) o ^ (k+2) := by have := hL k; positivity
  exact (N.r_norm J (a^2) hn (by positivity) hh).trans
    ((scaled_power hσ hR ha ha' hx (hL k) k).trans (le_max_right _ _))

variable [ProperSpace X]

/-- Uniform error bounds at every order, with a single upper limit
on the chart size for all orders, centres and choices of frame. -/
theorem Decay.chart_error (hd : J.Decay Φ o r₀) (h : Physical μ Φ g)
    (hB : 0 < B) (hσ : 0 < σ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∃ D : ℕ → ℝ, (∀ k, 1 ≤ D k) ∧
      ∀ᶠ R : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ a₀ →
        ∀ p, σ * R ≤ dist p o → ∀ A : C.Exponential Φ p, ∀ x ∈ closedBall (0:E3) B,
          ∀ k, JetAt k (a^2 * D k) (fun y => chartMetric A a R y - flatMetric) x := by
  have hs : 0 < σ/2 := half_pos hσ
  obtain ⟨M,hM,hm⟩ := hd.rescaled hs
  have hm₀ : 0 < M 0 := zero_lt_one.trans_le (hM 0)
  let d := 2*B
  have hd₀ : 0 < d := by unfold d; positivity
  have hh : d⁻¹ * B ≤ 1/2 := by unfold d; field_simp; exact le_rfl
  let a₀ := min 1 (min (σ/2/B) ((1/2)/(d*M 0*B)))
  have h₀ : 0 < a₀ := by unfold a₀; positivity
  have h₁ : a₀ ≤ 1 := min_le_left _ _
  choose D hD hjet using Cartan.metric_bound J B d M
  refine ⟨a₀,h₀,h₁,D,hD,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (r₀/(σ/2))]
    with R hR hr a ha ha₀ p hp A x hx k
  have ha' := ha₀.trans h₁
  have ha₂ : a^2 ≤ a := by rw [sq]; exact mul_le_of_le_one_right ha.le ha'
  have haB := (le_div_iff₀ hB).mp
    (ha₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haM : a^2 * (d*M 0*B) ≤ 1/2 :=
    (le_div_iff₀ (by positivity)).mp
      (ha₂.trans (ha₀.trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨N,hN⟩ := A.normalFrame h (mul_pos ha hR)
  have hN' : N.F = chart A a R := hN
  have hc : Cartan.Control N J (a^2) B d M := by
    refine ⟨by positivity,ha₂.trans ha',hB,hd₀,hM,?_,hh,by linarith⟩
    intro i y hy
    apply hm ha ha' hR ((div_lt_iff₀' hs).mp hr) N y _ i
    rw [hN']
    exact chart_lower h hR ha haB hp A hy
  have he := hjet k N hc x hx
  rw [hN'] at he
  exact he

theorem Decay.charts (hd : J.Decay Φ o r₀) (h : Physical μ Φ g)
    {η : ℝ} (hB : 0 < B) (hσ : 0 < σ) (hη : 0 < η) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∃ D : ℕ → ℝ, (∀ k, 1 ≤ D k) ∧
      ∀ᶠ R : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ a₀ →
        ∀ p, σ * R ≤ dist p o → ∀ A : C.Exponential Φ p, ∀ x ∈ closedBall (0:E3) B,
          JetAt 2 η (fun y => chartMetric A a R y - flatMetric) x ∧
            ∀ k, JetAt k (D k) (chartMetric A a R) x := by
  obtain ⟨a₀,h₀,h₁,D,hD,hj⟩ := hd.chart_error h hB hσ
  have h₂ := zero_lt_one.trans_le (hD 2)
  refine ⟨min a₀ (η / D 2), by positivity, (min_le_left _ _).trans h₁,
    fun k => D k + ‖flatMetric‖, fun k => (hD k).trans (le_add_of_nonneg_right (norm_nonneg flatMetric)), ?_⟩
  filter_upwards [hj] with R hr a ha ha₀ p hp A x hx
  have h' := ha₀.trans (min_le_left _ _)
  have ha₂ : a^2 ≤ a := by rw [sq]; exact mul_le_of_le_one_right ha.le (h'.trans h₁)
  have hj' := hr a ha h' p hp A x hx
  refine ⟨(hj' 2).mono le_rfl ((le_div_iff₀ h₂).mp
    (ha₂.trans (ha₀.trans (min_le_right _ _)))),fun k => ?_⟩
  have h₃ := (ha₂.trans h').trans h₁
  exact ((hj' k).mono le_rfl (mul_le_of_le_one_left (zero_le_one.trans (hD k)) h₃)).of_sub_const

open _root_.StationaryEnds.RiemannianAppendix.Lift

/-- Existence of the smoothing family in Appendix A from metric
and curvature hypotheses alone. -/
theorem Decay.smoothing [BorelSpace X] (hd : J.Decay Φ o r₀)
    (h : Physical μ Φ g) (hlen : LengthApprox Φ g) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∃ W : Averages X, ∃ M : ℝ,
      0 < M ∧ UniformAverages C Φ o W a M := by
  obtain ⟨η,hη⟩ := tolerance
  obtain ⟨a,ha,ha',D,_,hj⟩ :=
    hd.charts h (B := 10) (σ := 1) (by norm_num) zero_lt_one hη.1.1
  refine ⟨a,ha,ha',uniform_of_jets C h hlen o ha ha' hη (D := D (liftOrder + 2)) ?_⟩
  filter_upwards [hj] with R hr p hp _ A
  have hh := hr a ha le_rfl p (by simpa using hp) A
  exact ⟨fun x hx => (hh _ hx).1,fun x hx => (hh _ hx).2 _⟩

end StationaryEnds.RiemannianAppendix.MetricConnection.CurvatureTower
