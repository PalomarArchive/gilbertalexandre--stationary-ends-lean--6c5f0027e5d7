module

public import StationaryEnds.RiemannianAppendix.NormalSheet
public import StationaryEnds.RiemannianAppendix.SheetMetric

/-!
# Normal sheets for the actual cut region

Use ambient exponential charts on a scale smaller than the collar.
Projection through the collar has bounded distortion. Over the region
itself the local right inverses come from ordinary inverse branches
of the smooth exponential. The resulting transport bounds are uniform
even when the ambient injectivity radius collapses.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection.CurvatureTower

open Set Filter Topology Metric MeasureTheory Blowdown Cut Cut.Kernel
open _root_.StationaryEnds.RiemannianAppendix.Lift
open scoped ContDiff NNReal

variable {g : E3 → Bil3} {C : MetricConnection g} {J : CurvatureTower C}
  {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}
  {o : X} {r₀ σ ε a R M K D : ℝ} {P : Type} [MetricSpace P] {p : P}
  {e : P → X} {r : X → P}

private theorem projection_bound (h : Physical μ Φ g) (hR : 0 < R) (ha : 0 < a)
    (hM : 0 < M) (ha' : a ≤ 1/M) (hK : 0 < K) (hK' : Real.sqrt D * a * M ≤ K)
    (A : C.Exponential Φ (e p))
    (hb : ∀ x ∈ centers, ‖chartMetric A a R x‖ ≤ D)
    (hl : ∀ y ∈ ball (e p) (R/M), ∀ᶠ z in 𝓝 y,
      dist (r z) (r y) ≤ (M/R) * dist z y) :
    LipschitzOnWith K.toNNReal (r ∘ Φ ∘ chart A a R) (ball (0:E3) 1) := by
  apply global_on_ball hK
  intro x hx
  have hs : Φ (chart A a R x) ∈ ball (e p) (R/M) := by
    rw [mem_ball]
    rw [mem_ball,dist_zero_right] at hx
    exact (chart_distance A h ha hR x).trans_lt ((mul_lt_of_lt_one_right
      (mul_pos ha hR) hx).trans_le (by
        rw [mul_comm,←mul_one_div R M]
        exact mul_le_mul_of_nonneg_left ha' hR.le))
  have ht := (Φ.continuous.comp (chart_smooth A a R).continuous).tendsto x
  filter_upwards [ht.eventually (hl _ hs),lift_lipschitz h (mul_pos ha hR)
    (chart_smooth A a R) hb _ (ball_subset_closedBall hx)] with y hy hy'
  refine hy.trans ((mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ M/R)).trans ?_)
  rw [show M/R * (Real.sqrt D * (a*R) * dist y x) =
    Real.sqrt D * a * M * dist y x by field_simp]
  exact mul_le_mul_of_nonneg_right hK' dist_nonneg

private theorem core_section [ProperSpace X] (h : Physical μ Φ g) (hlen : LengthApprox Φ g)
    (hR : 0 < R) (ha : 0 < a) (hM : 0 < M) (hK' : 100*M/a ≤ K)
    (hc : Continuous e) (hd : ∀ x y, dist (e x) (e y) ≤ M*R*dist x y)
    (hr : ∀ x, r (e x) = x)
    (A : C.Exponential Φ (e p)) (he : Threshold ε) (hj : Near (chartMetric A a R) ε)
    {u : E3} (hu : ‖u‖ < 1/10) (hu' : Φ (chart A a R u) ∈ range e) :
    ∃ U ∈ 𝓝 (r (Φ (chart A a R u))), ∃ s : P → E3,
      ContinuousOn s U ∧ s (r (Φ (chart A a R u))) = u ∧ ∀ q ∈ U,
        (s q ∈ closedBall 0 (1/10) ∧ Φ (chart A a R (s q)) ∈ range e) ∧
        r (Φ (chart A a R (s q))) = q ∧ dist (s q) u ≤ K * dist q (r (Φ (chart A a R u))) := by
  obtain ⟨x,hx⟩ := hu'
  obtain ⟨s,hs,hs'⟩ := local_section C h hlen hR ha (chart_smooth A a R) he hj
    (show u ∈ centers by rw [mem_ball,dist_zero_right]; linarith)
  rw [←hx] at hs hs'
  rw [←hx,hr]
  have ht := (hc.tendsto x).eventually hs'
  have hm := ((hs'.self_of_nhds.1.comp (hc.continuousAt (x := x))).norm.tendsto).eventually
    (gt_mem_nhds (show ‖s (e x)‖ < 1/10 by rwa [hs]))
  refine ⟨_,(ht.and hm),s ∘ e,?_,hs,?_⟩
  · exact fun q hq => (hq.1.1.comp hc.continuousAt).continuousWithinAt
  intro q hq
  obtain ⟨⟨_,he',hb⟩,hu''⟩ := hq
  change (s (e q) ∈ closedBall 0 (1/10) ∧ Φ (chart A a R (s (e q))) ∈ range e) ∧
    r (Φ (chart A a R (s (e q)))) = q ∧ dist (s (e q)) u ≤ K * dist q x
  rw [he',hr,mem_closedBall,dist_zero_right]
  refine ⟨⟨hu''.le,mem_range_self _⟩,rfl,hb.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (hd q x) (by positivity : 0 ≤ 3/(a*R))).trans ?_
  rw [show 3/(a*R)*(M*R*dist q x) = (3*M/a)*dist q x by field_simp]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  exact (div_le_div_of_nonneg_right (by linarith) ha.le).trans hK'

private theorem normal_sheet [ProperSpace X] [CompactSpace P]
    (h : Physical μ Φ g) (hlen : LengthApprox Φ g) (hR : 0 < R) (ha : 0 < a)
    (hM : 0 < M) (ha' : a ≤ 1/M) (hK : 0 < K) (hK' : Real.sqrt D * a * M ≤ K)
    (hK'' : 100*M/a ≤ K)
    (hd : ∀ x y, dist (e x) (e y) ≤ M*R*dist x y) (hr : ∀ x, r (e x) = x)
    (hl : ∀ y ∈ ball (e p) (R/M), ∀ᶠ z in 𝓝 y, dist (r z) (r y) ≤ (M/R) * dist z y)
    (A : C.Exponential Φ (e p)) (he : Threshold ε) (hj : Near (chartMetric A a R) ε)
    (hb : ∀ x ∈ centers, ‖chartMetric A a R x‖ ≤ D) : Nonempty (NormalSheet P K p) := by
  let ψ := chart A a R
  have hc : Continuous e := by
    apply LipschitzWith.continuous (K := (M*R).toNNReal)
    exact LipschitzWith.of_dist_le_mul (fun x y => by
      rw [Real.coe_toNNReal _ (by positivity)]; exact hd x y)
  have hs : Continuous (Φ ∘ ψ) := Φ.continuous.comp (chart_smooth A a R).continuous
  have h₀ : Φ (ψ 0) = e p := chart_zero A a R
  let S := closedBall (0:E3) (1/10) ∩ (Φ ∘ ψ) ⁻¹' range e
  refine ⟨⟨r ∘ Φ ∘ ψ,projection_bound h hR ha hM ha' hK hK' A hb hl,?_,S,?_,
    inter_subset_left,?_,?_,?_,?_⟩⟩
  · exact (congrArg r h₀).trans (hr p)
  · exact (isCompact_closedBall _ _).inter_right ((isCompact_range hc).isClosed.preimage hs)
  · exact ⟨mem_closedBall_self (by norm_num),p,h₀.symm⟩
  · intro u hu hu'
    exact core_section h hlen hR ha hM hK'' hc hd hr A he hj hu' hu.2
  · intro q hq
    obtain ⟨v,hv,hv'⟩ := A.reach (A.reaches h hlen) (e q)
    have hm : M*R*dist q p ≤ a*R*(1/10) := by
      have h₁ := (div_le_iff₀ ha).mp hK''
      have h₂ := (lt_div_iff₀ hK).mp hq
      linarith [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hR.le (dist_nonneg (x := q) (y := p))),
        mul_lt_mul_of_pos_right h₂ (mul_pos ha hR),mul_pos ha hR]
    refine ⟨(a*R)⁻¹ • v,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (mul_pos ha hR),←hv']
      exact (hd q p).trans hm
    simp only [Function.comp_apply,ψ,chart,smul_inv_smul₀ (mul_pos ha hR).ne',hv,hr]
  intro u hu hup
  obtain ⟨x,hx⟩ := hu.2
  change e x = Φ (ψ u) at hx
  change r (Φ (ψ u)) = p at hup
  rw [←hx,hr] at hup
  subst x
  obtain ⟨B⟩ := C.exists_endpoint h
  obtain ⟨T,hT,hT',ht⟩ := transition_lipschitz B hR ha (chart_smooth A a R) he hj
    (show ‖u‖ ≤ 1/10 by simpa using hu.1) (Φ.injective (h₀.trans hx))
  exact ⟨T,hT,hT',fun z hz => congrArg (r ∘ Φ) (ht z hz)⟩

/-- A fixed collar distortion and intrinsic diameter give one atlas
constant for every sufficiently distant region, uniformly in scale. -/
theorem Decay.sheet_atlas [ProperSpace X] (hd : J.Decay Φ o r₀) (h : Physical μ Φ g)
    (hlen : LengthApprox Φ g) (hσ : 0 < σ) (hM : 1 ≤ M) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ᶠ R : ℝ in atTop, ∀ K ≥ K₀,
      ∀ {P : Type} [MetricSpace P] [CompactSpace P] (e : P → X) (r : X → P),
        (∀ p, σ*R ≤ dist (e p) o) → (∀ p q : P, dist p q ≤ M) →
        (∀ p q, dist (e p) (e q) ≤ M*R*dist p q) → (∀ p, r (e p) = p) →
        (∀ p, ∀ y ∈ ball (e p) (R/M), ∀ᶠ z in 𝓝 y, dist (r z) (r y) ≤ (M/R) * dist z y) →
        Nonempty (SheetAtlas P K) := by
  obtain ⟨ε,he⟩ := threshold
  obtain ⟨a₀,ha₀,_,D,_,hj⟩ := hd.charts h (B := 10) (by norm_num) hσ he.1
  have hM₀ := zero_lt_one.trans_le hM
  let a := min a₀ (1/M)
  let K₀ := max M (max (Real.sqrt (D 0) * a * M) (100*M/a))
  have ha : 0 < a := by unfold a; positivity
  have hM' : M ≤ K₀ := le_max_left _ _
  refine ⟨K₀,hM.trans hM',?_⟩
  filter_upwards [hj,eventually_gt_atTop (0:ℝ)] with R hr hR K hK P _ _ e r hp hdiam he' hret hl
  have hh := max_le_iff.mp ((le_max_right M _).trans hK)
  have hb (p : P) : Nonempty (NormalSheet P K p) := by
    obtain ⟨A⟩ := Exponential.nonempty h C (e p)
    have hn := hr a ha (min_le_left _ _) (e p) (hp p) A
    exact normal_sheet h hlen hR ha hM₀ (min_le_right _ _) (hM₀.trans_le (hM'.trans hK))
      hh.1 hh.2 he' hret (hl p) A he (fun x hx => (hn x hx).1)
      (fun x hx => ((hn x (centers_inside hx)).2 0).value)
  exact ⟨⟨fun p => Classical.choice (hb p),fun p q => (hdiam p q).trans (hM'.trans hK)⟩⟩

end StationaryEnds.RiemannianAppendix.MetricConnection.CurvatureTower
