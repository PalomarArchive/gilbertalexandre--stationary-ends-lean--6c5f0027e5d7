module

public import StationaryEnds.Completion.PoissonSchauder

/-!
# The Dirichlet problem on the unit ball

The boundary space is the trace of `C^{2,μ}(B̄₁)` with its quotient norm. The maximum
principle identifies classical solutions using only two interior derivatives and
continuity on the closed ball. Applied to a difference, this proves linearity at
fixed boundary data. The proof also shows that distinct traces give distinct
interior solutions.
-/

@[expose] public section

namespace StationaryEnds.Completion

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open scoped ENNReal

/-! ### Finite regularity and the maximum principle -/

section Finite

variable {U : Set R3} {u v : R3 → ℝ} {μ : ℝ}

theorem diff_ddl_two (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : R3} (hx : x ∈ U) {l : List (Fin 3)} (hl : l.length < 2) :
    DifferentiableAt ℝ (ddl l u) x := by
  have h := hu.contDiffAt (hU.mem_nhds hx)
  match l with
  | [] => exact h.differentiableAt (by norm_num)
  | [i] =>
    exact ((h.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := ev i))).differentiableAt one_ne_zero
  | _ :: _ :: _ => simp at hl

theorem ddl_sub_two (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hv : ContDiffOn ℝ 2 v U) : ∀ l : List (Fin 3), l.length ≤ 2 →
    EqOn (ddl l (fun x => u x - v x)) (fun x => ddl l u x - ddl l v x) U
  | [], _ => fun _ _ => rfl
  | i :: l, h => by
    intro x hx
    simp only [ddl_cons]
    have hl : l.length < 2 := by simpa [Nat.lt_iff_add_one_le] using h
    rw [dd_eqOn hU (ddl_sub_two hU hu hv l hl.le) i hx]
    simp [dd, fderiv_fun_sub (diff_ddl_two hU hu hx hl) (diff_ddl_two hU hv hx hl)]

theorem lapl_sub_two (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hv : ContDiffOn ℝ 2 v U) :
    EqOn (lapl (fun x => u x - v x)) (fun x => lapl u x - lapl v x) U := by
  intro x hx
  have h : ∀ i, dd i (dd i (fun x => u x - v x)) x =
      dd i (dd i u) x - dd i (dd i v) x := fun i => ddl_sub_two hU hu hv [i,i] le_rfl hx
  simp only [lapl_eq_three, h]
  ring

theorem cjNorm_sub_two (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hv : ContDiffOn ℝ 2 v U) :
    cjNorm μ 2 U (fun x => u x - v x) ≤ cjNorm μ 2 U u + cjNorm μ 2 U v :=
  cjNorm_le fun l hl => by
    rw [c0N_congr (ddl_sub_two hU hu hv l hl)]
    exact c0N_sub_le.trans (add_le_add (c0N_le_cjNorm hl) (c0N_le_cjNorm hl))

/-- A local maximum cannot have positive second derivative. Only the first derivative
needs to exist on a neighborhood. -/
theorem second_deriv_nonpos {f g : ℝ → ℝ} {c : ℝ} (hm : IsLocalMax f 0)
    (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) (hg : HasDerivAt g c 0) : c ≤ 0 := by
  by_contra! hp
  have h0 := hm.hasDerivAt_eq_zero hf.self_of_nhds
  have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * g t := by
    simpa [h0] using hg.tendsto_slope_zero.eventually (lt_mem_nhds hp)
  have hmax : ∀ᶠ t in 𝓝 0, f t ≤ f 0 := hm
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1
    ((hf.and hmax).and (eventually_nhdsWithin_iff.1 hpos))
  have hI : Icc (0 : ℝ) (r / 2) ⊆ ball 0 r := by
    intro t ht
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  have hder : ∀ t ∈ Icc (0 : ℝ) (r / 2), HasDerivAt f (g t) t :=
    fun _ ht => (hb (hI ht)).1.1
  obtain ⟨a, ha, hga⟩ := exists_hasDerivAt_eq_slope f g (by positivity : (0:ℝ) < r/2)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hneg : g a ≤ 0 := hga.le.trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hb (hI (right_mem_Icc.2 (by positivity)))).1.2) (by linarith))
  exact (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ha.1.le) hneg))
    ((hb (hI (Ioo_subset_Icc_self ha))).2 ha.1.ne')

theorem lapl_nonpos_at_localMax (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : R3} (hx : x ∈ U) (hm : IsLocalMax u x) : lapl u x ≤ 0 := by
  have h : ∀ i : Fin 3, dd i (dd i u) x ≤ 0 := by
    intro i
    let c := fun t : ℝ => x + t • ev i
    have hc : ∀ t, HasDerivAt c (ev i) t := fun t => by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (ev i)).const_add x
    have hc0 : c 0 = x := by simp [c]
    have hmax : IsLocalMax u (c 0) := by rwa [hc0]
    refine second_deriv_nonpos (g := dd i u ∘ c) (hmax.comp_continuous (hc 0).continuousAt) ?_ ?_
    · filter_upwards [(hc 0).continuousAt.eventually
        (hU.eventually_mem (show c 0 ∈ U by rwa [hc0]))] with t ht
      exact (diff_ddl_two hU hu ht (l := []) (by simp)).hasFDerivAt.comp_hasDerivAt t (hc t)
    · have hh : DifferentiableAt ℝ (dd i u) (c 0) :=
        diff_ddl_two hU hu (by rwa [hc0]) (l := [i]) (by simp)
      convert hh.hasFDerivAt.comp_hasDerivAt 0 (hc 0) using 1
      rw [hc0]
      rfl
  rw [lapl_eq_three]
  exact add_nonpos (add_nonpos (h _) (h _)) (h _)

end Finite

section Maximum

variable {u v : R3 → ℝ}

/-- Weak maximum principle for a classical subharmonic function continuous up to the sphere. -/
theorem ball_maximum (hu : ContDiffOn ℝ 2 u (ball 0 1)) (hc : ContinuousOn u (closedBall 0 1))
    (hΔ : ∀ x ∈ ball (0:R3) 1, 0 ≤ lapl u x)
    (hb : ∀ x ∈ sphere (0:R3) 1, u x ≤ 0) : ∀ x ∈ closedBall (0:R3) 1, u x ≤ 0 := by
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let w := fun z : R3 => ε * (1 - ‖z‖ ^ 2)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w :=
    contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hΔw : ∀ z, lapl w z = -6 * ε := by
    intro z
    have h : ∀ i, dd i (dd i w) z = ε * dd i (dd i (fun y => 1 - ‖y‖ ^ 2)) z :=
      fun i => ddl_const_mul_on isOpen_univ ε
        (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn [i, i] (mem_univ z)
    have he := lapl_one_sub_normsq z
    rw [lapl_eq_three] at he
    rw [lapl_eq_three, h, h, h]
    linear_combination ε * he
  have hm := (isCompact_closedBall (0:R3) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (hc.sub hw.continuous.continuousOn)
  obtain ⟨z, hz, hm⟩ := hm
  have hz' := mem_closedBall_zero_iff.1 hz
  rcases hz'.eq_or_lt with he|hlt
  · have h1 := hb z (mem_sphere_zero_iff_norm.2 he)
    have h2 : u x - w x ≤ u z - w z := hm hx
    simp only [w, he, one_pow, sub_self, mul_zero, sub_zero] at h2
    nlinarith [mul_nonneg hε.le (sq_nonneg ‖x‖)]
  · have hiz : z ∈ ball (0:R3) 1 := mem_ball_zero_iff.2 hlt
    have hzmax : IsLocalMax (fun x => u x - w x) z :=
      hm.isLocalMaxOn.isLocalMax (closedBall_mem_nhds_of_mem hiz)
    have hw2 : ContDiffOn ℝ 2 w (ball 0 1) := (hw.of_le (by simp)).contDiffOn
    have hn := lapl_nonpos_at_localMax isOpen_ball (hu.sub hw2) hiz hzmax
    rw [lapl_sub_two isOpen_ball hu hw2 hiz] at hn
    linarith [hΔ z hiz, hΔw z]

/-- The Laplacian and the boundary trace determine a finite-regularity solution uniquely. -/
theorem eqOn_closedBall_of_lapl_trace (hu : ContDiffOn ℝ 2 u (ball 0 1))
    (hv : ContDiffOn ℝ 2 v (ball 0 1)) (hcu : ContinuousOn u (closedBall 0 1))
    (hcv : ContinuousOn v (closedBall 0 1)) (hΔ : EqOn (lapl u) (lapl v) (ball 0 1))
    (hb : EqOn u v (sphere 0 1)) : EqOn u v (closedBall 0 1) := by
  intro x hx
  refine le_antisymm (sub_nonpos.1 ?_) (sub_nonpos.1 ?_)
  · exact ball_maximum (hu.sub hv) (hcu.sub hcv)
      (fun z hz => (lapl_sub_two isOpen_ball hu hv hz).ge.trans' (sub_nonneg.2 (hΔ hz).ge))
      (fun z hz => sub_nonpos.2 (hb hz).le) x hx
  · exact ball_maximum (hv.sub hu) (hcv.sub hcu)
      (fun z hz => (lapl_sub_two isOpen_ball hv hu hz).ge.trans' (sub_nonneg.2 (hΔ hz).le))
      (fun z hz => sub_nonpos.2 (hb hz).ge) x hx

end Maximum

/-! ### The trace space on the unit sphere -/

/-- Extension norm of a prescribed boundary value. The ambient representative of `b`
matters only on the sphere. Finite interior Hölder norms of the derivatives guarantee
that they extend continuously to the closed ball. -/
noncomputable def traceNorm (μ : ℝ) (b : R3 → ℝ) : ℝ≥0∞ :=
  ⨅ v : {v : R3 → ℝ // ContDiffOn ℝ 2 v (ball 0 1) ∧ ContinuousOn v (closedBall 0 1) ∧
    EqOn v b (sphere 0 1)}, cjNorm μ 2 (ball 0 1) v.1

section Traces

variable {μ : ℝ} {b b' v : R3 → ℝ}

theorem traceNorm_le (hv : ContDiffOn ℝ 2 v (ball 0 1)) (hc : ContinuousOn v (closedBall 0 1))
    (he : EqOn v b (sphere 0 1)) : traceNorm μ b ≤ cjNorm μ 2 (ball 0 1) v :=
  iInf_le (f := fun u : {u : R3 → ℝ // ContDiffOn ℝ 2 u (ball 0 1) ∧
    ContinuousOn u (closedBall 0 1) ∧ EqOn u b (sphere 0 1)} =>
    cjNorm μ 2 (ball 0 1) u.1) ⟨v, hv, hc, he⟩

theorem traceNorm_congr (he : EqOn b b' (sphere 0 1)) : traceNorm μ b = traceNorm μ b' :=
  le_antisymm (le_iInf fun v => traceNorm_le v.2.1 v.2.2.1 (v.2.2.2.trans he.symm))
    (le_iInf fun v => traceNorm_le v.2.1 v.2.2.1 (v.2.2.2.trans he))

theorem traceNorm_ge_value {x : R3} (hx : x ∈ sphere (0:R3) 1) :
    ENNReal.ofReal |b x| ≤ traceNorm μ b := by
  refine le_iInf fun v => ?_
  rw [← v.2.2.2 hx]
  have hi : ∀ y ∈ ball (0:R3) 1, ENNReal.ofReal |v.1 y| ≤ cjNorm μ 2 (ball 0 1) v.1 :=
    fun y hy => (le_supN hy).trans (supN_le_c0N.trans (c0N_le_cjNorm (l := []) (by simp)))
  have hc : ContinuousOn v.1 (closure (ball (0:R3) 1)) := by
    rw [closure_ball _ one_ne_zero]; exact v.2.2.1
  exact le_on_closure hi (ENNReal.continuous_ofReal.comp_continuousOn hc.abs)
    continuousOn_const (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hx)

theorem cjNorm_zero_func (j : ℕ) (S : Set R3) : cjNorm μ j S (fun _ => 0) = 0 := by
  simp [cjNorm, ddl_zero', c0N, supN, holN]

theorem traceNorm_zero : traceNorm μ (fun _ => 0) = 0 :=
  le_antisymm ((traceNorm_le contDiffOn_const continuousOn_const (fun _ _ => rfl)).trans
    (cjNorm_zero_func _ _).le) zero_le

theorem traceNorm_eq_zero_iff : traceNorm μ b = 0 ↔ EqOn b (fun _ => 0) (sphere 0 1) := by
  constructor
  · intro h x hx
    have hb : ENNReal.ofReal |b x| ≤ 0 := (traceNorm_ge_value hx).trans h.le
    exact abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 (le_antisymm hb zero_le))
  · exact fun he => (traceNorm_congr he).trans traceNorm_zero

theorem traceNorm_const (c : ℝ) : traceNorm μ (fun _ => c) = ENNReal.ofReal |c| := by
  refine le_antisymm ((traceNorm_le contDiffOn_const continuousOn_const (fun _ _ => rfl)).trans ?_)
    (traceNorm_ge_value (b := fun _ => c) (x := ev 0) (mem_sphere_zero_iff_norm.2 (norm_ev 0)))
  refine cjNorm_le fun l _ => ?_
  have h : ∀ l : List (Fin 3), l ≠ [] → ddl l (fun _ => c) = fun _ => 0 := by
    intro m
    induction m with
    | nil => simp
    | cons i m ih =>
      intro _
      rw [ddl_cons]
      funext x
      by_cases h : m = []
      · simp [h, dd]
      · simp [ih h, dd]
  by_cases e : l = []
  · simp [e, c0N, supN, holN]
  · simp [h _ e, c0N, supN, holN]

end Traces

/-- Classical Dirichlet solution. Continuity on the closed ball links the prescribed
boundary values to the interior equation, ruling out assignments only on the sphere. -/
structure SolvesDirichlet (u f b : R3 → ℝ) : Prop where
  regular : ContDiffOn ℝ 2 u (ball 0 1)
  continuous : ContinuousOn u (closedBall 0 1)
  lapl_eq : EqOn (lapl u) f (ball 0 1)
  trace : EqOn u b (sphere 0 1)

theorem SolvesDirichlet.unique {u v f b : R3 → ℝ}
    (hu : SolvesDirichlet u f b) (hv : SolvesDirichlet v f b) :
    EqOn u v (closedBall 0 1) :=
  eqOn_closedBall_of_lapl_trace hu.regular hv.regular hu.continuous hv.continuous
    (hu.lapl_eq.trans hv.lapl_eq.symm) (hu.trace.trans hv.trace.symm)

theorem SolvesDirichlet.sub {u v f g b : R3 → ℝ}
    (hu : SolvesDirichlet u f b) (hv : SolvesDirichlet v g b) :
    SolvesDirichlet (fun x => u x - v x) (fun x => f x - g x) (fun _ => 0) where
  regular := hu.regular.sub hv.regular
  continuous := hu.continuous.sub hv.continuous
  lapl_eq := (lapl_sub_two isOpen_ball hu.regular hv.regular).trans fun _ hx =>
    congrArg₂ (· - ·) (hu.lapl_eq hx) (hv.lapl_eq hx)
  trace := fun _ hx => sub_eq_zero.2 ((hu.trace hx).trans (hv.trace hx).symm)

/-- A Dirichlet operator on the unit ball for finite Hölder forcing and boundary trace
norms. Every such problem has a classical solution continuous on the closed ball, and
smooth forcing gives interior smoothness. -/
structure DirichletSchauderB1 (μ : ℝ) where
  sol : (R3 → ℝ) → (R3 → ℝ) → R3 → ℝ
  C₀ : ℝ
  one_le_C₀ : 1 ≤ C₀
  solves : ∀ f b, cjNorm μ 0 (ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
    SolvesDirichlet (sol f b) f b
  smooth : ∀ f b, cjNorm μ 0 (ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
    ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) (sol f b) (ball 0 1)
  schauder : ∀ f b, cjNorm μ 0 (ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
    cjNorm μ 2 (ball 0 1) (sol f b) ≤ ENNReal.ofReal C₀ * (traceNorm μ b + cjNorm μ 0 (ball 0 1) f)

theorem cjNorm_zero_order_eq (μ : ℝ) (S : Set R3) (u : R3 → ℝ) :
    cjNorm μ 0 S u = c0N μ S u := by
  refine le_antisymm (cjNorm_le fun l hl => ?_) c0N_le_cjNorm_zero
  rw [List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hl), ddl_nil]

theorem cjNorm_sub_zero_order {μ : ℝ} {u v : R3 → ℝ} {S : Set R3} :
    cjNorm μ 0 S (fun x => u x - v x) ≤ cjNorm μ 0 S u + cjNorm μ 0 S v := by
  simp only [cjNorm_zero_order_eq]
  exact c0N_sub_le

namespace DirichletSchauderB1

variable {μ : ℝ} (S : DirichletSchauderB1 μ) {f g b : R3 → ℝ}

/-- The fixed-boundary subtraction identity follows from classical uniqueness. -/
theorem sol_sub (hf : cjNorm μ 0 (ball 0 1) f ≠ ⊤) (hg : cjNorm μ 0 (ball 0 1) g ≠ ⊤)
    (hb : traceNorm μ b ≠ ⊤) :
    EqOn (fun x => S.sol f b x - S.sol g b x) (S.sol (fun x => f x - g x) (fun _ => 0))
      (closedBall 0 1) :=
  ((S.solves f b hf hb).sub (S.solves g b hg hb)).unique
    (S.solves _ _ (cjNorm_sub_zero_order.trans_lt
      (ENNReal.add_lt_top.2 ⟨hf.lt_top, hg.lt_top⟩)).ne (by simp [traceNorm_zero]))

/-- Boundary data on the sphere are visible even when the source is fixed. -/
theorem sol_distinguishes (hf : cjNorm μ 0 (ball 0 1) f ≠ ⊤) {b' : R3 → ℝ}
    (hb : traceNorm μ b ≠ ⊤) (hb' : traceNorm μ b' ≠ ⊤)
    (he : EqOn (S.sol f b) (S.sol f b') (ball 0 1)) : EqOn b b' (sphere 0 1) := by
  have hu := S.solves f b hf hb
  have hv := S.solves f b' hf hb'
  have he' := he.of_subset_closure hu.continuous hv.continuous ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero])
  exact hu.trace.symm.trans ((he'.mono sphere_subset_closedBall).trans hv.trace)

end DirichletSchauderB1

end StationaryEnds.Completion
