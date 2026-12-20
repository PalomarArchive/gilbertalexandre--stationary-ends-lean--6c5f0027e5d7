module

public import StationaryEnds.RiemannianAppendix.AnnularPropagation

/-!
# From local rescaled annuli to a dyadic chain

This formalizes the volume and chart selection argument in Proposition 17(b).
It starts with a positive volume ratio, a uniform covering number and local
embeddings as in Proposition 17(a). The volume test is propagated using
length and volume distortion on the Euclidean model shell. The initial test
is at the actual radius of the chosen point, with the factor of eight for
changing scales.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {o : X}

/-- Cover a shell by a bounded number of balls meeting the shell. Discarding
empty intersections does not change the covering. -/
def ShellCover (o : X) (N : ℕ) : Prop :=
  ∀ᶠ S : ℝ in atTop, ∃ c : Finset X, c.Nonempty ∧ c.card ≤ N ∧
    ball o (2 * S) \ ball o S ⊆ ⋃ p ∈ c, ball p (S / 40) ∧
    ∀ p ∈ c, ((ball o (2 * S) \ ball o S) ∩ ball p (S / 40)).Nonempty

/-- An annular volume lower bound, before choosing a center. -/
theorem shell_mass {v : ℝ} (hv : 0 < v)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v)) :
    ∀ᶠ S : ℝ in atTop, v * S ^ 3 ≤ μ.real (ball o (2 * S) \ ball o S) := by
  have hlo := hvol.eventually (lt_mem_nhds (by linarith : v / 2 < v))
  have hhi := hvol.eventually (gt_mem_nhds (by linarith : v < 2 * v))
  filter_upwards [eventually_gt_atTop 0, hhi,
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually hlo] with S hS h1 h2
  change μ.real (ball o S) / S ^ 3 < 2 * v at h1
  change v / 2 < μ.real (ball o (2 * S)) / (2 * S) ^ 3 at h2
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ (by positivity)] at h2
  rw [measureReal_sdiff (ball_subset_ball (by linarith : S ≤ 2 * S))
    measurableSet_ball measure_ball_lt_top.ne]
  linarith [mul_pos hv (pow_pos hS 3)]

theorem starting_point {v : ℝ} (hv : 0 < v) {N : ℕ} (hN : 0 < N)
    (hc : ShellCover o N)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v)) :
    ∀ᶠ S : ℝ in atTop, ∃ p, S ≤ dist p o ∧ dist p o < 2 * S ∧
      v / (8 * N) * dist p o ^ 3 ≤ μ.real (ball p (dist p o / 20)) := by
  filter_upwards [eventually_gt_atTop 0, hc, shell_mass hv hvol] with S hS hc' hm
  obtain ⟨c, hne, hn, hcov, hmeet⟩ := hc'
  obtain ⟨x, hx, hb⟩ := heavy_ball_exists (μ := μ) (B := fun p => ball p (S/40)) hne hcov
  obtain ⟨p, ⟨h1,h2⟩, h3⟩ := hmeet x hx
  have hpo : S ≤ dist p o := le_of_not_gt fun h => h2 (mem_ball.mpr h)
  have hp' : dist p o < 2 * S := mem_ball.mp h1
  have hsub : ball x (S/40) ⊆ ball p (dist p o / 20) :=
    ball_subset_ball' (by rw [dist_comm]; linarith [mem_ball.mp h3])
  have hmeas : μ.real (ball o (2 * S) \ ball o S) ≤ c.card * μ.real (ball x (S/40)) := by
    have hf : μ (ball x (S / 40)) ≠ ⊤ := measure_ball_lt_top.ne
    have h := ENNReal.toReal_mono (by finiteness) hb
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨p, hpo, hp', le_trans ?_ (measureReal_mono hsub measure_ball_lt_top.ne)⟩
  have hn' : (c.card : ℝ) ≤ N := by exact_mod_cast hn
  have hb' := mul_le_mul_of_nonneg_right hn' (measureReal_nonneg (μ := μ) (s := ball x (S/40)))
  have hpow := pow_le_pow_left₀ dist_nonneg hp'.le 3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hpow hv.le]

/-- Choose increasing derivative budgets as the physical radius tends to
infinity. Each fixed budget is eventually attained at all radii. -/
theorem diagonal_budget {P : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ S in atTop, P n S) :
    ∃ k : ℝ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ S in atTop, P (k S) S := by
  classical
  choose R hR using fun n => eventually_atTop.mp (h n)
  let k := fun S : ℝ => Nat.findGreatest (fun n => R n ≤ S) ⌊S⌋₊
  refine ⟨k, tendsto_atTop.2 ?_, ?_⟩
  · intro n
    filter_upwards [eventually_ge_atTop (n:ℝ), eventually_ge_atTop (R n)] with S h1 h2
    exact Nat.le_findGreatest (Nat.le_floor h1) h2
  · filter_upwards [eventually_ge_atTop (R 0)] with S h0
    exact hR (k S) S (Nat.findGreatest_spec (P := fun n => R n ≤ S) (Nat.zero_le ⌊S⌋₊) h0)


/-- Quantitative consequences of rescaled metric convergence on a single
model annulus. For the measure, require the pullback density and its lower
bound, with change of variables on compact subsets. -/
structure RescaledShell (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (S ε : ℝ)
    (e : ShellChart) : Prop where
  radial : e.Radial (fun x => dist (Φ x) o) S ε
  metric : ∀ u v : E3, 1/2 ≤ ‖u‖ → ‖u‖ ≤ 3 → dist v u ≤ 1 / 10 →
    dist (Φ (e.F v)) (Φ (e.F u)) ≤ (21 / 20) * S * dist v u
  density : ∃ J : E3 → ℝ, ContinuousOn J e.F.source ∧
    (∀ u ∈ e.F.source, 9 / 10 * S ^ 3 ≤ J u) ∧
    ∀ K ⊆ e.F.source, IsCompact K → μ.real ((Φ ∘ e.F) '' K) = ∫ u in K, J u

omit [BorelSpace X] in
/-- In a near-Euclidean shell, a point at radius `s` between `S` and `2S`
automatically meets the test with half the Euclidean constant. -/
theorem RescaledShell.test {Φ : E3 ≃ₜ X} {e : ShellChart} {S ε : ℝ}
    (h : RescaledShell μ Φ o S ε e) (hS : 0 < S) (hε : ε ≤ 1 / 1000)
    {x : E3} (hx : x ∈ e.F.target) (hl : S ≤ dist (Φ x) o) (hu : dist (Φ x) o ≤ 2 * S) :
    (π * 4 / 3 / 2 * (1/20) ^ 3) * dist (Φ x) o ^ 3 ≤
      μ.real (ball (Φ x) (dist (Φ x) o / 20)) := by
  let r := dist (Φ x) o
  let u := e.F.symm x
  let ρ := (9 / 200) * r / S
  have hr : 0 < r := hS.trans_le hl
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1 / 10 := by
    unfold ρ r
    rw [div_le_iff₀ hS]
    linarith
  have hu1 : 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 := by
    obtain ⟨h1,h2⟩ := abs_le.mp ((h.radial x hx).trans hε)
    have hlo : 1 ≤ dist (Φ x) o / S := (le_div_iff₀ hS).mpr (by linarith)
    have hhi : dist (Φ x) o / S ≤ 2 := (div_le_iff₀ hS).mpr hu
    unfold u
    exact ⟨by linarith, by linarith⟩
  have hK : closedBall u ρ ⊆ e.F.source := by
    intro v hv
    have hb := abs_le.mp ((abs_norm_sub_norm_le v u).trans
      (show ‖v - u‖ ≤ 1 / 10 by rw [← dist_eq_norm]; exact (mem_closedBall.mp hv).trans hρ'))
    exact e.source v (by linarith) (by linarith)
  have hsub : (Φ ∘ e.F) '' closedBall u ρ ⊆ ball (Φ x) (r / 20) := by
    rintro _ ⟨v, hv, rfl⟩
    have hh := h.metric u v hu1.1 hu1.2 ((mem_closedBall.mp hv).trans hρ')
    have he : e.F u = x := e.F.right_inv hx
    rw [he] at hh
    have hh' := mul_le_mul_of_nonneg_left (mem_closedBall.mp hv) (by positivity : 0 ≤ (21/20:ℝ) * S)
    have hr' : (21 / 20) * S * ρ = (21 / 20) * (9 / 200) * r := by
      unfold ρ
      field_simp
    apply mem_ball.mpr
    change dist (Φ (e.F v)) (Φ x) < r / 20
    linarith
  obtain ⟨J, hj, hjl, hcv⟩ := h.density
  have hKc := isCompact_closedBall u ρ
  have hlow := setIntegral_mono_on
    (continuousOn_const.integrableOn_compact (μ := volume) hKc)
    ((hj.mono hK).integrableOn_compact hKc) measurableSet_closedBall
    (fun v hv => hjl v (hK hv))
  rw [setIntegral_const, smul_eq_mul, ← hcv _ hK hKc,
    measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal (by positivity)] at hlow
  refine le_trans ?_ (hlow.trans (measureReal_mono hsub measure_ball_lt_top.ne))
  change (π * 4 / 3 / 2 * (1/20) ^ 3) * r ^ 3 ≤ _
  unfold ρ
  field_simp
  norm_num

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem ShellChart.next_radius {Φ : E3 ≃ₜ X} {e : ShellChart} {S ε : ℝ}
    (h : e.Radial (fun x => dist (Φ x) o) S ε) (hS : 0 < S) (hε : ε ≤ 1 / 1000) :
    ∃ x, x ∈ e.F.target ∧ dist (Φ x) o = 2 * S := by
  let b : E3 := EuclideanSpace.single 0 1
  have hb : ‖b‖ = 1 := by simp [b]
  let I : Set ℝ := Icc (19 / 10) (21 / 10)
  have he : ∀ a ∈ I, ‖a • b‖ = a := by
    intro a ha
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ha.1]), hb, mul_one]
  have hi : MapsTo (fun a : ℝ => a • b) I e.F.source :=
    fun a ha => e.source _ (by rw [he a ha]; linarith [ha.1]) (by rw [he a ha]; linarith [ha.2])
  let f := fun a : ℝ => dist (Φ (e.F (a • b))) o
  have hf : ContinuousOn f I :=
    (Φ.continuous.dist (continuous_const (y := o))).comp_continuousOn (e.F.continuousOn.comp
      (by fun_prop : ContinuousOn (fun a : ℝ => a • b) I) hi)
  have hacc : ∀ a ∈ I, |a - f a / S| ≤ 1 / 1000 := by
    intro a ha
    have h0 := (h _ (e.F.map_source (hi ha))).trans hε
    rw [e.F.left_inv (hi ha), he a ha] at h0
    exact h0
  have h1 : f (19/10) ≤ 2 * S := by
    rw [← div_le_iff₀ hS]
    linarith [(abs_le.mp (hacc (19/10) ⟨le_rfl, by norm_num⟩)).1]
  have h2 : 2 * S ≤ f (21/10) := by
    rw [← le_div_iff₀ hS]
    linarith [(abs_le.mp (hacc (21/10) ⟨by norm_num, le_rfl⟩)).2]
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc (by norm_num : (19:ℝ)/10 ≤ 21/10)
    hf (show 2 * S ∈ Icc (f (19/10)) (f (21/10)) from ⟨h1,h2⟩)
  exact ⟨e.F (a • b), e.F.map_source (hi ha), ha'⟩


/-- The error budget used in diagonal selection. -/
def chartError (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) / 1000

theorem chartError_le (n : ℕ) : chartError n ≤ 1 / 1000 := by
  unfold chartError
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (n:ℝ) + 1)).mpr
    (by simp)) (by norm_num)

/-- Local chart input from Proposition 17(a). The predicate `Q` lets one
retain any additional finite-order estimates, such as pullback metric bounds
through order `k`. No chart at a specified center or specified scale is
required until that center passes the metric-ball volume test. -/
def LocalAnnuli (μ : Measure X) (Φ : E3 ≃ₜ X) (o : X) (Q : ℕ → ℝ → ShellChart → Prop) : Prop :=
  ∀ a > (0 : ℝ), ∀ k : ℕ, ∀ᶠ S : ℝ in atTop, ∀ p : E3,
    dist (Φ p) o = S → a * S ^ 3 ≤ μ.real (ball (Φ p) (S / 20)) →
    ∃ e : ShellChart, p ∈ e.F.target ∧ RescaledShell μ Φ o S (chartError k) e ∧ Q k S e

/-- **Proposition 17(b).** A chain with the requested volume constant at
each center, a derivative budget tending to infinity, and simultaneous
eventual band coverage. `Φ` specifies the topological identification only. -/
theorem LocalAnnuli.chain {v η : ℝ} (hv : 0 < v) {N : ℕ} (hN : 0 < N)
    (hc : ShellCover o N)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v))
    {Φ : E3 ≃ₜ X} {Q : ℕ → ℝ → ShellChart → Prop} (ha : LocalAnnuli μ Φ o Q)
    (hη : 0 < η) (hη' : η < π * 4 / 3 / 2 * (1/20) ^ 3) :
    ∃ (A : ShellChain) (k : ℕ → ℕ) (p : ℕ → E3),
      A.r = (fun x => dist (Φ x) o) ∧ Tendsto k atTop atTop ∧
      (∀ j, A.r (p j) = A.S j ∧ η * A.S j ^ 3 ≤ μ.real (ball (Φ (p j)) (A.S j / 20)) ∧
        p j ∈ (A.e j).F.target ∧ p (j+1) ∈ (A.e j).F.target ∧
        RescaledShell μ Φ o (A.S j) (A.ε j) (A.e j) ∧ Q (k j) (A.S j) (A.e j)) ∧
      ∀ᶠ j in atTop, ∀ x, 1 ≤ A.r x / A.S j → A.r x / A.S j ≤ 5 / 2 →
        x ∈ (A.e j).F.target ∧ (3 / 2 ≤ A.r x / A.S j → x ∈ (A.e (j+1)).F.target) := by
  let a := min (v / (8 * N)) η
  have ha0 : 0 < a := lt_min (by positivity) hη
  obtain ⟨k, hk, hh⟩ := diagonal_budget (ha a ha0)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hh
  obtain ⟨R, ⟨hR0,hRT⟩, p₀, hR, _, hp₀⟩ :=
    (((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop T)).and
      (starting_point hv hN hc hvol)).exists
  let S : ℕ → ℝ := fun j => 2 ^ j * dist p₀ o
  have hs₀ : 0 < dist p₀ o := hR0.trans_le hR
  have hs : ∀ j, 0 < S j := fun j => mul_pos (by positivity) hs₀
  have hsucc : ∀ j, S (j+1) = 2 * S j := fun j => by unfold S; ring
  have hlarge : ∀ j, T ≤ S j := by
    intro j
    have hpow : 1 ≤ (2:ℝ) ^ j := one_le_pow₀ (by norm_num)
    unfold S
    exact (hRT.trans hR).trans (le_mul_of_one_le_left hs₀.le hpow)
  let P := fun j => {p : E3 // dist (Φ p) o = S j ∧
    a * S j ^ 3 ≤ μ.real (ball (Φ p) (S j / 20))}
  have hinit : dist (Φ (Φ.symm p₀)) o = S 0 ∧
      a * S 0 ^ 3 ≤ μ.real (ball (Φ (Φ.symm p₀)) (S 0 / 20)) := by
    simp only [S, pow_zero, one_mul, Homeomorph.apply_symm_apply, true_and]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hs₀.le 3)).trans hp₀
  have step : ∀ j, ∀ p : P j, ∃ (e : ShellChart) (q : P (j+1)),
      p.val ∈ e.F.target ∧ q.val ∈ e.F.target ∧
      RescaledShell μ Φ o (S j) (chartError (k (S j))) e ∧ Q (k (S j)) (S j) e := by
    intro j p
    obtain ⟨e, hp, he, hQ⟩ := hT (S j) (hlarge j) p.val p.property.1 p.property.2
    obtain ⟨q, hq, hrq⟩ := ShellChart.next_radius he.radial (hs j) (chartError_le _)
    have htest := he.test (hs j) (chartError_le _) hq (by linarith [hs j]) hrq.le
    rw [hrq, ← hsucc] at htest
    have htest' := (mul_le_mul_of_nonneg_right
      ((min_le_right (v / (8 * N)) η).trans hη'.le) (pow_nonneg (hs (j+1)).le 3)).trans htest
    exact ⟨e, ⟨q, hrq.trans (hsucc j).symm, htest'⟩, hp, hq, he, hQ⟩
  choose e next hstep using step
  let p : ∀ j, P j := Nat.rec (motive := P) ⟨Φ.symm p₀, hinit⟩ next
  have hlim : Tendsto S atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hs₀
  have hE : Tendsto chartError atTop (𝓝 0) := by
    unfold chartError
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (1000 : ℝ)
  let A : ShellChain :=
    { r := fun x => dist (Φ x) o
      continuous_r := Φ.continuous.dist continuous_const
      proper_r := (tendsto_dist_right_cocompact_atTop o).comp Φ.isClosedEmbedding.tendsto_cocompact
      S₀ := dist p₀ o
      hS₀ := hs₀
      e := fun j => e j (p j)
      ε := fun j => chartError (k (S j))
      small := fun _ => chartError_le _
      nonneg := fun _ => by unfold chartError; positivity
      limit := hE.comp (hk.comp hlim)
      radial := fun j => (hstep j (p j)).2.2.1.radial
      bridge := fun j => ⟨(p (j+1)).val, (hstep j (p j)).2.1,
        (hstep (j+1) (p (j+1))).1, (p (j+1)).property.1⟩ }
  refine ⟨A, k ∘ S, fun j => (p j).val, rfl, hk.comp hlim, ?_, A.bands⟩
  intro j
  have hr := (p j).property.1
  have hh' := hstep j (p j)
  refine ⟨hr, ?_, hh'⟩
  have htest := hh'.2.2.1.test (hs j) (chartError_le _) hh'.1 hr.ge (by linarith [hs j])
  rw [hr] at htest
  exact (mul_le_mul_of_nonneg_right hη'.le (pow_nonneg (hs j).le _)).trans htest

end StationaryEnds.RiemannianAppendix
