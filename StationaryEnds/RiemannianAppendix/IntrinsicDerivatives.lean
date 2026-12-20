module

public import StationaryEnds.Completeness.LapseDecay
public import StationaryEnds.RiemannianAppendix.HigherBochner
public import StationaryEnds.RiemannianAppendix.FrameCutoff

/-!
# All orders of intrinsic derivative decay for the stationary potentials

Each induction step applies the horizontal interior estimate on a ball
whose radius is one fourth the distance to the fixed origin. The
constants depend only on the already estimated ranks.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open MeasureTheory Completeness Completion.Coupled.Ernst

variable {g : E3 → Bil3} (C : MetricConnection g)
    {z : State} {v w : E3 → ℝ} {n : ℕ} {M r : ℝ}

theorem L_initial (ho : Orbit g v w z) (hz : regular g z) :
    L C (E C v w 0) z = 2 * C.laplace (C.ernstEnergy v w) z.1 := by
  have hs (y : State) (h : Orbit g v w y) :=
    C.ernstEnergy_smooth h.here.norm h.here.potential h.here.lapse
  rw [← L_base C (hs z ho) hz,
    ← L_scale C 2 (smooth_base (z:=z) (hs z ho))]
  refine L_congr C ?_ ?_ hz ?_
  · exact ho.near.mono fun _ h => smooth_E C h 0
  · exact ho.near.mono fun y h => contDiffAt_const.mul (smooth_base (hs y h))
  · exact Eventually.of_forall fun _ => E_zero C v w

theorem initial_inequality (ho : Orbit g v w z) (hz : regular g z) (r : ℝ) :
    1/3 * (scaled C v w r 0 z)^2 ≤ r^2 * L C (scaled C v w r 0) z := by
  rw [L_scaled C ho, L_initial C ho hz,scaled,E_zero C v w hz]
  linarith only [mul_le_mul_of_nonneg_left (bochner_frame C ho hz) (show 0 ≤ r^4 by positivity)]

/-- Uniform one-step estimate, including rank zero when there are no
lower derivatives to bound. -/
theorem test_exists (v w : E3 → ℝ) (n : ℕ) (hm : 1 ≤ M) :
    ∃ (T : ℝ → Field) (c d : ℝ), 0 < c ∧ 0 ≤ d ∧
      ∀ ⦃r z⦄, Good C v w n M r z →
        ContDiffAt ℝ ∞ (T r) z ∧ (size C v w r n z)^2 ≤ T r z ∧
        c*(T r z)^2 ≤ r^2*L C (T r) z + d := by
  cases n with
  | zero =>
    refine ⟨fun r => scaled C v w r 0, 1/3, 0, by norm_num, le_rfl, ?_⟩
    intro r z h
    exact ⟨smooth_scaled C h.orbit r 0, (size_sq C v w r 0 z).le,
      (initial_inequality C h.orbit h.frame r).trans_eq (add_zero _).symm⟩
  | succ n =>
    obtain ⟨c,d,hc,hd,hb⟩ := higher_bochner C v w n hm
    exact ⟨test C v w n M,c,d,hc,hd,fun r z h =>
      ⟨smooth_test C h.orbit n M r,test_bound C v w n M r z,hb h⟩⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
    {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}

theorem interior_size (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (v w : E3 → ℝ) (n : ℕ) (hm : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃r : ℝ⦄ ⦃x : E3⦄ ⦃W : Frame⦄, 0 < r →
      OrthonormalAt (g x) W →
      (∀ z ∈ frames g (domain Φ x r), Good C v w n M r z) →
      size C v w r n (x,W) ≤ K := by
  obtain ⟨T,c,d,hc,hd,ht⟩ := test_exists C v w n hm
  refine ⟨Real.sqrt (calabiBound c d),Real.sqrt_nonneg _,?_⟩
  intro r x W hr hw hg
  have hn (y : E3) (hy : y ∈ domain Φ x r) : ∀ u, 0 ≤ C.ricci y u := by
    obtain ⟨V,hV⟩ := C.exists_orthonormal y
    exact C.ricci_nonneg (hg (y,V) ⟨hy,hV⟩).orbit.here
  have hb := interior_estimate C (f:=T r) h ha hr hc hd hn
    (fun _ hz => (ht (hg _ hz)).1)
    (fun _ hz => (sq_nonneg _).trans (ht (hg _ hz)).2.1)
    (fun _ hz => (ht (hg _ hz)).2.2) hw
  have hx : (x,W) ∈ frames g (domain Φ x r) := ⟨by simp [domain,hr.le],hw⟩
  exact Real.le_sqrt_of_sq_le ((ht (hg _ hx)).2.1.trans hb)

theorem Good.reduce {C : MetricConnection g} {s : ℝ} (h : Good C v w n M r z)
    (hs : 0 ≤ s) (hle : s ≤ r) :
    Good C v w n M s z := by
  refine ⟨h.orbit,h.frame,hs,?_⟩
  intro j hj
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hle (j+1))
    (Real.sqrt_nonneg _)).trans (h.lower j hj)

theorem derivative_decay (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (o : X) (ho : ∀ᶠ y in cocompact E3, StationaryAt (chartMetric g) v w y) (n : ℕ) :
    ∃ M R : ℝ, 1 ≤ M ∧ 1 ≤ R ∧ ∀ z : State, R ≤ dist (Φ z.1) o →
      regular g z → Good C v w n M (dist (Φ z.1) o) z := by
  induction n with
  | zero =>
    obtain ⟨D,hD,h'⟩ := far_from Φ o ho
    refine ⟨1,D+1,le_rfl,by linarith,?_⟩
    intro z hz hreg
    refine ⟨?_,hreg,dist_nonneg,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    have ht : D < dist (Φ z.1) o := by linarith
    exact ((Φ.continuous.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds ht)).mono fun y hy => h' y (le_of_lt hy)
  | succ n ih =>
    obtain ⟨M,R,hm,hr,hg⟩ := ih
    obtain ⟨K,_,hk'⟩ := interior_size C h ha v w n hm
    refine ⟨max M (4^(n+1)*K),4*R, hm.trans (le_max_left _ _),by linarith,?_⟩
    intro z hz hreg
    have h₀ := hg z (by linarith) hreg
    refine ⟨h₀.orbit,hreg,dist_nonneg,?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|he
    · exact (h₀.lower j hl).trans (le_max_left _ _)
    subst j
    apply le_trans _ (le_max_right _ _)
    let r := dist (Φ z.1) o / 4
    have hp : 0 < r := by unfold r; linarith
    have h₁ : size C v w r n z ≤ K := by
      apply hk' hp hreg
      intro u hu
      have hd : dist (Φ u.1) (Φ z.1) ≤ dist (Φ z.1) o / 4 := hu.1
      have hh := dist_triangle (Φ z.1) (Φ u.1) o
      rw [dist_comm (Φ z.1) (Φ u.1)] at hh
      exact (hg u (by linarith) hu.2).reduce hp.le (by unfold r; linarith)
    rw [size,show dist (Φ z.1) o = 4*r by unfold r; ring,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)

end StationaryEnds.RiemannianAppendix.MetricConnection.Horizontal
