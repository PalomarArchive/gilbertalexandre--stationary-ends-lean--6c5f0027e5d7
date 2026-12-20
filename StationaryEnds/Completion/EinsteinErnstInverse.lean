module

public import StationaryEnds.Completion.EinsteinErnstGauge

/-!
# Inverse defect and uniqueness for specified potentials

At a fixed point of the symmetry-preserving iteration the inverse defect
satisfies E = h E h and therefore vanishes. Conversely every solution of
the usual coupled metric system is fixed by this iteration. The metric
solution is unique, symmetric and in radial gauge on both scales.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix

/-- Uniform bounds on the nine entries of a matrix, without a choice
of matrix norm. -/
structure Entries (M : Mat3) (a : ℝ) : Prop where
  nn : 0 ≤ a
  le : ∀ i j, |M i j| ≤ a

namespace Entries

variable {M N : Mat3} {a b : ℝ}

theorem mono (h : Entries M a) (hab : a ≤ b) : Entries M b :=
  ⟨h.nn.trans hab, fun i j => (h.le i j).trans hab⟩

theorem one : Entries 1 1 := by
  refine ⟨zero_le_one, fun i j => ?_⟩
  simp only [Matrix.one_apply]
  split <;> norm_num

theorem add (h : Entries M a) (k : Entries N b) : Entries (M+N) (a+b) := by
  refine ⟨add_nonneg h.nn k.nn, fun i j => ?_⟩
  rw [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (h.le i j) (k.le i j))

theorem sub (h : Entries M a) (k : Entries N b) : Entries (M-N) (a+b) := by
  refine ⟨add_nonneg h.nn k.nn, fun i j => ?_⟩
  rw [Matrix.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (h.le i j) (k.le i j))

theorem smul {t c : ℝ} (h : Entries M a) (ht : |t| ≤ c) : Entries (t • M) (c*a) := by
  refine ⟨mul_nonneg ((abs_nonneg _).trans ht) h.nn, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul ht (h.le i j) (abs_nonneg _) ((abs_nonneg _).trans ht)

theorem sum_bound {f : Fin 3 → ℝ} (hf : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ 3*a := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => hf i)).trans_eq (by simp))

theorem mul (h : Entries M a) (k : Entries N b) : Entries (M*N) (3*a*b) := by
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) h.nn) k.nn, fun i j => ?_⟩
  rw [Matrix.mul_apply, mul_assoc]
  exact sum_bound (fun p => by
    rw [abs_mul]
    exact mul_le_mul (h.le i p) (k.le p j) (abs_nonneg _) h.nn)

theorem trace (h : Entries M a) : |M.trace| ≤ 3*a :=
  sum_bound (fun i => h.le i i)

theorem zero_limit {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, Entries M (ε n)) : M = 0 := by
  ext i j
  exact abs_nonpos_iff.mp (ge_of_tendsto' hε (fun n => (h n).le i j))

end Entries

theorem vec_le (y : R3) (i : Fin 3) : |vec y i| ≤ ‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

theorem xx_le (y : R3) : Entries (vecMulVec (vec y) (vec y)) (‖y‖^2) := by
  refine ⟨sq_nonneg _, fun i j => ?_⟩
  rw [vecMulVec_apply, abs_mul, sq]
  exact mul_le_mul (vec_le y i) (vec_le y j) (abs_nonneg _) (norm_nonneg _)

theorem factored_le {A : Mat3} {a z : ℝ} (ha : Entries A a) (hz : |z| ≤ a) (y : R3) :
    Entries (factoredW A z (vec y)) (2*a*‖y‖^2) := by
  rw [factoredW, radXXT, radS_norm]
  refine ((ha.smul (abs_of_nonneg (sq_nonneg _)).le).add ((xx_le y).smul hz)).mono ?_
  exact le_of_eq (by ring)

variable {S : Scale} {δ : ℝ} {V : State} {U : Fields (Fin 2)} {y : R3}

theorem norm_le (hy : y ∈ B) : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le

theorem radius_le (hy : y ∈ B) : ‖y‖^2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (norm_le hy)

theorem W_le (hv : InBall S level δ V) (hy : y ∈ B) :
    Entries (W V y) (2*δ*‖y‖^2) :=
  factored_le ⟨(hv (.inr .z)).nonneg, fun i j => (hv (.inr (.mat i j))).abs_le hy⟩
    ((hv (.inr .z)).abs_le hy) y

theorem h_le (hv : InBall S level δ V) (hy : y ∈ B) :
    Entries (atPoint h V y) (2*δ*‖y‖^2) := by
  rw [h_factored]
  exact factored_le ⟨(hv (.inr .z)).nonneg, fun i j =>
    ((hv (.inr (.mat i j))).radial (show 1 ≤ 2 by decide)).abs_le hy⟩
    (((hv (.inr .z)).radial (show 1 ≤ 2 by decide)).abs_le hy) y

theorem h_uniform (hv : InBall S level δ V) (hy : y ∈ B) :
    Entries (atPoint h V y) (2*δ) :=
  (h_le hv hy).mono (mul_le_of_le_one_right
    (mul_nonneg zero_le_two (hv (.inr .z)).nonneg) (radius_le hy))

theorem corr_le (hv : InBall S level δ V) (hy : y ∈ B) : Entries (atPoint corr V y) δ :=
  ⟨(hv (.inr .z)).nonneg, fun i j => (hv (.inr (.inv i j))).abs_le hy⟩

theorem g_le (hv : InBall S level δ V) (hd : δ ≤ 1/10) (hy : y ∈ B) :
    Entries (atPoint g V y) 2 := by
  rw [at_g]
  exact (Entries.one.add (h_uniform hv hy)).mono (by linarith)

theorem gi_le (hv : InBall S level δ V) (hd : δ ≤ 1/10) (hy : y ∈ B) :
    Entries (atPoint gi V y) 2 := by
  rw [at_gi]
  exact (Entries.one.add ((corr_le hv hy).sub (h_uniform hv hy))).mono (by linarith)

/-- At a fixed point the sandwich update implies an identity for the
inverse defect, contracting entrywise by at least a factor of two. -/
theorem sandwich_inverse (hv : InBall S level δ V) (hd : δ ≤ 1/10)
    (hf : Agree (step U V) V) (hy : y ∈ B) : atPoint g V y * atPoint gi V y = 1 := by
  have he : atPoint sandwich V y = atPoint corr V y := by
    ext i j
    exact hf (.inr (.inv i j)) hy
  rw [at_sandwich] at he
  let M := atPoint h V y
  let E := atPoint g V y * atPoint gi V y - 1
  have h0 : atPoint gi V y - 1 + M = M * atPoint gi V y * M := by
    change atPoint gi V y - 1 + atPoint h V y = _
    rw [show M = atPoint h V y by rfl, he, at_gi]
    abel
  have eq : E = M * E * M := by
    unfold E
    rw [at_g]
    change (1+M) * atPoint gi V y - 1 = M * ((1+M) * atPoint gi V y - 1) * M
    calc
      _ = (1+M) * (atPoint gi V y - 1 + M) - M*M := by noncomm_ring
      _ = _ := by rw [h0]; noncomm_ring
  have ha := h_uniform hv hy
  have hM : Entries M (1/5) := ha.mono (by linarith)
  apply sub_eq_zero.mp
  refine Entries.zero_limit (M := E) (geometric_decay 13) ?_
  intro n
  induction n with
  | zero =>
    exact (((g_le hv hd hy).mul (gi_le hv hd hy)).sub Entries.one).mono (by norm_num)
  | succ n ih =>
    rw [eq]
    exact ((hM.mul ih).mul hM).mono (by rw [pow_succ]; linarith [ih.nn])

/-- The potential pair has been held fixed in the inner problem. -/
structure MetricSolution (U : Fields (Fin 2)) (V : State) : Prop where
  potentials : ∀ i, EqOn (pot i V) (U i) B
  auxiliary : ∀ i, EqOn (system (.inr i) V) (V (.inr i)) B

theorem MetricSolution.inverse (he : MetricSolution U V) (hy : y ∈ B) :
    atPoint g V y * atPoint gi V y = 1 := by
  rw [inverse_iff]
  ext i j
  exact he.auxiliary (.inv i j) hy

theorem MetricSolution.invD (he : MetricSolution U V) (hy : y ∈ B) :
    Ernst.invD V y = (1 + 4 * s V y * p V y)⁻¹ :=
  (reciprocal_iff V y).mpr (he.auxiliary .recip hy)

theorem MetricSolution.of_step (hv : InBall S level δ V) (hd : δ ≤ 1/10)
    (hf : Agree (step U V) V) : MetricSolution U V := by
  refine ⟨fun i => (hf (.inl i)).symm, ?_⟩
  intro i y hy
  cases i with
  | inv i j =>
    have he := (inverse_iff V y).mp (sandwich_inverse hv hd hf hy)
    exact congrArg (fun M : Mat3 => M i j) he
  | mat i j => exact hf (.inr (.mat i j)) hy
  | z => exact hf (.inr .z) hy
  | recip => exact hf (.inr .recip) hy

theorem MetricSolution.to_step (he : MetricSolution U V) : Agree (step U V) V := by
  intro i y hy
  cases i with
  | inl i => exact (he.potentials i hy).symm
  | inr i =>
    cases i with
    | inv i j =>
      have hg := he.inverse hy
      have hi := mul_eq_one_comm.mp hg
      have ha : atPoint h V y = atPoint g V y - 1 := by rw [at_g]; abel
      have hb : atPoint sandwich V y = atPoint corr V y := by
        rw [at_sandwich, ha, sub_mul, hg, one_mul, sub_mul, one_mul, mul_sub, hi, mul_one,
          at_g, at_gi]
        abel
      exact congrArg (fun M : Mat3 => M i j) hb
    | mat i j => exact he.auxiliary (.mat i j) hy
    | z => exact he.auxiliary .z hy
    | recip => exact he.auxiliary .recip hy

/-- Simultaneous existence and uniqueness of the metric for given potentials
on either function scale. The radius works for every smaller ball as well. -/
theorem metric_radius :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/10 ∧ ∀ S : Scale, ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      ∀ U : Fields (Fin 2), (∀ i, Bound S 2 δ (U i)) →
      ∃ V, InBall S level δ V ∧ MetricSolution U V ∧ Gauge V ∧
        ∀ V', InBall S level δ V' → MetricSolution U V' → Agree V' V := by
  obtain ⟨K,hK,he⟩ := common_estimate (ord := fun _ => 1) inner_est
  obtain ⟨R,H,h⟩ := choose_radius (P := 1) le_rfl hK
  refine ⟨min R (1/10), lt_min h.pos (by norm_num), min_le_right _ _, ?_⟩
  intro S δ hδ hle U hu
  obtain ⟨hr,hd⟩ := le_min_iff.mp hle
  have hk : K*δ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hr hK).trans (by simpa only [one_mul] using h.contracts)
  obtain ⟨V,hv,hf,hg,hq⟩ := step_fixed hδ (hr.trans h.le) he hk hu
  exact ⟨V,hv,MetricSolution.of_step hv hd hf,hg,fun W hw he' => hq W hw he'.to_step⟩

theorem matter_radius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : Scale, ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      ∀ V, InBall S level δ V → ∀ y ∈ B, |PiE V y| ≤ δ ∧ Entries (atPoint H V y) δ := by
  obtain ⟨C,hC⟩ := pi_est
  obtain ⟨D,hD,he⟩ := common_estimate (ord := fun _ => 1)
    (Φ := fun i : Fin 3 × Fin 3 => H i.1 i.2) (fun i => H_est i.1 i.2)
  obtain ⟨ε,T,h⟩ := choose_radius (P := 1) le_rfl (add_nonneg hC.nn hD)
  refine ⟨ε,h.pos, ?_⟩
  intro S δ hd hle V hv y hy
  have hk : (C+D)*δ ≤ 1/2 := (mul_le_mul_of_nonneg_left hle (add_nonneg hC.nn hD)).trans
    (by simpa only [one_mul] using h.contracts)
  have hm : ∀ K, K ≤ C+D → K*δ^2 ≤ δ := by
    intro K hK
    have h1 := (mul_le_mul_of_nonneg_right hK hd.le).trans hk
    linarith [mul_le_mul_of_nonneg_right h1 hd.le]
  refine ⟨((hC.size S δ hd (hle.trans h.le) V hv).mono
    (hm _ (le_add_of_nonneg_right hD))).abs_le hy, hd.le, fun i j => ?_⟩
  exact (((he (i,j)).size S δ hd (hle.trans h.le) V hv).mono
    (hm _ (le_add_of_nonneg_left hC.nn))).abs_le hy

end Ernst

end StationaryEnds.Completion.Coupled
