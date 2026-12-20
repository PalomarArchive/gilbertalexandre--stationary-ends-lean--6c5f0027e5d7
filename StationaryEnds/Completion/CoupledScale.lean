module

public import StationaryEnds.Completion.FiniteHolder

/-!
# Two scales for the coupled Einstein–Ernst equations

The component calculus keeps the finite Hölder bounds and the nested-ball
bounds together. Constants in product, derivative and radial estimates are
independent of the nested-ball parameter.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


/-- The same metric equations are evaluated at two regularities.
The nested norm parameter never enters the polynomial estimates. -/
inductive Scale where
  | finite {μ : ℝ} (lo : 0 < μ) (hi : μ < 1)
  | nested {μ D : ℝ} (lo : 0 < μ) (hi : μ < 1) (hD : 1 ≤ D)

namespace Scale

noncomputable def exponent : Scale → ℝ
  | @finite μ _ _ => μ
  | @nested μ _ _ _ _ => μ

theorem pos (s : Scale) : 0 < s.exponent := by
  cases s <;> simp only [exponent] <;> assumption

theorem lt (s : Scale) : s.exponent < 1 := by
  cases s <;> simp only [exponent] <;> assumption

noncomputable def order (s : Scale) (j : ℕ) : WithTop ℕ∞ :=
  match s with
  | finite _ _ => j
  | nested _ _ _ => (⊤ : ℕ∞)

noncomputable def size (s : Scale) (j : ℕ) (u : Scalar) : ℝ≥0∞ :=
  match s with
  | @finite μ _ _ => cjNorm μ j B u
  | @nested μ D _ _ _ => xNorm μ j D u

variable {s : Scale} {j : ℕ} {u v : Scalar}

theorem finite_le (s : Scale) (j : ℕ) (u : Scalar) :
    cjNorm s.exponent j B u ≤ s.size j u := by
  cases s with
  | finite _ _ => exact le_rfl
  | nested _ _ _ => exact cjNorm_ball_le_xNorm

theorem size_congr (s : Scale) (j : ℕ) (h : EqOn u v B) : s.size j u = s.size j v := by
  cases s with
  | finite _ _ => exact cjNorm_congr isOpen_ball subset_rfl h
  | nested _ _ _ => exact xNorm_congr h

theorem size_mono (s : Scale) {k : ℕ} (h : j ≤ k) (u : Scalar) :
    s.size j u ≤ s.size k u := by
  cases s with
  | finite _ _ => exact cjNorm_mono_j h
  | nested _ _ _ => exact xNorm_mono_j h

theorem order_mono (s : Scale) {k : ℕ} (h : j ≤ k) : s.order j ≤ s.order k := by
  cases s with
  | finite _ _ => exact Nat.cast_le.mpr h
  | nested _ _ _ => exact le_rfl

theorem size_zero (s : Scale) (j : ℕ) : s.size j (fun _ => 0) = 0 := by
  cases s with
  | finite _ _ => exact cjNorm_zero
  | nested _ _ _ => exact xNorm_zero

theorem regular (s : Scale) (j : ℕ) : (j : WithTop ℕ∞) ≤ s.order j := by
  cases s with
  | finite _ _ => exact le_rfl
  | nested _ _ _ => simp [order]

theorem eq_of_zero (h : s.size j (u-v) = 0) : EqOn u v B :=
  eqOn_of_cjNorm_sub_eq_zero (μ := s.exponent) (j := j)
    (le_antisymm ((s.finite_le j _).trans h.le) zero_le)

theorem sub_comm (hu : ContDiffOn ℝ (s.order j) u B) (hv : ContDiffOn ℝ (s.order j) v B) :
    s.size j (u-v) = s.size j (v-u) := by
  cases s with
  | finite _ _ => exact cj_sub_comm hu hv
  | nested _ _ _ => exact xNorm_sub_comm hu hv

theorem complete {g : ℕ → Scalar} (hg : ∀ n, ContDiffOn ℝ (s.order j) (g n) B)
    {ε : ℕ → ℝ} (hε0 : ∀ N, 0 ≤ ε N) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ N k m, N ≤ k → N ≤ m → s.size j (g k - g m) ≤ ENNReal.ofReal (ε N)) :
    ∃ v : Scalar, ContDiffOn ℝ (s.order j) v B ∧
      ∀ N k, N ≤ k → s.size j (g k - v) ≤ ENNReal.ofReal (2 * ε N) := by
  cases s with
  | finite _ _ => exact cj_complete hg hε0 hε hc
  | nested _ _ hD => exact xNorm_complete (zero_lt_one.trans_le hD) hg hε0 hε hc

end Scale

/-- A scalar component in a specified norm ball. -/
structure Bound (s : Scale) (j : ℕ) (A : ℝ) (u : Scalar) : Prop where
  nonneg : 0 ≤ A
  regular : ContDiffOn ℝ (s.order j) u B
  size : s.size j u ≤ ENNReal.ofReal A

namespace Bound

variable {s : Scale} {j : ℕ} {u v : Scalar} {A C : ℝ}

theorem finite (hu : Bound s j A u) : cjNorm s.exponent j B u ≤ ENNReal.ofReal A :=
  (s.finite_le _ _).trans hu.size

theorem contDiff (hu : Bound s j A u) : ContDiffOn ℝ j u B :=
  hu.regular.of_le (s.regular j)

theorem cont (hu : Bound s j A u) : ContinuousOn u B := hu.regular.continuousOn

theorem abs_le (hu : Bound s j A u) {x : R3} (hx : x ∈ B) : |u x| ≤ A :=
  abs_le_of_supN_le hx hu.nonneg
    (supN_le_c0N.trans ((c0N_le_cjNorm (l := []) (by simp)).trans hu.finite))

theorem mono (hu : Bound s j A u) (h : A ≤ C) : Bound s j C u :=
  ⟨hu.nonneg.trans h, hu.regular, hu.size.trans (ENNReal.ofReal_le_ofReal h)⟩

theorem lower (hu : Bound s j A u) {k : ℕ} (h : k ≤ j) : Bound s k A u :=
  ⟨hu.nonneg, hu.regular.of_le (s.order_mono h), (s.size_mono h _).trans hu.size⟩

theorem congr (hu : Bound s j A u) (he : EqOn v u B) : Bound s j A v :=
  ⟨hu.nonneg, hu.regular.congr he, (s.size_congr j he).le.trans hu.size⟩

theorem zero (s : Scale) (j : ℕ) : Bound s j 0 (fun _ => 0) :=
  ⟨le_rfl, contDiffOn_const, (s.size_zero j).le.trans zero_le⟩

theorem add (hu : Bound s j A u) (hv : Bound s j C v) : Bound s j (A+C) (u+v) := by
  refine ⟨add_nonneg hu.nonneg hv.nonneg, hu.regular.add hv.regular, ?_⟩
  rw [ENNReal.ofReal_add hu.nonneg hv.nonneg]
  refine le_trans ?_ (add_le_add hu.size hv.size)
  cases s with
  | finite _ _ => exact cj_add hu.contDiff hv.contDiff
  | nested _ _ _ => exact xNorm_add_le hu.regular hv.regular

theorem sub (hu : Bound s j A u) (hv : Bound s j C v) : Bound s j (A+C) (u-v) := by
  refine ⟨add_nonneg hu.nonneg hv.nonneg, hu.regular.sub hv.regular, ?_⟩
  rw [ENNReal.ofReal_add hu.nonneg hv.nonneg]
  refine le_trans ?_ (add_le_add hu.size hv.size)
  cases s with
  | finite _ _ => exact cj_sub hu.contDiff hv.contDiff
  | nested _ _ _ => exact xNorm_sub_le hu.regular hv.regular

theorem mul (hu : Bound s j A u) (hv : Bound s j C v) :
    Bound s j (8 * 2^j * A * C) (u*v) := by
  have ha := hu.nonneg; have hc := hv.nonneg
  refine ⟨by positivity, hu.regular.mul hv.regular, ?_⟩
  cases s with
  | nested _ _ hD =>
    exact xNorm_mul_le (zero_lt_one.trans_le hD) ha hc hu.regular hv.regular
      hu.size hv.size
  | @finite μ lo hi =>
    refine (cj_mul (μ := μ) hu.contDiff hv.contDiff).trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' hu.finite hv.finite)).trans ?_
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ (2:ℝ)^j * (A*C) := by positivity
    nlinarith

theorem deriv (hu : Bound s (j+1) A u) (a : Fin 3) :
    Bound s j A (dd a u) := by
  cases s with
  | finite _ _ => exact ⟨hu.nonneg, regular_dd hu.contDiff a, (cj_dd a).trans hu.size⟩
  | nested _ _ _ =>
    exact ⟨hu.nonneg, contDiffOn_dd isOpen_ball hu.regular a, (xNorm_dd_le hu.regular a).trans hu.size⟩

theorem radial (hu : Bound s 1 A u) {c : ℕ} (hc : 1 ≤ c) :
    Bound s 1 A (radAvg c u) := by
  cases s with
  | finite lo hi =>
    have h : ContDiffOn ℝ 1 u B := hu.regular
    exact ⟨hu.nonneg, regular_rad lo hi h (hu.finite.trans_lt ENNReal.ofReal_lt_top).ne hc,
      (cj_rad lo.le h hc).trans hu.size⟩
  | nested lo _ _ =>
    exact ⟨hu.nonneg, (radAvg_smooth hu.regular hc).1,
      (xNorm_radAvg_le lo.le hc hu.regular).trans hu.size⟩

theorem coord (s : Scale) (j : ℕ) (a : Fin 3) : Bound s j 3 (cproj a) := by
  refine ⟨by norm_num, (cproj a).contDiff.contDiffOn, ?_⟩
  norm_num
  cases s with
  | finite lo hi =>
    exact (cjNorm_mono j ball_subset_closedBall).trans (cjNorm_cproj_le lo.le hi.le le_rfl a j)
  | nested lo hi hD => exact xNorm_coord_le lo.le hi.le hD a j

theorem const (s : Scale) (j : ℕ) (c : ℝ) : Bound s j |c| (fun _ => c) := by
  have h (μ : ℝ) (S : Set R3) : cjNorm μ j S (fun _ => c) ≤ ENNReal.ofReal |c| := by
    refine cjNorm_le fun l _ => ?_
    by_cases hl : l = []
    · simp [hl, c0N, supN, holN]
    · rw [ddl_const_of_ne_nil c hl, c0N_zero]
      exact zero_le
  refine ⟨abs_nonneg _, contDiffOn_const, ?_⟩
  cases s with
  | finite _ _ => exact h _ _
  | @nested μ D _ _ _ =>
    refine xNorm_le fun ρ hρ n => ?_
    cases n with
    | zero =>
      rw [wgt_zero, ENNReal.ofReal_one, one_mul, Mn_zero_eq]
      exact h _ _
    | succ n =>
      have hz : Mn μ (n+1) j (fun _ => c) ρ = 0 :=
        le_antisymm (Mn_le fun l hl => by
          rw [ddl_const_of_ne_nil c (by intro e; simp [e] at hl), cjNorm_zero]) zero_le
      rw [hz, mul_zero]
      exact zero_le

end Bound

theorem Bound.deriv_sub {s : Scale} {j : ℕ} {u v : Scalar} {A C : ℝ}
    (hu : Bound s (j+1) A u) (hv : Bound s (j+1) A v) (hd : Bound s (j+1) C (u-v))
    (a : Fin 3) : Bound s j C (dd a u - dd a v) :=
  (hd.deriv a).congr (ddl_sub hu.contDiff hv.contDiff [a] (by simp)).symm

theorem Bound.radial_sub {s : Scale} {u v : Scalar} {A C : ℝ}
    (hu : Bound s 1 A u) (hv : Bound s 1 A v) (hd : Bound s 1 C (u-v)) {c : ℕ} (hc : 1 ≤ c) :
    Bound s 1 C (radAvg c u - radAvg c v) :=
  (hd.radial hc).congr (fun _ hx => (radAvg_sub hu.cont hv.cont hx).symm)

variable {ι : Type}

/-- Radius in the product of the spaces selected by the derivative orders L. -/
def InBall (s : Scale) (L : ι → ℕ) (δ : ℝ) (U : Fields ι) : Prop :=
  ∀ i, Bound s (L i) δ (U i)

namespace InBall

variable {s : Scale} {L : ι → ℕ} {δ r : ℝ} {U V : Fields ι}

theorem zero (s : Scale) (L : ι → ℕ) (hδ : 0 ≤ δ) : InBall s L δ 0 :=
  fun _ => (Bound.zero _ _).mono hδ

theorem mono (hU : InBall s L δ U) (h : δ ≤ r) : InBall s L r U :=
  fun i => (hU i).mono h

theorem sub (hU : InBall s L δ U) (hV : InBall s L r V) : InBall s L (δ+r) (U-V) :=
  fun i => (hU i).sub (hV i)

theorem add (hU : InBall s L δ U) (hV : InBall s L r V) : InBall s L (δ+r) (U+V) :=
  fun i => (hU i).add (hV i)

theorem finite (hU : InBall s L δ U) : InBall (.finite s.pos s.lt) L δ U :=
  fun i => ⟨(hU i).nonneg, (hU i).contDiff, (hU i).finite⟩

theorem reverse (hU : InBall s L δ U) (hV : InBall s L δ V) (hd : InBall s L r (U-V)) :
    InBall s L r (V-U) := fun i => by
  refine ⟨(hd i).nonneg, (hV i).regular.sub (hU i).regular, ?_⟩
  exact (Scale.sub_comm (hV i).regular (hU i).regular).le.trans (hd i).size

end InBall

end StationaryEnds.Completion.Coupled
