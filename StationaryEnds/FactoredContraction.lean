module

public import StationaryEnds.HarmonicSeries

/-!
# Banach contractions of Sections 3–5: eikonal radius, conformal origin shift, and prescribed
moments

This module builds the analytic layer on top of the quotient-binomial algebras `XSpace p`:

* **Nonlinearities in `X_p`.** Neumann inversion `(1 + u)⁻¹ = Σ (-u)ᵏ` for `‖u‖ < 1`, the
  exponential `expX κ = Σ κᵏ / k!` with `evalX (expX κ) = exp (evalX κ)`, quadratic and Lipschitz
  bounds on `expX κ - 1 - κ`, and inversion of `3 × 3` matrices near the identity over `X₁`.
* **Lemma 6 (`lem:radius`).** The rescaled eikonal equation
  `(E - 1) κ = 1 - Q - B·∇κ + (e^κ - 1 - κ) - ¼ Ω |dκ|²_h` is solved by a Banach contraction with
  constant `1/2` on a closed ball of zero-constant series in `X₁`; the fixed point is real
  analytic, vanishes at `0` with prescribed differential, and solves the genuine eikonal PDE
  `|d(e^κ Ω)|²_{e^{2κ} h} = 4 e^κ Ω` on the open quarter-cube.
* **Lemma 7 (`lem:conformal`).** The conformal variation identity
  `Ṗₙ = -½ κ Pₙ - aₙ dκ Pₙ₋₁` of the Geroch–Hansen recursion in a differential algebra, and its
  integrated consequences at `i`.
* **Proposition 11 (`prop:construction`), outer contraction.** For any nonlinearity `ℱ` with the
  cubic size and quadratic Lipschitz bounds of Lemma 10, `U ↦ U⁰ + 𝓛 ℱ(U)` contracts a ball in
  `X₂ × X₂`; the fixed point keeps the STF jets of the harmonic seed and solves `Δ U = ℱ(U)`.
-/

@[expose] public section

namespace StationaryEnds

open XSpace

open scoped BigOperators

/-! ### Evaluation as a continuous ring homomorphism -/

section Evaluation

variable {p : ℕ}

/-- Evaluation at a point of the closed quarter-cube is a ring homomorphism `X_p → ℝ`. -/
noncomputable def evalRingHom (p : ℕ) (x : Fin 3 → ℝ) (hx : InBox x) : XSpace p →+* ℝ where
  toFun f := evalX f x
  map_one' := evalX_one x
  map_mul' f g := evalX_mul f g hx
  map_zero' := map_zero (evalL p x hx)
  map_add' f g := evalX_add f g hx

@[simp] theorem evalRingHom_apply {x : Fin 3 → ℝ} (hx : InBox x) (f : XSpace p) :
    evalRingHom p x hx f = evalX f x := rfl

theorem evalX_pow (f : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) (n : ℕ) :
    evalX (f ^ n) x = evalX f x ^ n :=
  map_pow (evalRingHom p x hx) f n

theorem evalX_sub (f g : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (f - g) x = evalX f x - evalX g x :=
  map_sub (evalRingHom p x hx) f g

theorem evalX_neg (f : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) : evalX (-f) x = -evalX f x :=
  map_neg (evalRingHom p x hx) f

theorem evalX_sum {ι : Type*} (s : Finset ι) (f : ι → XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (∑ i ∈ s, f i) x = ∑ i ∈ s, evalX (f i) x :=
  map_sum (evalRingHom p x hx) f s

theorem evalX_incl {q : ℕ} (hpq : p ≤ q) (f : XSpace q) (x : Fin 3 → ℝ) :
    evalX (incl hpq f) x = evalX f x := by
  simp only [evalX, coeff_incl]

theorem inBox_zero : InBox (0 : Fin 3 → ℝ) := fun i => by simp

@[simp] theorem evalX_zero_elem (x : Fin 3 → ℝ) : evalX (0 : XSpace p) x = 0 := by
  simp [evalX]

theorem mono_zero_point (m : QIdx) (hm : m ≠ 0) : mono 0 m = 0 := by
  obtain ⟨α, j⟩ := m
  by_cases hα : α = 0
  · subst hα
    have hj : j ≠ 0 := fun h => hm (by rw [h]; rfl)
    simp [mono, radS, hj]
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra h
      exact hα (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    simp only [mono]
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
    simp [hi]

/-- At the origin a series evaluates to its constant coefficient. -/
theorem evalX_zero_point (f : XSpace p) : evalX f 0 = coeff f 0 := by
  rw [evalX, tsum_eq_single 0 (fun m hm => by rw [mono_zero_point m hm, mul_zero]), mono_zero,
    mul_one]

end Evaluation

/-! ### Neumann inversion `(1 + u)⁻¹` in `X_p` -/

section Neumann

variable {p : ℕ}

/-- The Neumann series `Σ (-u)ᵏ`, the inverse of `1 + u` when `‖u‖ < 1`. -/
noncomputable def invOnePlus (u : XSpace p) : XSpace p := ∑' k : ℕ, (-u) ^ k

theorem one_add_mul_invOnePlus {u : XSpace p} (hu : ‖u‖ < 1) : (1 + u) * invOnePlus u = 1 := by
  have h := mul_neg_geom_series (-u) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at h

theorem invOnePlus_mul_one_add {u : XSpace p} (hu : ‖u‖ < 1) : invOnePlus u * (1 + u) = 1 := by
  rw [mul_comm, one_add_mul_invOnePlus hu]

theorem invOnePlus_eq_ringInverse {u : XSpace p} (hu : ‖u‖ < 1) :
    invOnePlus u = Ring.inverse (1 + u) := by
  have h := geom_series_eq_inverse (-u) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at h

theorem isUnit_one_add {u : XSpace p} (hu : ‖u‖ < 1) : IsUnit (1 + u) :=
  IsUnit.of_mul_eq_one _ (one_add_mul_invOnePlus hu)

/-- `‖(1 + u)⁻¹‖ ≤ (1 - ‖u‖)⁻¹`. -/
theorem norm_invOnePlus_le {u : XSpace p} (hu : ‖u‖ < 1) : ‖invOnePlus u‖ ≤ (1 - ‖u‖)⁻¹ := by
  have h := tsum_geometric_le_of_norm_lt_one (-u) (by rwa [norm_neg])
  rw [norm_one, sub_self, zero_add, norm_neg] at h
  exact h

/-- `‖(1 + u)⁻¹ - 1‖ ≤ ‖u‖ / (1 - ‖u‖)`. -/
theorem norm_invOnePlus_sub_one_le {u : XSpace p} (hu : ‖u‖ < 1) :
    ‖invOnePlus u - 1‖ ≤ ‖u‖ * (1 - ‖u‖)⁻¹ := by
  have e : invOnePlus u - 1 = -(u * invOnePlus u) := by
    have h := one_add_mul_invOnePlus hu
    linear_combination h
  rw [e, norm_neg]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_invOnePlus_le hu) (norm_nonneg _))

/-- **Local Lipschitz bound** `‖(1 + u)⁻¹ - (1 + v)⁻¹‖ ≤ (1 - ‖u‖)⁻¹ (1 - ‖v‖)⁻¹ ‖u - v‖`. -/
theorem norm_invOnePlus_sub_le {u v : XSpace p} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖invOnePlus u - invOnePlus v‖ ≤ (1 - ‖u‖)⁻¹ * (1 - ‖v‖)⁻¹ * ‖u - v‖ := by
  have e : invOnePlus u - invOnePlus v = invOnePlus u * (v - u) * invOnePlus v := by
    have h1 := invOnePlus_mul_one_add hu
    have h2 := one_add_mul_invOnePlus hv
    linear_combination (-(invOnePlus u)) * h2 + (invOnePlus v) * h1
  rw [e, norm_sub_rev u v]
  calc ‖invOnePlus u * (v - u) * invOnePlus v‖
      ≤ ‖invOnePlus u‖ * ‖v - u‖ * ‖invOnePlus v‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 - ‖u‖)⁻¹ * ‖v - u‖ * (1 - ‖v‖)⁻¹ := by
        gcongr
        · exact norm_invOnePlus_le hu
        · exact norm_invOnePlus_le hv
    _ = (1 - ‖u‖)⁻¹ * (1 - ‖v‖)⁻¹ * ‖v - u‖ := by ring

/-- **Evaluation of the inverse**: `evalX ((1 + u)⁻¹) x = (1 + evalX u x)⁻¹` on the closed cube. -/
theorem evalX_invOnePlus {u : XSpace p} (hu : ‖u‖ < 1) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (invOnePlus u) x = (1 + evalX u x)⁻¹ := by
  have h := congrArg (evalRingHom p x hx) (one_add_mul_invOnePlus hu)
  simp only [map_mul, map_add, map_one, evalRingHom_apply] at h
  exact eq_inv_of_mul_eq_one_right h

end Neumann

/-! ### The exponential in `X_p` -/

section Exponential

variable {p : ℕ}

/-- The Taylor coefficient `1 / k!`. -/
noncomputable def expCoeff (k : ℕ) : ℝ := (k.factorial : ℝ)⁻¹

theorem expCoeff_nonneg (k : ℕ) : 0 ≤ expCoeff k := by unfold expCoeff; positivity

/-- The exponential `expX κ = Σ κᵏ / k!` of the Banach algebra `X_p`. -/
noncomputable def expX (κ : XSpace p) : XSpace p := NormedSpace.exp κ

theorem expX_eq_tsum (κ : XSpace p) : expX κ = ∑' k : ℕ, expCoeff k • κ ^ k := by
  rw [expX, NormedSpace.exp_eq_tsum ℝ]
  rfl

theorem summable_expSeries {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) : Summable fun k : ℕ => expCoeff k • a ^ k :=
  NormedSpace.expSeries_summable' (𝕂 := ℝ) a

theorem summable_norm_expSeries {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (a : A) :
    Summable fun k : ℕ => ‖expCoeff k • a ^ k‖ :=
  NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) a

theorem real_exp_eq_tsum (y : ℝ) : Real.exp y = ∑' k : ℕ, expCoeff k * y ^ k := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  rfl

theorem summable_real_exp (y : ℝ) : Summable fun k : ℕ => expCoeff k * y ^ k :=
  summable_expSeries y

/-- **Evaluation of the exponential**: `evalX (expX κ) x = exp (evalX κ x)`. -/
theorem evalX_expX (κ : XSpace p) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (expX κ) x = Real.exp (evalX κ x) := by
  rw [expX_eq_tsum, ← evalL_apply hx, ContinuousLinearMap.map_tsum _ (summable_expSeries κ),
    real_exp_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [map_smul, evalL_apply, evalX_pow κ hx, smul_eq_mul]

/-- Tail decomposition `Σ_{k ≥ N} aᵏ / k!` of the exponential series. -/
theorem exp_tail_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a : A)
    (N : ℕ) : NormedSpace.exp a - ∑ k ∈ Finset.range N, expCoeff k • a ^ k =
      ∑' k : ℕ, expCoeff (k + N) • a ^ (k + N) := by
  have h := (summable_expSeries a).sum_add_tsum_nat_add N
  have e : NormedSpace.exp a = ∑' k : ℕ, expCoeff k • a ^ k := by
    rw [NormedSpace.exp_eq_tsum ℝ]; rfl
  rw [e, ← h, add_sub_cancel_left]

theorem norm_exp_tail_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormOneClass A] (a : A) (N : ℕ) :
    ‖∑' k : ℕ, expCoeff (k + N) • a ^ (k + N)‖ ≤
      Real.exp ‖a‖ - ∑ k ∈ Finset.range N, expCoeff k * ‖a‖ ^ k := by
  have hs : Summable fun k : ℕ => expCoeff (k + N) * ‖a‖ ^ (k + N) :=
    (summable_nat_add_iff N).mpr (summable_real_exp ‖a‖)
  have hb : ∀ k, ‖expCoeff (k + N) • a ^ (k + N)‖ ≤ expCoeff (k + N) * ‖a‖ ^ (k + N) := fun k => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (expCoeff_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (expCoeff_nonneg _)
  calc ‖∑' k : ℕ, expCoeff (k + N) • a ^ (k + N)‖
      ≤ ∑' k : ℕ, expCoeff (k + N) * ‖a‖ ^ (k + N) := tsum_of_norm_bounded hs.hasSum hb
    _ = Real.exp ‖a‖ - ∑ k ∈ Finset.range N, expCoeff k * ‖a‖ ^ k := by
        rw [real_exp_eq_tsum, ← (summable_real_exp ‖a‖).sum_add_tsum_nat_add N,
          add_sub_cancel_left]

theorem exp_sub_one_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a : A) :
    NormedSpace.exp a - 1 = ∑' k : ℕ, expCoeff (k + 1) • a ^ (k + 1) := by
  rw [← exp_tail_eq a 1]
  simp [expCoeff]

theorem exp_sub_one_sub_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) : NormedSpace.exp a - 1 - a = ∑' k : ℕ, expCoeff (k + 2) • a ^ (k + 2) := by
  rw [← exp_tail_eq a 2]
  simp [expCoeff, Finset.sum_range_succ, sub_sub]

/-- `‖e^a - 1‖ ≤ e^{‖a‖} - 1` in any unital Banach algebra. -/
theorem norm_exp_sub_one_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormOneClass A] (a : A) : ‖NormedSpace.exp a - 1‖ ≤ Real.exp ‖a‖ - 1 := by
  rw [exp_sub_one_eq]
  refine (norm_exp_tail_le a 1).trans_eq ?_
  simp [expCoeff]

/-- `‖e^a - 1 - a‖ ≤ e^{‖a‖} - 1 - ‖a‖` in any unital Banach algebra. -/
theorem norm_exp_sub_one_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormOneClass A] (a : A) : ‖NormedSpace.exp a - 1 - a‖ ≤ Real.exp ‖a‖ - 1 - ‖a‖ := by
  rw [exp_sub_one_sub_eq]
  refine (norm_exp_tail_le a 2).trans_eq ?_
  simp [expCoeff, Finset.sum_range_succ, sub_sub]

/-- **Quadratic bound** `‖expX κ - 1 - κ‖ ≤ ‖κ‖²` for `‖κ‖ ≤ 1`. -/
theorem norm_expX_sub_one_sub_le {κ : XSpace p} (hκ : ‖κ‖ ≤ 1) :
    ‖expX κ - 1 - κ‖ ≤ ‖κ‖ ^ 2 := by
  refine (norm_exp_sub_one_sub_le κ).trans ?_
  have h := Real.abs_exp_sub_one_sub_id_le (x := ‖κ‖) (by rwa [abs_of_nonneg (norm_nonneg _)])
  exact (le_abs_self _).trans h

/-- `exp (r) - 1 ≤ 2 r` for `0 ≤ r ≤ 1`. -/
theorem real_exp_sub_one_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Real.exp r - 1 ≤ 2 * r := by
  have h := Real.abs_exp_sub_one_le (x := r) (by rwa [abs_of_nonneg hr0])
  rw [abs_of_nonneg hr0] at h
  exact (le_abs_self _).trans h

theorem hasFDerivAt_exp_sub_id {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) : HasFDerivAt (fun b : A => NormedSpace.exp b - 1 - b)
      (NormedSpace.exp a • (1 : A →L[ℝ] A) - 1) a := by
  have h := (hasFDerivAt_exp (𝕂 := ℝ) (x := a)).sub_const 1
  exact h.sub (hasFDerivAt_id a)

theorem norm_exp_smul_one_sub_one_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [NormOneClass A] (a : A) :
    ‖NormedSpace.exp a • (1 : A →L[ℝ] A) - 1‖ ≤ Real.exp ‖a‖ - 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun y => ?_
  · have := Real.add_one_le_exp ‖a‖
    linarith [norm_nonneg a]
  · have e : (NormedSpace.exp a • (1 : A →L[ℝ] A) - 1) y = (NormedSpace.exp a - 1) * y := by
      simp [sub_mul]
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_exp_sub_one_le a)
      (norm_nonneg y))

/-- **Lipschitz bound** of `κ ↦ e^κ - 1 - κ` on the ball `‖κ‖ ≤ r`: constant `e^r - 1`. -/
theorem norm_exp_sub_id_sub_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormOneClass A] {r : ℝ} {a b : A} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖(NormedSpace.exp a - 1 - a) - (NormedSpace.exp b - 1 - b)‖ ≤ (Real.exp r - 1) * ‖a - b‖ := by
  have hs : Convex ℝ (Metric.closedBall (0 : A) r) := convex_closedBall 0 r
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun c : A => NormedSpace.exp c - 1 - c)
    (fun c _ => (hasFDerivAt_exp_sub_id c).hasFDerivWithinAt) (fun c hc => ?_) hs
    (by rwa [Metric.mem_closedBall, dist_zero_right]) (by rwa [Metric.mem_closedBall, dist_zero_right])
  refine (norm_exp_smul_one_sub_one_le c).trans ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hc
  linarith [Real.exp_le_exp.mpr hc]

theorem norm_expX_sub_id_sub_le {r : ℝ} {a b : XSpace p} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖(expX a - 1 - a) - (expX b - 1 - b)‖ ≤ (Real.exp r - 1) * ‖a - b‖ :=
  norm_exp_sub_id_sub_le ha hb

/-- The quadratic tail `Σ κⁿ / (n + 2)!`. -/
noncomputable def expTail (κ : XSpace p) : XSpace p := ∑' k : ℕ, expCoeff (k + 2) • κ ^ k

theorem summable_expTail (κ : XSpace p) : Summable fun k : ℕ => expCoeff (k + 2) • κ ^ k := by
  refine Summable.of_norm_bounded (summable_real_exp ‖κ‖) fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (expCoeff_nonneg _)]
  refine mul_le_mul (?_ : expCoeff (k + 2) ≤ expCoeff k) (norm_pow_le _ _) (norm_nonneg _)
    (expCoeff_nonneg _)
  unfold expCoeff
  gcongr
  omega

/-- `expX κ - 1 - κ = κ² · Σ κⁿ / (n + 2)!`. -/
theorem expX_sub_one_sub_eq (κ : XSpace p) : expX κ - 1 - κ = κ ^ 2 * expTail κ := by
  rw [expX, exp_sub_one_sub_eq, expTail, ← (summable_expTail κ).tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mul_smul_comm, ← pow_add, add_comm 2 k]

/-- Exponential of a nonzero-norm-free example: `expX 0 = 1`. -/
theorem expX_zero : expX (0 : XSpace p) = 1 := NormedSpace.exp_zero

end Exponential

/-! ### Inversion of `3 × 3` matrices near the identity over a commutative Banach algebra

Used with `A = X₁` for the metric `g = I + O(δ²)` of Lemma 10. -/

section MatrixInverse

variable {A : Type*} [NormedCommRing A]

theorem det_one_add_sub_one (M : Matrix (Fin 3) (Fin 3) A) :
    (1 + M).det - 1 = (M 0 0 + M 1 1 + M 2 2) +
      (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 - M 1 2 * M 2 1 - M 0 1 * M 1 0 -
        M 0 2 * M 2 0) + M.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

theorem norm_mul₃_le' (a b c : A) : ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- `‖det (I + M) - 1‖ ≤ 3ε + 6ε² + 6ε³` for entries of norm at most `ε`. -/
theorem norm_det_one_add_sub_one_le {M : Matrix (Fin 3) (Fin 3) A} {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ i j, ‖M i j‖ ≤ ε) : ‖(1 + M).det - 1‖ ≤ 3 * ε + 6 * ε ^ 2 + 6 * ε ^ 3 := by
  rw [det_one_add_sub_one]
  have q : ∀ i j k l, ‖M i j * M k l‖ ≤ ε ^ 2 := by
    intro i j k l
    have h1 := mul_le_mul (hM i j) (hM k l) (norm_nonneg _) hε
    exact (norm_mul_le _ _).trans (by nlinarith)
  have c : ∀ i j k l m n, ‖M i j * M k l * M m n‖ ≤ ε ^ 3 := by
    intro i j k l m n
    have h1 := mul_le_mul (hM i j) (hM k l) (norm_nonneg _) hε
    have h2 := mul_le_mul h1 (hM m n) (norm_nonneg _) (by positivity)
    exact (norm_mul₃_le' _ _ _).trans (by nlinarith)
  have hL : ‖M 0 0 + M 1 1 + M 2 2‖ ≤ 3 * ε :=
    (norm_add₃_le).trans (by linarith [hM 0 0, hM 1 1, hM 2 2])
  have hQ : ‖M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 - M 1 2 * M 2 1 - M 0 1 * M 1 0 -
      M 0 2 * M 2 0‖ ≤ 6 * ε ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add₃_le) le_rfl)) le_rfl)) le_rfl).trans ?_
    linarith [q 0 0 1 1, q 0 0 2 2, q 1 1 2 2, q 1 2 2 1, q 0 1 1 0, q 0 2 2 0]
  have hC : ‖M.det‖ ≤ 6 * ε ^ 3 := by
    rw [Matrix.det_fin_three]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
      le_rfl)) le_rfl).trans ?_
    linarith [c 0 0 1 1 2 2, c 0 0 1 2 2 1, c 0 1 1 0 2 2, c 0 1 1 2 2 0, c 0 2 1 0 2 1,
      c 0 2 1 1 2 0]
  exact (norm_add₃_le).trans (by linarith)

/-- `I + M` is invertible over `A` when every entry has norm at most `1/10`. -/
theorem isUnit_det_one_add [CompleteSpace A] {M : Matrix (Fin 3) (Fin 3) A} (hM : ∀ i j, ‖M i j‖ ≤ 1 / 10) :
    IsUnit (1 + M).det := by
  have h := norm_det_one_add_sub_one_le (by norm_num) hM
  have e : (1 + M).det = 1 - (-((1 + M).det - 1)) := by ring
  rw [e]
  exact isUnit_one_sub_of_norm_lt_one (by rw [norm_neg]; linarith)

/-- **Symmetry is preserved**: `(I + M)⁻¹` is symmetric when `M` is. -/
theorem inv_one_add_symm {M : Matrix (Fin 3) (Fin 3) A} (hs : M.transpose = M) :
    (1 + M)⁻¹.transpose = (1 + M)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one, hs]

/-- **Radial vectors are preserved**: `g x = x ⟹ g⁻¹ x = x`. -/
theorem inv_mulVec_of_mulVec_eq [CompleteSpace A] {M : Matrix (Fin 3) (Fin 3) A} (hM : ∀ i j, ‖M i j‖ ≤ 1 / 10)
    {v : Fin 3 → A} (hv : Matrix.mulVec (1 + M) v = v) : Matrix.mulVec (1 + M)⁻¹ v = v := by
  have h := Matrix.nonsing_inv_mul (1 + M) (isUnit_det_one_add hM)
  calc Matrix.mulVec (1 + M)⁻¹ v = Matrix.mulVec (1 + M)⁻¹ (Matrix.mulVec (1 + M) v) := by rw [hv]
    _ = Matrix.mulVec ((1 + M)⁻¹ * (1 + M)) v := Matrix.mulVec_mulVec _ _ _
    _ = v := by rw [h, Matrix.one_mulVec]

/-- **Evaluation commutes with inversion**: for a ring homomorphism `f : A → ℝ` (such as
`evalRingHom`), `f ((I + M)⁻¹) = (f (I + M))⁻¹` entrywise. -/
theorem map_inv_one_add [CompleteSpace A] {M : Matrix (Fin 3) (Fin 3) A} (hM : ∀ i j, ‖M i j‖ ≤ 1 / 10)
    (f : A →+* ℝ) : ((1 + M)⁻¹).map f = ((1 + M).map f)⁻¹ := by
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_det_one_add hM)]
  exact Matrix.map_one f (map_zero f) (map_one f)

/-- **Quantitative inverse**: `‖((I + M)⁻¹ - I)ᵢⱼ‖ ≤ ε / (1 - 3ε)` for entries `‖Mᵢⱼ‖ ≤ ε ≤ 1/10`. -/
theorem norm_inv_one_add_sub_one_le [NormOneClass A] [CompleteSpace A] {M : Matrix (Fin 3) (Fin 3) A} {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 10) (hM : ∀ i j, ‖M i j‖ ≤ ε) (i j : Fin 3) :
    ‖((1 + M)⁻¹ - 1) i j‖ ≤ ε / (1 - 3 * ε) := by
  have hM' : ∀ i j, ‖M i j‖ ≤ 1 / 10 := fun i j => (hM i j).trans hε1
  set G := (1 + M)⁻¹
  have hG : G * (1 + M) = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_one_add hM')
  have hGsub : G - 1 = -(G * M) := by
    rw [mul_add, mul_one] at hG
    rw [← hG]
    abel
  have hrow : ∀ i j, ‖(G * M) i j‖ ≤ ε * ∑ k : Fin 3, ‖G i k‖ := fun i j => by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hM k j) (norm_nonneg _)
  have hr : ∑ k : Fin 3, ‖G i k‖ * (1 - 3 * ε) ≤ 1 := by
    have hbound : ∀ k, ‖G i k‖ ≤ ‖(1 : Matrix (Fin 3) (Fin 3) A) i k‖ + ε * ∑ l : Fin 3, ‖G i l‖ :=
      fun k => by
        have e : G i k = (1 : Matrix (Fin 3) (Fin 3) A) i k - (G * M) i k := by
          have := congrFun (congrFun hGsub i) k
          simp only [Matrix.sub_apply, Matrix.neg_apply] at this
          linear_combination this
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hrow i k))
    have hone : ∑ k : Fin 3, ‖(1 : Matrix (Fin 3) (Fin 3) A) i k‖ = 1 := by
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Matrix.one_apply_ne (Ne.symm hk), norm_zero])
        (by simp), Matrix.one_apply_eq, norm_one]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hbound k
    rw [Finset.sum_add_distrib, hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [← Finset.sum_mul]
    push_cast at hsum
    nlinarith
  have hpos : 0 < 1 - 3 * ε := by linarith
  have hS : ∑ k : Fin 3, ‖G i k‖ ≤ 1 / (1 - 3 * ε) := by
    rw [← Finset.sum_mul] at hr
    rw [le_div_iff₀ hpos]; exact hr
  rw [hGsub, Matrix.neg_apply, norm_neg]
  calc ‖(G * M) i j‖ ≤ ε * ∑ k : Fin 3, ‖G i k‖ := hrow i j
    _ ≤ ε * (1 / (1 - 3 * ε)) := mul_le_mul_of_nonneg_left hS hε
    _ = ε / (1 - 3 * ε) := by ring

/-- Non-vacuity: a nonzero symmetric perturbation with small entries and a fixed radial vector. -/
theorem exists_small_symm_perturbation :
    ∃ M : Matrix (Fin 3) (Fin 3) (XSpace 1), M ≠ 0 ∧ M.transpose = M ∧
      (∀ i j, ‖M i j‖ ≤ 1 / 10) := by
  refine ⟨Matrix.diagonal fun _ => (1 / 20 : ℝ) • (1 : XSpace 1), fun h => ?_,
    Matrix.diagonal_transpose _, fun i j => ?_⟩
  · have := congrFun (congrFun h 0) 0
    rw [Matrix.diagonal_apply_eq, Matrix.zero_apply] at this
    have h1 := congrArg norm this
    rw [norm_smul, norm_one, norm_zero] at h1
    norm_num at h1
  · by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, norm_smul, norm_one]; norm_num
    · rw [Matrix.diagonal_apply_ne _ hij, norm_zero]; norm_num

end MatrixInverse

/-! ### The low-degree ideals and the Euler operator -/

section LowDegree

variable {p : ℕ}

/-- `f` has no monomials of total degree `< k`. -/
def LowDeg (k : ℕ) (f : XSpace p) : Prop := ∀ m : QIdx, qDeg m < k → coeff f m = 0

theorem isClosed_lowDeg (k : ℕ) : IsClosed {f : XSpace p | LowDeg k f} := by
  have : {f : XSpace p | LowDeg k f} = ⋂ m : {m : QIdx // qDeg m < k}, (coeffL p m.1) ⁻¹' {0} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, coeffL_apply,
      Set.mem_singleton_iff, LowDeg, Subtype.forall]
  rw [this]
  exact isClosed_iInter fun m => isClosed_singleton.preimage (coeffL p m.1).continuous

theorem lowDeg_zero (k : ℕ) : LowDeg k (0 : XSpace p) := fun m _ => coeff_zero m

theorem LowDeg.add {k : ℕ} {f g : XSpace p} (hf : LowDeg k f) (hg : LowDeg k g) :
    LowDeg k (f + g) := fun m hm => by rw [coeff_add, hf m hm, hg m hm, add_zero]

theorem LowDeg.sub {k : ℕ} {f g : XSpace p} (hf : LowDeg k f) (hg : LowDeg k g) :
    LowDeg k (f - g) := fun m hm => by rw [coeff_sub, hf m hm, hg m hm, sub_zero]

theorem LowDeg.smul {k : ℕ} {f : XSpace p} (hf : LowDeg k f) (c : ℝ) : LowDeg k (c • f) :=
  fun m hm => by rw [coeff_smul, hf m hm, mul_zero]

theorem LowDeg.neg {k : ℕ} {f : XSpace p} (hf : LowDeg k f) : LowDeg k (-f) :=
  fun m hm => by rw [coeff_neg, hf m hm, neg_zero]

theorem LowDeg.mono {j k : ℕ} {f : XSpace p} (hf : LowDeg k f) (hjk : j ≤ k) : LowDeg j f :=
  fun m hm => hf m (by omega)

theorem lowDeg_sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → XSpace p}
    (hf : ∀ i ∈ s, LowDeg k (f i)) : LowDeg k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowDeg_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem LowDeg.incl {q k : ℕ} (hpq : p ≤ q) {f : XSpace q} (hf : LowDeg k f) :
    LowDeg k (XSpace.incl hpq f) := fun m hm => by rw [coeff_incl, hf m hm]

theorem qDeg_eq_zero_iff (m : QIdx) : qDeg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    obtain ⟨α, j⟩ := m
    simp only [qDeg] at h
    have hα : α = 0 := funext fun i => by fin_cases i <;> simp <;> omega
    have hj : j = 0 := by omega
    rw [hα, hj]; rfl
  · rintro rfl; rfl

theorem lowDeg_one_iff (f : XSpace p) : LowDeg 1 f ↔ coeff f 0 = 0 := by
  constructor
  · intro h; exact h 0 (by simp [qDeg_zero])
  · intro h m hm
    rw [(qDeg_eq_zero_iff m).mp (by omega)]; exact h

theorem hasSum_coeff_mul (f g : XSpace p) (m : QIdx) :
    HasSum (fun a => coeff f a * coeff (shiftOp p a g) m) (coeff (f * g) m) := by
  have hsum := hasSum_colOp (shiftOp p) 1 norm_shiftOp_le f
  have hmap := hsum.map (coeffL p m ∘L ContinuousLinearMap.apply ℝ (XSpace p) g)
    (coeffL p m ∘L ContinuousLinearMap.apply ℝ (XSpace p) g).continuous
  have e : (⇑(coeffL p m ∘L ContinuousLinearMap.apply ℝ (XSpace p) g) ∘
      fun s => coeff f s • shiftOp p s) = fun a => coeff f a * coeff (shiftOp p a g) m := by
    funext a
    simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, ContinuousLinearMap.apply_apply,
      map_smul, coeffL_apply, smul_eq_mul]
  rw [e] at hmap
  simpa [mul_def, mulL] using hmap

/-- **Degree additivity**: `LowDeg j f → LowDeg k g → LowDeg (j + k) (f g)`. -/
theorem LowDeg.mul {j k : ℕ} {f g : XSpace p} (hf : LowDeg j f) (hg : LowDeg k g) :
    LowDeg (j + k) (f * g) := by
  intro m hm
  refine ((hasSum_coeff_mul f g m).unique ?_)
  convert hasSum_zero with a
  by_cases ha : qDeg a < j
  · rw [hf a ha, zero_mul]
  · rw [coeff_shiftOp]
    refine mul_eq_zero_of_right _ ((tsum_congr fun t => ?_).trans tsum_zero)
    by_cases e : m = a + t
    · have ht : qDeg t < k := by
        have := congrArg qDeg e
        rw [qDeg_add] at this
        omega
      rw [hg t ht, zero_mul]
    · simp [e]

theorem LowDeg.pow {k : ℕ} {f : XSpace p} (hf : LowDeg k f) (n : ℕ) : LowDeg (n * k) (f ^ n) := by
  induction n with
  | zero => intro m hm; simp at hm
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

/-- The quadratic part of the exponential has no monomials of degree `< 2` once `κ(0) = 0`. -/
theorem lowDeg_expX_sub_one_sub {κ : XSpace p} (hκ : coeff κ 0 = 0) :
    LowDeg 2 (expX κ - 1 - κ) := by
  rw [expX_sub_one_sub_eq]
  have h1 : LowDeg 1 κ := (lowDeg_one_iff κ).mpr hκ
  have h2 : LowDeg (2 * 1) (κ ^ 2) := h1.pow 2
  exact h2.mul (fun m' hm' => absurd hm' (Nat.not_lt_zero _) : LowDeg 0 (expTail κ))

/-! The Euler operator `E = Σ xₐ ∂ₐ`, multiplying degree-`n` monomials by `n`. -/

theorem idxWeight_succ (p : ℕ) (m : QIdx) :
    idxWeight (p + 1) m = ((qDeg m : ℝ) + 1) * idxWeight p m := by
  unfold idxWeight qWeight
  rw [pow_succ]
  ring

theorem norm_euler_col_le (m : QIdx) : ‖single p m (qDeg m : ℝ)‖ ≤ 1 * idxWeight (p + 1) m := by
  rw [norm_single, abs_of_nonneg (Nat.cast_nonneg _), one_mul, idxWeight_succ]
  have := idxWeight_pos p m
  nlinarith

/-- The Euler operator `E : X_{p+1} → X_p`, of norm at most one. -/
noncomputable def eulerX (p : ℕ) : XSpace (p + 1) →L[ℝ] XSpace p :=
  colOp (p + 1) (fun m => single p m (qDeg m : ℝ)) 1 norm_euler_col_le

theorem coeff_eulerX (f : XSpace (p + 1)) (m : QIdx) :
    coeff (eulerX p f) m = (qDeg m : ℝ) * coeff f m := by
  rw [eulerX, coeff_colOp, tsum_eq_single m (fun s hs => by simp [coeff_single, Ne.symm hs])]
  simp [mul_comm]

theorem norm_eulerX_apply_le (f : XSpace (p + 1)) : ‖eulerX p f‖ ≤ ‖f‖ := by
  have h := norm_colOp_apply_le (fun m => single p m (qDeg m : ℝ)) 1 norm_euler_col_le f
  rwa [one_mul] at h

theorem sum_x_evalF_dcol (x : Fin 3 → ℝ) (m : QIdx) :
    ∑ a : Fin 3, x a * evalF x (dcol a m) = (qDeg m : ℝ) * mono x m := by
  obtain ⟨α, j⟩ := m
  simp only [evalF_dcol]
  have h1 : ∀ a : Fin 3, x a * ((α a : ℝ) * mono x (α - ue a, j)) = (α a : ℝ) * mono x (α, j) :=
    fun a => by
      rcases Nat.eq_zero_or_pos (α a) with h | h
      · rw [h]; simp
      · rw [← mono_sub_ue x α a j h]; ring
  have h2 : ∑ a : Fin 3, x a * (2 * (j : ℝ) * mono x (α + ue a, j - 1)) =
      2 * (j : ℝ) * mono x (α, j) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · have e : ∑ a : Fin 3, x a * mono x (α + ue a, j - 1) = mono x (α, j) := by
        have hs : mono x (α, j) = radS x * mono x (α, j - 1) := by
          obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
          simp only [mono, pow_succ, Nat.add_sub_cancel]; ring
        rw [hs, radS_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mono_add_ue]; ring
      rw [← e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
  simp only [mul_add, Finset.sum_add_distrib, h1, h2]
  rw [← Finset.sum_mul, sum_apply_eq_xdeg, qDeg_mk]
  push_cast
  ring

/-- **Evaluation of the Euler operator**: `evalX (E f) = Σₐ xₐ evalX (∂ₐ f)` on the closed cube. -/
theorem evalX_eulerX (f : XSpace (p + 1)) {x : Fin 3 → ℝ} (hx : InBox x) :
    evalX (eulerX p f) x = ∑ a : Fin 3, x a * evalX (pderivX p a f) x := by
  have e : (evalL p x hx).comp (eulerX p) =
      ∑ a : Fin 3, x a • (evalL p x hx).comp (pderivX p a) :=
    clm_ext fun m => by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, evalL_apply,
        FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      rw [eulerX, colOp_single, one_smul, evalX_single]
      simp only [pderivX_single, one_smul, evalX_toX _ hx]
      rw [sum_x_evalF_dcol]
  have := congrArg (fun T : XSpace (p + 1) →L[ℝ] ℝ => T f) e
  simpa using this

end LowDegree

/-! ### Lemma 6 (`lem:radius`): the eikonal Banach contraction in `X₁` -/

section Eikonal

/-- The coordinate function `xₐ` in `X_p`. -/
noncomputable def xcoord (p : ℕ) (a : Fin 3) : XSpace p := single p (ue a, 0) 1

theorem idxWeight_one_ue (a : Fin 3) : idxWeight 1 (ue a, 0) = 2 := by
  have h : qDeg (ue a, 0) = 1 := by fin_cases a <;> simp [qDeg, ue]
  simp only [idxWeight, qWeight, h]
  norm_num

/-- The linear series `Σ vₐ xₐ` in `X₁`. -/
noncomputable def linX (v : Fin 3 → ℝ) : XSpace 1 := ∑ a : Fin 3, v a • xcoord 1 a

theorem norm_linX_le (v : Fin 3 → ℝ) : ‖linX v‖ ≤ 2 * ∑ a : Fin 3, |v a| := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_smul, xcoord, norm_single, abs_one, one_mul, idxWeight_one_ue, Real.norm_eq_abs]
  linarith

theorem ue_ne_ue {a b : Fin 3} (h : a ≠ b) : ue a ≠ ue b := by
  intro e
  have := congrFun e a
  simp [ue, h] at this

theorem coeff_linX (v : Fin 3 → ℝ) (m : QIdx) :
    coeff (linX v) m = ∑ a : Fin 3, if m = (ue a, 0) then v a else 0 := by
  rw [linX, ← coeffL_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, coeffL_apply, xcoord, coeff_single, smul_eq_mul]
  split_ifs <;> simp

theorem coeff_linX_of_ne (v : Fin 3 → ℝ) {m : QIdx} (hm : qDeg m ≠ 1) : coeff (linX v) m = 0 := by
  rw [coeff_linX]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : m ≠ (ue a, 0) := by
    rintro rfl
    exact hm (by fin_cases a <;> simp [qDeg, ue])
  simp [this]

theorem coeff_linX_ue (v : Fin 3 → ℝ) (b : Fin 3) : coeff (linX v) (ue b, 0) = v b := by
  rw [coeff_linX, Finset.sum_eq_single b (fun a _ hab => by
    have : (ue b, 0) ≠ ((ue a, 0) : QIdx) := fun e => ue_ne_ue (Ne.symm hab) (congrArg Prod.fst e)
    simp [this]) (by simp)]
  simp

/-- The gradient component `∂ₐ κ : X₁ → X₀`. -/
noncomputable abbrev dX (a : Fin 3) : XSpace 1 →L[ℝ] XSpace 0 := pderivX 0 a

/-- The contractive inclusion `X₁ → X₀`. -/
noncomputable abbrev inc0 : XSpace 1 →L[ℝ] XSpace 0 := incl (Nat.zero_le 1)

theorem norm_dX_le (a : Fin 3) (κ : XSpace 1) : ‖dX a κ‖ ≤ 3 * ‖κ‖ := norm_pderivX_apply_le a κ

/-- Coefficients of the rescaled eikonal equation (after dilation): `Q = |dΩ|²_h / (4Ω)`, the
quadratically vanishing field `B = ½ grad_h Ω - E`, the conformal factor `Ω`, and the inverse
metric `h^{ab}`. -/
structure EikonalData where
  /-- The analytic quotient `Q = |dΩ|²_h / (4Ω)`. -/
  Q : XSpace 0
  /-- The field `B = ½ grad_h Ω - E`. -/
  B : Fin 3 → XSpace 0
  /-- The conformal factor `Ω`. -/
  Ω : XSpace 1
  /-- The inverse metric `h^{ab}`. -/
  hI : Fin 3 → Fin 3 → XSpace 0

/-- Smallness and vanishing-order hypotheses, achieved by dilation `x ↦ εx` (`Q → 1`, `B → 0`,
`Ω → s`): `1 - Q`, `B`, `Ω` vanish to second order, with explicit small norms. -/
structure EikonalData.Admissible (D : EikonalData) : Prop where
  lowQ : LowDeg 2 (1 - D.Q)
  lowB : ∀ a, LowDeg 2 (D.B a)
  lowΩ : LowDeg 2 D.Ω
  smallQ : ‖1 - D.Q‖ ≤ 1 / 10000
  smallB : ∀ a, ‖D.B a‖ ≤ 1 / 10000
  boundΩ : ‖D.Ω‖ ≤ 2
  boundH : ∀ a b, ‖D.hI a b‖ ≤ 1

namespace EikonalData

variable (D : EikonalData)

/-- `B·∇κ`. -/
noncomputable def bTerm (κ : XSpace 1) : XSpace 0 := ∑ a : Fin 3, D.B a * dX a κ

/-- `|dκ|²_h`. -/
noncomputable def hTerm (κ : XSpace 1) : XSpace 0 :=
  ∑ a : Fin 3, ∑ b : Fin 3, D.hI a b * (dX a κ * dX b κ)

/-- The right side `1 - Q - B·∇κ + (e^κ - 1 - κ) - ¼ Ω |dκ|²_h` of the eikonal equation. -/
noncomputable def rhs (κ : XSpace 1) : XSpace 0 :=
  (1 - D.Q) - D.bTerm κ + inc0 (expX κ - 1 - κ) - (1 / 4 : ℝ) • (inc0 D.Ω * D.hTerm κ)

/-- The eikonal fixed-point map `κ ↦ Σ vₐ xₐ + (E - 1)⁻¹ rhs(κ)`. -/
noncomputable def eikMap (v : Fin 3 → ℝ) (κ : XSpace 1) : XSpace 1 :=
  linX v + eulerMinusOneInv (D.rhs κ)

end EikonalData

/-- The closed ball of zero-constant series of radius `1/1000` in `X₁`. -/
def eikBall : Set (XSpace 1) := {κ | coeff κ 0 = 0 ∧ ‖κ‖ ≤ 1 / 1000}

theorem isClosed_eikBall : IsClosed eikBall := by
  have e : eikBall = (coeffL 1 0) ⁻¹' {0} ∩ Metric.closedBall 0 (1 / 1000) := by
    ext κ
    simp [eikBall, Metric.mem_closedBall, dist_zero_right]
  rw [e]
  exact (isClosed_singleton.preimage (coeffL 1 0).continuous).inter Metric.isClosed_closedBall

theorem zero_mem_eikBall : (0 : XSpace 1) ∈ eikBall := ⟨coeff_zero 0, by simp⟩

theorem norm_mul_sub_mul_le {A : Type*} [NormedRing A] (a₁ b₁ a₂ b₂ : A) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ ‖a₁‖ * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * ‖b₂‖ := by
  have e : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by noncomm_ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

namespace EikonalData

variable {D : EikonalData}

theorem rhs_sub (κ₁ κ₂ : XSpace 1) :
    D.rhs κ₁ - D.rhs κ₂ = -(D.bTerm κ₁ - D.bTerm κ₂) +
      inc0 ((expX κ₁ - 1 - κ₁) - (expX κ₂ - 1 - κ₂)) -
        (1 / 4 : ℝ) • (inc0 D.Ω * (D.hTerm κ₁ - D.hTerm κ₂)) := by
  simp only [rhs, map_sub, mul_sub, smul_sub]
  abel

theorem norm_bTerm_sub_le (hD : D.Admissible) (κ₁ κ₂ : XSpace 1) :
    ‖D.bTerm κ₁ - D.bTerm κ₂‖ ≤ 9 / 10000 * ‖κ₁ - κ₂‖ := by
  have e : D.bTerm κ₁ - D.bTerm κ₂ = ∑ a : Fin 3, D.B a * dX a (κ₁ - κ₂) := by
    simp only [bTerm, map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ a : Fin 3, ‖D.B a * dX a (κ₁ - κ₂)‖ ≤ 3 / 10000 * ‖κ₁ - κ₂‖ := fun a =>
    (norm_mul_le _ _).trans (by
      nlinarith [hD.smallB a, norm_dX_le a (κ₁ - κ₂), norm_nonneg (D.B a),
        norm_nonneg (dX a (κ₁ - κ₂)), norm_nonneg (κ₁ - κ₂)])
  calc ∑ a : Fin 3, ‖D.B a * dX a (κ₁ - κ₂)‖ ≤ ∑ _a : Fin 3, 3 / 10000 * ‖κ₁ - κ₂‖ :=
        Finset.sum_le_sum fun a _ => hb a
    _ = 9 / 10000 * ‖κ₁ - κ₂‖ := by simp; ring

theorem norm_hTerm_sub_le (hD : D.Admissible) {κ₁ κ₂ : XSpace 1} (h₁ : ‖κ₁‖ ≤ 1 / 1000)
    (h₂ : ‖κ₂‖ ≤ 1 / 1000) : ‖D.hTerm κ₁ - D.hTerm κ₂‖ ≤ 162 / 1000 * ‖κ₁ - κ₂‖ := by
  have e : D.hTerm κ₁ - D.hTerm κ₂ = ∑ a : Fin 3, ∑ b : Fin 3,
      D.hI a b * (dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂) := by
    simp only [hTerm, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  have hab : ∀ a b : Fin 3, ‖D.hI a b * (dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂)‖ ≤
      18 / 1000 * ‖κ₁ - κ₂‖ := fun a b => by
    have hp := norm_mul_sub_mul_le (dX a κ₁) (dX b κ₁) (dX a κ₂) (dX b κ₂)
    rw [← map_sub, ← map_sub] at hp
    have ha1 := norm_dX_le a κ₁
    have hb2 := norm_dX_le b κ₂
    have hd1 := norm_dX_le b (κ₁ - κ₂)
    have hd2 := norm_dX_le a (κ₁ - κ₂)
    have hp' : ‖dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂‖ ≤ 18 / 1000 * ‖κ₁ - κ₂‖ := by
      refine hp.trans ?_
      have hn := norm_nonneg (κ₁ - κ₂)
      nlinarith [norm_nonneg (dX a κ₁), norm_nonneg (dX b κ₂), norm_nonneg (dX b (κ₁ - κ₂)),
        norm_nonneg (dX a (κ₁ - κ₂)), mul_le_mul ha1 hd1 (norm_nonneg _) (by positivity),
        mul_le_mul hd2 hb2 (norm_nonneg _) (by positivity)]
    refine (norm_mul_le _ _).trans ?_
    nlinarith [hD.boundH a b, norm_nonneg (D.hI a b), norm_nonneg (κ₁ - κ₂),
      norm_nonneg (dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : Fin 3, ‖∑ b : Fin 3, D.hI a b * (dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂)‖
      ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, 18 / 1000 * ‖κ₁ - κ₂‖ :=
        Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hab a b)
    _ = 162 / 1000 * ‖κ₁ - κ₂‖ := by simp; ring

/-- **Lipschitz bound of the eikonal right side** on the ball `‖κ‖ ≤ 1/1000` of `X₁`. -/
theorem norm_rhs_sub_le (hD : D.Admissible) {κ₁ κ₂ : XSpace 1} (h₁ : ‖κ₁‖ ≤ 1 / 1000)
    (h₂ : ‖κ₂‖ ≤ 1 / 1000) : ‖D.rhs κ₁ - D.rhs κ₂‖ ≤ 84 / 1000 * ‖κ₁ - κ₂‖ := by
  rw [rhs_sub]
  have hB := norm_bTerm_sub_le hD κ₁ κ₂
  have hH := norm_hTerm_sub_le hD h₁ h₂
  have hE : ‖inc0 ((expX κ₁ - 1 - κ₁) - (expX κ₂ - 1 - κ₂))‖ ≤ 2 / 1000 * ‖κ₁ - κ₂‖ := by
    refine (norm_incl_le _ _).trans ((norm_expX_sub_id_sub_le h₁ h₂).trans ?_)
    exact mul_le_mul_of_nonneg_right (real_exp_sub_one_le_two_mul (by norm_num) (by norm_num))
      (norm_nonneg _) |>.trans_eq (by ring)
  have hΩ : ‖(1 / 4 : ℝ) • (inc0 D.Ω * (D.hTerm κ₁ - D.hTerm κ₂))‖ ≤ 81 / 1000 * ‖κ₁ - κ₂‖ := by
    rw [norm_smul]
    have h1 : ‖inc0 D.Ω‖ ≤ 2 := (norm_incl_le _ _).trans hD.boundΩ
    have h2 := norm_mul_le (inc0 D.Ω) (D.hTerm κ₁ - D.hTerm κ₂)
    have hn := norm_nonneg (κ₁ - κ₂)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    nlinarith [mul_le_mul h1 hH (norm_nonneg _) (by norm_num), norm_nonneg (inc0 D.Ω),
      norm_nonneg (D.hTerm κ₁ - D.hTerm κ₂)]
  calc ‖-(D.bTerm κ₁ - D.bTerm κ₂) + inc0 ((expX κ₁ - 1 - κ₁) - (expX κ₂ - 1 - κ₂)) -
        (1 / 4 : ℝ) • (inc0 D.Ω * (D.hTerm κ₁ - D.hTerm κ₂))‖
      ≤ ‖D.bTerm κ₁ - D.bTerm κ₂‖ + ‖inc0 ((expX κ₁ - 1 - κ₁) - (expX κ₂ - 1 - κ₂))‖ +
          ‖(1 / 4 : ℝ) • (inc0 D.Ω * (D.hTerm κ₁ - D.hTerm κ₂))‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
        rw [norm_neg]
    _ ≤ 84 / 1000 * ‖κ₁ - κ₂‖ := by nlinarith [norm_nonneg (κ₁ - κ₂)]

theorem rhs_zero : D.rhs 0 = 1 - D.Q := by
  simp [rhs, bTerm, hTerm, expX_zero]

theorem norm_rhs_le (hD : D.Admissible) {κ : XSpace 1} (hκ : ‖κ‖ ≤ 1 / 1000) :
    ‖D.rhs κ‖ ≤ 1 / 10000 + 84 / 1000 * ‖κ‖ := by
  have h := norm_rhs_sub_le hD hκ (by simp : ‖(0 : XSpace 1)‖ ≤ 1 / 1000)
  rw [rhs_zero, sub_zero] at h
  calc ‖D.rhs κ‖ = ‖(D.rhs κ - (1 - D.Q)) + (1 - D.Q)‖ := by rw [sub_add_cancel]
    _ ≤ ‖D.rhs κ - (1 - D.Q)‖ + ‖1 - D.Q‖ := norm_add_le _ _
    _ ≤ 1 / 10000 + 84 / 1000 * ‖κ‖ := by linarith [hD.smallQ]

/-- On zero-constant series the eikonal right side vanishes in degrees `0` and `1`. -/
theorem lowDeg_rhs (hD : D.Admissible) {κ : XSpace 1} (hκ : coeff κ 0 = 0) : LowDeg 2 (D.rhs κ) := by
  have hb : LowDeg 2 (D.bTerm κ) := lowDeg_sum _ fun a _ => by
    simpa using (hD.lowB a).mul (fun m hm => absurd hm (Nat.not_lt_zero _) : LowDeg 0 (dX a κ))
  have he : LowDeg 2 (inc0 (expX κ - 1 - κ)) := (lowDeg_expX_sub_one_sub hκ).incl _
  have hh : LowDeg 2 (inc0 D.Ω * D.hTerm κ) := by
    simpa using (hD.lowΩ.incl (Nat.zero_le 1)).mul
      (fun m hm => absurd hm (Nat.not_lt_zero _) : LowDeg 0 (D.hTerm κ))
  exact ((hD.lowQ.sub hb).add he).sub (hh.smul _)

theorem coeff_eikMap_zero (v : Fin 3 → ℝ) (κ : XSpace 1) : coeff (D.eikMap v κ) 0 = 0 := by
  rw [eikMap, coeff_add, coeff_linX_of_ne v (by simp [qDeg_zero]), coeff_eulerMinusOneInv]
  simp [qDeg_zero]

/-- The eikonal map sends the closed ball `eikBall` into itself. -/
theorem mapsTo_eikMap (hD : D.Admissible) {v : Fin 3 → ℝ} (hv : ∑ a : Fin 3, |v a| ≤ 1 / 8000) :
    Set.MapsTo (D.eikMap v) eikBall eikBall := by
  intro κ hκ
  refine ⟨coeff_eikMap_zero v κ, ?_⟩
  have h1 := norm_linX_le v
  have h2 := norm_eulerMinusOneInv_apply_le (D.rhs κ)
  have h3 := norm_rhs_le hD hκ.2
  calc ‖D.eikMap v κ‖ ≤ ‖linX v‖ + ‖eulerMinusOneInv (D.rhs κ)‖ := norm_add_le _ _
    _ ≤ 1 / 1000 := by nlinarith [hκ.2, norm_nonneg κ]

/-- The eikonal map has Lipschitz constant `1/2` on `eikBall`. -/
theorem norm_eikMap_sub_le (hD : D.Admissible) (v : Fin 3 → ℝ) {κ₁ κ₂ : XSpace 1}
    (h₁ : κ₁ ∈ eikBall) (h₂ : κ₂ ∈ eikBall) :
    ‖D.eikMap v κ₁ - D.eikMap v κ₂‖ ≤ 1 / 2 * ‖κ₁ - κ₂‖ := by
  have e : D.eikMap v κ₁ - D.eikMap v κ₂ = eulerMinusOneInv (D.rhs κ₁ - D.rhs κ₂) := by
    rw [eikMap, eikMap, map_sub]; abel
  rw [e]
  refine (norm_eulerMinusOneInv_apply_le _).trans ?_
  nlinarith [norm_rhs_sub_le hD h₁.2 h₂.2, norm_nonneg (κ₁ - κ₂)]

/-- **Lemma 6, contraction**: the restriction of the eikonal map to `eikBall` is
`ContractingWith (1/2)`. -/
theorem eikMap_contracting (hD : D.Admissible) {v : Fin 3 → ℝ}
    (hv : ∑ a : Fin 3, |v a| ≤ 1 / 8000) :
    ContractingWith (1 / 2) ((mapsTo_eikMap hD hv).restrict (D.eikMap v) eikBall eikBall) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun κ₁ κ₂ => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  simpa using norm_eikMap_sub_le hD v κ₁.2 κ₂.2

/-- Uniqueness of fixed points of the eikonal map in `eikBall`. -/
theorem eikMap_fixed_unique (hD : D.Admissible) (v : Fin 3 → ℝ) {κ₁ κ₂ : XSpace 1}
    (h₁ : κ₁ ∈ eikBall) (h₂ : κ₂ ∈ eikBall) (f₁ : D.eikMap v κ₁ = κ₁) (f₂ : D.eikMap v κ₂ = κ₂) :
    κ₁ = κ₂ := by
  have h := norm_eikMap_sub_le hD v h₁ h₂
  rw [f₁, f₂] at h
  have : ‖κ₁ - κ₂‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (κ₁ - κ₂)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- **Lemma 6, existence and uniqueness** of the eikonal fixed point in `eikBall`. -/
theorem existsUnique_eikonal (hD : D.Admissible) {v : Fin 3 → ℝ}
    (hv : ∑ a : Fin 3, |v a| ≤ 1 / 8000) : ∃! κ, κ ∈ eikBall ∧ D.eikMap v κ = κ := by
  have : CompleteSpace eikBall := isClosed_eikBall.isComplete.completeSpace_coe
  have : Nonempty eikBall := ⟨⟨0, zero_mem_eikBall⟩⟩
  have hc := eikMap_contracting hD hv
  set κ := ContractingWith.fixedPoint _ hc
  have hfix : D.eikMap v κ.1 = κ.1 := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hc)
  exact ⟨κ.1, ⟨κ.2, hfix⟩, fun κ' hκ' => eikMap_fixed_unique hD v hκ'.1 κ.2 hκ'.2 hfix⟩

end EikonalData

end Eikonal

/-! ### Lemma 6: properties of the eikonal fixed point -/

section EikonalSolution

/-- The coordinate derivative `∂ₐ f (x)` of a function on `ℝ³` along the `a`-th axis. -/
noncomputable def pdiff (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  deriv (fun t => f (Function.update x a t)) (x a)

theorem inBox_of_open {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) : InBox x := fun i => (hx i).le

theorem pdiff_evalX {p : ℕ} (f : XSpace (p + 1)) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4)
    (a : Fin 3) : pdiff (evalX f) x a = evalX (pderivX p a f) x :=
  (hasDerivAt_evalX f (inBox_of_open hx) a (hx a)).deriv

theorem dcol_apply_zero (a : Fin 3) (s : QIdx) :
    dcol a s 0 = if s = (ue a, 0) then 1 else 0 := by
  obtain ⟨α, j⟩ := s
  simp only [dcol, Finsupp.add_apply, Finsupp.single_apply]
  have h2 : ¬ ((α + ue a, j - 1) = (0 : QIdx)) := by
    intro e
    have := congrFun (congrArg Prod.fst e) a
    simp [ue] at this
  simp only [h2, ↓reduceIte, add_zero]
  by_cases hs : (α, j) = ((ue a, 0) : QIdx)
  · obtain ⟨hα, hj⟩ := Prod.mk.inj hs
    subst hα hj
    simp [ue]
  · simp only [hs, ↓reduceIte]
    split_ifs with h1
    · have hj : j = 0 := congrArg Prod.snd h1
      have hb : ∀ b, α b - ue a b = 0 := fun b => congrFun (congrArg Prod.fst h1) b
      rcases Nat.eq_zero_or_pos (α a) with h0 | hpos
      · simp [h0]
      · exfalso
        apply hs
        have ha : α a = 1 := by
          have := hb a
          simp [ue] at this
          omega
        refine Prod.ext (funext fun b => ?_) hj
        by_cases hba : b = a
        · subst hba; simp [ue, ha]
        · have := hb b
          simp [ue, hba] at this ⊢
          exact this
    · rfl

/-- The constant coefficient of `∂ₐ f` is the coefficient of `xₐ` in `f`. -/
theorem coeff_pderivX_zero {p : ℕ} (a : Fin 3) (f : XSpace (p + 1)) :
    coeff (pderivX p a f) 0 = coeff f (ue a, 0) := by
  rw [pderivX, coeff_colOp, tsum_eq_single (ue a, 0) (fun s hs => by
    simp [coeff_toX, dcol_apply_zero, hs])]
  simp [coeff_toX, dcol_apply_zero]

namespace EikonalData

variable {D : EikonalData} {v : Fin 3 → ℝ} {κ : XSpace 1}

theorem coeff_fixed (hfix : D.eikMap v κ = κ) (m : QIdx) :
    coeff κ m = coeff (linX v) m + coeff (eulerMinusOneInv (D.rhs κ)) m := by
  rw [← coeff_add]
  exact congrArg (coeff · m) hfix.symm

/-- **Formal eikonal equation** `(E - 1) κ = rhs(κ)` in `X₀`, exactly. -/
theorem eulerX_sub_eq_rhs (hD : D.Admissible) (hκ : κ ∈ eikBall) (hfix : D.eikMap v κ = κ) :
    eulerX 0 κ - inc0 κ = D.rhs κ := by
  have hlow := lowDeg_rhs hD hκ.1
  refine XSpace.ext fun m => ?_
  rw [coeff_sub, coeff_eulerX, coeff_incl]
  by_cases hm : 2 ≤ qDeg m
  · have h := eulerMinusOneInv_solves (D.rhs κ) hlow m
    rw [coeff_fixed hfix m, coeff_linX_of_ne v (by omega), zero_add]
    linear_combination h
  · rw [hlow m (by omega)]
    rcases Nat.lt_or_ge (qDeg m) 1 with h0 | h1
    · rw [(qDeg_eq_zero_iff m).mp (by omega), hκ.1]; ring
    · have : qDeg m = 1 := by omega
      rw [this]; push_cast; ring

/-- The fixed point vanishes at the origin. -/
theorem evalX_fixed_zero (hκ : κ ∈ eikBall) : evalX κ 0 = 0 := by
  rw [evalX_zero_point, hκ.1]

/-- The coefficient of `xₐ` in the fixed point is the prescribed `vₐ`. -/
theorem coeff_fixed_ue (hfix : D.eikMap v κ = κ) (a : Fin 3) : coeff κ (ue a, 0) = v a := by
  rw [coeff_fixed hfix, coeff_linX_ue, coeff_eulerMinusOneInv]
  have : ¬ 2 ≤ qDeg (ue a, 0) := by fin_cases a <;> simp [qDeg, ue]
  simp [this]

/-- The fixed point has coordinate derivatives `vₐ` at the origin. -/
theorem hasDerivAt_fixed_zero (hfix : D.eikMap v κ = κ) (a : Fin 3) :
    HasDerivAt (fun t => evalX κ (Function.update 0 a t)) (v a) 0 := by
  have h := hasDerivAt_evalX (p := 0) κ inBox_zero a (by simp)
  rw [evalX_zero_point, coeff_pderivX_zero, coeff_fixed_ue hfix] at h
  simpa using h

/-- **Prescribed differential at the origin**: `d(evalX κ)(0) = v`. -/
theorem fderiv_fixed_zero (hfix : D.eikMap v κ = κ) (y : Fin 3 → ℝ) :
    fderiv ℝ (evalX κ) 0 y = ∑ a : Fin 3, v a * y a := by
  have hd : DifferentiableAt ℝ (evalX κ) 0 :=
    (analyticAt_evalX κ (fun i => by simp)).differentiableAt
  have hcomp : ∀ a : Fin 3, fderiv ℝ (evalX κ) 0 (Pi.single a 1) = v a := fun a => by
    have h1 : HasDerivAt (fun t => evalX κ (Function.update 0 a t))
        (fderiv ℝ (evalX κ) 0 (Pi.single a 1)) 0 := by
      have hu := hasDerivAt_update (0 : Fin 3 → ℝ) a 0
      have hz : Function.update (0 : Fin 3 → ℝ) a 0 = 0 := by simp
      rw [← hz] at hd
      have := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu
      rw [hz] at this
      exact this
    exact h1.unique (hasDerivAt_fixed_zero hfix a)
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (Pi.single a (y a) : Fin 3 → ℝ) = y a • Pi.single a 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, hcomp, smul_eq_mul, mul_comm]

/-- **The eikonal equation as an identity of real-analytic functions** on the open quarter-cube:
`Σ xₐ ∂ₐκ - κ = 1 - Q - B·∇κ + (e^κ - 1 - κ) - ¼ Ω |dκ|²_h`. -/
theorem eikonal_functional (hD : D.Admissible) (hκ : κ ∈ eikBall) (hfix : D.eikMap v κ = κ)
    {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) :
    ∑ a : Fin 3, x a * pdiff (evalX κ) x a - evalX κ x =
      (1 - evalX D.Q x) - ∑ a : Fin 3, evalX (D.B a) x * pdiff (evalX κ) x a +
        (Real.exp (evalX κ x) - 1 - evalX κ x) -
          1 / 4 * (evalX D.Ω x * ∑ a : Fin 3, ∑ b : Fin 3,
            evalX (D.hI a b) x * (pdiff (evalX κ) x a * pdiff (evalX κ) x b)) := by
  have hb := inBox_of_open hx
  have h := congrArg (fun f => evalX f x) (eulerX_sub_eq_rhs hD hκ hfix)
  simp only [pdiff_evalX κ hx]
  rw [evalX_sub _ _ hb, evalX_eulerX _ hb, evalX_incl] at h
  rw [h, rhs, bTerm, hTerm]
  simp only [evalX_sub _ _ hb, evalX_add _ _ hb, evalX_smul _ _ hb, evalX_mul _ _ hb,
    evalX_incl, evalX_one, evalX_expX _ hb, evalX_sum _ _ hb]

/-- **Lemma 6, the genuine eikonal PDE.** Suppose that at `x` the data come from an analytic
completion: `4 Ω Q = |dΩ|²_h`, `½ h^{ab} ∂_b Ω = xₐ + Bₐ`, and `h` is symmetric. Then the fixed
point solves `|d(e^κ Ω)|²_{e^{2κ} h} = 4 e^κ Ω` at `x`, i.e. `e^κ Ω` is a squared-distance
function for the rescaled metric `e^{2κ} h`. -/
theorem eikonal_pde (hD : D.Admissible) (hκ : κ ∈ eikBall) (hfix : D.eikMap v κ = κ)
    {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4)
    (hQ : 4 * evalX D.Ω x * evalX D.Q x = ∑ a : Fin 3, ∑ b : Fin 3,
      evalX (D.hI a b) x * (pdiff (evalX D.Ω) x a * pdiff (evalX D.Ω) x b))
    (hB : ∀ a : Fin 3, 1 / 2 * ∑ b : Fin 3, evalX (D.hI a b) x * pdiff (evalX D.Ω) x b =
      x a + evalX (D.B a) x)
    (hsym : ∀ a b : Fin 3, evalX (D.hI a b) x = evalX (D.hI b a) x) :
    ∑ a : Fin 3, ∑ b : Fin 3, (Real.exp (-(2 * evalX κ x)) * evalX (D.hI a b) x) *
        (pdiff (fun y => Real.exp (evalX κ y) * evalX D.Ω y) x a *
          pdiff (fun y => Real.exp (evalX κ y) * evalX D.Ω y) x b) =
      4 * (Real.exp (evalX κ x) * evalX D.Ω x) := by
  have hb := inBox_of_open hx
  have hE := eikonal_functional hD hκ hfix hx
  -- derivatives of `e^κ Ω`
  have hd : ∀ a : Fin 3, pdiff (fun y => Real.exp (evalX κ y) * evalX D.Ω y) x a =
      Real.exp (evalX κ x) * (pdiff (evalX κ) x a * evalX D.Ω x + pdiff (evalX D.Ω) x a) := by
    intro a
    have h1 := (hasDerivAt_evalX (p := 0) κ hb a (hx a)).exp
    have h2 := hasDerivAt_evalX (p := 0) D.Ω hb a (hx a)
    have h3 : HasDerivAt (fun t => Real.exp (evalX κ (Function.update x a t)) *
        evalX D.Ω (Function.update x a t)) _ (x a) := h1.mul h2
    simp only [Function.update_eq_self] at h3
    rw [pdiff, h3.deriv, pdiff_evalX κ hx, pdiff_evalX D.Ω hx]
    ring
  simp only [hd]
  set E := Real.exp (evalX κ x) with hEdef
  set F := Real.exp (-(2 * evalX κ x)) with hFdef
  have hFE : F * E * E = 1 := by
    rw [hEdef, hFdef, ← Real.exp_add, ← Real.exp_add,
      show -(2 * evalX κ x) + evalX κ x + evalX κ x = 0 by ring, Real.exp_zero]
  set k := evalX κ x
  set W := evalX D.Ω x
  set q := evalX D.Q x
  set dk := fun a => pdiff (evalX κ) x a with hdk
  set dW := fun a => pdiff (evalX D.Ω) x a with hdW
  set h := fun a b => evalX (D.hI a b) x with hh
  set B := fun a => evalX (D.B a) x with hBdef
  change ∑ a : Fin 3, ∑ b : Fin 3, F * h a b * (E * (dk a * W + dW a) * (E * (dk b * W + dW b))) =
    4 * (E * W)
  change ∑ a : Fin 3, x a * dk a - k = (1 - q) - ∑ a : Fin 3, B a * dk a + (E - 1 - k) -
    1 / 4 * (W * ∑ a : Fin 3, ∑ b : Fin 3, h a b * (dk a * dk b)) at hE
  change 4 * W * q = ∑ a : Fin 3, ∑ b : Fin 3, h a b * (dW a * dW b) at hQ
  change ∀ a, 1 / 2 * ∑ b : Fin 3, h a b * dW b = x a + B a at hB
  change ∀ a b, h a b = h b a at hsym
  have hB0 := hB 0
  have hB1 := hB 1
  have hB2 := hB 2
  have s01 := hsym 0 1
  have s02 := hsym 0 2
  have s12 := hsym 1 2
  simp only [Fin.sum_univ_three] at hE hQ hB0 hB1 hB2 ⊢
  rw [← s01, ← s02, ← s12] at *
  linear_combination
    ((h 0 0 * (dk 0 * W + dW 0) * (dk 0 * W + dW 0) + h 0 1 * (dk 0 * W + dW 0) * (dk 1 * W + dW 1) +
      h 0 2 * (dk 0 * W + dW 0) * (dk 2 * W + dW 2) + h 0 1 * (dk 1 * W + dW 1) * (dk 0 * W + dW 0) +
      h 1 1 * (dk 1 * W + dW 1) * (dk 1 * W + dW 1) + h 1 2 * (dk 1 * W + dW 1) * (dk 2 * W + dW 2) +
      h 0 2 * (dk 2 * W + dW 2) * (dk 0 * W + dW 0) + h 1 2 * (dk 2 * W + dW 2) * (dk 1 * W + dW 1) +
      h 2 2 * (dk 2 * W + dW 2) * (dk 2 * W + dW 2))) * hFE - hQ +
    (4 * W * dk 0) * hB0 + (4 * W * dk 1) * hB1 + (4 * W * dk 2) * hB2 + (4 * W) * hE

end EikonalData

end EikonalSolution

/-! ### Lemma 7 (`lem:conformal`): conformal variation of the Geroch–Hansen moments

We work in a commutative `ℚ`-algebra `R` of (formal) symmetric trace-free fields, with three
`ℚ`-derivations: the projected covariant derivative `D = 𝒟_h`, the rank operator `N` (`N A = k A`
on rank-`k` fields, so `[N, D] = D`), and the variation `T = d/dt` along `h_t = e^{2tκ} h`,
`φ_t = e^{-tκ/2} φ`. The conformal connection and Schouten formulas `(eq:conformal)` read
`𝒟_{h_t} A = 𝒟_h A - 2t (dκ ⋆ N A)` and `S_{h_t} = S_h - t 𝒟 dκ + t² dκ²`. -/

section Conformal

/-- The Geroch–Hansen coefficient `aₙ = n (n - ½)`. -/
def confA (n : ℕ) : ℚ := n * (n - 1 / 2)

theorem confA_zero : confA 0 = 0 := by simp [confA]

theorem confA_succ (n : ℕ) : confA (n + 1) = confA n + 2 * n + 1 / 2 := by
  unfold confA; push_cast; ring

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The conformally varied STF derivative `𝒟_{h_t} A = 𝒟_h A - 2t (dκ ⋆ N A)`. -/
def confD (D N : Derivation ℚ R R) (t κ A : R) : R := D A - 2 * t * D κ * N A

/-- The conformally varied trace-free Ricci tensor `S_{h_t} = S_h - t 𝒟 dκ + t² dκ²`. -/
def confS (D : Derivation ℚ R R) (t κ S : R) : R := S - t * D (D κ) + t ^ 2 * D κ ^ 2

/-- The Geroch–Hansen recursion `(eq:recursion)` for the metric `h_t`:
`P₀ = φ_t`, `P₁ = 𝒟 P₀`, `Pₙ₊₁ = 𝒟 Pₙ - aₙ S Pₙ₋₁`. -/
def confP (D N : Derivation ℚ R R) (t κ S φ : R) : ℕ → R
  | 0 => φ
  | 1 => confD D N t κ φ
  | n + 2 => confD D N t κ (confP D N t κ S φ (n + 1)) -
      algebraMap ℚ R (confA (n + 1)) * confS D t κ S * confP D N t κ S φ n

variable (D N T : Derivation ℚ R R) (t κ S φ : R)

theorem confP_succ (n : ℕ) : confP D N t κ S φ (n + 1) =
    confD D N t κ (confP D N t κ S φ n) -
      algebraMap ℚ R (confA n) * confS D t κ S * confP D N t κ S φ (n - 1) := by
  rcases n with _ | n
  · simp [confP, confA_zero]
  · rfl

theorem confD_mul (A B : R) :
    confD D N t κ (A * B) = confD D N t κ A * B + A * confD D N t κ B := by
  simp only [confD, Derivation.leibniz, smul_eq_mul]
  ring

theorem confD_add (A B : R) : confD D N t κ (A + B) = confD D N t κ A + confD D N t κ B := by
  simp only [confD, map_add]
  ring

theorem confD_natCast_mul (k : ℕ) (A : R) :
    confD D N t κ ((k : R) * A) = (k : R) * confD D N t κ A := by
  simp only [confD, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast]
  ring

theorem confD_algebraMap_mul (q : ℚ) (A : R) :
    confD D N t κ (algebraMap ℚ R q * A) = algebraMap ℚ R q * confD D N t κ A := by
  simp only [confD, Derivation.leibniz, smul_eq_mul, Derivation.map_algebraMap]
  ring

variable {D N T t κ S φ}

theorem derivation_two (Δ : Derivation ℚ R R) : Δ (2 : R) = 0 := by
  rw [show (2 : R) = ((2 : ℕ) : R) by norm_num, Derivation.map_natCast]

/-- **Rank bookkeeping**: `N Pₙ = n Pₙ`. -/
theorem rank_confP (hND : ∀ r, N (D r) = D (N r) + D r) (hNt : N t = 0) (hNκ : N κ = 0)
    (hNS : N S = 2 * S) (hNφ : N φ = 0) (n : ℕ) :
    N (confP D N t κ S φ n) = (n : R) * confP D N t κ S φ n := by
  have hNdk : N (D κ) = D κ := by rw [hND, hNκ, map_zero, zero_add]
  have hNddk : N (D (D κ)) = 2 * D (D κ) := by rw [hND, hNdk]; ring
  have hNconfD : ∀ A : R, N (confD D N t κ A) = confD D N t κ (N A) + confD D N t κ A := by
    intro A
    simp only [confD, map_sub, Derivation.leibniz, smul_eq_mul, hND, hNt, hNκ, map_zero,
      derivation_two]
    ring
  have hNSt : N (confS D t κ S) = 2 * confS D t κ S := by
    simp only [confS, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      hNS, hNt, hNdk, hNddk, nsmul_eq_mul]
    push_cast
    ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [confP, hNφ]
    · simp only [confP, hNconfD, hNφ]
      have : confD D N t κ (0 : R) = 0 := by simp [confD]
      rw [this, zero_add]
      push_cast
      ring
    · rw [confP, map_sub, hNconfD, ih (n + 1) (by omega), confD_natCast_mul,
        Derivation.leibniz, Derivation.leibniz, ih n (by omega), Derivation.map_algebraMap,
        hNSt]
      simp only [smul_eq_mul]
      push_cast
      ring

/-- **Lemma 7, conformal variation identity** `Ṗₙ = -½ κ Pₙ - aₙ dκ Pₙ₋₁` (`a₀ = 0`). Here
`T = d/dt` commutes with `D` and `N`, `T t = 1`, `κ` and `S = S_h` are `t`-independent, `N`
measures rank, `[N, D] = D`, and `φ_t = e^{-tκ/2} φ` has `T φ_t = -½ κ φ_t`. -/
theorem conformal_variation (hND : ∀ r, N (D r) = D (N r) + D r) (hTD : ∀ r, T (D r) = D (T r))
    (hTN : ∀ r, T (N r) = N (T r)) (hTt : T t = 1) (hNt : N t = 0) (hTκ : T κ = 0)
    (hNκ : N κ = 0) (hTS : T S = 0) (hNS : N S = 2 * S)
    (hTφ : T φ = -(algebraMap ℚ R (1 / 2) * κ * φ)) (hNφ : N φ = 0) (n : ℕ) :
    T (confP D N t κ S φ n) = -(algebraMap ℚ R (1 / 2) * κ * confP D N t κ S φ n) -
      algebraMap ℚ R (confA n) * D κ * confP D N t κ S φ (n - 1) := by
  have hTdk : T (D κ) = 0 := by rw [hTD, hTκ, map_zero]
  have hNdk : N (D κ) = D κ := by rw [hND, hNκ, map_zero, zero_add]
  have hTconfD : ∀ A : R, T (confD D N t κ A) = confD D N t κ (T A) - 2 * D κ * N A := by
    intro A
    simp only [confD, map_sub, Derivation.leibniz, smul_eq_mul, hTD, hTN, hTt, hTκ,
      map_zero, derivation_two]
    ring
  have hconfDκ : confD D N t κ κ = D κ := by simp [confD, hNκ]
  have hTSt : T (confS D t κ S) = -confD D N t κ (D κ) := by
    simp only [confS, confD, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, hTS, hTt, hTdk, hTD, hNdk, nsmul_eq_mul, map_zero]
    push_cast
    ring
  have hrank := rank_confP hND hNt hNκ hNS hNφ
  have hrec := confP_succ D N t κ S φ
  -- two-step induction
  suffices h : ∀ n, T (confP D N t κ S φ n) = -(algebraMap ℚ R (1 / 2) * κ * confP D N t κ S φ n) -
      algebraMap ℚ R (confA n) * D κ * confP D N t κ S φ (n - 1) ∧
      T (confP D N t κ S φ (n + 1)) = -(algebraMap ℚ R (1 / 2) * κ * confP D N t κ S φ (n + 1)) -
      algebraMap ℚ R (confA (n + 1)) * D κ * confP D N t κ S φ n from (h n).1
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [confP, hTφ, confA_zero], ?_⟩
    have hA1 : confA 1 = 1 / 2 := by norm_num [confA]
    simp only [confP, hTconfD, hTφ, hNφ, mul_zero, sub_zero, hA1]
    rw [show -(algebraMap ℚ R (1 / 2) * κ * φ) = algebraMap ℚ R (-(1 / 2)) * (κ * φ) by
      rw [map_neg]; ring, confD_algebraMap_mul, confD_mul, hconfDκ, map_neg]
    ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [hrec (n + 1), Nat.add_sub_cancel, map_sub, hTconfD, ih.2, Derivation.leibniz,
      Derivation.leibniz, Derivation.map_algebraMap, ih.1, hTSt, hrank (n + 1)]
    have e1 : confD D N t κ (-(algebraMap ℚ R (1 / 2) * κ * confP D N t κ S φ (n + 1)) -
        algebraMap ℚ R (confA (n + 1)) * D κ * confP D N t κ S φ n) =
        -(algebraMap ℚ R (1 / 2) * (D κ * confP D N t κ S φ (n + 1) +
            κ * confD D N t κ (confP D N t κ S φ (n + 1)))) -
          algebraMap ℚ R (confA (n + 1)) * (confD D N t κ (D κ) * confP D N t κ S φ n +
            D κ * confD D N t κ (confP D N t κ S φ n)) := by
      rw [show -(algebraMap ℚ R (1 / 2) * κ * confP D N t κ S φ (n + 1)) -
          algebraMap ℚ R (confA (n + 1)) * D κ * confP D N t κ S φ n =
          algebraMap ℚ R (-(1 / 2)) * (κ * confP D N t κ S φ (n + 1)) +
            algebraMap ℚ R (-confA (n + 1)) * (D κ * confP D N t κ S φ n) by
        simp only [map_neg]; ring]
      rw [confD_add, confD_algebraMap_mul, confD_algebraMap_mul, confD_mul, confD_mul, hconfDκ]
      simp only [map_neg]
      ring
    rw [e1]
    have hrn := hrec n
    have hA := confA_succ (n + 1)
    have hA' : algebraMap ℚ R (confA (n + 1 + 1)) =
        algebraMap ℚ R (confA (n + 1)) + 2 * ((n : R) + 1) + algebraMap ℚ R (1 / 2) := by
      rw [hA, map_add, map_add, map_mul, map_natCast]
      push_cast
      simp only [map_ofNat]
    rw [hA']
    simp only [smul_eq_mul]
    rw [hrn]
    push_cast
    ring

end Conformal

/-! #### Integration of the triangular system at `i` -/

section MomentFlow

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The moments `pₙ(τ) = Pₙ(i; τ)` solve the triangular system `(eq:trans)`:
`ṗ₀ = 0`, `ṗₙ = -aₙ v pₙ₋₁` (`a₀ = 0`). -/
def IsMomentFlow (v : A) (p : ℕ → ℝ → A) : Prop :=
  ∀ n τ, HasDerivAt (p n) (-((confA n : ℝ) • (v * p (n - 1) τ))) τ

theorem const_of_hasDerivAt_zero {f : ℝ → A} (hf : ∀ τ, HasDerivAt f 0 τ) (τ : ℝ) :
    f τ = f 0 :=
  is_const_of_deriv_eq_zero (fun τ => (hf τ).differentiableAt) (fun τ => (hf τ).deriv) τ 0

/-- **Origin invariance for `v = 0`**: every moment is unchanged along the flow. -/
theorem IsMomentFlow.const_of_v_zero {p : ℕ → ℝ → A} (hp : IsMomentFlow 0 p) (n : ℕ) (τ : ℝ) :
    p n τ = p n 0 :=
  const_of_hasDerivAt_zero (fun τ => by simpa using hp n τ) τ

/-- **Least occupied rank is origin-independent.** If `pₖ(0) = 0` for `k < ℓ`, then `pₖ ≡ 0` for
`k < ℓ`, `p_ℓ` is constant, and `p_{ℓ+1}(1) = p_{ℓ+1}(0) - a_{ℓ+1} v p_ℓ(0)`. -/
theorem IsMomentFlow.least_rank {v : A} {p : ℕ → ℝ → A} (hp : IsMomentFlow v p) {ℓ : ℕ}
    (h0 : ∀ k < ℓ, p k 0 = 0) :
    (∀ k < ℓ, ∀ τ, p k τ = 0) ∧ (∀ τ, p ℓ τ = p ℓ 0) ∧
      p (ℓ + 1) 1 = p (ℓ + 1) 0 - (confA (ℓ + 1) : ℝ) • (v * p ℓ 0) := by
  have hlow : ∀ k < ℓ, ∀ τ, p k τ = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk τ
      rw [const_of_hasDerivAt_zero (f := p 0) (fun τ => by simpa [confA_zero] using hp 0 τ) τ,
        h0 0 hk]
    | succ k ih =>
      intro hk τ
      have hd : ∀ τ, HasDerivAt (p (k + 1)) 0 τ := fun τ => by
        simpa [ih (by omega) τ] using hp (k + 1) τ
      rw [const_of_hasDerivAt_zero hd τ, h0 (k + 1) hk]
  have hℓ : ∀ τ, p ℓ τ = p ℓ 0 := by
    have hd : ∀ τ, HasDerivAt (p ℓ) 0 τ := fun τ => by
      rcases Nat.eq_zero_or_pos ℓ with h | h
      · subst h; simpa [confA_zero] using hp 0 τ
      · simpa [hlow (ℓ - 1) (by omega) τ] using hp ℓ τ
    exact const_of_hasDerivAt_zero hd
  refine ⟨hlow, hℓ, ?_⟩
  set c : A := -((confA (ℓ + 1) : ℝ) • (v * p ℓ 0))
  have hg : ∀ τ, HasDerivAt (fun σ => p (ℓ + 1) σ - σ • c) 0 τ := fun τ => by
    have h1 := hp (ℓ + 1) τ
    rw [Nat.add_sub_cancel, hℓ τ] at h1
    have h2 := (hasDerivAt_id τ).smul_const c
    have h3 := h1.sub h2
    have e : -((confA (ℓ + 1) : ℝ) • (v * p ℓ 0)) - (1 : ℝ) • c = 0 := by simp [c]
    rw [e] at h3
    exact h3
  have := const_of_hasDerivAt_zero hg 1
  simp only [one_smul, zero_smul, sub_zero] at this
  rw [← this]
  simp only [c, sub_neg_eq_add]
  abel

/-- **Bridge**: if `ev τ : R →+* A` evaluates fields at `i` along `κ_τ = τ κ` (so that
`τ ↦ ev τ r` has derivative `ev τ (T r)`), with `κ(i) = 0` and `dκ(i) = v`, then the evaluated
Geroch–Hansen moments solve the triangular system `(eq:trans)`. -/
theorem conformal_moment_flow {R : Type*} [CommRing R] [Algebra ℚ R] {D N T : Derivation ℚ R R}
    {t κ S φ : R} (hND : ∀ r, N (D r) = D (N r) + D r) (hTD : ∀ r, T (D r) = D (T r))
    (hTN : ∀ r, T (N r) = N (T r)) (hTt : T t = 1) (hNt : N t = 0) (hTκ : T κ = 0)
    (hNκ : N κ = 0) (hTS : T S = 0) (hNS : N S = 2 * S)
    (hTφ : T φ = -(algebraMap ℚ R (1 / 2) * κ * φ)) (hNφ : N φ = 0)
    (ev : ℝ → R →+* A) (hev : ∀ r τ, HasDerivAt (fun σ => ev σ r) (ev τ (T r)) τ)
    (hκ : ∀ τ, ev τ κ = 0) {v : A} (hv : ∀ τ, ev τ (D κ) = v) :
    IsMomentFlow v (fun n τ => ev τ (confP D N t κ S φ n)) := by
  intro n τ
  have h := hev (confP D N t κ S φ n) τ
  rw [conformal_variation hND hTD hTN hTt hNt hTκ hNκ hTS hNS hTφ hNφ n] at h
  have hq : ∀ q : ℚ, ev τ (algebraMap ℚ R q) = algebraMap ℝ A (q : ℝ) := fun q =>
    RingHom.congr_fun (RingHom.ext_rat ((ev τ).comp (algebraMap ℚ R))
      ((algebraMap ℝ A).comp (Rat.castHom ℝ))) q
  simp only [map_sub, map_neg, map_mul, hq, hκ, hv, mul_zero, zero_mul, neg_zero,
    zero_sub] at h
  simpa [Algebra.smul_def, mul_assoc] using h

/-- Non-vacuity of the triangular system with `v ≠ 0`: the explicit flow
`pₙ(τ) = (-1)ⁿ a₁ ⋯ aₙ τⁿ / n!` (`v = 1`), whose first moment does move. -/
theorem exists_momentFlow :
    ∃ p : ℕ → ℝ → ℝ, IsMomentFlow (1 : ℝ) p ∧ p 0 0 = 1 ∧ p 1 1 ≠ p 1 0 := by
  let c : ℕ → ℝ := fun n => (-1) ^ n * (∏ k ∈ Finset.range n, (confA (k + 1) : ℝ))
  refine ⟨fun n τ => c n * τ ^ n / n.factorial, fun n τ => ?_, by simp [c], ?_⟩
  · rcases n with _ | m
    · simpa [c, confA_zero] using hasDerivAt_const τ (1 : ℝ)
    · have h := ((hasDerivAt_pow (m + 1) τ).const_mul (c (m + 1))).div_const
        ((m + 1).factorial : ℝ)
      convert h using 1
      simp only [c, Finset.prod_range_succ, Nat.add_sub_cancel, Nat.factorial_succ, smul_eq_mul]
      push_cast
      field_simp
      ring
  · simp [c, confA]
    norm_num

end MomentFlow

/-! #### A non-degenerate model of the conformal-variation hypotheses

`R = ℚ[x, e]⟦t⟧` with `κ = x`, the rank-one generator `e` (`dκ = e`), `D = e ∂ₓ`, `N = e ∂ₑ`
(extended coefficientwise), `T = d/dt`, `S = e²`, and `φ_t = exp(-t x / 2)`. -/

section ConformalModel

/-- Coefficients `ℚ[x, e]` of the model (`x = X 0`, `e = X 1`). -/
abbrev ModelA := MvPolynomial (Fin 2) ℚ

/-- Coefficientwise extension of a derivation of `ℚ[x, e]` to power series in `t`. -/
noncomputable def coeffwiseDeriv (δ : Derivation ℚ ModelA ModelA) :
    Derivation ℚ (PowerSeries ModelA) (PowerSeries ModelA) :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun n => δ (PowerSeries.coeff n f)
      map_add' := fun f g => PowerSeries.ext fun n => by simp
      map_smul' := fun q f => PowerSeries.ext fun n => by
        simp only [PowerSeries.coeff_mk, RingHom.id_apply]
        rw [show PowerSeries.coeff n (q • f) = q • PowerSeries.coeff n f from
            LinearMap.map_smul_of_tower _ _ _,
          show PowerSeries.coeff n (q • PowerSeries.mk fun n => δ (PowerSeries.coeff n f)) =
            q • PowerSeries.coeff n (PowerSeries.mk fun n => δ (PowerSeries.coeff n f)) from
            LinearMap.map_smul_of_tower _ _ _,
          PowerSeries.coeff_mk, δ.map_smul] }
    (fun f g => PowerSeries.ext fun n => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, smul_eq_mul,
        map_add, PowerSeries.coeff_mul, map_sum, Derivation.leibniz, Finset.sum_add_distrib]
      congr 1
      exact Finset.Nat.sum_antidiagonal_swap (f := fun p =>
        PowerSeries.coeff p.1 g * δ (PowerSeries.coeff p.2 f)))

@[simp] theorem coeff_coeffwiseDeriv (δ : Derivation ℚ ModelA ModelA) (f : PowerSeries ModelA)
    (n : ℕ) : PowerSeries.coeff n (coeffwiseDeriv δ f) = δ (PowerSeries.coeff n f) := by
  simp [coeffwiseDeriv]

/-- `D₀ = e ∂ₓ` on `ℚ[x, e]`. -/
noncomputable def modelD0 : Derivation ℚ ModelA ModelA := (MvPolynomial.X 1 : ModelA) • MvPolynomial.pderiv 0

/-- `N₀ = e ∂ₑ` on `ℚ[x, e]` (rank in `e`). -/
noncomputable def modelN0 : Derivation ℚ ModelA ModelA := (MvPolynomial.X 1 : ModelA) • MvPolynomial.pderiv 1

theorem modelD0_X0 : modelD0 (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [modelD0, MvPolynomial.pderiv_X]

theorem modelD0_X1 : modelD0 (MvPolynomial.X 1) = 0 := by
  simp [modelD0, MvPolynomial.pderiv_X]

theorem modelN0_X0 : modelN0 (MvPolynomial.X 0) = 0 := by
  simp [modelN0, MvPolynomial.pderiv_X]

theorem modelN0_X1 : modelN0 (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [modelN0, MvPolynomial.pderiv_X]

theorem modelN0_D0 (a : ModelA) : modelN0 (modelD0 a) = modelD0 (modelN0 a) + modelD0 a := by
  have h : ⁅modelN0, modelD0⁆ = modelD0 := MvPolynomial.derivation_ext fun i => by
    fin_cases i
    · simp [Derivation.commutator_apply, modelD0_X0, modelN0_X0, modelN0_X1]
    · simp [Derivation.commutator_apply, modelD0_X1, modelN0_X1]
  have := congrArg (fun δ : Derivation ℚ ModelA ModelA => δ a) h
  simp only [Derivation.commutator_apply] at this
  linear_combination this

/-- The rank-raising derivation `D = e ∂ₓ` (coefficientwise). -/
noncomputable def modelD : Derivation ℚ (PowerSeries ModelA) (PowerSeries ModelA) :=
  coeffwiseDeriv modelD0

/-- The rank operator `N = e ∂ₑ` (coefficientwise). -/
noncomputable def modelN : Derivation ℚ (PowerSeries ModelA) (PowerSeries ModelA) :=
  coeffwiseDeriv modelN0

/-- The variation `T = d/dt`. -/
noncomputable def modelT : Derivation ℚ (PowerSeries ModelA) (PowerSeries ModelA) :=
  Derivation.restrictScalars ℚ (PowerSeries.derivative (R := ModelA))

theorem modelT_apply (f : PowerSeries ModelA) : modelT f = PowerSeries.derivative f := rfl

theorem coeff_modelT (f : PowerSeries ModelA) (n : ℕ) :
    PowerSeries.coeff n (modelT f) = PowerSeries.coeff (n + 1) f * (n + 1) := by
  rw [modelT_apply]
  exact PowerSeries.coeff_derivative f n

/-- `φ_t = exp(-t x / 2)`. -/
noncomputable def modelφ : PowerSeries ModelA :=
  PowerSeries.mk fun n => algebraMap ℚ ModelA ((-1 / 2) ^ n / n.factorial) * MvPolynomial.X 0 ^ n

theorem derivation_natCast_mul (δ : Derivation ℚ ModelA ModelA) (a : ModelA) (k : ℕ) :
    δ (a * (k : ModelA)) = δ a * k := by
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- **The model satisfies every hypothesis of `conformal_variation`, non-degenerately.** -/
theorem conformal_model :
    (∀ r, modelN (modelD r) = modelD (modelN r) + modelD r) ∧
    (∀ r, modelT (modelD r) = modelD (modelT r)) ∧
    (∀ r, modelT (modelN r) = modelN (modelT r)) ∧
    modelT PowerSeries.X = 1 ∧ modelN PowerSeries.X = 0 ∧
    modelT (PowerSeries.C (MvPolynomial.X 0)) = 0 ∧ modelN (PowerSeries.C (MvPolynomial.X 0)) = 0 ∧
    modelT (PowerSeries.C (MvPolynomial.X 1 ^ 2)) = 0 ∧
    modelN (PowerSeries.C (MvPolynomial.X 1 ^ 2)) = 2 * PowerSeries.C (MvPolynomial.X 1 ^ 2) ∧
    modelT modelφ = -(algebraMap ℚ (PowerSeries ModelA) (1 / 2) * PowerSeries.C (MvPolynomial.X 0) *
      modelφ) ∧
    modelN modelφ = 0 ∧
    PowerSeries.C (MvPolynomial.X 0 : ModelA) ≠ 0 ∧
    modelD (PowerSeries.C (MvPolynomial.X 0)) ≠ 0 ∧ modelφ ≠ 0 := by
  refine ⟨fun r => PowerSeries.ext fun n => ?_, fun r => PowerSeries.ext fun n => ?_,
    fun r => PowerSeries.ext fun n => ?_, ?_, PowerSeries.ext fun n => ?_, ?_,
    PowerSeries.ext fun n => ?_, ?_, PowerSeries.ext fun n => ?_, PowerSeries.ext fun n => ?_,
    PowerSeries.ext fun n => ?_, ?_, ?_, ?_⟩
  · simp [modelD, modelN, modelN0_D0]
  · simp only [modelD, coeff_modelT, coeff_coeffwiseDeriv]
    rw [show ((n : ModelA) + 1) = ((n + 1 : ℕ) : ModelA) by push_cast; ring,
      derivation_natCast_mul]
  · simp only [modelN, coeff_modelT, coeff_coeffwiseDeriv]
    rw [show ((n : ModelA) + 1) = ((n + 1 : ℕ) : ModelA) by push_cast; ring,
      derivation_natCast_mul]
  · rw [modelT_apply]; exact PowerSeries.derivative_X
  · simp only [modelN, coeff_coeffwiseDeriv, PowerSeries.coeff_X, map_zero]
    split_ifs <;> simp
  · rw [modelT_apply]; exact PowerSeries.derivative_C
  · simp only [modelN, coeff_coeffwiseDeriv, PowerSeries.coeff_C, map_zero]
    split_ifs <;> simp [modelN0_X0]
  · rw [modelT_apply]; exact PowerSeries.derivative_C
  · rw [show (2 : PowerSeries ModelA) = PowerSeries.C (2 : ModelA) from (map_ofNat _ 2).symm,
      ← map_mul]
    simp only [modelN, coeff_coeffwiseDeriv, PowerSeries.coeff_C]
    split_ifs
    · simp only [Derivation.leibniz_pow, modelN0_X1, nsmul_eq_mul, smul_eq_mul]
      push_cast; ring
    · simp
  · rw [coeff_modelT, PowerSeries.algebraMap_apply, mul_assoc, map_neg,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    simp only [modelφ, PowerSeries.coeff_mk]
    have hq : ((-1 / 2 : ℚ) ^ (n + 1) / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) =
        -(1 / 2) * ((-1 / 2) ^ n / (n.factorial : ℚ)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have := congrArg (fun q => algebraMap ℚ ModelA q * (MvPolynomial.X 0 : ModelA) ^ (n + 1)) hq
    simp only [map_mul, map_neg, map_add, map_natCast, map_one] at this ⊢
    linear_combination this
  · simp only [modelN, coeff_coeffwiseDeriv, modelφ, PowerSeries.coeff_mk, Derivation.leibniz,
      Derivation.leibniz_pow, modelN0_X0, Derivation.map_algebraMap, smul_zero, add_zero,
      map_zero]
  · intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp [PowerSeries.coeff_C, MvPolynomial.X_ne_zero] at this
  · intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp [modelD, PowerSeries.coeff_C, modelD0_X0, MvPolynomial.X_ne_zero] at this
  · intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp [modelφ] at this

/-- `d/dX` on `ℝ[X]` as a `ℚ`-derivation. -/
noncomputable def polyDeriv : Derivation ℚ (Polynomial ℝ) (Polynomial ℝ) :=
  Derivation.mk' (Polynomial.derivative.restrictScalars ℚ) (fun a b => by
    simp only [LinearMap.coe_restrictScalars, Polynomial.derivative_mul, smul_eq_mul]
    ring)

/-- Non-vacuity of the hypotheses of `conformal_moment_flow`: polynomial evaluation along the
flow of the flat data (`D = N = 0`, `κ = 0`, `φ = 1`), with nonzero monopole `p₀ ≡ 1`. -/
theorem conformal_bridge_witness :
    IsMomentFlow (0 : ℝ) (fun n τ => Polynomial.evalRingHom τ
      (confP (0 : Derivation ℚ (Polynomial ℝ) (Polynomial ℝ)) 0 Polynomial.X 0 0 1 n)) ∧
    ∀ τ, Polynomial.evalRingHom τ
      (confP (0 : Derivation ℚ (Polynomial ℝ) (Polynomial ℝ)) 0 Polynomial.X 0 0 1 0) = 1 := by
  refine ⟨conformal_moment_flow (T := polyDeriv) (by simp) (by simp) (by simp) ?_ (by simp)
    (by simp) (by simp) (by simp) (by simp) ?_ (by simp) (fun τ => Polynomial.evalRingHom τ)
    (fun r τ => Polynomial.hasDerivAt r τ) (by simp) (by simp), fun τ => by simp [confP]⟩
  · show Polynomial.derivative Polynomial.X = 1
    exact Polynomial.derivative_X
  · show Polynomial.derivative (1 : Polynomial ℝ) = _
    simp

end ConformalModel

/-! ### Proposition 11 (`prop:construction`): the outer prescribed-moment contraction -/

section Prescribed

/-- Pairs `U = (U_M, U_J)` of potentials in `X₂`. -/
abbrev Pot2 := XSpace 2 × XSpace 2

/-- Pairs of sources in `X₀`. -/
abbrev Src0 := XSpace 0 × XSpace 0

/-- The componentwise flat Laplace right inverse `𝓛 × 𝓛`. -/
noncomputable def lapInv2 : Src0 →L[ℝ] Pot2 := lapInv.prodMap lapInv

theorem lapInv2_apply (F : Src0) : lapInv2 F = (lapInv F.1, lapInv F.2) := rfl

theorem norm_lapInv2_apply_le (F : Src0) : ‖lapInv2 F‖ ≤ 3 / 4 * ‖F‖ := by
  rw [lapInv2_apply, norm_prod_le_iff]
  exact ⟨(norm_lapInv_apply_le _).trans (by gcongr; exact norm_fst_le F),
    (norm_lapInv_apply_le _).trans (by gcongr; exact norm_snd_le F)⟩

/-- **The bounds of Lemma 10 on `ℱ`** (`‖ℱ(U)‖ = O(δ³)`, Lipschitz `O(δ²)`) on the ball
`‖U‖ ≤ δ` of `X₂ × X₂`, with the smallness of `δ` used in Proposition 11. -/
structure OuterBounds (ℱ : Pot2 → Src0) (δ C₁ C₂ : ℝ) : Prop where
  pos : 0 < δ
  size : ∀ U : Pot2, ‖U‖ ≤ δ → ‖ℱ U‖ ≤ C₁ * δ ^ 3
  lip : ∀ U V : Pot2, ‖U‖ ≤ δ → ‖V‖ ≤ δ → ‖ℱ U - ℱ V‖ ≤ C₂ * δ ^ 2 * ‖U - V‖
  small₁ : C₁ * δ ^ 2 ≤ 1 / 2
  small₂ : C₂ * δ ^ 2 ≤ 2 / 3

/-- The outer fixed-point map `U ↦ U⁰ + 𝓛 ℱ(U)`. -/
noncomputable def outerMap (U₀ : Pot2) (ℱ : Pot2 → Src0) (U : Pot2) : Pot2 := U₀ + lapInv2 (ℱ U)

variable {ℱ : Pot2 → Src0} {δ C₁ C₂ : ℝ} {U₀ : Pot2}

theorem mapsTo_outerMap (hB : OuterBounds ℱ δ C₁ C₂) (hU₀ : ‖U₀‖ ≤ δ / 2) :
    Set.MapsTo (outerMap U₀ ℱ) (Metric.closedBall 0 δ) (Metric.closedBall 0 δ) := by
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right] at hU ⊢
  have h1 := norm_lapInv2_apply_le (ℱ U)
  have h2 := hB.size U hU
  have h3 : C₁ * δ ^ 3 ≤ δ / 2 := by nlinarith [hB.small₁, hB.pos]
  calc ‖U₀ + lapInv2 (ℱ U)‖ ≤ ‖U₀‖ + ‖lapInv2 (ℱ U)‖ := norm_add_le _ _
    _ ≤ δ := by nlinarith [norm_nonneg (ℱ U)]

theorem norm_outerMap_sub_le (hB : OuterBounds ℱ δ C₁ C₂) {U V : Pot2} (hU : ‖U‖ ≤ δ)
    (hV : ‖V‖ ≤ δ) : ‖outerMap U₀ ℱ U - outerMap U₀ ℱ V‖ ≤ 1 / 2 * ‖U - V‖ := by
  have e : outerMap U₀ ℱ U - outerMap U₀ ℱ V = lapInv2 (ℱ U - ℱ V) := by
    rw [outerMap, outerMap, map_sub]; abel
  rw [e]
  refine (norm_lapInv2_apply_le _).trans ?_
  have h := hB.lip U V hU hV
  have h2 : C₂ * δ ^ 2 * ‖U - V‖ ≤ 2 / 3 * ‖U - V‖ :=
    mul_le_mul_of_nonneg_right hB.small₂ (norm_nonneg _)
  linarith

/-- **Proposition 11, contraction**: `U ↦ U⁰ + 𝓛 ℱ(U)` is `ContractingWith (1/2)` on the closed
ball `‖U‖ ≤ δ` whenever `‖U⁰‖ ≤ δ/2`. -/
theorem outerMap_contracting (hB : OuterBounds ℱ δ C₁ C₂) (hU₀ : ‖U₀‖ ≤ δ / 2) :
    ContractingWith (1 / 2) ((mapsTo_outerMap hB hU₀).restrict (outerMap U₀ ℱ)
      (Metric.closedBall 0 δ) (Metric.closedBall 0 δ)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun U V => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have hU := U.2
  have hV := V.2
  rw [Metric.mem_closedBall, dist_zero_right] at hU hV
  simpa using norm_outerMap_sub_le hB hU hV

theorem existsUnique_outer (hB : OuterBounds ℱ δ C₁ C₂) (hU₀ : ‖U₀‖ ≤ δ / 2) :
    ∃! U : Pot2, ‖U‖ ≤ δ ∧ outerMap U₀ ℱ U = U := by
  have : CompleteSpace (Metric.closedBall (0 : Pot2) δ) :=
    Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty (Metric.closedBall (0 : Pot2) δ) :=
    ⟨⟨0, Metric.mem_closedBall_self hB.pos.le⟩⟩
  have hc := outerMap_contracting hB hU₀
  set U := ContractingWith.fixedPoint _ hc
  have hfix : outerMap U₀ ℱ U.1 = U.1 :=
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hc)
  have hU := U.2
  rw [Metric.mem_closedBall, dist_zero_right] at hU
  refine ⟨U.1, ⟨hU, hfix⟩, fun V hV => ?_⟩
  have h := norm_outerMap_sub_le (U₀ := U₀) hB hV.1 hU
  rw [hV.2, hfix] at h
  have : ‖V - U.1‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (V - U.1)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- **The fixed point keeps the STF jets of the harmonic seed** (Lemma 9: the correction
`𝓛 ℱ(U)` is `s`-divisible). -/
theorem outer_fixed_jets {U : Pot2} (hfix : outerMap U₀ ℱ U = U) (n : ℕ) :
    stfProj n (jetAtZero n U.1) = stfProj n (jetAtZero n U₀.1) ∧
      stfProj n (jetAtZero n U.2) = stfProj n (jetAtZero n U₀.2) := by
  rw [← hfix]
  simp only [outerMap, lapInv2_apply, Prod.fst_add, Prod.snd_add]
  have h0 : ∀ F : XSpace 0, stfProj n (jetL 2 n (lapInv F)) = 0 := fun F =>
    stfProj_jetAtZero_of_isSDivisible (isSDivisible_lapInv F) n
  refine ⟨?_, ?_⟩
  · rw [jetAtZero, map_add, map_add, h0, add_zero]; rfl
  · rw [jetAtZero, map_add, map_add, h0, add_zero]; rfl

/-- **The fixed point solves `Δ U = ℱ(U)`** with genuine second derivatives on the open
quarter-cube, when the seed is harmonic. -/
theorem outer_fixed_laplacian {U : Pot2} (hfix : outerMap U₀ ℱ U = U) (hM : lapX U₀.1 = 0)
    (hJ : lapX U₀.2 = 0) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) :
    ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (ℱ U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (ℱ U).2 x := by
  have hb := inBox_of_open hx
  refine ⟨?_, ?_⟩
  · rw [laplacian_evalX _ hx]
    conv_lhs => rw [← hfix]
    simp only [outerMap, lapInv2_apply, Prod.fst_add, map_add, hM, zero_add]
    exact evalX_lapX_lapInv _ hb
  · rw [laplacian_evalX _ hx]
    conv_lhs => rw [← hfix]
    simp only [outerMap, lapInv2_apply, Prod.snd_add, map_add, hJ, zero_add]
    exact evalX_lapX_lapInv _ hb

/-- Norm bound for the harmonic potential with prescribed jets. -/
theorem norm_harmonicPotential_le {M : (n : ℕ) → Tensor n} {C L : ℝ}
    (hCL : ∀ n, |‖M n‖| ≤ C * L ^ n * n.factorial) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₀ : ρ ≤ 1 / (6 * (|L| + 1))) :
    ‖harmonicPotential ρ M‖ ≤ |C| * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 2) ^ n := by
  have hr : 3 * ρ * |L| ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hρ₀
    nlinarith [abs_nonneg L]
  have hr0 : 0 ≤ 3 * ρ * |L| := by positivity
  have hb : ∀ n : ℕ, ‖ρ ^ n • stfPoly n (M n)‖ ≤ |C| * (((n : ℝ) + 1) ^ 2 * (1 / 2) ^ n) := by
    intro n
    have hMn := factorialClass_norm_le hCL n
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hρ]
    calc ρ ^ n * ‖stfPoly n (M n)‖
        ≤ ρ ^ n * (((n : ℝ) + 1) ^ 2 * 3 ^ n / n.factorial * (|C| * |L| ^ n * n.factorial)) := by
          gcongr
          exact (norm_stfPoly_le _).trans (mul_le_mul_of_nonneg_left hMn (by positivity))
      _ = |C| * (((n : ℝ) + 1) ^ 2 * (3 * ρ * |L|) ^ n) := by
          have : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ |C| * (((n : ℝ) + 1) ^ 2 * (1 / 2) ^ n) := by gcongr
  rw [harmonicPotential, ← tsum_mul_left]
  exact tsum_of_norm_bounded (summable_sq_geom.mul_left |C|).hasSum hb

/-- The dilated harmonic seed `U⁰_ρ(x) = ρ U⁰(ρ x)` of Proposition 11. -/
noncomputable def harmonicSeed (ρ : ℝ) (M J : (n : ℕ) → Tensor n) : Pot2 :=
  (ρ • harmonicPotential ρ M, ρ • harmonicPotential ρ J)

/-- **Proposition 11, prescribed moments.** For STF sequences `(Mₙ, Jₙ)` of factorial class and
any nonlinearity `ℱ` with the bounds of Lemma 10 on `‖U‖ ≤ δ`, there is a dilation `ρ > 0` and a
unique `U` in the ball with `U = U⁰_ρ + 𝓛 ℱ(U)`. It is real analytic on the open quarter-cube,
solves `Δ U = ℱ(U)` there, and has STF Taylor jets `ρⁿ⁺¹ Mₙ`, `ρⁿ⁺¹ Jₙ` (the dilation
`U_ρ(x) = ρ U(ρx)` scales rank-`n` moments by `ρⁿ⁺¹`). -/
theorem prescribed_moments {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J)
    (hB : OuterBounds ℱ δ C₁ C₂) :
    ∃ ρ > 0, ∃ U : Pot2, ‖U‖ ≤ δ ∧ outerMap (harmonicSeed ρ M J) ℱ U = U ∧
      (∀ V : Pot2, ‖V‖ ≤ δ → outerMap (harmonicSeed ρ M J) ℱ V = V → V = U) ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
      (∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
        ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
          evalX (ℱ U).1 x ∧
        ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
          evalX (ℱ U).2 x) ∧
      AnalyticOnNhd ℝ (evalX U.1) {y | ∀ i, |y i| < 1 / 4} ∧
      AnalyticOnNhd ℝ (evalX U.2) {y | ∀ i, |y i| < 1 / 4} := by
  obtain ⟨ρM, hρM, hsM⟩ := harmonicPotential_spec hM hFM
  obtain ⟨ρJ, hρJ, hsJ⟩ := harmonicPotential_spec hJ hFJ
  obtain ⟨CM, LM, hCLM⟩ := hFM
  obtain ⟨CJ, LJ, hCLJ⟩ := hFJ
  set K := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n
  have hK : 0 ≤ K := tsum_nonneg fun n => by positivity
  set ρ := min (min ρM ρJ) (min (min (1 / (6 * (|LM| + 1))) (1 / (6 * (|LJ| + 1))))
    (δ / (2 * ((|CM| + |CJ|) * K + 1)))) with hρdef
  have hδ := hB.pos
  have hρ : 0 < ρ := by
    simp only [hρdef, lt_min_iff]
    refine ⟨⟨hρM, hρJ⟩, ⟨⟨by positivity, by positivity⟩, by positivity⟩⟩
  have hρM' : ρ ≤ ρM := (min_le_left _ _).trans (min_le_left _ _)
  have hρJ' : ρ ≤ ρJ := (min_le_left _ _).trans (min_le_right _ _)
  have hρLM : ρ ≤ 1 / (6 * (|LM| + 1)) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρLJ : ρ ≤ 1 / (6 * (|LJ| + 1)) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρδ : ρ ≤ δ / (2 * ((|CM| + |CJ|) * K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨-, hlM, -, hjM⟩ := hsM ρ hρ hρM'
  obtain ⟨-, hlJ, -, hjJ⟩ := hsJ ρ hρ hρJ'
  have hnM := norm_harmonicPotential_le hCLM hρ hρLM
  have hnJ := norm_harmonicPotential_le hCLJ hρ hρLJ
  have hU₀ : ‖harmonicSeed ρ M J‖ ≤ δ / 2 := by
    have hden : 0 < 2 * ((|CM| + |CJ|) * K + 1) := by positivity
    have hρK : ρ * ((|CM| + |CJ|) * K + 1) ≤ δ / 2 := by
      rw [le_div_iff₀ hden] at hρδ
      linarith
    have h1 : ‖harmonicPotential ρ M‖ ≤ (|CM| + |CJ|) * K + 1 := by
      nlinarith [mul_nonneg (abs_nonneg CJ) hK]
    have h2 : ‖harmonicPotential ρ J‖ ≤ (|CM| + |CJ|) * K + 1 := by
      nlinarith [mul_nonneg (abs_nonneg CM) hK]
    rw [harmonicSeed, norm_prod_le_iff, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact ⟨(mul_le_mul_of_nonneg_left h1 hρ.le).trans hρK,
      (mul_le_mul_of_nonneg_left h2 hρ.le).trans hρK⟩
  obtain ⟨U, ⟨hU, hfix⟩, huniq⟩ := existsUnique_outer hB hU₀
  have hseed1 : lapX (harmonicSeed ρ M J).1 = 0 := by
    simp [harmonicSeed, map_smul, hlM]
  have hseed2 : lapX (harmonicSeed ρ M J).2 = 0 := by
    simp [harmonicSeed, map_smul, hlJ]
  refine ⟨ρ, hρ, U, hU, hfix, fun V hV hV' => huniq V ⟨hV, hV'⟩, fun n => ?_, fun n => ?_,
    fun x hx => outer_fixed_laplacian hfix hseed1 hseed2 hx, analyticOnNhd_evalX _,
    analyticOnNhd_evalX _⟩
  · rw [(outer_fixed_jets hfix n).1]
    simp only [harmonicSeed, jetAtZero, map_smul]
    rw [← jetAtZero, hjM, map_smul, stfProj_of_mem (hM n), smul_smul, ← pow_succ']
  · rw [(outer_fixed_jets hfix n).2]
    simp only [harmonicSeed, jetAtZero, map_smul]
    rw [← jetAtZero, hjJ, map_smul, stfProj_of_mem (hJ n), smul_smul, ← pow_succ']

end Prescribed

/-! ### Non-vacuity witnesses for Lemma 6 and Proposition 11 -/

section Witnesses

/-- Flat eikonal data: `h = δ`, `Ω = s`, `Q = 1`, `B = 0` (the dilation limit). -/
noncomputable def flatEikonal : EikonalData where
  Q := 1
  B := fun _ => 0
  Ω := sElem 1
  hI := fun a b => if a = b then 1 else 0

theorem norm_sElem_one : ‖sElem 1‖ = 3 / 2 := by
  rw [sElem, norm_single, abs_one, one_mul]
  simp [idxWeight, qWeight, qDeg]
  norm_num

theorem flatEikonal_admissible : flatEikonal.Admissible where
  lowQ := by simpa [flatEikonal] using lowDeg_zero (p := 0) 2
  lowB := fun _ => lowDeg_zero 2
  lowΩ := fun m hm => by
    simp only [flatEikonal, sElem, coeff_single]
    split_ifs with h
    · subst h; simp [qDeg] at hm
    · rfl
  smallQ := by simp [flatEikonal]
  smallB := fun _ => by simp [flatEikonal]
  boundΩ := by rw [show flatEikonal.Ω = sElem 1 from rfl, norm_sElem_one]; norm_num
  boundH := fun a b => by
    simp only [flatEikonal]
    split_ifs <;> simp

theorem mono_ue (x : Fin 3 → ℝ) (a : Fin 3) : mono x (ue a, 0) = x a := by
  have h := mono_add_ue x 0 a 0
  rw [zero_add] at h
  rw [h]
  simp [mono]

theorem pdiff_sElem {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) (a : Fin 3) :
    pdiff (evalX (sElem 1)) x a = 2 * x a := by
  rw [pdiff_evalX (p := 0) _ hx, sElem, show (single 1 ((0 : Fin 3 → ℕ), 1) 1 : XSpace 1) =
    single (0 + 1) ((0 : Fin 3 → ℕ), 1) 1 from rfl, pderivX_single, one_smul,
    evalX_toX _ (inBox_of_open hx), evalF_dcol]
  simp only [Pi.zero_apply, CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one, mul_one,
    Nat.sub_self]
  rw [mono_ue]

theorem evalX_sElem (x : Fin 3 → ℝ) : evalX (sElem 1) x = radS x := by
  rw [sElem, evalX_single, one_mul]
  simp [mono]

/-- The flat data satisfy the geometric hypotheses of `eikonal_pde` at every point of the open
quarter-cube: `4 s · 1 = |ds|²` and `½ ∂ₐ s = xₐ`. -/
theorem flatEikonal_geometric {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) :
    (4 * evalX flatEikonal.Ω x * evalX flatEikonal.Q x = ∑ a : Fin 3, ∑ b : Fin 3,
      evalX (flatEikonal.hI a b) x * (pdiff (evalX flatEikonal.Ω) x a *
        pdiff (evalX flatEikonal.Ω) x b)) ∧
    (∀ a : Fin 3, 1 / 2 * ∑ b : Fin 3, evalX (flatEikonal.hI a b) x *
      pdiff (evalX flatEikonal.Ω) x b = x a + evalX (flatEikonal.B a) x) ∧
    (∀ a b : Fin 3, evalX (flatEikonal.hI a b) x = evalX (flatEikonal.hI b a) x) := by
  have hΩ : flatEikonal.Ω = sElem 1 := rfl
  have hh : ∀ a b : Fin 3, evalX (flatEikonal.hI a b) x = if a = b then 1 else 0 := fun a b => by
    simp only [flatEikonal]
    split_ifs <;> simp [evalX_one]
  have hQ : evalX flatEikonal.Q x = 1 := evalX_one x
  have hB : ∀ a, evalX (flatEikonal.B a) x = 0 := fun a => evalX_zero_elem x
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · rw [hQ, hΩ, evalX_sElem, radS_eq_sum]
    simp only [hh, pdiff_sElem hx, Fin.sum_univ_three]
    simp
    ring
  · rw [hB]
    simp only [hh, hΩ, pdiff_sElem hx]
    fin_cases a <;> simp
  · rw [hh, hh]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]

/-- **Non-vacuity of Lemma 6**: admissible eikonal data satisfying the geometric hypotheses
everywhere on the open quarter-cube, a nonzero prescribed differential, and a nonzero eikonal
solution. -/
theorem exists_eikonal_witness :
    ∃ (D : EikonalData) (v : Fin 3 → ℝ) (κ : XSpace 1), D.Admissible ∧ v ≠ 0 ∧
      ∑ a : Fin 3, |v a| ≤ 1 / 8000 ∧ κ ∈ eikBall ∧ D.eikMap v κ = κ ∧ κ ≠ 0 := by
  let v : Fin 3 → ℝ := fun a => if a = 0 then 1 / 8000 else 0
  have hv : ∑ a : Fin 3, |v a| ≤ 1 / 8000 := by
    simp [v, Fin.sum_univ_three]
  obtain ⟨κ, ⟨hκ, hfix⟩, -⟩ := EikonalData.existsUnique_eikonal flatEikonal_admissible hv
  refine ⟨flatEikonal, v, κ, flatEikonal_admissible, fun h => ?_, hv, hκ, hfix, fun h => ?_⟩
  · have := congrFun h 0
    simp [v] at this
  · have := EikonalData.coeff_fixed_ue hfix 0
    rw [h, coeff_zero] at this
    simp [v] at this

/-- A genuinely cubic nonlinearity `ℱ(U) = (U_M³, U_J³)`, with `‖ℱ(U)‖ ≤ δ³` and Lipschitz constant
`3δ²` as in Lemma 10. -/
noncomputable def cubicF (U : Pot2) : Src0 :=
  (incl (Nat.zero_le 2) U.1 ^ 3, incl (Nat.zero_le 2) U.2 ^ 3)

theorem norm_cube_sub_cube_le {A : Type*} [NormedCommRing A] {r : ℝ} {a b : A} (ha : ‖a‖ ≤ r)
    (hb : ‖b‖ ≤ r) : ‖a ^ 3 - b ^ 3‖ ≤ 3 * r ^ 2 * ‖a - b‖ := by
  have e : a ^ 3 - b ^ 3 = (a - b) * (a * a + a * b + b * b) := by ring
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  have h1 : ‖a * a + a * b + b * b‖ ≤ 3 * r ^ 2 := by
    refine (norm_add₃_le).trans ?_
    have := norm_mul_le a a
    have := norm_mul_le a b
    have := norm_mul_le b b
    nlinarith [norm_nonneg a, norm_nonneg b]
  nlinarith [norm_nonneg (a - b)]

theorem cubicF_outerBounds : OuterBounds cubicF (1 / 4) 1 3 where
  pos := by norm_num
  size := fun U hU => by
    have h1 : ‖incl (Nat.zero_le 2) U.1‖ ≤ 1 / 4 :=
      (norm_incl_le _ _).trans ((norm_fst_le U).trans hU)
    have h2 : ‖incl (Nat.zero_le 2) U.2‖ ≤ 1 / 4 :=
      (norm_incl_le _ _).trans ((norm_snd_le U).trans hU)
    rw [cubicF, norm_prod_le_iff]
    constructor
    · refine (norm_pow_le _ 3).trans ?_
      have := pow_le_pow_left₀ (norm_nonneg _) h1 3
      linarith
    · refine (norm_pow_le _ 3).trans ?_
      have := pow_le_pow_left₀ (norm_nonneg _) h2 3
      linarith
  lip := fun U V hU hV => by
    rw [cubicF, cubicF, Prod.mk_sub_mk, norm_prod_le_iff]
    have hd1 : ‖incl (Nat.zero_le 2) U.1 - incl (Nat.zero_le 2) V.1‖ ≤ ‖U - V‖ := by
      rw [← map_sub]; exact (norm_incl_le _ _).trans (norm_fst_le (U - V))
    have hd2 : ‖incl (Nat.zero_le 2) U.2 - incl (Nat.zero_le 2) V.2‖ ≤ ‖U - V‖ := by
      rw [← map_sub]; exact (norm_incl_le _ _).trans (norm_snd_le (U - V))
    constructor
    · refine (norm_cube_sub_cube_le ((norm_incl_le _ _).trans ((norm_fst_le U).trans hU))
        ((norm_incl_le _ _).trans ((norm_fst_le V).trans hV))).trans ?_
      nlinarith [norm_nonneg (U - V)]
    · refine (norm_cube_sub_cube_le ((norm_incl_le _ _).trans ((norm_snd_le U).trans hU))
        ((norm_incl_le _ _).trans ((norm_snd_le V).trans hV))).trans ?_
      nlinarith [norm_nonneg (U - V)]
  small₁ := by norm_num
  small₂ := by norm_num

theorem cubicF_ne_zero : cubicF (single 2 0 1, 0) ≠ 0 := by
  intro h
  have := congrArg (fun F : Src0 => coeff F.1 0) h
  simp only [cubicF, Prod.fst_zero, coeff_zero] at this
  rw [show incl (Nat.zero_le 2) (single 2 0 1) = (1 : XSpace 0) from
    XSpace.ext fun m => by rw [coeff_incl, coeff_single, one_def, coeff_single]] at this
  rw [one_pow, one_def, coeff_single_self] at this
  exact one_ne_zero this

/-- **Non-vacuity of Proposition 11**: nonzero factorial-class STF data and a nonzero cubic
nonlinearity satisfying all bounds of Lemma 10. -/
theorem exists_prescribed_witness :
    ∃ (M J : (n : ℕ) → Tensor n) (ℱ : Pot2 → Src0), (∀ n, M n ∈ stf n) ∧ (∀ n, J n ∈ stf n) ∧
      FactorialClass M ∧ FactorialClass J ∧ OuterBounds ℱ (1 / 4) 1 3 ∧ M 0 ≠ 0 ∧
      (∃ U, ℱ U ≠ 0) :=
  ⟨monopoleSeq, monopoleSeq, cubicF, monopoleSeq_mem_stf, monopoleSeq_mem_stf,
    factorialClass_monopoleSeq, factorialClass_monopoleSeq, cubicF_outerBounds,
    unitTensor0_ne_zero, ⟨_, cubicF_ne_zero⟩⟩

end Witnesses

end StationaryEnds
