module

public import StationaryEnds.EllipticRegularity.CauchyEstimates
public import StationaryEnds.EllipticRegularity.Bootstrap
public import StationaryEnds.EllipticRegularity.FriedmanRecursion

/-!
# Friedman–Morrey analyticity for constant-coefficient elliptic operators

For `Lu = Σ cᵢⱼ ∂ᵢ∂ⱼu` with `Σᵢⱼ (cᵢⱼ - δᵢⱼ)² ≤ ε² < 1` the shrinking-ball `L²` masses
`N2 u x₀ k ρ = Σ_{|l|=k} ∫_{B(x₀,ρ)} (∂_l u)²` obey the nested-ball recursion
`N2 (k+2) r ≤ C (N2 (Lu) k R + (R - r)⁻² N2 (k+1) R + (R - r)⁻⁴ N2 k R)`
(`N2_recursion`, from `interior_hessian_estimate` and the commutation `L ∂_l = ∂_l L`).
Friedman's recursion (`friedman_bound`) then gives `√(N2 u x₀ k ρ) (R₀ - ρ)ᵏ ≤ M Bᵏ k!`, the localized
Sobolev bound converts these into pointwise Cauchy estimates on `B(x₀, R₀/2)`, and
`analyticOnNhd_of_iteratedFDeriv_bound` concludes:

* `analyticOnNhd_of_constCoeff_elliptic`: a smooth solution of `Lu = f` on `B(x₀, R₀)`, with
  `f` obeying uniform Cauchy estimates there, is real-analytic on `B(x₀, R₀/2)`.
* `analyticOnNhd_of_lapl_eq_zero`: every smooth harmonic function on an open subset of `ℝ³` is
  real-analytic there.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric Nat
open scoped ContDiff

/-! ### Summed derivative masses on shrinking balls -/

/-- `N2 u x₀ k ρ = Σ_{|l| = k} ∫_{B(x₀, ρ)} (∂_l u)²`. -/
noncomputable def N2 (u : R3 → ℝ) (x₀ : R3) (k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ l : Fin k → Fin 3, ∫ x in ball x₀ ρ, ddl (List.ofFn l) u x ^ 2

theorem sum_cons_fin {k : ℕ} (F : (Fin (k + 1) → Fin 3) → ℝ) :
    ∑ L, F L = ∑ i : Fin 3, ∑ l : Fin k → Fin 3, F (Fin.cons i l) := by
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
  rfl

theorem ofFn_cons {k : ℕ} (i : Fin 3) (l : Fin k → Fin 3) :
    List.ofFn (Fin.cons i l : Fin (k + 1) → Fin 3) = i :: List.ofFn l := by
  simp [List.ofFn_succ]

theorem N2_nonneg (u : R3 → ℝ) (x₀ : R3) (k : ℕ) (ρ : ℝ) : 0 ≤ N2 u x₀ k ρ :=
  Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _

theorem integrableOn_ddl_sq {u : R3 → ℝ} (hu : ContDiff ℝ ∞ u) (l : List (Fin 3)) (x₀ : R3)
    (ρ : ℝ) : IntegrableOn (fun x => ddl l u x ^ 2) (ball x₀ ρ) :=
  integrableOn_ball_of_continuous ((contDiff_ddl hu l).continuous.pow 2) x₀ ρ

theorem setIntegral_ball_mono {f : R3 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {x₀ x₁ : R3} {ρ ρ' : ℝ} (h : ball x₀ ρ ⊆ ball x₁ ρ') :
    ∫ x in ball x₀ ρ, f x ≤ ∫ x in ball x₁ ρ', f x :=
  setIntegral_mono_set (integrableOn_ball_of_continuous hf x₁ ρ')
    (Eventually.of_forall fun x => hf0 x) (Eventually.of_forall fun _ hx => h hx)

theorem N2_mono {u : R3 → ℝ} (hu : ContDiff ℝ ∞ u) (x₀ : R3) (k : ℕ) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    N2 u x₀ k ρ ≤ N2 u x₀ k ρ' :=
  Finset.sum_le_sum fun _ _ => setIntegral_ball_mono
    ((contDiff_ddl hu _).continuous.pow 2) (fun _ => sq_nonneg _) (ball_subset_ball h)

theorem integral_gradSq_ball {w : R3 → ℝ} (hw : ContDiff ℝ ∞ w) (x₀ : R3) (ρ : ℝ) :
    ∫ x in ball x₀ ρ, gradSq w x = ∑ i : Fin 3, ∫ x in ball x₀ ρ, dd i w x ^ 2 :=
  integral_finsetSum _ fun i _ => integrableOn_ball_of_continuous ((continuous_dd hw i).pow 2) x₀ ρ

theorem integral_hessSq_ball {w : R3 → ℝ} (hw : ContDiff ℝ ∞ w) (x₀ : R3) (ρ : ℝ) :
    ∫ x in ball x₀ ρ, hessSq w x =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in ball x₀ ρ, dd i (dd j w) x ^ 2 := by
  have h1 : ∀ i : Fin 3, ∫ x in ball x₀ ρ, ∑ j : Fin 3, dd i (dd j w) x ^ 2 =
      ∑ j : Fin 3, ∫ x in ball x₀ ρ, dd i (dd j w) x ^ 2 := fun i =>
    integral_finsetSum _ fun j _ =>
      integrableOn_ball_of_continuous ((continuous_dd_dd hw i j).pow 2) x₀ ρ
  rw [← Finset.sum_congr rfl fun i _ => h1 i]
  exact integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrableOn_ball_of_continuous ((continuous_dd_dd hw i j).pow 2) x₀ ρ

theorem N2_succ {u : R3 → ℝ} (hu : ContDiff ℝ ∞ u) (x₀ : R3) (k : ℕ) (ρ : ℝ) :
    N2 u x₀ (k + 1) ρ =
      ∑ l : Fin k → Fin 3, ∫ x in ball x₀ ρ, gradSq (ddl (List.ofFn l) u) x := by
  rw [N2, sum_cons_fin]
  simp only [ofFn_cons, ddl_cons, integral_gradSq_ball (contDiff_ddl hu _)]
  exact Finset.sum_comm

theorem N2_succ_succ {u : R3 → ℝ} (hu : ContDiff ℝ ∞ u) (x₀ : R3) (k : ℕ) (ρ : ℝ) :
    N2 u x₀ (k + 1 + 1) ρ =
      ∑ l : Fin k → Fin 3, ∫ x in ball x₀ ρ, hessSq (ddl (List.ofFn l) u) x := by
  rw [N2, sum_cons_fin]
  simp only [sum_cons_fin (k := k), ofFn_cons, ddl_cons, integral_hessSq_ball (contDiff_ddl hu _)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

/-! ### The nested-ball recursion -/

theorem closeToId_constA {c : Fin 3 → Fin 3 → ℝ} {ε : ℝ}
    (hc : ∑ i, ∑ j, (c i j - kd i j) ^ 2 ≤ ε ^ 2) (x : R3) : CloseToId (constA c) ε x := hc

/-- **Nested-ball recursion for constant-coefficient operators.** -/
theorem N2_recursion {c : Fin 3 → Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hc : ∑ i, ∑ j, (c i j - kd i j) ^ 2 ≤ ε ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : R3 → ℝ) (x₀ : R3) (k : ℕ) (r R : ℝ), ContDiff ℝ ∞ u → 0 ≤ r →
      r < R → N2 u x₀ (k + 2) r ≤ C * (N2 (opA (constA c) u) x₀ k R +
        ((R - r) ^ 2)⁻¹ * N2 u x₀ (k + 1) R + ((R - r) ^ 4)⁻¹ * N2 u x₀ k R) := by
  obtain ⟨C, hC, hest⟩ := interior_hessian_estimate hε hε1
  refine ⟨C, hC, fun u x₀ k r R hu hr hrR => ?_⟩
  have h := fun l : Fin k → Fin 3 => hest (constA c) (ddl (List.ofFn l) u) x₀ r R
    (fun i j => continuous_const) (contDiff_ddl hu _) hr hrR fun x _ => closeToId_constA hc x
  simp only [opA_const_ddl c hu] at h
  rw [show k + 2 = k + 1 + 1 from rfl, N2_succ_succ hu, N2_succ hu, N2, N2]
  calc ∑ l : Fin k → Fin 3, ∫ x in ball x₀ r, hessSq (ddl (List.ofFn l) u) x
      ≤ ∑ l : Fin k → Fin 3, C * ((∫ x in ball x₀ R, ddl (List.ofFn l) (opA (constA c) u) x ^ 2) +
          ((R - r) ^ 2)⁻¹ * (∫ x in ball x₀ R, gradSq (ddl (List.ofFn l) u) x) +
          ((R - r) ^ 4)⁻¹ * ∫ x in ball x₀ R, ddl (List.ofFn l) u x ^ 2) :=
        Finset.sum_le_sum fun l _ => h l
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]

/-! ### Elementary inequalities -/

theorem sqrt_add3_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    √(x + y + z) ≤ √x + √y + √z := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hx; have := Real.sq_sqrt hy; have := Real.sq_sqrt hz
  have := Real.sqrt_nonneg x; have := Real.sqrt_nonneg y; have := Real.sqrt_nonneg z
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y),
    mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg z),
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg z)]

theorem sqrt_inv_sq_mul {g y : ℝ} (hg : 0 < g) :
    √((g ^ 2)⁻¹ * y) = g⁻¹ * √y := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hg.le]

theorem sqrt_inv_four_mul {g y : ℝ} (hg : 0 < g) :
    √((g ^ 4)⁻¹ * y) = (g ^ 2)⁻¹ * √y := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_inv,
    show g ^ 4 = (g ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem succ_mul_succ_le (k : ℕ) : (k + 1) * (k + 2) ≤ 2 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h3 : (k + 2) * (k + 3) ≤ 3 * ((k + 1) * (k + 2)) := by nlinarith
    calc (k + 1 + 1) * (k + 1 + 2) = (k + 2) * (k + 3) := by ring
      _ ≤ 3 * ((k + 1) * (k + 2)) := h3
      _ ≤ 3 * (2 * 3 ^ k) := by omega
      _ = 2 * 3 ^ (k + 1) := by ring

theorem factorial_add_two_le (k : ℕ) : ((k + 2) ! : ℝ) ≤ 2 * 3 ^ k * (k ! : ℝ) := by
  have h := succ_mul_succ_le k
  have e : (k + 2) ! = (k + 2) * (k + 1) * k ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have h2 : (k + 2) ! ≤ 2 * 3 ^ k * k ! := by
    rw [e]
    calc (k + 2) * (k + 1) * k ! = ((k + 1) * (k + 2)) * k ! := by ring
      _ ≤ (2 * 3 ^ k) * k ! := Nat.mul_le_mul_right _ h
  exact_mod_cast h2

theorem abs_le_of_sq_le_mul_sq {w D A B C : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h : w ^ 2 ≤ D * (A ^ 2 + B ^ 2 + C ^ 2)) : |w| ≤ √D * (A + B + C) := by
  have h2 : w ^ 2 ≤ (√D * (A + B + C)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hD)
    nlinarith [mul_nonneg hA hB, mul_nonneg hB hC, mul_nonneg hA hC]
  have := Real.abs_le_sqrt h2
  rwa [Real.sqrt_sq (by positivity)] at this

/-! ### Forcing bounds from Cauchy estimates -/

theorem N2_le_of_iteratedFDeriv_bound {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {x₀ : R3} {R₀ R : ℝ}
    (hR : R ≤ R₀) {k : ℕ} {B : ℝ} (hb : ∀ x ∈ ball x₀ R₀, ‖iteratedFDeriv ℝ k f x‖ ≤ B) :
    N2 f x₀ k R ≤ 3 ^ k * (volume.real (ball x₀ R₀) * B ^ 2) := by
  unfold N2
  have hterm : ∀ l : Fin k → Fin 3,
      ∫ x in ball x₀ R, ddl (List.ofFn l) f x ^ 2 ≤ volume.real (ball x₀ R₀) * B ^ 2 :=
    fun l => by
      calc ∫ x in ball x₀ R, ddl (List.ofFn l) f x ^ 2 ≤ ∫ _ in ball x₀ R, B ^ 2 :=
            setIntegral_mono_on (integrableOn_ddl_sq hf _ _ _)
              (integrableOn_ball_of_continuous continuous_const x₀ R) measurableSet_ball
              fun x hx => by
                have h1 := (abs_ddl_le_norm hf l x).trans (hb x (ball_subset_ball hR hx))
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = volume.real (ball x₀ R) * B ^ 2 := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ volume.real (ball x₀ R₀) * B ^ 2 :=
            mul_le_mul_of_nonneg_right (measureReal_mono (ball_subset_ball hR)
              measure_ball_lt_top.ne) (sq_nonneg B)
  calc ∑ l : Fin k → Fin 3, ∫ x in ball x₀ R, ddl (List.ofFn l) f x ^ 2
      ≤ ∑ _l : Fin k → Fin 3, volume.real (ball x₀ R₀) * B ^ 2 :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = 3 ^ k * (volume.real (ball x₀ R₀) * B ^ 2) := by simp

theorem sqrt_forcing_le {V Cf Lf N : ℝ} (hV : 0 ≤ V) (k : ℕ)
    (hN : N ≤ 3 ^ k * (V * (|Cf| * |Lf| ^ k * (k ! : ℝ)) ^ 2)) :
    √N ≤ √V * |Cf| * (2 * |Lf|) ^ k * k ! := by
  refine (Real.sqrt_le_sqrt hN).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have h34 : (3 : ℝ) ^ k ≤ (2 ^ k) ^ 2 := by
    have h4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have e : (√V * |Cf| * (2 * |Lf|) ^ k * (k ! : ℝ)) ^ 2 =
      (2 ^ k) ^ 2 * (V * (|Cf| * |Lf| ^ k * (k ! : ℝ)) ^ 2) := by
    rw [mul_pow 2 |Lf|]
    have := Real.sq_sqrt hV
    calc (√V * |Cf| * (2 ^ k * |Lf| ^ k) * (k ! : ℝ)) ^ 2
        = (√V) ^ 2 * (2 ^ k) ^ 2 * (|Cf| * |Lf| ^ k * (k ! : ℝ)) ^ 2 := by ring
      _ = _ := by rw [this]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h34 (by positivity)

/-! ### Analyticity -/

theorem sqrt_recursion {C X Y Z g : ℝ} (hC : 0 ≤ C) (hg : 0 < g) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) {N : ℝ} (h : N ≤ C * (X + (g ^ 2)⁻¹ * Y + (g ^ 4)⁻¹ * Z)) :
    √N ≤ √C * (√X + g⁻¹ * √Y + (g ^ 2)⁻¹ * √Z) := by
  calc √N ≤ √(C * (X + (g ^ 2)⁻¹ * Y + (g ^ 4)⁻¹ * Z)) := Real.sqrt_le_sqrt h
    _ = √C * √(X + (g ^ 2)⁻¹ * Y + (g ^ 4)⁻¹ * Z) := Real.sqrt_mul hC _
    _ ≤ √C * (√X + √((g ^ 2)⁻¹ * Y) + √((g ^ 4)⁻¹ * Z)) :=
        mul_le_mul_of_nonneg_left (sqrt_add3_le hX (by positivity) (by positivity))
          (Real.sqrt_nonneg _)
    _ = √C * (√X + g⁻¹ * √Y + (g ^ 2)⁻¹ * √Z) := by
        rw [sqrt_inv_sq_mul hg, sqrt_inv_four_mul hg]

theorem bound_at_three_quarters {R₀ M B a : ℝ} (hR₀ : 0 < R₀) (hB : 1 ≤ B) (hM : 0 ≤ M) (j : ℕ)
    (h : a * (R₀ - 3 * R₀ / 4) ^ j ≤ M * B ^ j * j !) :
    a ≤ M * (4 * B / R₀ + 1) ^ j * j ! := by
  have hT : R₀ - 3 * R₀ / 4 = R₀ / 4 := by ring
  rw [hT] at h
  have hpos : 0 < (R₀ / 4) ^ j := by positivity
  have h1 : a ≤ M * (4 * B / R₀) ^ j * j ! := by
    rw [← le_div_iff₀ hpos] at h
    refine h.trans (le_of_eq ?_)
    rw [div_eq_iff hpos.ne', div_pow, div_pow, mul_pow]
    field_simp
  refine h1.trans ?_
  gcongr
  linarith

theorem le_top_term {M B' : ℝ} (hM : 0 ≤ M) (hB' : 1 ≤ B') (k j : ℕ) (hj : j ≤ k + 2) : M * B' ^ j * j ! ≤ M * B' ^ (k + 2) * (2 * 3 ^ k * k !) := by
  have h1 : B' ^ j ≤ B' ^ (k + 2) := pow_le_pow_right₀ hB' hj
  have h2 : (j ! : ℝ) ≤ (k + 2) ! := by exact_mod_cast Nat.factorial_le hj
  have h3 := factorial_add_two_le k
  have h0 : (0 : ℝ) ≤ B' ^ j := by positivity
  calc M * B' ^ j * j ! ≤ M * B' ^ (k + 2) * (k + 2) ! := by gcongr
    _ ≤ M * B' ^ (k + 2) * (2 * 3 ^ k * k !) := by gcongr

/-- **Friedman–Morrey analyticity for constant-coefficient elliptic equations.** If `u` is smooth,
`L = Σ cᵢⱼ ∂ᵢ∂ⱼ` is `ε`-close to the Laplacian (`ε < 1`) and `Lu` obeys the uniform Cauchy estimates
`‖Dᵏ(Lu)‖ ≤ C_f L_fᵏ k!` on `B(x₀, R₀)`, then `u` is real-analytic on `B(x₀, R₀/2)`. -/
theorem analyticOnNhd_of_constCoeff_elliptic {c : Fin 3 → Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) (hc : ∑ i, ∑ j, (c i j - kd i j) ^ 2 ≤ ε ^ 2) {u : R3 → ℝ}
    (hu : ContDiff ℝ ∞ u) {x₀ : R3} {R₀ Cf Lf : ℝ} (hR₀ : 0 < R₀)
    (hf : ∀ x ∈ ball x₀ R₀, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (opA (constA c) u) x‖ ≤ Cf * Lf ^ k * k !) :
    AnalyticOnNhd ℝ u (ball x₀ (R₀ / 2)) := by
  have hfs : ContDiff ℝ ∞ (opA (constA c) u) := contDiff_opA_const c hu
  obtain ⟨C, hC, hrec⟩ := N2_recursion hε hε1 hc
  have hV : 0 ≤ volume.real (ball x₀ R₀) := measureReal_nonneg
  have hFb : ∀ k R, 0 ≤ R → R < R₀ → √(N2 (opA (constA c) u) x₀ k R) ≤
      √(volume.real (ball x₀ R₀)) * |Cf| * (2 * |Lf|) ^ k * k ! := fun k R _ hR =>
    sqrt_forcing_le hV k (N2_le_of_iteratedFDeriv_bound hfs hR.le fun x hx =>
      (hf x hx k).trans (by
        calc Cf * Lf ^ k * k ! ≤ |Cf * Lf ^ k * k !| := le_abs_self _
          _ = |Cf| * |Lf| ^ k * k ! := by
            rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]))
  have hrec' : ∀ k r R, 0 ≤ r → r < R → R < R₀ →
      √(N2 u x₀ (k + 2) r) ≤ √C * (√(N2 (opA (constA c) u) x₀ k R) +
        (R - r)⁻¹ * √(N2 u x₀ (k + 1) R) + ((R - r) ^ 2)⁻¹ * √(N2 u x₀ k R)) :=
    fun k r R hr hrR _ => sqrt_recursion hC.le (by linarith) (N2_nonneg _ _ _ _)
      (N2_nonneg _ _ _ _) (N2_nonneg _ _ _ _) (hrec u x₀ k r R hu hr hrR)
  obtain ⟨M, B, hM, hB, hab⟩ := friedman_bound hR₀ (Real.sqrt_nonneg C)
    (by positivity : 0 ≤ √(volume.real (ball x₀ R₀)) * |Cf|) (by positivity : 0 ≤ 2 * |Lf|)
    (Real.sqrt_nonneg (N2 u x₀ 0 R₀)) (Real.sqrt_nonneg (N2 u x₀ 1 R₀))
    (fun k ρ => √(N2 u x₀ k ρ)) (fun k ρ => √(N2 (opA (constA c) u) x₀ k ρ))
    (fun _ _ => Real.sqrt_nonneg _)
    (fun ρ _ hρ => Real.sqrt_le_sqrt (N2_mono hu x₀ 0 hρ.le))
    (fun ρ _ hρ => Real.sqrt_le_sqrt (N2_mono hu x₀ 1 hρ.le)) hFb hrec'
  obtain ⟨Cs, hCs, hsob⟩ := local_sobolev_sq_le
  set ρs : ℝ := min (R₀ / 4) 1 with hρs
  have hρs0 : 0 < ρs := lt_min (by positivity) one_pos
  have hρs1 : ρs ≤ 1 := min_le_right _ _
  have hρs4 : ρs ≤ R₀ / 4 := min_le_left _ _
  set B' : ℝ := 4 * B / R₀ + 1 with hB'
  have hB'1 : 1 ≤ B' := by
    have hB0 : (0 : ℝ) ≤ B := by linarith
    have : 0 ≤ 4 * B / R₀ := by positivity
    linarith
  have ha : ∀ j, √(N2 u x₀ j (3 * R₀ / 4)) ≤ M * B' ^ j * j ! := fun j =>
    bound_at_three_quarters hR₀ hB hM j (hab j (3 * R₀ / 4) (by positivity) (by linarith))
  set D : ℝ := Cs / ρs ^ 4 with hD
  have hD0 : 0 ≤ D := by positivity
  have hpt : ∀ x ∈ ball x₀ (R₀ / 2), ∀ (k : ℕ) (l : Fin k → Fin 3),
      |ddl (List.ofFn l) u x| ≤ √D * (3 * (M * B' ^ (k + 2) * (2 * 3 ^ k * k !))) := by
    intro x hx k l
    have hsub : ball x ρs ⊆ ball x₀ (3 * R₀ / 4) := fun y hy => by
      rw [mem_ball] at hy hx ⊢
      linarith [dist_triangle y x x₀]
    set w := ddl (List.ofFn l) u with hw
    have hws : ContDiff ℝ ∞ w := contDiff_ddl hu _
    have hs := hsob w x ρs hws hρs0 hρs1
    -- the three integrals
    have hI0 : ∫ y in ball x ρs, w y ^ 2 ≤ N2 u x₀ k (3 * R₀ / 4) := by
      refine (setIntegral_ball_mono (hws.continuous.pow 2) (fun _ => sq_nonneg _) hsub).trans ?_
      exact Finset.single_le_sum (f := fun l => ∫ y in ball x₀ (3 * R₀ / 4),
        ddl (List.ofFn l) u y ^ 2) (fun _ _ => setIntegral_nonneg measurableSet_ball
        fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    have hI1 : ∫ y in ball x ρs, gradSq w y ≤ N2 u x₀ (k + 1) (3 * R₀ / 4) := by
      refine (setIntegral_ball_mono (continuous_gradSq hws) (gradSq_nonneg w) hsub).trans ?_
      rw [N2_succ hu]
      exact Finset.single_le_sum (f := fun l => ∫ y in ball x₀ (3 * R₀ / 4),
        gradSq (ddl (List.ofFn l) u) y) (fun _ _ => setIntegral_nonneg measurableSet_ball
        fun _ _ => gradSq_nonneg _ _) (Finset.mem_univ l)
    have hI2 : ∫ y in ball x ρs, hessSq w y ≤ N2 u x₀ (k + 2) (3 * R₀ / 4) := by
      refine (setIntegral_ball_mono (continuous_hessSq hws) (hessSq_nonneg w) hsub).trans ?_
      rw [show k + 2 = k + 1 + 1 from rfl, N2_succ_succ hu]
      exact Finset.single_le_sum (f := fun l => ∫ y in ball x₀ (3 * R₀ / 4),
        hessSq (ddl (List.ofFn l) u) y) (fun _ _ => setIntegral_nonneg measurableSet_ball
        fun _ _ => hessSq_nonneg _ _) (Finset.mem_univ l)
    have hsq : ∀ j, N2 u x₀ j (3 * R₀ / 4) = √(N2 u x₀ j (3 * R₀ / 4)) ^ 2 := fun j =>
      (Real.sq_sqrt (N2_nonneg _ _ _ _)).symm
    have hmain : w x ^ 2 ≤ D * (√(N2 u x₀ k (3 * R₀ / 4)) ^ 2 +
        √(N2 u x₀ (k + 1) (3 * R₀ / 4)) ^ 2 + √(N2 u x₀ (k + 2) (3 * R₀ / 4)) ^ 2) := by
      rw [← hsq, ← hsq, ← hsq, ← sq_abs]
      refine hs.trans (mul_le_mul_of_nonneg_left ?_ hD0)
      linarith
    refine (abs_le_of_sq_le_mul_sq hD0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hmain).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have t0 := (ha k).trans (le_top_term hM hB'1 k k (by omega))
    have t1 := (ha (k + 1)).trans (le_top_term hM hB'1 k (k + 1) (by omega))
    have t2 := (ha (k + 2)).trans (le_top_term hM hB'1 k (k + 2) le_rfl)
    linarith
  refine analyticOnNhd_of_iteratedFDeriv_bound (C := √D * (6 * M * B' ^ 2)) (L := 9 * B')
    (fun z _ => hu.contDiffAt) fun z hz k => ?_
  refine (norm_iteratedFDeriv_le_of_ddl hu (hpt z hz k)).trans (le_of_eq ?_)
  rw [show (9 : ℝ) * B' = 3 * (3 * B') by ring, mul_pow, mul_pow, pow_add]
  ring

/-! ### Local versions on open sets -/

/-- A function smooth on an open set agrees near each point with a globally smooth function. -/
theorem exists_smooth_extension {U : Set R3} (hU : IsOpen U) {u : R3 → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) {z : R3} (hz : z ∈ U) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ v : R3 → ℝ, ContDiff ℝ ∞ v ∧ Set.EqOn v u (ball z R₁) ∧
      ball z R₁ ⊆ U := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨K, _, hcut⟩ := exists_cutoff
  obtain ⟨χ, hχ⟩ := hcut z (R / 2) (3 * R / 4) (by positivity) (by linarith)
  refine ⟨R / 2, by positivity, fun y => χ y * u y, ?_, ?_,
    (ball_subset_ball (by linarith)).trans hRU⟩
  · refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ U
    · exact hχ.smooth.contDiffAt.mul (hu.contDiffAt (hU.mem_nhds hy))
    · have hyt : y ∉ tsupport χ := fun h =>
        hy (hRU (ball_subset_ball (by linarith) (hχ.tsupport_sub h)))
      have hev : (fun y => χ y * u y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hyt] with w hw
        rw [hw]
        simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro y hy
    simp [hχ.eq_one y (ball_subset_closedBall hy)]

/-- **Analyticity of smooth solutions of constant-coefficient elliptic equations on open sets.**
If `Lu = f` on an open `U`, with `L = Σ cᵢⱼ ∂ᵢ∂ⱼ` `ε`-close to the Laplacian and `f` obeying local
uniform Cauchy estimates, then `u` is real-analytic on `U`. -/
theorem analyticOnNhd_of_constCoeff_elliptic_local {c : Fin 3 → Fin 3 → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hc : ∑ i, ∑ j, (c i j - kd i j) ^ 2 ≤ ε ^ 2) {U : Set R3}
    (hU : IsOpen U) {u f : R3 → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    (heq : ∀ x ∈ U, opA (constA c) u x = f x)
    (hf : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ Cf Lf : ℝ, ∀ x ∈ ball z r, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k f x‖ ≤ Cf * Lf ^ k * k !) :
    AnalyticOnNhd ℝ u U := by
  intro z hz
  obtain ⟨R₁, hR₁, v, hv, hEq, hsub⟩ := exists_smooth_extension hU hu hz
  obtain ⟨r, hr, Cf, Lf, hb⟩ := hf z hz
  have hR₀ : 0 < min R₁ r := lt_min hR₁ hr
  have hL : ∀ x ∈ ball z (min R₁ r), opA (constA c) v x = f x := fun x hx => by
    have hx1 : x ∈ ball z R₁ := ball_subset_ball (min_le_left _ _) hx
    rw [← heq x (hsub hx1)]
    unfold opA
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [eqOn_dd isOpen_ball (eqOn_dd isOpen_ball hEq j) i hx1]
  have hbound : ∀ x ∈ ball z (min R₁ r), ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (opA (constA c) v) x‖ ≤ Cf * Lf ^ k * k ! := fun x hx k => by
    have hev : opA (constA c) v =ᶠ[𝓝 x] f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hL
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hb x (ball_subset_ball (min_le_right _ _) hx) k
  have han := analyticOnNhd_of_constCoeff_elliptic hε hε1 hc hv hR₀ hbound
  have hzA : AnalyticAt ℝ v z := han z (mem_ball_self (by positivity))
  exact hzA.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR₁)) hEq)

/-- **Smooth harmonic functions on open subsets of `ℝ³` are real-analytic.** -/
theorem analyticOnNhd_of_lapl_eq_zero {U : Set R3} (hU : IsOpen U) {u : R3 → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hlap : ∀ x ∈ U, lapl u x = 0) : AnalyticOnNhd ℝ u U :=
  analyticOnNhd_of_constCoeff_elliptic_local (c := kd) (ε := 1 / 2) (by norm_num) (by norm_num)
    (by simp) hU hu (f := fun _ => 0) (fun x hx => by rw [← hlap x hx]; exact opA_kdA u x)
    fun _ _ => ⟨1, one_pos, 0, 0, fun x _ k => by simp [iteratedFDeriv_fun_zero]⟩

end StationaryEnds.Elliptic
