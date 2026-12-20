module

public import StationaryEnds.InnerContraction

/-!
# Proposition 18 (`prop:null`): the convergent null-data bijection

**Formal core.** Over any commutative `ℝ`-algebra `B`, with formal integration, the formal
initial-value solution of `A'' = -ℛ A`, `A(0) = 1`, `A'(0) = 0`, formal inverses and Mathlib's
formal compositional inverse `substInvOfIsUnit`:

* the forward map `nullFwd : F ↦ ℛ = ((2F'² - FF'') F⁻⁶) ∘ w`, `w = s⁻¹`, `s = ∫₀ʷ F²`, and
* the reverse map `nullBwd : ℛ ↦ F = A ∘ s`, `s = w⁻¹`, `w = ∫₀ˢ A⁻²`,

are mutually inverse between centered series (`F(0) = 1`, `F'(0) = 0`) and all series `ℛ`
(`nullBwd_nullFwd`, `nullFwd_nullBwd`), by the chain rule (`formal_forward`, `formal_backward`)
and uniqueness of formal solutions (`formal_ivp_unique`).

**Analytic core.** For a complete normed commutative `ℝ`-algebra `B` with `‖1‖ = 1` (for instance
the graded `ℓ¹` STF algebra of Appendix B), `SeriesL1 B r` is the Banach algebra of power series
`Σ cₙ wⁿ` with `Σ ‖cₙ‖ rⁿ < ∞`, stored by scaled coefficients in `ℓ¹(ℕ, B)`; its power-series map
`coeffPS` is an injective ring homomorphism. Proved: factorial extraction in both directions
(`factClass_iff`), formal integration (norm `≤ r`) and differentiation into the half radius,
restriction, analytic composition `u ∘ v = Σ cₙ vⁿ` agreeing with formal substitution
(`coeffPS_compS`), the analytic compositional inverse by a `1/2`-contraction (`exists_compInv`),
the Volterra `1/2`-contraction for the reverse problem, and convergence of both directions
(`nullFwd_converges`, `nullBwd_converges`). Packaged: `prop_null_bijection` (both maps preserve the
factorial class `‖Gₙ‖ ≤ C Lⁿ n!` and are mutually inverse) and `nullF_factClass` (`F = M² + J²` of
centered moment data). The square-root step `φ = J F^{-1/2} ∘ w` and the construction of the STF
algebra itself are not formalized here.
-/

@[expose] public section

namespace StationaryEnds

open scoped BigOperators

/-! ### The formal correspondence of Proposition 18 -/

section Formal

variable {B : Type*} [CommRing B] [Algebra ℝ B]

open PowerSeries

/-- `x (n + 1) = (n + 1) • x` for the natural-number cast in an `ℝ`-algebra. -/
theorem mul_natCast_succ (x : B) (n : ℕ) : x * ((n : B) + 1) = ((n : ℝ) + 1) • x := by
  rw [Algebra.smul_def, mul_comm]
  simp

/-- **Uniqueness of formal solutions** of `P'' = -ℛ P` with prescribed `P(0)`, `P'(0)`. -/
theorem formal_ivp_unique {Rs P Q : PowerSeries B}
    (hP : derivative (R := B) (derivative (R := B) P) = -(Rs * P))
    (hQ : derivative (R := B) (derivative (R := B) Q) = -(Rs * Q))
    (h0 : coeff 0 P = coeff 0 Q) (h1 : coeff 1 P = coeff 1 Q) : P = Q := by
  set D := P - Q with hD
  have hDD : derivative (R := B) (derivative (R := B) D) = -(Rs * D) := by
    rw [hD, map_sub, map_sub, hP, hQ]
    ring
  have key : ∀ n, ∀ m < n + 2, coeff m D = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm
      interval_cases m
      · rw [hD, map_sub, h0, sub_self]
      · rw [hD, map_sub, h1, sub_self]
    | succ n ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
      · exact ih m hm
      subst hm
      have e := congrArg (coeff n) hDD
      rw [coeff_derivative, coeff_derivative, mul_natCast_succ, mul_natCast_succ, map_neg,
        coeff_mul, Finset.sum_eq_zero, neg_zero, smul_smul] at e
      · rcases smul_eq_zero.mp e with h | h
        · exact absurd h (by positivity)
        · exact h
      · intro kl hkl
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
        rw [ih kl.2 (by omega), mul_zero]
  exact sub_eq_zero.mp (PowerSeries.ext fun n => key n n (by omega))

/-- Coefficients of the formal integral `∫₀ʷ P`. -/
noncomputable def integCoeff (P : PowerSeries B) : ℕ → B
  | 0 => 0
  | m + 1 => ((m : ℝ) + 1)⁻¹ • coeff m P

/-- The formal integral `∫₀ʷ P`. -/
noncomputable def integPS (P : PowerSeries B) : PowerSeries B := mk (integCoeff P)

theorem derivative_integPS (P : PowerSeries B) : derivative (R := B) (integPS P) = P := by
  ext n
  rw [coeff_derivative, integPS, coeff_mk, integCoeff, mul_natCast_succ, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem coeff_zero_integPS (P : PowerSeries B) : coeff 0 (integPS P) = 0 := by
  rw [integPS, coeff_mk, integCoeff]

/-- **Uniqueness of antiderivatives** vanishing at `0`. -/
theorem eq_integPS {Q P : PowerSeries B} (hQ : derivative (R := B) Q = P) (h0 : coeff 0 Q = 0) :
    Q = integPS P := by
  ext n
  rcases n with _ | m
  · rw [h0, coeff_zero_integPS]
  · rw [integPS, coeff_mk, integCoeff, ← hQ, coeff_derivative, mul_natCast_succ, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]

/-- Coefficients of the formal solution of `A'' = -ℛ A`, `A(0) = 1`, `A'(0) = 0`. -/
noncomputable def ivpCoeff (R : PowerSeries B) : ℕ → B
  | 0 => 1
  | 1 => 0
  | n + 2 => -(((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ •
      ∑ i ∈ Finset.range (n + 1), coeff i R * ivpCoeff R (n - i)
  decreasing_by omega

/-- The formal solution of `A'' = -ℛ A`, `A(0) = 1`, `A'(0) = 0`. -/
noncomputable def ivpSol (R : PowerSeries B) : PowerSeries B := mk (ivpCoeff R)

theorem ivpSol_spec (R : PowerSeries B) :
    derivative (R := B) (derivative (R := B) (ivpSol R)) = -(R * ivpSol R) ∧
      coeff 0 (ivpSol R) = 1 ∧ coeff 1 (ivpSol R) = 0 := by
  refine ⟨?_, by rw [ivpSol, coeff_mk, ivpCoeff], by rw [ivpSol, coeff_mk, ivpCoeff]⟩
  ext n
  rw [coeff_derivative, coeff_derivative, mul_natCast_succ, mul_natCast_succ, smul_smul, map_neg,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i R * coeff j (ivpSol R))]
  rw [show n + 1 + 1 = n + 2 by ring, ivpSol, coeff_mk, ivpCoeff, smul_smul]
  rw [show ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) * -(((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ = -1 by
    push_cast; field_simp; ring, neg_one_smul]
  simp only [coeff_mk, Nat.succ_eq_add_one]

/-- A formal inverse of a series with constant coefficient `1`. -/
noncomputable def invPS (P : PowerSeries B) : PowerSeries B := invOfUnit P 1

omit [Algebra ℝ B] in
theorem mul_invPS {P : PowerSeries B} (h : coeff 0 P = 1) : P * invPS P = 1 :=
  mul_invOfUnit P 1 (by rw [← coeff_zero_eq_constantCoeff_apply, h, Units.val_one])

/-- The formal compositional inverse (defined as `0` when `s'(0)` is not a unit). -/
noncomputable def cinv (s : PowerSeries B) : PowerSeries B := by
  classical exact if h : IsUnit (coeff 1 s) then substInvOfIsUnit s h else 0

omit [Algebra ℝ B] in
theorem cinv_spec {s : PowerSeries B} (h0 : constantCoeff s = 0) (h1 : IsUnit (coeff 1 s)) :
    constantCoeff (cinv s) = 0 ∧ subst (cinv s) s = X ∧ subst s (cinv s) = X := by
  have e : cinv s = substInvOfIsUnit s h1 := dite_eq_left_of_eq_true (eq_true h1)
  rw [e]
  exact ⟨constantCoeff_substInvOfIsUnit s h1, subst_substInvOfIsUnit_right s h0 h1,
    subst_substInvOfIsUnit_left s h0 h1⟩

omit [Algebra ℝ B] in
theorem eq_cinv {s Q : PowerSeries B} (h0 : constantCoeff s = 0) (h1 : IsUnit (coeff 1 s))
    (hQ : constantCoeff Q = 0) (hsQ : subst Q s = X) : Q = cinv s := by
  have e : cinv s = substInvOfIsUnit s h1 := dite_eq_left_of_eq_true (eq_true h1)
  rw [e]
  exact eq_substInvOfIsUnit_of_subst_eq_X s h0 h1 (HasSubst.of_constantCoeff_zero' hQ) hsQ

/-- The null-data integrand `(2 F'² - F F'') F⁻⁶`, given an inverse `Fi` of `F`. -/
noncomputable def nullIntegrand (F Fi : PowerSeries B) : PowerSeries B :=
  (2 * derivative (R := B) F ^ 2 - F * derivative (R := B) (derivative (R := B) F)) * Fi ^ 6

/-- **The forward map** `F ↦ ℛ`: `s = ∫₀ʷ F²`, `w = s⁻¹`, `ℛ = ((2F'² - FF'') / F⁶) ∘ w`. -/
noncomputable def nullFwd (F : PowerSeries B) : PowerSeries B :=
  subst (cinv (integPS (F ^ 2))) (nullIntegrand F (invPS F))

/-- **The reverse map** `ℛ ↦ F`: `A'' = -ℛA`, `w = ∫₀ˢ A⁻²`, `s = w⁻¹`, `F = A ∘ s`. -/
noncomputable def nullBwd (R : PowerSeries B) : PowerSeries B :=
  subst (cinv (integPS (invPS (ivpSol R) ^ 2))) (ivpSol R)

omit [Algebra ℝ B] in
theorem subst_X_self (F : PowerSeries B) : subst (X : PowerSeries B) F = F := by
  rw [← map_algebraMap_eq_subst_X, Algebra.algebraMap_self, map_id]
  rfl

omit [Algebra ℝ B] in
theorem coeff_zero_subst {w : PowerSeries B} (hw : constantCoeff w = 0) (F : PowerSeries B) :
    coeff 0 (subst w F : PowerSeries B) = coeff 0 F := by
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_subst_of_constantCoeff_zero hw F

theorem coeff_one_subst_eq_zero {w F : PowerSeries B} (hw0 : constantCoeff w = 0)
    (hF1 : coeff 1 F = 0) : coeff 1 (subst w F : PowerSeries B) = 0 := by
  have hwsub : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  have e := congrArg (coeff 0) (derivative_subst (f := F) hwsub)
  rw [coeff_derivative, mul_natCast_succ, coeff_mul, Finset.sum_eq_single (0, 0) (by
      intro b hb hb0
      exfalso; apply hb0
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
      exact Prod.ext (by omega) (by omega)) (by simp), coeff_zero_subst hw0, coeff_derivative,
    mul_natCast_succ, hF1, smul_zero, zero_mul] at e
  simpa using e

omit [Algebra ℝ B] in
theorem subst_one' {w : PowerSeries B} (hw : HasSubst w) : subst w (1 : PowerSeries B) = 1 := by
  rw [← coe_substAlgHom hw, map_one]

omit [Algebra ℝ B] in
/-- **The forward computation** by the chain rule: with `s' = F²`, `w = s⁻¹` and `A = F ∘ w`,
`A'' = -ℛ A` and `A² w' = 1`. -/
theorem formal_forward {F Fi s w : PowerSeries B} (hFi : F * Fi = 1)
    (hs : derivative (R := B) s = F ^ 2) (hw0 : constantCoeff w = 0) (hsw : subst w s = X) :
    derivative (R := B) (derivative (R := B) (subst w F)) =
        -(subst w (nullIntegrand F Fi) * subst w F) ∧
      (subst w F : PowerSeries B) ^ 2 * derivative (R := B) w = 1 := by
  have hw : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  set φ := substAlgHom (R := B) hw with hφ
  have hφa : ∀ f : PowerSeries B, subst w f = φ f := fun f => by rw [hφ, coe_substAlgHom]
  have hch : ∀ f : PowerSeries B, derivative (R := B) (φ f) =
      φ (derivative (R := B) f) * derivative (R := B) w := fun f => by
    rw [← hφa, ← hφa]; exact derivative_subst hw
  simp only [hφa] at hsw ⊢
  set a := φ F
  set u := φ Fi
  set p := φ (derivative (R := B) F)
  set q := φ (derivative (R := B) (derivative (R := B) F))
  set v := derivative (R := B) w
  have h1 : a * u = 1 := by rw [← map_mul, hFi, map_one]
  have h2 : a ^ 2 * v = 1 := by
    have e := congrArg (derivative (R := B)) hsw
    rw [hch, hs, map_pow, derivative_X] at e
    exact e
  have hDa : derivative (R := B) a = p * v := hch F
  have hDp : derivative (R := B) p = q * v := hch _
  have h3 : a ^ 2 * derivative (R := B) v + 2 * a * p * v ^ 2 = 0 := by
    have e := congrArg (derivative (R := B)) h2
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, sq, Derivation.leibniz, hDa] at e
    simp only [smul_eq_mul] at e
    linear_combination e
  have hv : v = u ^ 2 := by linear_combination u ^ 2 * h2 - v * (a * u + 1) * h1
  have hdv : derivative (R := B) v = -2 * u * p * v ^ 2 := by
    linear_combination u ^ 2 * h3 - (derivative (R := B) v * (a * u + 1) + 2 * u * p * v ^ 2) * h1
  refine ⟨?_, h2⟩
  rw [hDa, Derivation.leibniz, hDp, smul_eq_mul, smul_eq_mul, nullIntegrand]
  simp only [map_mul, map_sub, map_pow, map_ofNat]
  linear_combination p * hdv + (q - 2 * u * p ^ 2) * (v + u ^ 2) * hv +
    (2 * p ^ 2 * u ^ 5 - q * u ^ 4 * (a * u + 1)) * h1

omit [Algebra ℝ B] in
/-- **The reverse computation**: with `w' = A⁻²`, `s = w⁻¹` and `F = A ∘ s`, `s' = F²`. -/
theorem formal_backward {A Ai w s : PowerSeries B} (hAi : A * Ai = 1)
    (hw : derivative (R := B) w = Ai ^ 2) (hs0 : constantCoeff s = 0) (hws : subst s w = X) :
    derivative (R := B) s = (subst s A : PowerSeries B) ^ 2 := by
  have hsub : HasSubst s := HasSubst.of_constantCoeff_zero' hs0
  have e := congrArg (derivative (R := B)) hws
  rw [derivative_subst hsub, hw, derivative_X, subst_pow hsub] at e
  have hF : (subst s A : PowerSeries B) * subst s Ai = 1 := by
    rw [← subst_mul hsub, hAi, subst_one' hsub]
  linear_combination (subst s A : PowerSeries B) ^ 2 * e -
    derivative (R := B) s * ((subst s A : PowerSeries B) * subst s Ai + 1) * hF

theorem isUnit_coeff_one_integPS_sq {P : PowerSeries B} (h : coeff 0 P = 1) :
    IsUnit (coeff 1 (integPS (P ^ 2))) := by
  rw [integPS, coeff_mk, integCoeff, coeff_zero_eq_constantCoeff_apply, map_pow,
    ← coeff_zero_eq_constantCoeff_apply, h, one_pow]
  simp

theorem constantCoeff_integPS (P : PowerSeries B) : constantCoeff (integPS P) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_integPS]

omit [Algebra ℝ B] in
theorem coeff_zero_invPS (P : PowerSeries B) : coeff 0 (invPS P) = 1 := by
  rw [invPS, coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit, inv_one, Units.val_one]

/-- The reverse map produces centered data `F(0) = 1`, `F'(0) = 0`. -/
theorem nullBwd_spec (R : PowerSeries B) :
    coeff 0 (nullBwd R) = 1 ∧ coeff 1 (nullBwd R) = 0 := by
  obtain ⟨hA, hA0, hA1⟩ := ivpSol_spec R
  have hi := coeff_zero_invPS (ivpSol R)
  obtain ⟨hs0, -, -⟩ := cinv_spec (constantCoeff_integPS (invPS (ivpSol R) ^ 2))
    (isUnit_coeff_one_integPS_sq hi)
  have hsub : HasSubst (cinv (integPS (invPS (ivpSol R) ^ 2))) := HasSubst.of_constantCoeff_zero' hs0
  exact ⟨by rw [nullBwd, coeff_zero_subst hs0, hA0], by
    rw [nullBwd]; exact coeff_one_subst_eq_zero hs0 hA1⟩

/-- **Proposition 18, formal core: the reverse map inverts the forward map** on centered data
`F(0) = 1`, `F'(0) = 0`. -/
theorem nullBwd_nullFwd {F : PowerSeries B} (hF0 : coeff 0 F = 1) (hF1 : coeff 1 F = 0) :
    nullBwd (nullFwd F) = F := by
  set s := integPS (F ^ 2) with hsdef
  have hs0 : constantCoeff s = 0 := constantCoeff_integPS _
  have hs1 := isUnit_coeff_one_integPS_sq hF0
  obtain ⟨hw0, hsw, hws⟩ := cinv_spec hs0 hs1
  set w := cinv s with hwdef
  have hwsub : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  have hFi := mul_invPS hF0
  obtain ⟨hode, hAw⟩ := formal_forward hFi (derivative_integPS _) hw0 hsw
  -- the forward reparametrized field `A = F ∘ w` solves the reverse problem
  have hA0 : coeff 0 (subst w F : PowerSeries B) = 1 := by rw [coeff_zero_subst hw0, hF0]
  have hA1 : coeff 1 (subst w F : PowerSeries B) = 0 := coeff_one_subst_eq_zero hw0 hF1
  obtain ⟨hI, hI0, hI1⟩ := ivpSol_spec (nullFwd F)
  have hAeq : ivpSol (nullFwd F) = subst w F :=
    formal_ivp_unique hI hode (by rw [hI0, hA0]) (by rw [hI1, hA1])
  -- the reverse reparametrization `w` is recovered
  have h2 : (subst w F : PowerSeries B) * subst w (invPS F) = 1 := by
    rw [← subst_mul hwsub, hFi, subst_one' hwsub]
  have hinv : invPS (ivpSol (nullFwd F)) = subst w (invPS F) := by
    have h1 := mul_invPS (P := ivpSol (nullFwd F)) hI0
    have h1' : invPS (ivpSol (nullFwd F)) * subst w F = 1 := by rw [← hAeq, mul_comm]; exact h1
    exact left_inv_eq_right_inv h1' h2
  have hw' : integPS (invPS (ivpSol (nullFwd F)) ^ 2) = w := by
    refine (eq_integPS ?_ (by rw [coeff_zero_eq_constantCoeff_apply, hw0])).symm
    rw [hinv]
    linear_combination (subst w (invPS F) : PowerSeries B) ^ 2 * hAw -
      derivative (R := B) w * ((subst w F : PowerSeries B) * subst w (invPS F) + 1) * h2
  have hw1 : IsUnit (coeff 1 w) := by
    rw [← hw']; exact isUnit_coeff_one_integPS_sq (coeff_zero_invPS (ivpSol (nullFwd F)))
  have hs' : cinv w = s := (eq_cinv hw0 hw1 hs0 hws).symm
  rw [nullBwd, hw', hs', hAeq, subst_comp_subst_apply hwsub (HasSubst.of_constantCoeff_zero' hs0),
    hws, subst_X_self]

/-- **Proposition 18, formal core: the forward map inverts the reverse map**. -/
theorem nullFwd_nullBwd (R : PowerSeries B) : nullFwd (nullBwd R) = R := by
  obtain ⟨hA, hA0, hA1⟩ := ivpSol_spec R
  set A := ivpSol R
  have hAi := mul_invPS hA0
  set w := integPS (invPS A ^ 2) with hwdef
  have hw0 : constantCoeff w = 0 := constantCoeff_integPS _
  have hw1 := isUnit_coeff_one_integPS_sq (coeff_zero_invPS A)
  obtain ⟨hs0, hw_s, hs_w⟩ := cinv_spec hw0 hw1
  set s := cinv w
  have hssub : HasSubst s := HasSubst.of_constantCoeff_zero' hs0
  have hwsub : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  set F := (subst s A : PowerSeries B)
  have hF0 : coeff 0 F = 1 := by rw [coeff_zero_subst hs0, hA0]
  have hDs := formal_backward hAi (derivative_integPS _) hs0 hw_s
  have hs' : integPS (F ^ 2) = s := (eq_integPS hDs (by rw [coeff_zero_eq_constantCoeff_apply, hs0])).symm
  have hs1 : IsUnit (coeff 1 s) := by rw [← hs']; exact isUnit_coeff_one_integPS_sq hF0
  have hw' : cinv s = w := (eq_cinv hs0 hs1 hw0 hs_w).symm
  have hFw : (subst w F : PowerSeries B) = A := by
    rw [subst_comp_subst_apply hssub hwsub, hs_w, subst_X_self]
  obtain ⟨hode, -⟩ := formal_forward (mul_invPS hF0) hDs hw0 hs_w
  rw [hFw, hA] at hode
  have e : (nullFwd F - R) * A = 0 := by
    rw [nullFwd, hs', hw', sub_mul]
    linear_combination hode
  have := congrArg (· * invPS A) e
  simp only [zero_mul, mul_assoc, hAi, mul_one] at this
  exact sub_eq_zero.mp this

end Formal

/-- Weighted `ℓ¹` power series of radius `r` over `B`, stored by scaled coefficients
`uₙ = rⁿ cₙ`. -/
def SeriesL1 (B : Type*) [NormedCommRing B] (_r : ℝ) : Type _ := lp (fun _ : ℕ => B) 1

namespace SeriesL1

variable {B : Type*} [NormedCommRing B] {r : ℝ}

noncomputable instance : NormedAddCommGroup (SeriesL1 B r) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ => B) 1))

noncomputable instance [NormedAlgebra ℝ B] : NormedSpace ℝ (SeriesL1 B r) :=
  inferInstanceAs (NormedSpace ℝ (lp (fun _ : ℕ => B) 1))

instance [CompleteSpace B] : CompleteSpace (SeriesL1 B r) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : ℕ => B) 1))

/-- The underlying `ℓ¹` element. -/
def toLp (u : SeriesL1 B r) : lp (fun _ : ℕ => B) 1 := u

/-- The scaled coefficient `uₙ = rⁿ cₙ`. -/
def sc (u : SeriesL1 B r) (n : ℕ) : B := toLp u n

theorem ext {u v : SeriesL1 B r} (h : ∀ n, sc u n = sc v n) : u = v := by
  show toLp u = toLp v
  exact lp.ext (funext h)

@[simp] theorem sc_add (u v : SeriesL1 B r) (n : ℕ) : sc (u + v) n = sc u n + sc v n := by
  show (toLp u + toLp v) n = _
  simp [sc]
@[simp] theorem sc_sub (u v : SeriesL1 B r) (n : ℕ) : sc (u - v) n = sc u n - sc v n := by
  show (toLp u - toLp v) n = _
  simp [sc]
@[simp] theorem sc_neg (u : SeriesL1 B r) (n : ℕ) : sc (-u) n = -sc u n := by
  show (-toLp u) n = _
  simp [sc]
@[simp] theorem sc_zero (n : ℕ) : sc (0 : SeriesL1 B r) n = 0 := by
  show (0 : lp (fun _ : ℕ => B) 1) n = 0
  simp
@[simp] theorem sc_smul [NormedAlgebra ℝ B] (c : ℝ) (u : SeriesL1 B r) (n : ℕ) : sc (c • u) n = c • sc u n := by
  show (c • toLp u) n = _
  simp [sc]

theorem summable_norm (u : SeriesL1 B r) : Summable fun n => ‖sc u n‖ := by
  have h := (lp.memℓp (toLp u)).summable (by norm_num : 0 < (1 : ENNReal).toReal)
  simpa [sc] using h

theorem norm_eq_tsum (u : SeriesL1 B r) : ‖u‖ = ∑' n, ‖sc u n‖ := by
  rw [show ‖u‖ = ‖toLp u‖ from rfl,
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp [sc]

theorem norm_sc_le (u : SeriesL1 B r) (n : ℕ) : ‖sc u n‖ ≤ ‖u‖ :=
  lp.norm_apply_le_norm (by norm_num) (toLp u) n

/-- Build a series from summable scaled coefficients. -/
def mk' (f : ℕ → B) (hf : Summable fun n => ‖f n‖) : SeriesL1 B r :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

@[simp] theorem sc_mk' (f : ℕ → B) (hf : Summable fun n => ‖f n‖) (n : ℕ) :
    sc (mk' (r := r) f hf) n = f n := rfl

theorem norm_mk' (f : ℕ → B) (hf : Summable fun n => ‖f n‖) :
    ‖mk' (r := r) f hf‖ = ∑' n, ‖f n‖ := by
  rw [norm_eq_tsum]; rfl

/-! ### The Cauchy product -/

theorem summable_cauchy (u v : SeriesL1 B r) :
    Summable fun n => ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, sc u kl.1 * sc v kl.2‖ :=
  summable_norm_sum_mul_antidiagonal_of_summable_norm (summable_norm u) (summable_norm v)

noncomputable instance : Mul (SeriesL1 B r) :=
  ⟨fun u v => mk' (fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, sc u kl.1 * sc v kl.2)
    (summable_cauchy u v)⟩

theorem sc_mul (u v : SeriesL1 B r) (n : ℕ) :
    sc (u * v) n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, sc u kl.1 * sc v kl.2 := rfl

/-- The scaled coefficients of the unit. -/
def oneSeq (n : ℕ) : B := if n = 0 then 1 else 0

theorem summable_oneSeq : Summable fun n => ‖(oneSeq n : B)‖ := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  simp [oneSeq, Finset.mem_singleton.not.mp hn]

noncomputable instance : One (SeriesL1 B r) := ⟨mk' oneSeq summable_oneSeq⟩

theorem sc_one (n : ℕ) : sc (1 : SeriesL1 B r) n = if n = 0 then 1 else 0 := rfl

/-- The scaled power series of a series. -/
noncomputable def toPS (u : SeriesL1 B r) : PowerSeries B := PowerSeries.mk (sc u)

theorem toPS_injective : Function.Injective (toPS (B := B) (r := r)) := fun u v h =>
  ext fun n => by
    have := congrArg (PowerSeries.coeff n) h
    simpa [toPS] using this

theorem toPS_mul (u v : SeriesL1 B r) : toPS (u * v) = toPS u * toPS v := by
  ext n
  simp [toPS, sc_mul, PowerSeries.coeff_mul]

theorem toPS_one : toPS (1 : SeriesL1 B r) = 1 := by
  ext n
  simp [toPS, sc_one, PowerSeries.coeff_one]

theorem toPS_add (u v : SeriesL1 B r) : toPS (u + v) = toPS u + toPS v := by
  ext n; simp [toPS]

theorem toPS_zero : toPS (0 : SeriesL1 B r) = 0 := by
  ext n; simp [toPS]

theorem toPS_smul [NormedAlgebra ℝ B] (c : ℝ) (u : SeriesL1 B r) : toPS (c • u) = c • toPS u := by
  ext n; simp [toPS]

noncomputable instance : CommRing (SeriesL1 B r) :=
  { (inferInstance : AddCommGroup (SeriesL1 B r)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun u v w => toPS_injective (by rw [toPS_mul, toPS_mul, toPS_mul, toPS_mul, mul_assoc])
    one_mul := fun u => toPS_injective (by rw [toPS_mul, toPS_one, one_mul])
    mul_one := fun u => toPS_injective (by rw [toPS_mul, toPS_one, mul_one])
    left_distrib := fun u v w => toPS_injective (by
      rw [toPS_mul, toPS_add, toPS_add, toPS_mul, toPS_mul, mul_add])
    right_distrib := fun u v w => toPS_injective (by
      rw [toPS_mul, toPS_add, toPS_add, toPS_mul, toPS_mul, add_mul])
    zero_mul := fun u => toPS_injective (by rw [toPS_mul, toPS_zero, zero_mul])
    mul_zero := fun u => toPS_injective (by rw [toPS_mul, toPS_zero, mul_zero])
    mul_comm := fun u v => toPS_injective (by rw [toPS_mul, toPS_mul, mul_comm]) }

/-- **Submultiplicativity with constant one.** -/
theorem norm_mul_le' (u v : SeriesL1 B r) : ‖u * v‖ ≤ ‖u‖ * ‖v‖ := by
  have hu : Summable fun n => ‖‖sc u n‖‖ := by simpa using summable_norm u
  have hv : Summable fun n => ‖‖sc v n‖‖ := by simpa using summable_norm v
  rw [norm_eq_tsum, norm_eq_tsum, norm_eq_tsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => ‖sc u n‖)
      (g := fun n => ‖sc v n‖) hu hv]
  refine (summable_cauchy u v).tsum_le_tsum (fun n => ?_) ?_
  · rw [sc_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ => norm_mul_le _ _)
  · exact (summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => ‖sc u n‖)
      (g := fun n => ‖sc v n‖) hu hv).of_norm

noncomputable instance : NormedCommRing (SeriesL1 B r) :=
  { (inferInstance : NormedAddCommGroup (SeriesL1 B r)), (inferInstance : CommRing (SeriesL1 B r)) with
    norm_mul_le := norm_mul_le' }

theorem norm_one' [NormOneClass B] : ‖(1 : SeriesL1 B r)‖ = 1 := by
  rw [show (1 : SeriesL1 B r) = mk' oneSeq summable_oneSeq from rfl, norm_mk',
    tsum_eq_single 0 (fun n hn => by simp [oneSeq, hn])]
  simp [oneSeq]

instance [NormOneClass B] : NormOneClass (SeriesL1 B r) := ⟨norm_one'⟩

variable [NormedAlgebra ℝ B]

noncomputable instance : Algebra ℝ (SeriesL1 B r) :=
  Algebra.ofModule
    (fun c u v => toPS_injective (by rw [toPS_mul, toPS_smul, toPS_smul, toPS_mul, smul_mul_assoc]))
    (fun c u v => toPS_injective (by rw [toPS_mul, toPS_smul, toPS_smul, toPS_mul, mul_smul_comm]))

noncomputable instance : NormedAlgebra ℝ (SeriesL1 B r) :=
  { (inferInstance : Algebra ℝ (SeriesL1 B r)) with
    norm_smul_le := fun c u => norm_smul_le c u }

@[simp] theorem sc_algebraMap (c : ℝ) (n : ℕ) :
    sc (algebraMap ℝ (SeriesL1 B r) c) n = if n = 0 then algebraMap ℝ B c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, sc_smul, sc_one]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

/-! ### True coefficients and the formal power series -/

/-- The true coefficient `cₙ = r⁻ⁿ uₙ`. -/
noncomputable def cf (u : SeriesL1 B r) (n : ℕ) : B := (r ^ n)⁻¹ • sc u n

theorem sc_eq_smul_cf (hr : r ≠ 0) (u : SeriesL1 B r) (n : ℕ) : sc u n = r ^ n • cf u n := by
  rw [cf, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hr), one_smul]

@[simp] theorem cf_add (u v : SeriesL1 B r) (n : ℕ) : cf (u + v) n = cf u n + cf v n := by
  simp [cf, smul_add]

@[simp] theorem cf_sub (u v : SeriesL1 B r) (n : ℕ) : cf (u - v) n = cf u n - cf v n := by
  simp [cf, smul_sub]

@[simp] theorem cf_neg (u : SeriesL1 B r) (n : ℕ) : cf (-u) n = -cf u n := by
  simp [cf]

@[simp] theorem cf_zero (n : ℕ) : cf (0 : SeriesL1 B r) n = 0 := by
  simp [cf]

@[simp] theorem cf_smul (c : ℝ) (u : SeriesL1 B r) (n : ℕ) : cf (c • u) n = c • cf u n := by
  simp [cf, smul_comm c]

theorem cf_one (n : ℕ) : cf (1 : SeriesL1 B r) n = if n = 0 then 1 else 0 := by
  rw [cf, sc_one]
  split_ifs with h
  · simp [h]
  · simp

theorem cf_mul (u v : SeriesL1 B r) (n : ℕ) :
    cf (u * v) n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, cf u kl.1 * cf v kl.2 := by
  rw [cf, sc_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [cf, cf, smul_mul_smul_comm, ← mul_inv, ← pow_add, hkl]

/-- The true power series `Σ cₙ wⁿ` of a weighted series, a ring homomorphism into `B⟦w⟧`. -/
noncomputable def coeffPS : SeriesL1 B r →+* PowerSeries B where
  toFun u := PowerSeries.mk (cf u)
  map_one' := by ext n; simp [cf_one, PowerSeries.coeff_one]
  map_mul' u v := by ext n; simp [cf_mul, PowerSeries.coeff_mul]
  map_zero' := by ext n; simp
  map_add' u v := by ext n; simp

@[simp] theorem coeff_coeffPS (u : SeriesL1 B r) (n : ℕ) :
    PowerSeries.coeff n (coeffPS u) = cf u n := by
  simp [coeffPS]

theorem coeffPS_smul (c : ℝ) (u : SeriesL1 B r) : coeffPS (c • u) = c • coeffPS u := by
  ext n; simp

/-- **Injectivity**: for `r ≠ 0` a weighted series is determined by its power series. -/
theorem coeffPS_injective (hr : r ≠ 0) : Function.Injective (coeffPS (B := B) (r := r)) :=
  fun u v h => ext fun n => by
    have := congrArg (PowerSeries.coeff n) h
    rw [coeff_coeffPS, coeff_coeffPS] at this
    rw [sc_eq_smul_cf hr, sc_eq_smul_cf hr, this]

theorem norm_cf_le (hr : 0 < r) (u : SeriesL1 B r) (n : ℕ) : ‖cf u n‖ ≤ ‖u‖ * (1 / r) ^ n := by
  rw [cf, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hr n), one_div, inv_pow,
    mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_sc_le u n) (inv_nonneg.mpr (pow_pos hr n).le)

/-! ### Factorial extraction, both directions -/

/-- The Taylor jet `Gₙ = n! cₙ`. -/
noncomputable def jet (u : SeriesL1 B r) (n : ℕ) : B := (n.factorial : ℝ) • cf u n

/-- **Jets of a weighted `ℓ¹` series are factorial class**: `‖Gₙ‖ ≤ ‖u‖ (1/r)ⁿ n!`. -/
theorem norm_jet_le (hr : 0 < r) (u : SeriesL1 B r) (n : ℕ) :
    ‖jet u n‖ ≤ ‖u‖ * (1 / r) ^ n * n.factorial := by
  rw [jet, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_cf_le hr u n) (Nat.cast_nonneg _)

/-- Scaled coefficients `rⁿ Gₙ / n!` of prescribed jets. -/
noncomputable def jetSeq (r : ℝ) (G : ℕ → B) (n : ℕ) : B := (r ^ n / n.factorial) • G n

theorem norm_jetSeq_le {G : ℕ → B} {C L : ℝ} (hG : ∀ n, ‖G n‖ ≤ C * L ^ n * n.factorial)
    (hr : 0 ≤ r) (n : ℕ) : ‖jetSeq r G n‖ ≤ C * (L * r) ^ n := by
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  rw [jetSeq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hr n) hf.le)]
  calc r ^ n / n.factorial * ‖G n‖ ≤ r ^ n / n.factorial * (C * L ^ n * n.factorial) :=
        mul_le_mul_of_nonneg_left (hG n) (div_nonneg (pow_nonneg hr n) hf.le)
    _ = C * (L * r) ^ n := by field_simp; ring

theorem summable_jetSeq {G : ℕ → B} {C L : ℝ} (hG : ∀ n, ‖G n‖ ≤ C * L ^ n * n.factorial)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hLr : L * r < 1) : Summable fun n => ‖jetSeq r G n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_jetSeq_le hG hr)
    ((summable_geometric_of_lt_one (mul_nonneg hL hr) hLr).mul_left C)

/-- The series with prescribed jets `G`. -/
noncomputable def ofJets (G : ℕ → B) (hG : Summable fun n => ‖jetSeq r G n‖) : SeriesL1 B r :=
  mk' (jetSeq r G) hG

theorem cf_ofJets (hr : r ≠ 0) (G : ℕ → B) (hG : Summable fun n => ‖jetSeq r G n‖) (n : ℕ) :
    cf (ofJets G hG) n = ((n.factorial : ℝ))⁻¹ • G n := by
  rw [cf, ofJets, sc_mk', jetSeq, smul_smul]
  congr 1
  field_simp

theorem jet_ofJets (hr : r ≠ 0) (G : ℕ → B) (hG : Summable fun n => ‖jetSeq r G n‖) (n : ℕ) :
    jet (ofJets G hG) n = G n := by
  rw [jet, cf_ofJets hr, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
    one_smul]

/-- **Factorial-class jets give an `ℓ¹` series** of norm `≤ C / (1 - L r)`. -/
theorem norm_ofJets_le {G : ℕ → B} {C L : ℝ} (hG : ∀ n, ‖G n‖ ≤ C * L ^ n * n.factorial)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hLr : L * r < 1) :
    ‖ofJets G (summable_jetSeq hG hL hr hLr)‖ ≤ C / (1 - L * r) := by
  rw [ofJets, norm_mk', div_eq_mul_inv, ← tsum_geometric_of_lt_one (mul_nonneg hL hr) hLr,
    ← tsum_mul_left]
  exact (summable_jetSeq hG hL hr hLr).tsum_le_tsum (norm_jetSeq_le hG hr)
    ((summable_geometric_of_lt_one (mul_nonneg hL hr) hLr).mul_left C)

/-- Factorial class: `‖Gₙ‖ ≤ C Lⁿ n!` for some `C` and `L ≥ 0`. -/
def FactClass (G : ℕ → B) : Prop := ∃ C L : ℝ, 0 ≤ L ∧ ∀ n, ‖G n‖ ≤ C * L ^ n * n.factorial

/-- **Factorial extraction, both directions**: a jet sequence is factorial class iff it is the
jet sequence of an element of some `SeriesL1 B r`, `r > 0`. -/
theorem factClass_iff (G : ℕ → B) :
    FactClass G ↔ ∃ r : ℝ, 0 < r ∧ ∃ u : SeriesL1 B r, ∀ n, jet u n = G n := by
  constructor
  · rintro ⟨C, L, hL, hG⟩
    refine ⟨1 / (2 * (L + 1)), by positivity, ofJets G (summable_jetSeq hG hL (by positivity) ?_),
      jet_ofJets (by positivity) G _⟩
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  · rintro ⟨r, hr, u, hu⟩
    exact ⟨‖u‖, 1 / r, by positivity, fun n => hu n ▸ norm_jet_le hr u n⟩

/-! ### Formal integration and differentiation -/

/-- Scaled coefficients of `∫₀ʷ u`. -/
noncomputable def integSeq (u : SeriesL1 B r) : ℕ → B
  | 0 => 0
  | n + 1 => (r / ((n : ℝ) + 1)) • sc u n

theorem norm_integSeq_succ_le (u : SeriesL1 B r) (n : ℕ) :
    ‖integSeq u (n + 1)‖ ≤ |r| * ‖sc u n‖ := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [integSeq, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg r) hn) (norm_nonneg _)

theorem summable_integSeq (u : SeriesL1 B r) : Summable fun n => ‖integSeq u n‖ :=
  (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_integSeq_succ_le u) ((summable_norm u).mul_left |r|))

theorem norm_integ_le (u : SeriesL1 B r) :
    ‖mk' (r := r) (integSeq u) (summable_integSeq u)‖ ≤ |r| * ‖u‖ := by
  rw [norm_mk', (summable_integSeq u).tsum_eq_zero_add, norm_eq_tsum, ← tsum_mul_left]
  simp only [integSeq, norm_zero, zero_add]
  exact ((summable_nat_add_iff 1).mpr (summable_integSeq u)).tsum_le_tsum
    (norm_integSeq_succ_le u) ((summable_norm u).mul_left |r|)

/-- Formal integration `u ↦ ∫₀ʷ u` as a linear map. -/
noncomputable def integL : SeriesL1 B r →ₗ[ℝ] SeriesL1 B r where
  toFun u := mk' (integSeq u) (summable_integSeq u)
  map_add' u v := ext fun n => by cases n <;> simp [integSeq, smul_add]
  map_smul' c u := ext fun n => by cases n <;> simp [integSeq, smul_comm c]

/-- Formal integration `∫₀ʷ`, a bounded operator of norm `≤ |r|`. -/
noncomputable def integS : SeriesL1 B r →L[ℝ] SeriesL1 B r :=
  integL.mkContinuous |r| norm_integ_le

theorem sc_integS (u : SeriesL1 B r) (n : ℕ) : sc (integS u) n = integSeq u n := rfl

theorem norm_integS_le (u : SeriesL1 B r) : ‖integS u‖ ≤ |r| * ‖u‖ := norm_integ_le u

theorem cf_integS_zero (u : SeriesL1 B r) : cf (integS u) 0 = 0 := by
  simp [cf, sc_integS, integSeq]

theorem cf_integS_succ (hr : r ≠ 0) (u : SeriesL1 B r) (n : ℕ) :
    cf (integS u) (n + 1) = ((n : ℝ) + 1)⁻¹ • cf u n := by
  rw [cf, sc_integS, integSeq, cf, smul_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- `(∫₀ʷ u)' = u` and `(∫₀ʷ u)(0) = 0`. -/
theorem derivative_coeffPS_integS (hr : r ≠ 0) (u : SeriesL1 B r) :
    PowerSeries.derivative (R := B) (coeffPS (integS u)) = coeffPS u := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_coeffPS, coeff_coeffPS, cf_integS_succ hr,
    mul_natCast_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem constantCoeff_coeffPS_integS (u : SeriesL1 B r) :
    PowerSeries.coeff 0 (coeffPS (integS u)) = 0 := by
  rw [coeff_coeffPS, cf_integS_zero]

/-- Scaled coefficients (for radius `r / 2`) of the derivative `u'`. -/
noncomputable def derivSeq (u : SeriesL1 B r) (n : ℕ) : B :=
  (((n : ℝ) + 1) / (2 ^ n * r)) • sc u (n + 1)

theorem norm_derivSeq_le (u : SeriesL1 B r) (n : ℕ) :
    ‖derivSeq u n‖ ≤ |r|⁻¹ * ‖sc u (n + 1)‖ := by
  have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  rw [derivSeq, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [show ((n : ℝ) + 1) / (2 ^ n * |r|) = ((n + 1) / 2 ^ n) * |r|⁻¹ by
    rw [div_mul_eq_div_div, div_eq_mul_inv]]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg r))
    ((div_le_one (by positivity)).mpr h2)

theorem summable_derivSeq (u : SeriesL1 B r) : Summable fun n => ‖derivSeq u n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_derivSeq_le u)
    (((summable_nat_add_iff 1).mpr (summable_norm u)).mul_left |r|⁻¹)

theorem norm_deriv_le (u : SeriesL1 B r) :
    ‖mk' (r := r / 2) (derivSeq u) (summable_derivSeq u)‖ ≤ |r|⁻¹ * ‖u‖ := by
  rw [norm_mk', norm_eq_tsum, (summable_norm u).tsum_eq_zero_add]
  calc ∑' n, ‖derivSeq u n‖ ≤ ∑' n, |r|⁻¹ * ‖sc u (n + 1)‖ :=
        (summable_derivSeq u).tsum_le_tsum (norm_derivSeq_le u)
          (((summable_nat_add_iff 1).mpr (summable_norm u)).mul_left |r|⁻¹)
    _ = |r|⁻¹ * ∑' n, ‖sc u (n + 1)‖ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
          (inv_nonneg.mpr (abs_nonneg r))

/-- Formal differentiation as a linear map into the half radius. -/
noncomputable def derivL : SeriesL1 B r →ₗ[ℝ] SeriesL1 B (r / 2) where
  toFun u := mk' (derivSeq u) (summable_derivSeq u)
  map_add' u v := ext fun n => by simp [derivSeq, smul_add]
  map_smul' c u := ext fun n => by simp [derivSeq, smul_comm c]

/-- Formal differentiation `u ↦ u'`, a bounded operator `SeriesL1 B r → SeriesL1 B (r/2)` of norm
`≤ 1/|r|`. -/
noncomputable def derivS : SeriesL1 B r →L[ℝ] SeriesL1 B (r / 2) :=
  derivL.mkContinuous |r|⁻¹ norm_deriv_le

theorem norm_derivS_le (u : SeriesL1 B r) : ‖derivS u‖ ≤ |r|⁻¹ * ‖u‖ := norm_deriv_le u

theorem cf_derivS (hr : r ≠ 0) (u : SeriesL1 B r) (n : ℕ) :
    cf (derivS u) n = ((n : ℝ) + 1) • cf u (n + 1) := by
  show ((r / 2) ^ n)⁻¹ • derivSeq u n = _
  rw [derivSeq, cf, smul_smul, smul_smul]
  congr 1
  rw [div_pow]
  field_simp
  ring

/-- `derivS` is the formal derivative. -/
theorem coeffPS_derivS (hr : r ≠ 0) (u : SeriesL1 B r) :
    coeffPS (derivS u) = PowerSeries.derivative (R := B) (coeffPS u) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_coeffPS, coeff_coeffPS, cf_derivS hr, mul_natCast_succ]

/-- **The fundamental theorem of calculus** across radii: `(∫₀ʷ u)' = u`. -/
theorem coeffPS_derivS_integS (hr : r ≠ 0) (u : SeriesL1 B r) :
    coeffPS (derivS (integS u)) = coeffPS u := by
  rw [coeffPS_derivS hr, derivative_coeffPS_integS hr]

/-! ### The Volterra inverse of Proposition 18 -/

section Volterra

variable [CompleteSpace B]

/-- The twice-integrated equation `A = 1 - ∫∫ ℛ A` of `A'' = -ℛ A`, `A(0) = 1`, `A'(0) = 0`. -/
noncomputable def volt (R A : SeriesL1 B r) : SeriesL1 B r := 1 - integS (integS (R * A))

omit [CompleteSpace B] in
theorem norm_integS_integS_le (u : SeriesL1 B r) : ‖integS (integS u)‖ ≤ r ^ 2 * ‖u‖ := by
  calc ‖integS (integS u)‖ ≤ |r| * (|r| * ‖u‖) :=
        (norm_integS_le _).trans (mul_le_mul_of_nonneg_left (norm_integS_le u) (abs_nonneg r))
    _ = r ^ 2 * ‖u‖ := by rw [← mul_assoc, ← sq, sq_abs]

omit [CompleteSpace B] in
theorem norm_volt_sub_le (R A A' : SeriesL1 B r) :
    ‖volt R A - volt R A'‖ ≤ r ^ 2 * ‖R‖ * ‖A - A'‖ := by
  have h : volt R A - volt R A' = -integS (integS (R * (A - A'))) := by
    simp only [volt, mul_sub, map_sub]
    abel
  rw [h, norm_neg, mul_assoc]
  exact (norm_integS_integS_le _).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (sq_nonneg r))

omit [CompleteSpace B] in
/-- **The Volterra map is a `1/2`-contraction** when `r² ‖ℛ‖ ≤ 1/2`. -/
theorem volt_contracting (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) :
    ContractingWith (1 / 2) (volt R) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul
    fun A A' => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  exact (norm_volt_sub_le R A A').trans
    (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

/-- The solution `A` of the reverse initial-value problem. -/
noncomputable def voltFix (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) : SeriesL1 B r :=
  ContractingWith.fixedPoint (volt R) (volt_contracting R hR)

theorem voltFix_eq (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) :
    voltFix R hR = 1 - integS (integS (R * voltFix R hR)) :=
  (ContractingWith.fixedPoint_isFixedPt (volt_contracting R hR)).symm

/-- **Uniqueness in `SeriesL1 B r`** of the solution of the Volterra equation. -/
theorem voltFix_unique (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) {A : SeriesL1 B r}
    (hA : A = 1 - integS (integS (R * A))) : A = voltFix R hR :=
  ContractingWith.fixedPoint_unique (volt_contracting R hR) hA.symm

/-- The formal initial-value problem: `A'' = -ℛ A`, `A(0) = 1`, `A'(0) = 0`. -/
theorem voltFix_ode (hr : r ≠ 0) (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) :
    PowerSeries.derivative (R := B) (PowerSeries.derivative (R := B) (coeffPS (voltFix R hR))) =
        -(coeffPS R * coeffPS (voltFix R hR)) ∧
      PowerSeries.coeff 0 (coeffPS (voltFix R hR)) = 1 ∧
      PowerSeries.coeff 1 (coeffPS (voltFix R hR)) = 0 := by
  have hA := voltFix_eq R hR
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hA]
    rw [map_sub, map_one, map_sub, PowerSeries.derivative_one, zero_sub, map_neg,
      derivative_coeffPS_integS hr, derivative_coeffPS_integS hr, map_mul]
  · rw [hA, coeff_coeffPS, cf_sub, cf_integS_zero, cf_one]
    simp
  · rw [hA, coeff_coeffPS, cf_sub, cf_integS_succ hr, cf_integS_zero, cf_one]
    simp

/-- The formal solution of the reverse problem converges: every formal solution equals the
Volterra fixed point. -/
theorem voltFix_eq_of_formal (hr : r ≠ 0) (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2)
    {P : PowerSeries B}
    (hP : PowerSeries.derivative (R := B) (PowerSeries.derivative (R := B) P) = -(coeffPS R * P))
    (h0 : PowerSeries.coeff 0 P = 1) (h1 : PowerSeries.coeff 1 P = 0) :
    P = coeffPS (voltFix R hR) := by
  obtain ⟨hA, hA0, hA1⟩ := voltFix_ode hr R hR
  exact formal_ivp_unique hP hA (by rw [h0, hA0]) (by rw [h1, hA1])

variable [NormOneClass B]

theorem norm_voltFix_le (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) : ‖voltFix R hR‖ ≤ 2 := by
  have h := norm_integS_integS_le (R * voltFix R hR)
  have h2 := norm_mul_le R (voltFix R hR)
  have h3 : ‖voltFix R hR‖ ≤ 1 + r ^ 2 * (‖R‖ * ‖voltFix R hR‖) := by
    conv_lhs => rw [voltFix_eq R hR]
    have h4 := h.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg r))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  nlinarith [norm_nonneg (voltFix R hR), norm_nonneg R]

theorem norm_voltFix_sub_one_le (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) :
    ‖voltFix R hR - 1‖ ≤ 2 * (r ^ 2 * ‖R‖) := by
  have hA := voltFix_eq R hR
  have h : voltFix R hR - 1 = -integS (integS (R * voltFix R hR)) := by
    conv_lhs => rw [hA]
    abel
  rw [h, norm_neg]
  calc _ ≤ r ^ 2 * ‖R * voltFix R hR‖ := norm_integS_integS_le _
    _ ≤ r ^ 2 * (‖R‖ * 2) := mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_voltFix_le R hR) (norm_nonneg _)))
          (sq_nonneg r)
    _ = 2 * (r ^ 2 * ‖R‖) := by ring

/-- The inverse `A⁻¹` by the Neumann series, for `r² ‖ℛ‖ ≤ 1/4`. -/
noncomputable def voltInv (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) : SeriesL1 B r :=
  ninv (voltFix R hR - 1)

theorem norm_voltFix_sub_one_lt (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2)
    (hR' : r ^ 2 * ‖R‖ ≤ 1 / 4) : ‖voltFix R hR - 1‖ ≤ 1 / 2 :=
  (norm_voltFix_sub_one_le R hR).trans (by linarith)

theorem voltFix_mul_voltInv (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2)
    (hR' : r ^ 2 * ‖R‖ ≤ 1 / 4) : voltFix R hR * voltInv R hR = 1 := by
  have h := one_add_mul_ninv (u := voltFix R hR - 1)
    ((norm_voltFix_sub_one_lt R hR hR').trans_lt (by norm_num))
  rwa [add_sub_cancel] at h

theorem norm_voltInv_le (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2)
    (hR' : r ^ 2 * ‖R‖ ≤ 1 / 4) : ‖voltInv R hR‖ ≤ 2 := by
  have h1 := norm_voltFix_sub_one_lt R hR hR'
  refine (norm_ninv_le (h1.trans_lt (by norm_num))).trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- The reparametrization `w(s) = ∫₀ˢ A⁻²`. -/
noncomputable def voltW (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2) : SeriesL1 B r :=
  integS (voltInv R hR * voltInv R hR)

/-- `w(0) = 0` and `A² w' = 1`. -/
theorem voltW_spec (hr : r ≠ 0) (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2)
    (hR' : r ^ 2 * ‖R‖ ≤ 1 / 4) :
    PowerSeries.coeff 0 (coeffPS (voltW R hR)) = 0 ∧
      coeffPS (voltFix R hR) ^ 2 * PowerSeries.derivative (R := B) (coeffPS (voltW R hR)) = 1 := by
  refine ⟨constantCoeff_coeffPS_integS _, ?_⟩
  rw [voltW, derivative_coeffPS_integS hr, ← map_pow, ← map_mul]
  have h := voltFix_mul_voltInv R hR hR'
  rw [show voltFix R hR ^ 2 * (voltInv R hR * voltInv R hR) =
    (voltFix R hR * voltInv R hR) * (voltFix R hR * voltInv R hR) by ring, h, mul_one, map_one]

theorem norm_voltW_le (R : SeriesL1 B r) (hR : r ^ 2 * ‖R‖ ≤ 1 / 2)
    (hR' : r ^ 2 * ‖R‖ ≤ 1 / 4) : ‖voltW R hR‖ ≤ 4 * |r| := by
  have h := norm_voltInv_le R hR hR'
  calc ‖voltW R hR‖ ≤ |r| * ‖voltInv R hR * voltInv R hR‖ := norm_integS_le _
    _ ≤ |r| * (‖voltInv R hR‖ * ‖voltInv R hR‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg r)
    _ ≤ |r| * (2 * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul h h (norm_nonneg _) (by norm_num)) (abs_nonneg r)
    _ = 4 * |r| := by ring

end Volterra

/-! ### Restriction, constants and composition -/

section Composition

variable {ρ : ℝ}

/-- Restriction to a smaller radius `r' ≤ r`; it preserves the power series. -/
noncomputable def restrSeq (r' : ℝ) (u : SeriesL1 B r) (n : ℕ) : B := (r' / r) ^ n • sc u n

theorem norm_restrSeq_le (hr' : 0 ≤ r') (hrr : r' ≤ r) (u : SeriesL1 B r) (n : ℕ) :
    ‖restrSeq r' u n‖ ≤ ‖sc u n‖ := by
  rw [restrSeq, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_one₀ (abs_nonneg _) ?_
  rcases hr'.eq_or_lt with h | h
  · simp [← h]
  · rw [abs_of_nonneg (div_nonneg hr' (h.trans_le hrr).le)]
    exact div_le_one_of_le₀ hrr (h.trans_le hrr).le

/-- Restriction `SeriesL1 B r → SeriesL1 B r'` for `0 ≤ r' ≤ r`. -/
noncomputable def restrS {r' : ℝ} (hr' : 0 ≤ r') (hrr : r' ≤ r) (u : SeriesL1 B r) :
    SeriesL1 B r' :=
  mk' (restrSeq r' u) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_restrSeq_le hr' hrr u) (summable_norm u))

theorem norm_restrS_le {r' : ℝ} (hr' : 0 ≤ r') (hrr : r' ≤ r) (u : SeriesL1 B r) :
    ‖restrS hr' hrr u‖ ≤ ‖u‖ := by
  rw [restrS, norm_mk', norm_eq_tsum]
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_restrSeq_le hr' hrr u)
    (summable_norm u)).tsum_le_tsum (norm_restrSeq_le hr' hrr u) (summable_norm u)

theorem cf_restrS {r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) (u : SeriesL1 B r) (n : ℕ) :
    cf (restrS hr'.le hrr u) n = cf u n := by
  have hr : r ≠ 0 := (hr'.trans_le hrr).ne'
  show (r' ^ n)⁻¹ • restrSeq r' u n = _
  rw [restrSeq, cf, smul_smul, div_pow]
  congr 1
  field_simp

theorem coeffPS_restrS {r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) (u : SeriesL1 B r) :
    coeffPS (restrS hr'.le hrr u) = coeffPS u := by
  ext n; rw [coeff_coeffPS, coeff_coeffPS, cf_restrS hr' hrr]

/-- The constant series `c`. -/
noncomputable def constS (c : B) : SeriesL1 B ρ :=
  mk' (fun n => if n = 0 then c else 0) (summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp [Finset.mem_singleton.not.mp hn])

omit [NormedAlgebra ℝ B] in
theorem toPS_constS (c : B) : toPS (constS (ρ := ρ) c) = PowerSeries.C c := by
  ext n; simp [toPS, constS, PowerSeries.coeff_C]

theorem coeffPS_constS (c : B) : coeffPS (constS (ρ := ρ) c) = PowerSeries.C c := by
  ext n; cases n <;> simp [cf, constS, PowerSeries.coeff_C]

omit [NormedAlgebra ℝ B] in
theorem constS_mul (a b : B) : constS (ρ := ρ) (a * b) = constS a * constS b :=
  toPS_injective (by rw [toPS_mul, toPS_constS, toPS_constS, toPS_constS, map_mul])

omit [NormedAlgebra ℝ B] in
theorem constS_add (a b : B) : constS (ρ := ρ) (a + b) = constS a + constS b :=
  toPS_injective (by rw [toPS_add, toPS_constS, toPS_constS, toPS_constS, map_add])

omit [NormedAlgebra ℝ B] in
theorem constS_one : constS (ρ := ρ) (1 : B) = 1 :=
  toPS_injective (by rw [toPS_one, toPS_constS, map_one])

omit [NormedAlgebra ℝ B] in
theorem constS_zero : constS (ρ := ρ) (0 : B) = 0 :=
  toPS_injective (by rw [toPS_zero, toPS_constS, map_zero])

omit [NormedAlgebra ℝ B] in
theorem norm_constS (c : B) : ‖constS (ρ := ρ) c‖ = ‖c‖ := by
  rw [constS, norm_mk', tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

/-- The constant embedding as a ring homomorphism. -/
noncomputable def constHom : B →+* SeriesL1 B ρ where
  toFun := constS
  map_one' := constS_one
  map_mul' := constS_mul
  map_zero' := constS_zero
  map_add' := constS_add

theorem cf_constS_mul (c : B) (x : SeriesL1 B ρ) (n : ℕ) :
    cf (constS c * x) n = c * cf x n := by
  rw [← coeff_coeffPS, map_mul, coeffPS_constS, PowerSeries.coeff_C_mul, coeff_coeffPS]

/-- The coefficient functional `u ↦ cₙ`. -/
noncomputable def cfL (n : ℕ) : SeriesL1 B r →L[ℝ] B :=
  LinearMap.mkContinuous
    { toFun := fun u => cf u n
      map_add' := fun u v => cf_add u v n
      map_smul' := fun c u => cf_smul c u n } ‖(r ^ n)⁻¹‖
    fun u => by
      show ‖(r ^ n)⁻¹ • sc u n‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_sc_le u n) (norm_nonneg _)

theorem cfL_apply (n : ℕ) (u : SeriesL1 B r) : cfL n u = cf u n := rfl

/-- The identity series `w ↦ w`, as `∫₀ʷ 1`. -/
noncomputable def idS : SeriesL1 B r := integS 1

theorem cf_idS (hr : r ≠ 0) (n : ℕ) : cf (idS (B := B) (r := r)) n = if n = 1 then 1 else 0 := by
  rcases n with _ | n
  · simp [idS, cf_integS_zero]
  · rw [idS, cf_integS_succ hr, cf_one]
    rcases n with _ | n <;> simp

theorem coeffPS_idS (hr : r ≠ 0) : coeffPS (idS (B := B) (r := r)) = PowerSeries.X := by
  ext n; rw [coeff_coeffPS, cf_idS hr, PowerSeries.coeff_X]

/-- The terms `cₙ(u) vⁿ` of the composition `u ∘ v`. -/
noncomputable def compTerm (u : SeriesL1 B r) (v : SeriesL1 B ρ) (n : ℕ) : SeriesL1 B ρ :=
  constS (cf u n) * v ^ n

/-- **Composition** `u ∘ v = Σ cₙ(u) vⁿ`, for `‖v‖_ρ ≤ r`. -/
noncomputable def compS (u : SeriesL1 B r) (v : SeriesL1 B ρ) : SeriesL1 B ρ :=
  ∑' n, compTerm u v n

theorem norm_cf_mul_pow (hr : 0 < r) (u : SeriesL1 B r) (n : ℕ) :
    ‖cf u n‖ * r ^ n = ‖sc u n‖ := by
  rw [cf, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hr n), mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hr n).ne', one_mul]

theorem compS_idS (hr : 0 < r) (v : SeriesL1 B ρ) : compS (idS (B := B) (r := r)) v = v := by
  rw [compS, tsum_eq_single 1 (fun n hn => by rw [compTerm, cf_idS hr.ne', ite_eq_right_iff.mpr (fun h => absurd h hn), constS_zero,
    zero_mul]), compTerm, cf_idS hr.ne']
  simp [constS_one]

theorem cf_pow_zero (v : SeriesL1 B ρ) (n : ℕ) : cf (v ^ n) 0 = cf v 0 ^ n := by
  rw [← coeff_coeffPS, map_pow, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffPS]

theorem cf_pow_eq_zero {v : SeriesL1 B ρ} (hv0 : cf v 0 = 0) {d n : ℕ}
    (hnd : n < d) : cf (v ^ d) n = 0 := by
  rw [← coeff_coeffPS, map_pow]
  have hX : (PowerSeries.X : PowerSeries B) ∣ coeffPS v := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffPS, hv0]
  exact PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX d) n hnd

variable [NormOneClass B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem norm_idS (hr : 0 ≤ r) : ‖idS (B := B) (r := r)‖ ≤ r := by
  have h := norm_integS_le (1 : SeriesL1 B r)
  rwa [norm_one, mul_one, abs_of_nonneg hr] at h

omit [CompleteSpace B] in
theorem norm_compTerm_le' (u : SeriesL1 B r) (v : SeriesL1 B ρ) (n : ℕ) :
    ‖compTerm u v n‖ ≤ ‖cf u n‖ * ‖v‖ ^ n := by
  rw [compTerm]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_constS]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ n) (norm_nonneg _)

omit [CompleteSpace B] in
theorem norm_compTerm_le (hr : 0 < r) (u : SeriesL1 B r) {v : SeriesL1 B ρ} (hv : ‖v‖ ≤ r)
    (n : ℕ) : ‖compTerm u v n‖ ≤ ‖sc u n‖ :=
  (norm_compTerm_le' u v n).trans (by
    rw [← norm_cf_mul_pow hr u n]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv n) (norm_nonneg _))

omit [CompleteSpace B] in
theorem summable_compTerm (hr : 0 < r) (u : SeriesL1 B r) {v : SeriesL1 B ρ} (hv : ‖v‖ ≤ r) :
    Summable fun n => ‖compTerm u v n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_compTerm_le hr u hv) (summable_norm u)

omit [CompleteSpace B] in
theorem norm_compS_le (hr : 0 < r) (u : SeriesL1 B r) {v : SeriesL1 B ρ} (hv : ‖v‖ ≤ r) :
    ‖compS u v‖ ≤ ‖u‖ := by
  rw [compS, norm_eq_tsum u]
  exact tsum_of_norm_bounded (summable_norm u).hasSum (norm_compTerm_le hr u hv)

theorem compS_add (hr : 0 < r) (u u' : SeriesL1 B r) {v : SeriesL1 B ρ} (hv : ‖v‖ ≤ r) :
    compS (u + u') v = compS u v + compS u' v := by
  rw [compS, compS, compS, ← (summable_compTerm hr u hv).of_norm.tsum_add
    (summable_compTerm hr u' hv).of_norm]
  congr 1; funext n
  rw [compTerm, compTerm, compTerm, cf_add, constS_add, add_mul]

/-- **Composition is multiplicative** in the outer series (Cauchy product in `SeriesL1 B ρ`). -/
theorem compS_mul (hr : 0 < r) (u u' : SeriesL1 B r) {v : SeriesL1 B ρ} (hv : ‖v‖ ≤ r) :
    compS (u * u') v = compS u v * compS u' v := by
  rw [compS, compS, compS, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_compTerm hr u hv) (summable_compTerm hr u' hv)]
  congr 1; funext n
  have hsum : constS (ρ := ρ) (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, cf u kl.1 * cf u' kl.2) =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, constS (cf u kl.1 * cf u' kl.2) :=
    map_sum (constHom (B := B) (ρ := ρ)) _ _
  rw [compTerm, cf_mul, hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [compTerm, compTerm, ← hkl, pow_add, constS_mul]
  ring

/-- `cₙ(u ∘ v) = Σ_d c_d(u) cₙ(vᵈ)`. -/
theorem cf_compS (hr : 0 < r) (u : SeriesL1 B r) {v : SeriesL1 B ρ} (hv : ‖v‖ ≤ r)
    (n : ℕ) : cf (compS u v) n = ∑' d, cf u d * cf (v ^ d) n := by
  rw [← cfL_apply, compS, (cfL n).map_tsum (summable_compTerm hr u hv).of_norm]
  congr 1; funext d
  rw [cfL_apply, compTerm, cf_constS_mul]

/-- **Analytic composition is formal substitution**: `coeffPS (u ∘ v) = (coeffPS u)(coeffPS v)`
for `v(0) = 0`. -/
theorem coeffPS_compS (hr : 0 < r) (u : SeriesL1 B r) {v : SeriesL1 B ρ}
    (hv : ‖v‖ ≤ r) (hv0 : cf v 0 = 0) :
    coeffPS (compS u v) = PowerSeries.subst (coeffPS v) (coeffPS u) := by
  have hsub : PowerSeries.HasSubst (coeffPS v) := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffPS, hv0])
  ext n
  rw [coeff_coeffPS, cf_compS hr u hv, PowerSeries.coeff_subst' hsub,
    tsum_eq_sum (s := Finset.range (n + 1)) (fun d hd => by
      rw [cf_pow_eq_zero hv0 (by simpa using hd), mul_zero]),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ (fun d hd => by
      by_contra h
      apply hd
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
      show PowerSeries.coeff d (coeffPS u) • PowerSeries.coeff n (coeffPS v ^ d) = 0
      rw [coeff_coeffPS, ← map_pow, coeff_coeffPS, cf_pow_eq_zero hv0 (by omega), smul_zero])]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_coeffPS, ← map_pow, coeff_coeffPS, smul_eq_mul]

end Composition

/-! ### The analytic compositional inverse -/

section CompInverse

variable [NormOneClass B] [CompleteSpace B]

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
theorem norm_pow_succ_sub_le {x y : SeriesL1 B r} {K : ℝ} (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K)
    (m : ℕ) : ‖x ^ (m + 1) - y ^ (m + 1)‖ ≤ ((m : ℝ) + 1) * K ^ m * ‖x - y‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hx
  induction m with
  | zero => simp
  | succ m ih =>
    have e : x ^ (m + 1 + 1) - y ^ (m + 1 + 1) =
        x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖x * (x ^ (m + 1) - y ^ (m + 1))‖ ≤ K * (((m : ℝ) + 1) * K ^ m * ‖x - y‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hx ih (norm_nonneg _) hK)
    have h2 : ‖(x - y) * y ^ (m + 1)‖ ≤ ‖x - y‖ * K ^ (m + 1) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)) (norm_nonneg _))
    calc _ ≤ K * (((m : ℝ) + 1) * K ^ m * ‖x - y‖) + ‖x - y‖ * K ^ (m + 1) := add_le_add h1 h2
      _ = (((m + 1 : ℕ) : ℝ) + 1) * K ^ (m + 1) * ‖x - y‖ := by push_cast; ring

/-- Hypotheses for the compositional inverse of `s ∈ SeriesL1 B r`: `s(0) = 0`, `s'(0) = 1` and
`‖s - id‖_r ≤ r/2`. -/
structure InvData (s : SeriesL1 B r) : Prop where
  pos : 0 < r
  zero : cf s 0 = 0
  one : cf s 1 = 1
  small : ‖s - idS‖ ≤ r / 2

/-- The closed set `{‖w‖ ≤ κ, w(0) = 0}` of the inverse contraction. -/
def invSet {ρ : ℝ} (κ : ℝ) : Set (SeriesL1 B ρ) := {w | ‖w‖ ≤ κ ∧ cf w 0 = 0}

omit [NormOneClass B] [CompleteSpace B] in
theorem isClosed_invSet {ρ : ℝ} (κ : ℝ) : IsClosed (invSet (B := B) (ρ := ρ) κ) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_eq (cfL (B := B) (r := ρ) 0).continuous continuous_const)

/-- The contraction `w ↦ id + w - s(w) = id - (s - id)(w)`. -/
noncomputable def invT (s : SeriesL1 B r) (w : SeriesL1 B (r / 16)) : SeriesL1 B (r / 16) :=
  idS - compS (s - idS) w

omit [NormOneClass B] [CompleteSpace B] in
theorem cf_sub_idS_zero {s : SeriesL1 B r} (hs : InvData s) : cf (s - idS) 0 = 0 := by
  rw [cf_sub, hs.zero, cf_idS hs.pos.ne']; simp

omit [NormOneClass B] [CompleteSpace B] in
theorem cf_sub_idS_one {s : SeriesL1 B r} (hs : InvData s) : cf (s - idS) 1 = 0 := by
  rw [cf_sub, hs.one, cf_idS hs.pos.ne']; simp

omit [CompleteSpace B] in
theorem norm_compS_sub_idS_le {s : SeriesL1 B r} (hs : InvData s) {w : SeriesL1 B (r / 16)}
    (hw : ‖w‖ ≤ r / 8) : ‖compS (s - idS) w‖ ≤ ‖s - idS‖ / 64 := by
  have hr := hs.pos
  rw [compS]
  have hsum : HasSum (fun n => ‖sc (s - idS) n‖ / 64) (‖s - idS‖ / 64) := by
    rw [norm_eq_tsum (s - idS)]; exact (summable_norm _).hasSum.div_const 64
  refine tsum_of_norm_bounded hsum fun n => ?_
  · refine (norm_compTerm_le' _ w n).trans ?_
    rcases n with _ | _ | n
    · rw [cf_sub_idS_zero hs, norm_zero, zero_mul]; positivity
    · rw [cf_sub_idS_one hs, norm_zero, zero_mul]; positivity
    · have h8 : (1 / 8 : ℝ) ^ (n + 2) ≤ 1 / 64 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ n + 2)).trans
          (by norm_num)
      calc ‖cf (s - idS) (n + 2)‖ * ‖w‖ ^ (n + 2) ≤ ‖cf (s - idS) (n + 2)‖ * (r / 8) ^ (n + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
        _ = ‖sc (s - idS) (n + 2)‖ * (1 / 8) ^ (n + 2) := by
            rw [← norm_cf_mul_pow hr, div_pow, one_div_pow]; ring
        _ ≤ ‖sc (s - idS) (n + 2)‖ * (1 / 64) := mul_le_mul_of_nonneg_left h8 (norm_nonneg _)
        _ = ‖sc (s - idS) (n + 2)‖ / 64 := by ring

theorem invT_mapsTo {s : SeriesL1 B r} (hs : InvData s) :
    Set.MapsTo (invT s) (invSet (r / 8)) (invSet (r / 8)) := by
  intro w hw
  have hr := hs.pos
  refine ⟨?_, ?_⟩
  · have h1 := norm_compS_sub_idS_le hs hw.1
    have h2 := norm_idS (B := B) (r := r / 16) (by positivity)
    have h3 := hs.small
    calc ‖invT s w‖ ≤ ‖(idS : SeriesL1 B (r / 16))‖ + ‖compS (s - idS) w‖ := norm_sub_le _ _
      _ ≤ r / 8 := by linarith
  · rw [invT, cf_sub, cf_idS (by positivity), cf_compS hr _ (hw.1.trans (by linarith))]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num)), zero_sub, neg_eq_zero]
    refine (tsum_congr fun d => ?_).trans tsum_zero
    rcases d with _ | d
    · rw [cf_sub_idS_zero hs, zero_mul]
    · rw [cf_pow_zero, hw.2, zero_pow (Nat.succ_ne_zero d), mul_zero]

theorem invT_lip {s : SeriesL1 B r} (hs : InvData s) {w w' : SeriesL1 B (r / 16)}
    (hw : w ∈ invSet (r / 8)) (hw' : w' ∈ invSet (r / 8)) :
    ‖invT s w - invT s w'‖ ≤ 1 / 2 * ‖w - w'‖ := by
  have hr := hs.pos
  set N := s - idS
  have hle : ∀ x : SeriesL1 B (r / 16), x ∈ invSet (r / 8) → ‖x‖ ≤ r :=
    fun x hx => hx.1.trans (by linarith)
  have e : invT s w - invT s w' = -∑' n, (compTerm N w n - compTerm N w' n) := by
    rw [invT, invT, compS, compS, (summable_compTerm hr N (hle w hw)).of_norm.tsum_sub
      (summable_compTerm hr N (hle w' hw')).of_norm]
    abel
  rw [e, norm_neg]
  have hsum : HasSum (fun n => ‖sc N n‖ / r * ‖w - w'‖) (‖N‖ / r * ‖w - w'‖) := by
    rw [norm_eq_tsum N]
    exact ((summable_norm N).hasSum.div_const r).mul_right _
  refine (tsum_of_norm_bounded hsum fun n => ?_).trans ?_
  · rw [compTerm, compTerm, ← mul_sub]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_constS]
    rcases n with _ | m
    · simp only [pow_zero, sub_self, norm_zero, mul_zero]; positivity
    · have hp := norm_pow_succ_sub_le (K := r / 8) hw.1 hw'.1 m
      have hm : (m : ℝ) + 1 ≤ 8 ^ m := by
        have : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
        exact this.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      have hc := norm_cf_mul_pow hr N (m + 1)
      calc ‖cf N (m + 1)‖ * ‖w ^ (m + 1) - w' ^ (m + 1)‖
          ≤ ‖cf N (m + 1)‖ * (((m : ℝ) + 1) * (r / 8) ^ m * ‖w - w'‖) :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ = ‖sc N (m + 1)‖ / r * (((m : ℝ) + 1) / 8 ^ m) * ‖w - w'‖ := by
            rw [← hc, div_pow]; field_simp; ring
        _ ≤ ‖sc N (m + 1)‖ / r * 1 * ‖w - w'‖ := by
            gcongr
            exact (div_le_one (by positivity)).mpr hm
        _ = _ := by ring
  · have h3 := hs.small
    calc ‖N‖ / r * ‖w - w'‖ ≤ (r / 2) / r * ‖w - w'‖ := by gcongr
      _ = 1 / 2 * ‖w - w'‖ := by field_simp

theorem invT_contracting {s : SeriesL1 B r} (hs : InvData s) :
    ContractingWith (1 / 2) ((invT_mapsTo hs).restrict (invT s) (invSet (r / 8))
      (invSet (r / 8))) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  simpa using invT_lip hs a.2 b.2

/-- **The analytic compositional inverse**: `w ∈ SeriesL1 B (r/16)` with `‖w‖ ≤ r/8`,
`w(0) = 0` and `s ∘ w = id`. -/
theorem exists_compInv {s : SeriesL1 B r} (hs : InvData s) :
    ∃ w : SeriesL1 B (r / 16), ‖w‖ ≤ r / 8 ∧ cf w 0 = 0 ∧ compS s w = idS := by
  have hr := hs.pos
  have h0 : (0 : SeriesL1 B (r / 16)) ∈ invSet (r / 8) := ⟨by simp; positivity, cf_zero 0⟩
  obtain ⟨w, hw, hfix, -⟩ := ContractingWith.exists_fixedPoint' (isClosed_invSet _).isComplete
    (invT_mapsTo hs) (invT_contracting hs) h0 (edist_ne_top _ _)
  refine ⟨w, hw.1, hw.2, ?_⟩
  have hwr : ‖w‖ ≤ r := hw.1.trans (by linarith)
  have hsplit : s = (s - idS) + idS := by abel
  have hfix' : idS - compS (s - idS) w = w := hfix
  have h1 : compS s w = compS (s - idS) w + w := by
    conv_lhs => rw [hsplit]
    rw [compS_add hr _ _ hwr, compS_idS hr]
  rw [h1, add_comm]
  exact (sub_eq_iff_eq_add.mp hfix').symm

/-- The analytic inverse is the formal compositional inverse. -/
theorem coeffPS_compInv {s : SeriesL1 B r} (hs : InvData s) {w : SeriesL1 B (r / 16)}
    (hw : ‖w‖ ≤ r / 8) (hw0 : cf w 0 = 0) (hsw : compS s w = idS) :
    coeffPS w = cinv (coeffPS s) := by
  have hr := hs.pos
  have hρ : r / 16 ≠ 0 := by positivity
  refine eq_cinv ?_ ?_ ?_ ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffPS, hs.zero]
  · rw [coeff_coeffPS, hs.one]; exact isUnit_one
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffPS, hw0]
  · rw [← coeffPS_compS hr s (hw.trans (by linarith)) hw0, hsw, coeffPS_idS hρ]

end CompInverse

/-! ### Convergence of both directions of Proposition 18 -/

section Convergence

variable [NormOneClass B] [CompleteSpace B]

omit [NormOneClass B] [CompleteSpace B] in
theorem cf_mul_zero (u v : SeriesL1 B r) : cf (u * v) 0 = cf u 0 * cf v 0 := by
  rw [← coeff_coeffPS, map_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_coeffPS, coeff_coeffPS]

omit [NormedAlgebra ℝ B] [NormOneClass B] [CompleteSpace B] in
theorem norm_sq_sub_one_le {x : SeriesL1 B r} {a : ℝ} (hx : ‖x - 1‖ ≤ a) :
    ‖x * x - 1‖ ≤ a * a + 2 * a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hx
  have e : x * x - 1 = (x - 1) * (x - 1) + (x - 1) + (x - 1) := by ring
  rw [e]
  calc _ ≤ ‖(x - 1) * (x - 1)‖ + ‖x - 1‖ + ‖x - 1‖ := norm_add₃_le
    _ ≤ a * a + a + a := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul hx hx (norm_nonneg _) ha)
    _ = a * a + 2 * a := by ring

omit [NormOneClass B] in
theorem coeffPS_ninv {x : SeriesL1 B r} (hx : ‖x - 1‖ < 1) (h0 : cf x 0 = 1) :
    coeffPS (ninv (x - 1)) = invPS (coeffPS x) := by
  have h1 : x * ninv (x - 1) = 1 := by
    have h := one_add_mul_ninv hx
    rwa [add_sub_cancel] at h
  have h2 := mul_invPS (P := coeffPS x) (by rw [coeff_coeffPS, h0])
  exact left_inv_eq_right_inv (by rw [← map_mul, mul_comm, h1, map_one]) h2

/-- **Convergence of the forward map**: for `F ∈ SeriesL1 B r` with `F(0) = 1` and
`‖F - 1‖ ≤ 1/8`, the null datum `ℛ = nullFwd F` converges on the radius `r/16`. -/
theorem nullFwd_converges (hr : 0 < r) {F : SeriesL1 B r} (hF0 : cf F 0 = 1)
    (hF : ‖F - 1‖ ≤ 1 / 8) : ∃ R : SeriesL1 B (r / 16), coeffPS R = nullFwd (coeffPS F) := by
  have hF1 : ‖F - 1‖ < 1 := hF.trans_lt (by norm_num)
  set Fi := ninv (F - 1)
  have hFi : coeffPS Fi = invPS (coeffPS F) := coeffPS_ninv hF1 hF0
  set sS := integS (F * F)
  have hsS : coeffPS sS = integPS (coeffPS F ^ 2) := by
    refine eq_integPS ?_ (by rw [coeff_coeffPS, cf_integS_zero])
    rw [derivative_coeffPS_integS hr.ne', map_mul, sq]
  have hinv : InvData sS := by
    refine ⟨hr, cf_integS_zero _, ?_, ?_⟩
    · rw [cf_integS_succ hr.ne', cf_mul_zero, hF0]; simp
    · have e : sS - idS = integS (F * F - 1) := by rw [map_sub]; rfl
      rw [e]
      refine (norm_integS_le _).trans ?_
      have h := norm_sq_sub_one_le hF
      rw [abs_of_pos hr]
      nlinarith [norm_nonneg (F - 1)]
  obtain ⟨w, hw, hw0, hsw⟩ := exists_compInv hinv
  have hwc : coeffPS w = cinv (integPS (coeffPS F ^ 2)) := by
    rw [coeffPS_compInv hinv hw hw0 hsw, hsS]
  have h2 : (0 : ℝ) < r / 2 / 2 := by positivity
  set F' := derivS F
  set F'' := derivS F'
  have hl1 : r / 2 / 2 ≤ r / 2 := by linarith
  have hl2 : r / 2 / 2 ≤ r := by linarith
  set G : SeriesL1 B (r / 2 / 2) :=
    (2 * restrS h2.le hl1 F' ^ 2 - restrS h2.le hl2 F * F'') * restrS h2.le hl2 Fi ^ 6
  have e1 : coeffPS (restrS h2.le hl1 F') = PowerSeries.derivative (R := B) (coeffPS F) := by
    rw [coeffPS_restrS h2 hl1, coeffPS_derivS hr.ne']
  have e2 : coeffPS (restrS h2.le hl2 F) = coeffPS F := coeffPS_restrS h2 hl2 F
  have e3 : coeffPS F'' = PowerSeries.derivative (R := B) (PowerSeries.derivative (R := B)
      (coeffPS F)) := by
    rw [coeffPS_derivS (by positivity : r / 2 ≠ 0), coeffPS_derivS hr.ne']
  have e4 : coeffPS (restrS h2.le hl2 Fi) = invPS (coeffPS F) := by
    rw [coeffPS_restrS h2 hl2, hFi]
  have hG : coeffPS G = nullIntegrand (coeffPS F) (invPS (coeffPS F)) := by
    simp only [G, map_mul, map_sub, map_pow, map_ofNat, e1, e2, e3, e4, nullIntegrand]
  refine ⟨compS G w, ?_⟩
  rw [coeffPS_compS h2 G (hw.trans (by linarith)) hw0, hG, hwc, nullFwd]

/-- **Convergence of the reverse map**: for `ℛ ∈ SeriesL1 B r` with `r² ‖ℛ‖ ≤ 1/64`, the field
`F = nullBwd ℛ` converges on the radius `r/16`. -/
theorem nullBwd_converges (hr : 0 < r) {R : SeriesL1 B r} (hR : r ^ 2 * ‖R‖ ≤ 1 / 64) :
    ∃ F : SeriesL1 B (r / 16), coeffPS F = nullBwd (coeffPS R) := by
  have hR2 : r ^ 2 * ‖R‖ ≤ 1 / 2 := hR.trans (by norm_num)
  set A := voltFix R hR2
  obtain ⟨hAode, hA0, hA1⟩ := voltFix_ode hr.ne' R hR2
  obtain ⟨hI, hI0, hI1⟩ := ivpSol_spec (coeffPS R)
  have hAc : coeffPS A = ivpSol (coeffPS R) :=
    formal_ivp_unique hAode hI (by rw [hA0, hI0]) (by rw [hA1, hI1])
  have hA1n : ‖A - 1‖ ≤ 1 / 32 := (norm_voltFix_sub_one_le R hR2).trans (by linarith)
  have hAc0 : cf A 0 = 1 := by rw [← coeff_coeffPS, hA0]
  set Ai := ninv (A - 1)
  have hAAi : A * Ai = 1 := by
    have h := one_add_mul_ninv (u := A - 1) (hA1n.trans_lt (by norm_num))
    rwa [add_sub_cancel] at h
  have hAic : coeffPS Ai = invPS (ivpSol (coeffPS R)) := by
    rw [coeffPS_ninv (hA1n.trans_lt (by norm_num)) hAc0, hAc]
  have hAi_norm : ‖Ai‖ ≤ 32 / 31 := by
    refine (norm_ninv_le (hA1n.trans_lt (by norm_num))).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hAi1 : ‖Ai - 1‖ ≤ 1 / 31 := by
    have e : Ai - 1 = -(Ai * (A - 1)) := by
      rw [mul_sub, mul_comm Ai A, hAAi]; ring
    rw [e, norm_neg]
    calc _ ≤ ‖Ai‖ * ‖A - 1‖ := norm_mul_le _ _
      _ ≤ 32 / 31 * (1 / 32) := mul_le_mul hAi_norm hA1n (norm_nonneg _) (by norm_num)
      _ = 1 / 31 := by norm_num
  set wS := integS (Ai * Ai)
  have hwS : coeffPS wS = integPS (invPS (ivpSol (coeffPS R)) ^ 2) := by
    refine eq_integPS ?_ (by rw [coeff_coeffPS, cf_integS_zero])
    rw [derivative_coeffPS_integS hr.ne', map_mul, hAic, sq]
  have hAi0 : cf Ai 0 = 1 := by
    have h := congrArg (fun x => cf x 0) hAAi
    simp only [cf_mul_zero, hAc0, one_mul, cf_one, ↓reduceIte] at h
    exact h
  have hinv : InvData wS := by
    refine ⟨hr, cf_integS_zero _, ?_, ?_⟩
    · rw [cf_integS_succ hr.ne', cf_mul_zero, hAi0]; simp
    · have e : wS - idS = integS (Ai * Ai - 1) := by rw [map_sub]; rfl
      rw [e]
      refine (norm_integS_le _).trans ?_
      have h := norm_sq_sub_one_le hAi1
      rw [abs_of_pos hr]
      nlinarith [norm_nonneg (Ai * Ai - 1)]
  obtain ⟨sS, hs, hs0, hws⟩ := exists_compInv hinv
  have hsc : coeffPS sS = cinv (integPS (invPS (ivpSol (coeffPS R)) ^ 2)) := by
    rw [coeffPS_compInv hinv hs hs0 hws, hwS]
  refine ⟨compS A sS, ?_⟩
  rw [coeffPS_compS hr A (hs.trans (by linarith)) hs0, hAc, hsc, nullBwd]

/-! ### Factorial classes of power series and the packaged Proposition 18 -/

/-- Taylor jets `n! cₙ` of a formal power series. -/
noncomputable def psJet (P : PowerSeries B) (n : ℕ) : B := (n.factorial : ℝ) • PowerSeries.coeff n P

omit [NormOneClass B] [CompleteSpace B] in
/-- **Factorial extraction for power series**: `P` has factorial-class jets iff it is the power
series of an element of some `SeriesL1 B r`, `r > 0`. -/
theorem factClass_psJet_iff (P : PowerSeries B) :
    FactClass (psJet P) ↔ ∃ r : ℝ, 0 < r ∧ ∃ u : SeriesL1 B r, coeffPS u = P := by
  rw [factClass_iff]
  refine ⟨fun ⟨r, hr, u, hu⟩ => ⟨r, hr, u, PowerSeries.ext fun n => ?_⟩,
    fun ⟨r, hr, u, hu⟩ => ⟨r, hr, u, fun n => by rw [jet, psJet, ← hu, coeff_coeffPS]⟩⟩
  have h := hu n
  rw [jet, psJet] at h
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [coeff_coeffPS]
  have := congrArg (fun x => ((n.factorial : ℝ))⁻¹ • x) h
  simpa [smul_smul, inv_mul_cancel₀ hf] using this

omit [NormOneClass B] [CompleteSpace B] in
theorem coeffPS_ofJets_psJet (hr : r ≠ 0) (P : PowerSeries B)
    (hP : Summable fun n => ‖jetSeq r (psJet P) n‖) : coeffPS (ofJets (psJet P) hP) = P := by
  ext n
  rw [coeff_coeffPS, cf_ofJets hr, psJet, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]

omit [NormOneClass B] [CompleteSpace B] in
/-- A centered factorial-class series is `1/8`-close to `1` on a small radius. -/
theorem exists_series_near_one {P : PowerSeries B} (hP : FactClass (psJet P))
    (hP0 : PowerSeries.coeff 0 P = 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : SeriesL1 B r, coeffPS u = P ∧ ‖u - 1‖ ≤ 1 / 8 := by
  obtain ⟨C, L, hL, hG⟩ := hP
  have hC : 0 ≤ C := by
    have := hG 0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at this
    exact (norm_nonneg _).trans this
  set r := 1 / (16 * (C + 1) * (L + 1)) with hrdef
  have hr : 0 < r := by positivity
  have hLr : L * r ≤ 1 / 16 := by
    rw [hrdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hCLr : C * (L * r) ≤ 1 / 16 := by
    rw [hrdef, mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hC hL]
  have hLr1 : L * r < 1 := by linarith
  refine ⟨r, hr, ofJets (psJet P) (summable_jetSeq hG hL hr.le hLr1),
    coeffPS_ofJets_psJet hr.ne' P _, ?_⟩
  set u := ofJets (psJet P) (summable_jetSeq hG hL hr.le hLr1)
  have hsum := summable_jetSeq hG hL hr.le hLr1
  have h0 : sc (u - 1) 0 = 0 := by
    simp only [sc_sub, sc_one, ↓reduceIte]
    show jetSeq r (psJet P) 0 - 1 = 0
    simp [jetSeq, psJet, hP0]
  rw [norm_eq_tsum, (summable_norm (u - 1)).tsum_eq_zero_add, h0, norm_zero, zero_add]
  have hterm : ∀ n, ‖sc (u - 1) (n + 1)‖ ≤ C * (L * r) * (L * r) ^ n := fun n => by
    simp only [sc_sub, sc_one, Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
    exact (norm_jetSeq_le hG hr.le (n + 1)).trans (le_of_eq (by ring))
  have hgeo : Summable fun n : ℕ => C * (L * r) * (L * r) ^ n :=
    (summable_geometric_of_lt_one (mul_nonneg hL hr.le) hLr1).mul_left _
  calc ∑' n, ‖sc (u - 1) (n + 1)‖ ≤ ∑' n : ℕ, C * (L * r) * (L * r) ^ n :=
        ((summable_nat_add_iff 1).mpr (summable_norm (u - 1))).tsum_le_tsum hterm hgeo
    _ = C * (L * r) / (1 - L * r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hL hr.le) hLr1, div_eq_mul_inv]
    _ ≤ 1 / 8 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith

omit [NormOneClass B] [CompleteSpace B] in
/-- A factorial-class series has `r² ‖ℛ‖_r ≤ 1/64` on a small radius. -/
theorem exists_series_small {P : PowerSeries B} (hP : FactClass (psJet P)) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : SeriesL1 B r, coeffPS u = P ∧ r ^ 2 * ‖u‖ ≤ 1 / 64 := by
  obtain ⟨C, L, hL, hG⟩ := hP
  have hC : 0 ≤ C := by
    have := hG 0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at this
    exact (norm_nonneg _).trans this
  set r := 1 / (16 * (C + 1) * (L + 1)) with hrdef
  have hr : 0 < r := by positivity
  have hLr : L * r ≤ 1 / 16 := by
    rw [hrdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hCr : C * r ≤ 1 / 16 := by
    rw [hrdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hC hL]
  have hr1 : r ≤ 1 / 16 := by
    rw [hrdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hC hL]
  have hLr1 : L * r < 1 := by linarith
  refine ⟨r, hr, ofJets (psJet P) (summable_jetSeq hG hL hr.le hLr1),
    coeffPS_ofJets_psJet hr.ne' P _, ?_⟩
  have hn := norm_ofJets_le hG hL hr.le hLr1
  have hn' : ‖ofJets (psJet P) (summable_jetSeq hG hL hr.le hLr1)‖ ≤ 2 * C := by
    refine hn.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc r ^ 2 * ‖ofJets (psJet P) (summable_jetSeq hG hL hr.le hLr1)‖ ≤ r ^ 2 * (2 * C) :=
        mul_le_mul_of_nonneg_left hn' (sq_nonneg r)
    _ ≤ 1 / 64 := by nlinarith

/-- **Proposition 18 (`prop:null`), the `F ↔ ℛ` core**: the forward map `F ↦ ℛ` and the reverse
map `ℛ ↦ F` are mutually inverse bijections between centered series `F` (`F(0) = 1`, `F'(0) = 0`)
and all series `ℛ`, and both preserve the factorial class `‖Gₙ‖ ≤ C Lⁿ n!`. -/
theorem prop_null_bijection :
    (∀ F : PowerSeries B, PowerSeries.coeff 0 F = 1 → PowerSeries.coeff 1 F = 0 →
        FactClass (psJet F) → FactClass (psJet (nullFwd F))) ∧
      (∀ R : PowerSeries B, FactClass (psJet R) →
        FactClass (psJet (nullBwd R)) ∧ PowerSeries.coeff 0 (nullBwd R) = 1 ∧
          PowerSeries.coeff 1 (nullBwd R) = 0) ∧
      (∀ F : PowerSeries B, PowerSeries.coeff 0 F = 1 → PowerSeries.coeff 1 F = 0 →
        nullBwd (nullFwd F) = F) ∧
      (∀ R : PowerSeries B, nullFwd (nullBwd R) = R) := by
  refine ⟨fun F hF0 _ hF => ?_, fun R hR => ?_, fun F hF0 hF1 => nullBwd_nullFwd hF0 hF1,
    nullFwd_nullBwd⟩
  · obtain ⟨r, hr, u, hu, hu1⟩ := exists_series_near_one hF hF0
    obtain ⟨R, hR⟩ := nullFwd_converges hr (by rw [← coeff_coeffPS, hu, hF0]) hu1
    rw [← hu]
    exact (factClass_psJet_iff _).mpr ⟨r / 16, by positivity, R, hR⟩
  · obtain ⟨r, hr, u, hu, hu1⟩ := exists_series_small hR
    obtain ⟨F, hF⟩ := nullBwd_converges hr hu1
    refine ⟨(factClass_psJet_iff _).mpr ⟨r / 16, by positivity, F, by rw [hF, hu]⟩,
      nullBwd_spec R⟩

omit [NormOneClass B] [CompleteSpace B] in
/-- The forward map starts from the moment data: `F = M² + J²` of centered factorial-class
moment series (`M(0) = 1`, `J(0) = 0`, `M'(0) = 0`) is centered and factorial class. -/
theorem nullF_factClass {M J : PowerSeries B} (hM : FactClass (psJet M)) (hJ : FactClass (psJet J))
    (hM0 : PowerSeries.coeff 0 M = 1) (hJ0 : PowerSeries.coeff 0 J = 0)
    (hM1 : PowerSeries.coeff 1 M = 0) :
    FactClass (psJet (M ^ 2 + J ^ 2)) ∧ PowerSeries.coeff 0 (M ^ 2 + J ^ 2) = 1 ∧
      PowerSeries.coeff 1 (M ^ 2 + J ^ 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r₁, hr₁, u, hu⟩ := (factClass_psJet_iff M).mp hM
    obtain ⟨r₂, hr₂, v, hv⟩ := (factClass_psJet_iff J).mp hJ
    have hm : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    refine (factClass_psJet_iff _).mpr ⟨min r₁ r₂, hm,
      restrS hm.le (min_le_left _ _) u ^ 2 + restrS hm.le (min_le_right _ _) v ^ 2, ?_⟩
    rw [map_add, map_pow, map_pow, coeffPS_restrS hm, coeffPS_restrS hm, hu, hv]
  · have hM0' : PowerSeries.constantCoeff M = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hM0]
    have hJ0' : PowerSeries.constantCoeff J = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hJ0]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_pow, map_pow, hM0', hJ0']
    ring
  · rw [map_add, sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i M *
        PowerSeries.coeff j M),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i J *
        PowerSeries.coeff j J)]
    simp [Finset.sum_range_succ, hM0, hJ0, hM1]

/-! ### Non-vacuity witnesses -/

/-- `SeriesL1 ℝ 1` is a nondegenerate unital Banach algebra. -/
theorem seriesL1_witness : ∃ u : SeriesL1 ℝ 1, ‖u‖ = 1 ∧ cf u 0 = 1 :=
  ⟨1, norm_one, by rw [cf_one]; rfl⟩

/-- The identity series satisfies the hypotheses of the compositional inverse. -/
theorem invData_witness : ∃ s : SeriesL1 ℝ 1, InvData s :=
  ⟨idS, ⟨one_pos, by rw [cf_idS one_ne_zero]; rfl, by rw [cf_idS one_ne_zero]; rfl,
    by rw [sub_self, norm_zero]; norm_num⟩⟩

/-- A nonzero Volterra datum within the convergence hypothesis `r² ‖ℛ‖ ≤ 1/64`. -/
theorem volterra_witness : ∃ R : SeriesL1 ℝ (1 / 2), R ≠ 0 ∧ (1 / 2 : ℝ) ^ 2 * ‖R‖ ≤ 1 / 64 := by
  refine ⟨constS (1 / 16), fun h => ?_, ?_⟩
  · have := congrArg (fun x : SeriesL1 ℝ (1 / 2) => ‖x‖) h
    simp only [norm_constS, norm_zero] at this
    norm_num at this
  · rw [norm_constS]; norm_num

theorem factClass_psJet_C (c : ℝ) : FactClass (psJet (PowerSeries.C c : PowerSeries ℝ)) := by
  refine ⟨|c|, 1, zero_le_one, fun n => ?_⟩
  rcases n with _ | n
  · simp [psJet]
  · simp only [psJet, PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, smul_zero, norm_zero]
    positivity

/-- **Non-vacuity of Proposition 18**: Kerr's constant null datum `ℛ = 4a²` (`a = 1`) is a
nonzero factorial-class series whose reverse image is factorial class and is mapped back to it. -/
theorem prop_null_witness :
    ∃ R : PowerSeries ℝ, R ≠ 0 ∧ FactClass (psJet R) ∧ FactClass (psJet (nullBwd R)) ∧
      nullFwd (nullBwd R) = R := by
  refine ⟨PowerSeries.C 4, fun h => ?_, factClass_psJet_C 4,
    ((prop_null_bijection (B := ℝ)).2.1 _ (factClass_psJet_C 4)).1, nullFwd_nullBwd _⟩
  have := congrArg (PowerSeries.coeff 0) h
  simp at this

end Convergence

end SeriesL1

end StationaryEnds
