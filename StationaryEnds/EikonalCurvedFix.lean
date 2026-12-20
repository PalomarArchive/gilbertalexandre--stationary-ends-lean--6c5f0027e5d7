module

public import StationaryEnds.CurvedSpacetimeLift

/-!
# Lemma 6 for genuinely curved inverse metrics

`EikonalData.Admissible` bounds the inverse metric by `‖h^{ab}‖ ≤ 1` in the weighted `ℓ¹` norm of
`X₀`. Since the constant coefficient of `h^{aa}` is `1` (normal coordinates at `i`), this bound
forces `h^{aa} = 1` identically and excludes the compact Schwarzschild metric. Here we allow
slack around the identity.

* `CurvedEikonalData`: eikonal data whose inverse metric satisfies
  `‖h^{ab} - δ^{ab}‖ ≤ 1/2` (`hI_close`) with constant term `δ^{ab}` (`hI_const`), together with the
  low-degree and smallness hypotheses on `Q`, `B`, `Ω` of `EikonalData.Admissible`;
* `norm_rhs_sub_le`: the eikonal right side is `1/8`-Lipschitz on the ball `‖κ‖ ≤ 1/1000`;
* **`curved_eikonal_contraction`** (Lemma 6): the eikonal map is a contraction with constant `1/2`
  on `eikBall`, with a unique fixed point there;
* `curved_eikonal_pde`: at points where the data come from an analytic completion, the fixed point
  solves the genuine eikonal equation `|d(e^κ Ω)|²_{e^{2κ} h} = 4 e^κ Ω`;
* **`curved_eikonal_schwarzschild_witness`**: the exact compact Schwarzschild metric of mass
  `1/10` has inverse `h⁻¹ = (I - xxᵀ/100) / (1 - |x|²/100)`. This inverse is nonconstant, is
  positive definite, fixes `x`, and is represented in the series algebra by a convergent
  Neumann series. Both geometric identities hold for `Ω = |x|²`, `Q = 1`, `B = 0`. The fixed
  point solves the eikonal PDE on the whole open quarter-cube for every small covector.
-/

@[expose] public section

namespace StationaryEnds

open XSpace

section CurvedEikonal

/-- The Kronecker delta `δ^{ab}` in `X₀`. -/
noncomputable def deltaX (a b : Fin 3) : XSpace 0 := if a = b then 1 else 0

theorem norm_deltaX_le (a b : Fin 3) : ‖deltaX a b‖ ≤ 1 := by
  unfold deltaX
  split_ifs <;> simp

/-- **Eikonal data with a curved inverse metric.** The inverse metric is only required to lie
within `1/2` of the identity in `X₀` and to equal `δ^{ab}` at the origin; the remaining
hypotheses are those of `EikonalData.Admissible`. -/
structure CurvedEikonalData extends EikonalData where
  lowQ : LowDeg 2 (1 - Q)
  lowB : ∀ a, LowDeg 2 (B a)
  lowΩ : LowDeg 2 Ω
  smallQ : ‖1 - Q‖ ≤ 1 / 10000
  smallB : ∀ a, ‖B a‖ ≤ 1 / 10000
  boundΩ : ‖Ω‖ ≤ 2
  /-- Genuine slack of the inverse metric around the identity. -/
  hI_close : ∀ a b, ‖hI a b - deltaX a b‖ ≤ 1 / 2
  /-- The inverse metric is `δ^{ab}` at the origin. -/
  hI_const : ∀ a b, coeff (hI a b) 0 = if a = b then 1 else 0

namespace CurvedEikonalData

variable (D : CurvedEikonalData)

theorem norm_hI_le (a b : Fin 3) : ‖D.hI a b‖ ≤ 3 / 2 := by
  have h := norm_add_le (D.hI a b - deltaX a b) (deltaX a b)
  rw [sub_add_cancel] at h
  linarith [D.hI_close a b, norm_deltaX_le a b]

theorem norm_hTerm_sub_le {κ₁ κ₂ : XSpace 1} (h₁ : ‖κ₁‖ ≤ 1 / 1000) (h₂ : ‖κ₂‖ ≤ 1 / 1000) :
    ‖D.hTerm κ₁ - D.hTerm κ₂‖ ≤ 243 / 1000 * ‖κ₁ - κ₂‖ := by
  have e : D.hTerm κ₁ - D.hTerm κ₂ = ∑ a : Fin 3, ∑ b : Fin 3,
      D.hI a b * (dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂) := by
    simp only [EikonalData.hTerm, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  have hab : ∀ a b : Fin 3, ‖D.hI a b * (dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂)‖ ≤
      27 / 1000 * ‖κ₁ - κ₂‖ := fun a b => by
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
    nlinarith [D.norm_hI_le a b, norm_nonneg (D.hI a b), norm_nonneg (κ₁ - κ₂),
      norm_nonneg (dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : Fin 3, ‖∑ b : Fin 3, D.hI a b * (dX a κ₁ * dX b κ₁ - dX a κ₂ * dX b κ₂)‖
      ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, 27 / 1000 * ‖κ₁ - κ₂‖ :=
        Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hab a b)
    _ = 243 / 1000 * ‖κ₁ - κ₂‖ := by simp; ring

theorem norm_bTerm_sub_le (κ₁ κ₂ : XSpace 1) :
    ‖D.bTerm κ₁ - D.bTerm κ₂‖ ≤ 9 / 10000 * ‖κ₁ - κ₂‖ := by
  have e : D.bTerm κ₁ - D.bTerm κ₂ = ∑ a : Fin 3, D.B a * dX a (κ₁ - κ₂) := by
    simp only [EikonalData.bTerm, map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ a : Fin 3, ‖D.B a * dX a (κ₁ - κ₂)‖ ≤ 3 / 10000 * ‖κ₁ - κ₂‖ := fun a =>
    (norm_mul_le _ _).trans (by
      nlinarith [D.smallB a, norm_dX_le a (κ₁ - κ₂), norm_nonneg (D.B a),
        norm_nonneg (dX a (κ₁ - κ₂)), norm_nonneg (κ₁ - κ₂)])
  calc ∑ a : Fin 3, ‖D.B a * dX a (κ₁ - κ₂)‖ ≤ ∑ _a : Fin 3, 3 / 10000 * ‖κ₁ - κ₂‖ :=
        Finset.sum_le_sum fun a _ => hb a
    _ = 9 / 10000 * ‖κ₁ - κ₂‖ := by simp; ring

/-- **Lipschitz bound of the eikonal right side** for curved data, on `‖κ‖ ≤ 1/1000`. -/
theorem norm_rhs_sub_le {κ₁ κ₂ : XSpace 1} (h₁ : ‖κ₁‖ ≤ 1 / 1000) (h₂ : ‖κ₂‖ ≤ 1 / 1000) :
    ‖D.rhs κ₁ - D.rhs κ₂‖ ≤ 125 / 1000 * ‖κ₁ - κ₂‖ := by
  rw [EikonalData.rhs_sub]
  have hB := D.norm_bTerm_sub_le κ₁ κ₂
  have hH := D.norm_hTerm_sub_le h₁ h₂
  have hE : ‖inc0 ((expX κ₁ - 1 - κ₁) - (expX κ₂ - 1 - κ₂))‖ ≤ 2 / 1000 * ‖κ₁ - κ₂‖ := by
    refine (norm_incl_le _ _).trans ((norm_expX_sub_id_sub_le h₁ h₂).trans ?_)
    exact mul_le_mul_of_nonneg_right (real_exp_sub_one_le_two_mul (by norm_num) (by norm_num))
      (norm_nonneg _) |>.trans_eq (by ring)
  have hΩ : ‖(1 / 4 : ℝ) • (inc0 D.Ω * (D.hTerm κ₁ - D.hTerm κ₂))‖ ≤
      1215 / 10000 * ‖κ₁ - κ₂‖ := by
    rw [norm_smul]
    have h1 : ‖inc0 D.Ω‖ ≤ 2 := (norm_incl_le _ _).trans D.boundΩ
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
    _ ≤ 125 / 1000 * ‖κ₁ - κ₂‖ := by nlinarith [norm_nonneg (κ₁ - κ₂)]

theorem norm_rhs_le {κ : XSpace 1} (hκ : ‖κ‖ ≤ 1 / 1000) :
    ‖D.rhs κ‖ ≤ 1 / 10000 + 125 / 1000 * ‖κ‖ := by
  have h := D.norm_rhs_sub_le hκ (by simp : ‖(0 : XSpace 1)‖ ≤ 1 / 1000)
  rw [EikonalData.rhs_zero, sub_zero] at h
  calc ‖D.rhs κ‖ = ‖(D.rhs κ - (1 - D.Q)) + (1 - D.Q)‖ := by rw [sub_add_cancel]
    _ ≤ ‖D.rhs κ - (1 - D.Q)‖ + ‖1 - D.Q‖ := norm_add_le _ _
    _ ≤ 1 / 10000 + 125 / 1000 * ‖κ‖ := by linarith [D.smallQ]

/-- On zero-constant series the right side vanishes in degrees `0` and `1`. -/
theorem lowDeg_rhs {κ : XSpace 1} (hκ : coeff κ 0 = 0) : LowDeg 2 (D.rhs κ) := by
  have hb : LowDeg 2 (D.bTerm κ) := lowDeg_sum _ fun a _ => by
    simpa using (D.lowB a).mul (fun m hm => absurd hm (Nat.not_lt_zero _) : LowDeg 0 (dX a κ))
  have he : LowDeg 2 (inc0 (expX κ - 1 - κ)) := (lowDeg_expX_sub_one_sub hκ).incl _
  have hh : LowDeg 2 (inc0 D.Ω * D.hTerm κ) := by
    simpa using (D.lowΩ.incl (Nat.zero_le 1)).mul
      (fun m hm => absurd hm (Nat.not_lt_zero _) : LowDeg 0 (D.hTerm κ))
  exact ((D.lowQ.sub hb).add he).sub (hh.smul _)

/-- The eikonal map sends `eikBall` into itself. -/
theorem mapsTo_eikMap {v : Fin 3 → ℝ} (hv : ∑ a : Fin 3, |v a| ≤ 1 / 8000) :
    Set.MapsTo (D.eikMap v) eikBall eikBall := by
  intro κ hκ
  refine ⟨EikonalData.coeff_eikMap_zero (D := D.toEikonalData) v κ, ?_⟩
  have h1 := norm_linX_le v
  have h2 := norm_eulerMinusOneInv_apply_le (D.rhs κ)
  have h3 := D.norm_rhs_le hκ.2
  calc ‖D.eikMap v κ‖ ≤ ‖linX v‖ + ‖eulerMinusOneInv (D.rhs κ)‖ := norm_add_le _ _
    _ ≤ 1 / 1000 := by nlinarith [hκ.2, norm_nonneg κ]

theorem norm_eikMap_sub_le (v : Fin 3 → ℝ) {κ₁ κ₂ : XSpace 1} (h₁ : κ₁ ∈ eikBall)
    (h₂ : κ₂ ∈ eikBall) : ‖D.eikMap v κ₁ - D.eikMap v κ₂‖ ≤ 1 / 2 * ‖κ₁ - κ₂‖ := by
  have e : D.eikMap v κ₁ - D.eikMap v κ₂ = eulerMinusOneInv (D.rhs κ₁ - D.rhs κ₂) := by
    rw [EikonalData.eikMap, EikonalData.eikMap, map_sub]; abel
  rw [e]
  refine (norm_eulerMinusOneInv_apply_le _).trans ?_
  nlinarith [D.norm_rhs_sub_le h₁.2 h₂.2, norm_nonneg (κ₁ - κ₂)]

theorem eikMap_contracting {v : Fin 3 → ℝ} (hv : ∑ a : Fin 3, |v a| ≤ 1 / 8000) :
    ContractingWith (1 / 2) ((D.mapsTo_eikMap hv).restrict (D.eikMap v) eikBall eikBall) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun κ₁ κ₂ => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  simpa using D.norm_eikMap_sub_le v κ₁.2 κ₂.2

end CurvedEikonalData

/-- **Lemma 6 for curved data.** For every curved eikonal datum and every prescribed differential
`v` with `Σ |vₐ| ≤ 1/8000`, the eikonal map `κ ↦ Σ vₐ xₐ + (E - 1)⁻¹ rhs(κ)` is a contraction with
constant `1/2` on the closed ball `eikBall` of zero-constant series of radius `1/1000` in `X₁`,
and it has exactly one fixed point there. -/
theorem curved_eikonal_contraction (D : CurvedEikonalData) {v : Fin 3 → ℝ}
    (hv : ∑ a : Fin 3, |v a| ≤ 1 / 8000) :
    ContractingWith (1 / 2) ((D.mapsTo_eikMap hv).restrict (D.eikMap v) eikBall eikBall) ∧
      ∃! κ, κ ∈ eikBall ∧ D.eikMap v κ = κ := by
  refine ⟨D.eikMap_contracting hv, ?_⟩
  have : CompleteSpace eikBall := isClosed_eikBall.isComplete.completeSpace_coe
  have : Nonempty eikBall := ⟨⟨0, zero_mem_eikBall⟩⟩
  have hc := D.eikMap_contracting hv
  set κ := ContractingWith.fixedPoint _ hc
  have hfix : D.eikMap v κ.1 = κ.1 :=
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hc)
  refine ⟨κ.1, ⟨κ.2, hfix⟩, fun κ' hκ' => ?_⟩
  have h := D.norm_eikMap_sub_le v hκ'.1 κ.2
  rw [hκ'.2, hfix] at h
  have : ‖κ' - κ.1‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (κ' - κ.1)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-! ### The eikonal equation for curved data -/

namespace CurvedEikonalData

variable {D : CurvedEikonalData} {v : Fin 3 → ℝ} {κ : XSpace 1}

/-- **Formal eikonal equation** `(E - 1) κ = rhs(κ)` in `X₀`. -/
theorem eulerX_sub_eq_rhs (hκ : κ ∈ eikBall) (hfix : D.eikMap v κ = κ) :
    eulerX 0 κ - inc0 κ = D.rhs κ := by
  have hlow := D.lowDeg_rhs hκ.1
  refine XSpace.ext fun m => ?_
  rw [coeff_sub, coeff_eulerX, coeff_incl]
  by_cases hm : 2 ≤ qDeg m
  · have h := eulerMinusOneInv_solves (D.rhs κ) hlow m
    rw [EikonalData.coeff_fixed (D := D.toEikonalData) hfix m, coeff_linX_of_ne v (by omega),
      zero_add]
    linear_combination h
  · rw [hlow m (by omega)]
    rcases Nat.lt_or_ge (qDeg m) 1 with h0 | h1
    · rw [(qDeg_eq_zero_iff m).mp (by omega), hκ.1]; ring
    · have : qDeg m = 1 := by omega
      rw [this]; push_cast; ring

/-- The eikonal equation as an identity of real-analytic functions on the open quarter-cube. -/
theorem eikonal_functional (hκ : κ ∈ eikBall) (hfix : D.eikMap v κ = κ)
    {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) :
    ∑ a : Fin 3, x a * pdiff (evalX κ) x a - evalX κ x =
      (1 - evalX D.Q x) - ∑ a : Fin 3, evalX (D.B a) x * pdiff (evalX κ) x a +
        (Real.exp (evalX κ x) - 1 - evalX κ x) -
          1 / 4 * (evalX D.Ω x * ∑ a : Fin 3, ∑ b : Fin 3,
            evalX (D.hI a b) x * (pdiff (evalX κ) x a * pdiff (evalX κ) x b)) := by
  have hb := inBox_of_open hx
  have h := congrArg (fun f => evalX f x) (eulerX_sub_eq_rhs hκ hfix)
  simp only [pdiff_evalX κ hx]
  rw [evalX_sub _ _ hb, evalX_eulerX _ hb, evalX_incl] at h
  rw [h, EikonalData.rhs, EikonalData.bTerm, EikonalData.hTerm]
  simp only [evalX_sub _ _ hb, evalX_add _ _ hb, evalX_smul _ _ hb, evalX_mul _ _ hb,
    evalX_incl, evalX_one, evalX_expX _ hb, evalX_sum _ _ hb]

end CurvedEikonalData

/-- **Lemma 6, the genuine eikonal PDE for curved data.** If at `x` the data come from an analytic
completion (`4 Ω Q = |dΩ|²_h`, `½ h^{ab} ∂_b Ω = xₐ + Bₐ`, `h` symmetric), then the fixed point
solves `|d(e^κ Ω)|²_{e^{2κ} h} = 4 e^κ Ω` at `x`. -/
theorem curved_eikonal_pde {D : CurvedEikonalData} {v : Fin 3 → ℝ} {κ : XSpace 1}
    (hκ : κ ∈ eikBall) (hfix : D.eikMap v κ = κ) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4)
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
  have hE := CurvedEikonalData.eikonal_functional hκ hfix hx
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

/-! ### A non-flat witness -/

theorem coeff_one_xspace {p : ℕ} (m : QIdx) : coeff (1 : XSpace p) m = if m = 0 then 1 else 0 := by
  rw [one_def, coeff_single]

theorem sIdx_ne_zero : ((0 : Fin 3 → ℕ), 1) ≠ (0 : QIdx) := by
  intro h
  have := congrArg Prod.snd h
  simp at this

theorem norm_sElem_zero_le : ‖sElem 0‖ ≤ 3 / 2 := by
  rw [sElem, norm_single, abs_one, one_mul]
  have h := norm_sElem_one
  rw [sElem, norm_single, abs_one, one_mul] at h
  rw [← h]
  exact idxWeight_mono (Nat.zero_le 1) _

theorem evalX_sElem_zero (x : Fin 3 → ℝ) : evalX (sElem 0) x = radS x := by
  rw [sElem, evalX_single, one_mul]
  simp [mono]

open Matrix

/-- The denominator perturbation in the compact inverse Schwarzschild metric, mass `1/10`. -/
noncomputable def schwDenX : XSpace 0 := (-1 / 100 : ℝ) • sElem 0

theorem schwDenX_small : ‖schwDenX‖ ≤ 1 / 50 := by
  rw [schwDenX, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num : (-1 / 100 : ℝ) < 0)]
  linarith [norm_sElem_zero_le]

theorem norm_xcoord_zero_le (a : Fin 3) : ‖xcoord 0 a‖ ≤ 2 := by
  rw [xcoord, norm_single, abs_one, one_mul, ← idxWeight_one_ue a]
  exact idxWeight_mono (Nat.zero_le 1) _

/-- The power series representing `(I - xxᵀ/100)/(1 - s/100)`. -/
noncomputable def curvedHI (a b : Fin 3) : XSpace 0 :=
  invOnePlus schwDenX * (deltaX a b - (1 / 100 : ℝ) • (xcoord 0 a * xcoord 0 b))

theorem norm_curvedHI_sub_le (a b : Fin 3) : ‖curvedHI a b - deltaX a b‖ ≤ 1 / 2 := by
  have h := schwDenX_small.trans_lt (by norm_num : (1 / 50 : ℝ) < 1)
  have hi : (1 - ‖schwDenX‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖schwDenX‖)]
    linarith [schwDenX_small]
  have ha : ‖invOnePlus schwDenX - 1‖ ≤ 1 / 25 :=
    (norm_invOnePlus_sub_one_le h).trans <| calc
      ‖schwDenX‖ * (1 - ‖schwDenX‖)⁻¹ ≤ 1 / 50 * 2 :=
        mul_le_mul schwDenX_small hi (by positivity) (by norm_num)
      _ = 1 / 25 := by norm_num
  have hb : ‖xcoord 0 a * xcoord 0 b‖ ≤ 4 :=
    (norm_mul_le _ _).trans <| calc
      ‖xcoord 0 a‖ * ‖xcoord 0 b‖ ≤ 2 * 2 :=
        mul_le_mul (norm_xcoord_zero_le _) (norm_xcoord_zero_le _) (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have he : curvedHI a b - deltaX a b =
      (invOnePlus schwDenX - 1) * deltaX a b -
        invOnePlus schwDenX * ((1 / 100 : ℝ) • (xcoord 0 a * xcoord 0 b)) := by
    rw [curvedHI, mul_sub, sub_mul, one_mul]; abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
  calc _ ≤ 1 / 25 * 1 + 2 * (1 / 100 * 4) :=
          add_le_add (mul_le_mul ha (norm_deltaX_le _ _) (norm_nonneg _) (by norm_num))
            (mul_le_mul ((norm_invOnePlus_le h).trans hi)
              (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity) (by norm_num))
       _ ≤ (1 / 2 : ℝ) := by norm_num

theorem evalX_curvedHI {x : Fin 3 → ℝ} (hx : InBox x) (a b : Fin 3) :
    evalX (curvedHI a b) x = schwGinv (1 / 10) x a b := by
  have h := schwDenX_small.trans_lt (by norm_num : (1 / 50 : ℝ) < 1)
  have hδ : evalX (deltaX a b) x = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    rw [deltaX, Matrix.one_apply]
    split_ifs <;> simp [evalX_one]
  have hc (i : Fin 3) : evalX (xcoord 0 i) x = x i := by
    rw [xcoord, evalX_single, one_mul, mono_ue]
  rw [curvedHI, evalX_mul _ _ hx, evalX_invOnePlus h hx, evalX_sub _ _ hx, hδ, schwDenX,
      evalX_smul _ _ hx, evalX_sElem_zero, evalX_smul _ _ hx, evalX_mul _ _ hx, hc, hc]
  simp only [schwGinv, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, vecMulVec_apply]
  rw [show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num, neg_div, neg_mul, ← sub_eq_add_neg]

/-- Curved data from the exact Schwarzschild compact metric. -/
noncomputable def curvedEikonal : CurvedEikonalData where
  Q := 1
  B := fun _ => 0
  Ω := sElem 1
  hI := curvedHI
  lowQ := flatEikonal_admissible.lowQ
  lowB := flatEikonal_admissible.lowB
  lowΩ := flatEikonal_admissible.lowΩ
  smallQ := flatEikonal_admissible.smallQ
  smallB := flatEikonal_admissible.smallB
  boundΩ := flatEikonal_admissible.boundΩ
  hI_close := norm_curvedHI_sub_le
  hI_const := fun a b => by
    rw [← evalX_zero_point, evalX_curvedHI inBox_zero]
    simp [schwGinv, radS, Matrix.one_apply]

theorem norm_curvedHI_gt_one : 1 < ‖curvedHI 0 0‖ := by
  have hb : InBox ![0, 1 / 8, 0] := by
    intro i; fin_cases i <;> norm_num
  refine lt_of_lt_of_le ?_ (abs_evalX_le (curvedHI 0 0) hb)
  rw [evalX_curvedHI hb]
  norm_num [schwGinv, radS, dotProduct, vecMulVec_apply, Fin.sum_univ_three]

theorem curvedHI_ne_one : curvedHI 0 0 ≠ 1 := by
  intro h
  have := norm_curvedHI_gt_one
  rw [h, norm_one] at this
  exact lt_irrefl _ this

/-- The compact Schwarzschild metric is positive definite throughout `m² s < 1`. -/
theorem schwG_posDef {m : ℝ} {x : Fin 3 → ℝ} (hx : m ^ 2 * radS x < 1) :
    (schwG m x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun u hu => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, schwG_transpose]
  · have h : 0 < u ⬝ᵥ u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hu))
    rw [star_trivial, schwG_quad]
    nlinarith [mul_pos (sub_pos.mpr hx) h, mul_nonneg (sq_nonneg m) (sq_nonneg (x ⬝ᵥ u))]

theorem schwGinv_mulVec_self {m : ℝ} {x : Fin 3 → ℝ} (hx : m ^ 2 * radS x ≠ 1) :
    schwGinv m x *ᵥ x = x := by
  calc
    _ = schwGinv m x *ᵥ (schwG m x *ᵥ x) := by rw [schwG_mulVec_self]
    _ = x := by rw [mulVec_mulVec, mul_eq_one_comm.mp (schwG_mul_inv hx), one_mulVec]

theorem curvedHI_radial {x : Fin 3 → ℝ} (hx : InBox x) (a : Fin 3) :
    ∑ b, evalX (curvedHI a b) x * x b = x a := by
  simp only [evalX_curvedHI hx]
  have h : (1 / 10 : ℝ) ^ 2 * radS x < 1 := by linarith [radS_le x hx]
  exact congrFun (schwGinv_mulVec_self h.ne) a

/-- The identities relating the series coefficients to the completion in the given coordinates.
They involve the inverse metric and the value and differential of the defining factor. -/
def EikonalData.GeometricAt (D : EikonalData) (x : Fin 3 → ℝ) : Prop :=
  (4 * evalX D.Ω x * evalX D.Q x = ∑ a : Fin 3, ∑ b : Fin 3,
    evalX (D.hI a b) x * (pdiff (evalX D.Ω) x a * pdiff (evalX D.Ω) x b)) ∧
  (∀ a : Fin 3, 1 / 2 * ∑ b : Fin 3, evalX (D.hI a b) x *
    pdiff (evalX D.Ω) x b = x a + evalX (D.B a) x) ∧
  (∀ a b : Fin 3, evalX (D.hI a b) x = evalX (D.hI b a) x)

/-- The data have `Q = 1` and `B = 0` because the inverse metric fixes the radial vector. -/
theorem curvedEikonal_geometric {x : Fin 3 → ℝ} (hx : ∀ i, |x i| < 1 / 4) :
    curvedEikonal.toEikonalData.GeometricAt x := by
  have hb := inBox_of_open hx
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · change 4 * evalX (sElem 1) x * evalX (1 : XSpace 0) x = ∑ a, ∑ b,
      evalX (curvedHI a b) x *
        (pdiff (evalX (sElem 1)) x a * pdiff (evalX (sElem 1)) x b)
    have hs : ∀ a, ∑ b, evalX (curvedHI a b) x * (2 * x a * (2 * x b)) = 4 * x a ^ 2 := by
      intro a
      calc _ = ∑ b, 4 * x a * (evalX (curvedHI a b) x * x b) :=
              Finset.sum_congr rfl fun _ _ => by ring
           _ = 4 * x a ^ 2 := by rw [← Finset.mul_sum, curvedHI_radial hb]; ring
    simp only [evalX_sElem, radS_eq_sum, evalX_one, pdiff_sElem hx, hs, mul_one, Finset.mul_sum]
  · change 1 / 2 * ∑ b, evalX (curvedHI a b) x * pdiff (evalX (sElem 1)) x b =
      x a + evalX (0 : XSpace 0) x
    simp only [pdiff_sElem hx, evalX_zero_elem, add_zero]
    calc _ = 1 / 2 * ∑ b, 2 * (evalX (curvedHI a b) x * x b) := by
                congr 1
                exact Finset.sum_congr rfl fun _ _ => by ring
         _ = x a := by rw [← Finset.mul_sum, curvedHI_radial hb]; ring
  · change evalX (curvedHI a b) x = evalX (curvedHI b a) x
    rw [evalX_curvedHI hb, evalX_curvedHI hb]
    simp [schwGinv, Matrix.one_apply, vecMulVec_apply, eq_comm, mul_comm]

/-- The rescaled eikonal equation in coordinates, with inverse metric `H` before rescaling. -/
def EikonalAt (Ω : (Fin 3 → ℝ) → ℝ) (H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (κ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∑ a, ∑ b, (Real.exp (-(2 * κ x)) * H x a b) *
    (pdiff (fun y => Real.exp (κ y) * Ω y) x a * pdiff (fun y => Real.exp (κ y) * Ω y) x b) =
      4 * (Real.exp (κ x) * Ω x)

/-- **Curved non-vacuity for Lemma 6.** The compact metric is the same positive definite
Schwarzschild metric as in the spacetime lift. Every small covector, including every nonzero
one in the stated ball, occurs as the derivative of a genuine eikonal solution. -/
theorem curved_eikonal_schwarzschild_witness :
    curvedEikonal.hI 0 0 ≠ 1 ∧ 1 < ‖curvedEikonal.hI 0 0‖ ∧
    (∀ x : Fin 3 → ℝ, InBox x →
      (schwG (1 / 10) x).PosDef ∧
      (schwG (1 / 10) x * schwGinv (1 / 10) x = 1) ∧
      (schwGinv (1 / 10) x *ᵥ x = x) ∧
      ∀ a b, evalX (curvedEikonal.hI a b) x = schwGinv (1 / 10) x a b) ∧
    (∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) → curvedEikonal.toEikonalData.GeometricAt x) ∧
    ∀ v : Fin 3 → ℝ, ∑ a, |v a| ≤ 1 / 8000 → ∃! κ : XSpace 1,
      κ ∈ eikBall ∧ curvedEikonal.eikMap v κ = κ ∧ evalX κ 0 = 0 ∧
      (∀ a, HasDerivAt (fun t => evalX κ (Function.update 0 a t)) (v a) 0) ∧
      ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
        AnalyticAt ℝ (evalX κ) x ∧ EikonalAt radS (schwGinv (1 / 10)) (evalX κ) x := by
  refine ⟨curvedHI_ne_one, norm_curvedHI_gt_one, fun x hx => ?_,
    fun _ hx => curvedEikonal_geometric hx, fun v hv => ?_⟩
  · have h : (1 / 10 : ℝ) ^ 2 * radS x < 1 := by linarith [radS_le x hx]
    exact ⟨schwG_posDef h, schwG_mul_inv h.ne, schwGinv_mulVec_self h.ne, evalX_curvedHI hx⟩
  obtain ⟨κ, ⟨hκ, hf⟩, hu⟩ := (curved_eikonal_contraction curvedEikonal hv).2
  refine ⟨κ, ⟨hκ, hf, EikonalData.evalX_fixed_zero hκ, EikonalData.hasDerivAt_fixed_zero hf,
    fun x hx => ⟨analyticAt_evalX κ hx, ?_⟩⟩, fun κ' hκ' => hu κ' ⟨hκ'.1, hκ'.2.1⟩⟩
  obtain ⟨hq, hb, hs⟩ := curvedEikonal_geometric hx
  have he := curved_eikonal_pde hκ hf hx hq hb hs
  simpa only [EikonalAt, curvedEikonal, evalX_curvedHI (inBox_of_open hx), evalX_sElem] using he

end CurvedEikonal

end StationaryEnds
