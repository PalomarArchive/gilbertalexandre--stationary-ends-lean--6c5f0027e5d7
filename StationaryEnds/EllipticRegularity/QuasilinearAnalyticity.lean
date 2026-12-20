module

public import StationaryEnds.EllipticRegularity.Controlled

/-!
# Real-analyticity of smooth solutions of quasilinear elliptic systems

We prove the Morrey–Friedman (Müller zum Hagen) analyticity theorem for smooth solutions
`u = (u_α)_{α ∈ J}` on an open set `U ⊆ ℝ³` of diagonal quasilinear elliptic systems

  `Σᵢⱼ aⁱʲ(u) ∂ᵢ∂ⱼ u_α = F_α(u, ∂u)`,

with polynomial coefficients `aⁱʲ` that are `ε`-close to the identity (`ε < 1`) on `U` and
polynomial forcing `F_α` in `u` and `∂u` (`analyticOnNhd_of_quasilinear_elliptic`). Coordinate
dependence `a(x, u)`, `F(x, u, ∂u)` is included by adjoining the coordinates as extra unknowns
(`analyticOnNhd_of_quasilinear_elliptic_coord`).

The proof is the nonlinear nested-ball induction. With `T = R₀ - ρ`, `q = B / T` and the majorants
`Aq`, `Sq` of `Majorants.lean`, every derivative of order `j` of every component satisfies the `L²`
bound `M Aq(q, j)` on `B(x₀, ρ)` and the sup bound `M_S Sq(q, j)`. Low orders are uniformly bounded;
sup bounds follow from three consecutive `L²` bounds by the scaled Sobolev embedding
(`sup_of_L2`); the polynomial nonlinearities are controlled by the Cauchy–Friedman majorant
`ctrl_eval`; the commutator `[∂_l, a(u)] ∂²u` by `conv_comm`; and the interior Hessian estimate on
the ball `B(x₀, ρ + T/(k+2))` closes the recursion at order `k + 2` once `B` is large (`absorb`).
The resulting uniform factorial bounds give analyticity via `analyticOnNhd_of_iteratedFDeriv_bound`.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric Finset
open scoped ContDiff

/-! ### Linear algebra of `ddl`, `opA` and `nb` -/

theorem ddl_finset_sum {β : Type*} (S : Finset β) (h : β → R3 → ℝ)
    (hh : ∀ b, ContDiff ℝ ∞ (h b)) (l : List (Fin 3)) :
    ddl l (fun y => ∑ b ∈ S, h b y) = fun y => ∑ b ∈ S, ddl l (h b) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ddl_zero l
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ddl_add (hh a) (ContDiff.sum fun b _ => hh b) l, ih]

/-- The commutator terms of `∂_l (f g)`: the splittings putting at least one derivative on `f`. -/
noncomputable def commL (l : List (Fin 3)) (f g : R3 → ℝ) (y : R3) : ℝ :=
  ((splits l).map fun p => if p.1 = [] then 0 else ddl p.1 f y * ddl p.2 g y).sum

theorem continuous_commL (l : List (Fin 3)) {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : Continuous (commL l f g) := by
  unfold commL
  refine continuous_list_sum _ _ fun p _ => ?_
  split_ifs
  · exact continuous_const
  · exact (contDiff_ddl hf p.1).continuous.mul (contDiff_ddl hg p.2).continuous

/-- **Commutator identity** `a ∂ᵢ∂ⱼ (∂_l f) = ∂_l (a ∂ᵢ∂ⱼ f) - [∂_l, a] ∂ᵢ∂ⱼ f`. -/
theorem opA_ddl_eq {a : Fin 3 → Fin 3 → R3 → ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) {f : R3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (l : List (Fin 3)) (y : R3) :
    opA a (ddl l f) y = ddl l (opA a f) y - ∑ i, ∑ j, commL l (a i j) (dd i (dd j f)) y := by
  have hg : ∀ i j, ContDiff ℝ ∞ (dd i (dd j f)) := fun i j => contDiff_dd (contDiff_dd hf j) i
  have hprod : ∀ i j, ContDiff ℝ ∞ (fun x => a i j x * dd i (dd j f) x) := fun i j =>
    (ha i j).mul (hg i j)
  have e1 : opA a f = fun x => ∑ i, ∑ j, a i j x * dd i (dd j f) x := rfl
  have key : ddl l (opA a f) y =
      opA a (ddl l f) y + ∑ i, ∑ j, commL l (a i j) (dd i (dd j f)) y := by
    rw [e1, ddl_finset_sum _ _ (fun i => ContDiff.sum fun j _ => hprod i j) l]
    simp only
    unfold opA
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ddl_finset_sum _ _ (fun j => hprod i j) l, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ddl_mul_eq_add (ha i j) (hg i j) l y, ddl_dd_comm (contDiff_dd hf j) i l,
      ddl_dd_comm hf j l]
    rfl
  linarith

theorem eqOn_ddl {f g : R3 → ℝ} {S : Set R3} (hS : IsOpen S) (h : Set.EqOn f g S) :
    ∀ l : List (Fin 3), Set.EqOn (ddl l f) (ddl l g) S
  | [] => h
  | i :: l => eqOn_dd hS (eqOn_ddl hS h l) i

theorem nb_congr {f g : R3 → ℝ} {x₀ : R3} {ρ : ℝ} (h : Set.EqOn f g (ball x₀ ρ)) :
    nb x₀ ρ f = nb x₀ ρ g := by
  unfold nb
  have e : Set.EqOn (fun x => f x ^ 2) (fun x => g x ^ 2) (ball x₀ ρ) := fun x hx => by
    simp only [h hx]
  rw [setIntegral_congr_fun measurableSet_ball e]

theorem nb_neg (f : R3 → ℝ) (x₀ : R3) (ρ : ℝ) : nb x₀ ρ (fun x => -f x) = nb x₀ ρ f := by
  simp [nb]

theorem nb_sub_le {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (x₀ : R3) (ρ : ℝ) :
    nb x₀ ρ (fun x => f x - g x) ≤ nb x₀ ρ f + nb x₀ ρ g := by
  have h := nb_add_le (g := fun x => -g x) hf hg.neg x₀ ρ
  rw [nb_neg] at h
  have e : (fun x => f x + -g x) = fun x => f x - g x := funext fun x => by ring
  rwa [e] at h

theorem nb_finset_sum_le {β : Type*} (S : Finset β) (h : β → R3 → ℝ)
    (hh : ∀ b, Continuous (h b)) (x₀ : R3) (ρ : ℝ) :
    nb x₀ ρ (fun y => ∑ b ∈ S, h b y) ≤ ∑ b ∈ S, nb x₀ ρ (h b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nb]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (nb_add_le (hh a) (continuous_finsetSum _ fun b _ => hh b) x₀ ρ).trans
      (add_le_add_right ih _)

theorem volume_ball_le (x₀ : R3) {ρ R : ℝ} (h : ρ ≤ R) :
    volume.real (ball x₀ ρ) ≤ volume.real (ball x₀ R) :=
  measureReal_mono (ball_subset_ball h) measure_ball_lt_top.ne

theorem abs_ddl_le_norm' {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin 3)) (x : R3) :
    |ddl l f x| ≤ ‖iteratedFDeriv ℝ l.length f x‖ := by
  have h := abs_ddl_le_norm hf l.get x
  rwa [List.ofFn_get] at h

/-- Uniform bounds for the low-order derivatives of a finite smooth family on a closed ball. -/
theorem exists_low_order_bound {J : Type*} [Fintype J] {u : J → R3 → ℝ}
    (hu : ∀ α, ContDiff ℝ ∞ (u α)) (x₀ : R3) (R₀ : ℝ) (N : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ α (l : List (Fin 3)), l.length ≤ N → ∀ x ∈ closedBall x₀ R₀,
      |ddl l (u α) x| ≤ M₀ := by
  set Φ : R3 → ℝ := fun x => ∑ α, ∑ n ∈ range (N + 1), ‖iteratedFDeriv ℝ n (u α) x‖ with hΦ
  have hc : Continuous Φ := continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun n _ =>
    ((hu α).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R₀).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|, abs_nonneg _, fun α l hl x hx => ?_⟩
  refine (abs_ddl_le_norm' (hu α) l x).trans ?_
  have h1 : ‖iteratedFDeriv ℝ l.length (u α) x‖ ≤ Φ x := by
    have hmem : l.length ∈ range (N + 1) := Finset.mem_range.mpr (by omega)
    refine (Finset.single_le_sum (f := fun n => ‖iteratedFDeriv ℝ n (u α) x‖)
      (fun _ _ => norm_nonneg _) hmem).trans ?_
    exact Finset.single_le_sum (f := fun β => ∑ n ∈ range (N + 1),
      ‖iteratedFDeriv ℝ n (u β) x‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ α)
  have h2 := hC x hx
  rw [Real.norm_eq_abs] at h2
  exact h1.trans ((le_abs_self _).trans (h2.trans (le_abs_self _)))

/-! ### The Hessian step and the Sobolev transfer -/

/-- **Interior Hessian estimate in `nb` form.** -/
theorem hess_nb_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin 3 → Fin 3 → R3 → ℝ) (w : R3 → ℝ) (x₀ : R3) (ρ R X Y Z : ℝ),
      (∀ i j, Continuous (a i j)) → ContDiff ℝ ∞ w → 0 ≤ ρ → ρ < R →
      (∀ x ∈ ball x₀ R, CloseToId a ε x) → nb x₀ R (opA a w) ≤ X →
      (∀ i, nb x₀ R (dd i w) ≤ Y) → nb x₀ R w ≤ Z →
      ∀ i j, nb x₀ ρ (dd i (dd j w)) ≤ C * (X + Y / (R - ρ) + Z / (R - ρ) ^ 2) := by
  obtain ⟨C, hC, hH⟩ := interior_hessian_estimate hε hε1
  refine ⟨√(3 * C), by positivity, fun a w x₀ ρ R X Y Z ha hw hρ hρR hcl hX hY hZ i j => ?_⟩
  have hg : 0 < R - ρ := by linarith
  have hX0 : 0 ≤ X := (nb_nonneg _ _ _).trans hX
  have hY0 : 0 ≤ Y := (nb_nonneg _ _ _).trans (hY 0)
  have hZ0 : 0 ≤ Z := (nb_nonneg _ _ _).trans hZ
  have hint := hH a w x₀ ρ R ha hw hρ hρR hcl
  have hwij : ContDiff ℝ ∞ (dd i (dd j w)) := contDiff_dd (contDiff_dd hw j) i
  -- the single Hessian entry is bounded by the full Hessian
  have h1 : ∫ x in ball x₀ ρ, dd i (dd j w) x ^ 2 ≤ ∫ x in ball x₀ ρ, hessSq w x := by
    refine setIntegral_mono_on (integrableOn_ball_of_continuous (hwij.continuous.pow 2) x₀ ρ)
      (integrableOn_ball_of_continuous (continuous_hessSq hw) x₀ ρ) measurableSet_ball
      fun x _ => ?_
    unfold hessSq
    refine (Finset.single_le_sum (f := fun j' => dd i (dd j' w) x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i' => ∑ j', dd i' (dd j' w) x ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  -- the gradient term
  have h2 : ∫ x in ball x₀ R, gradSq w x ≤ 3 * Y ^ 2 := by
    rw [integral_gradSq_ball hw x₀ R]
    calc ∑ i, ∫ x in ball x₀ R, dd i w x ^ 2 = ∑ i : Fin 3, nb x₀ R (dd i w) ^ 2 := by
          simp only [sq_nb]
      _ ≤ ∑ _i : Fin 3, Y ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (nb_nonneg _ _ _) (hY i) 2
      _ = 3 * Y ^ 2 := by simp
  have h3 : ∫ x in ball x₀ R, opA a w x ^ 2 ≤ X ^ 2 := by
    rw [← sq_nb]; exact pow_le_pow_left₀ (nb_nonneg _ _ _) hX 2
  have h4 : ∫ x in ball x₀ R, w x ^ 2 ≤ Z ^ 2 := by
    rw [← sq_nb]; exact pow_le_pow_left₀ (nb_nonneg _ _ _) hZ 2
  set S := X + Y / (R - ρ) + Z / (R - ρ) ^ 2 with hS
  have hYg : 0 ≤ Y / (R - ρ) := by positivity
  have hZg : 0 ≤ Z / (R - ρ) ^ 2 := by positivity
  have hkey : ∫ x in ball x₀ ρ, dd i (dd j w) x ^ 2 ≤ 3 * C * S ^ 2 := by
    refine h1.trans (hint.trans ?_)
    have e2 : ((R - ρ) ^ 2)⁻¹ * (3 * Y ^ 2) = 3 * (Y / (R - ρ)) ^ 2 := by
      field_simp
    have e4 : ((R - ρ) ^ 4)⁻¹ * Z ^ 2 = (Z / (R - ρ) ^ 2) ^ 2 := by
      field_simp
    have hg2 : 0 ≤ ((R - ρ) ^ 2)⁻¹ := by positivity
    have hg4 : 0 ≤ ((R - ρ) ^ 4)⁻¹ := by positivity
    calc C * ((∫ x in ball x₀ R, opA a w x ^ 2) + ((R - ρ) ^ 2)⁻¹ * (∫ x in ball x₀ R, gradSq w x)
          + ((R - ρ) ^ 4)⁻¹ * ∫ x in ball x₀ R, w x ^ 2) ≤
        C * (X ^ 2 + ((R - ρ) ^ 2)⁻¹ * (3 * Y ^ 2) + ((R - ρ) ^ 4)⁻¹ * Z ^ 2) := by gcongr
      _ = C * (X ^ 2 + 3 * (Y / (R - ρ)) ^ 2 + (Z / (R - ρ) ^ 2) ^ 2) := by rw [e2, e4]
      _ ≤ 3 * C * S ^ 2 := by
          rw [hS]
          nlinarith [mul_nonneg hX0 hYg, mul_nonneg hX0 hZg, mul_nonneg hYg hZg,
            sq_nonneg (Y / (R - ρ)), sq_nonneg X, sq_nonneg (Z / (R - ρ) ^ 2)]
  have hS0 : 0 ≤ S := by positivity
  calc nb x₀ ρ (dd i (dd j w)) = √(∫ x in ball x₀ ρ, dd i (dd j w) x ^ 2) := rfl
    _ ≤ √(3 * C * S ^ 2) := Real.sqrt_le_sqrt hkey
    _ = √(3 * C) * S := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hS0]

theorem radius_ratio {B T : ℝ} (hT : 0 < T) (n : ℕ) :
    B / (T - T / ((n : ℝ) + 2)) = ((n : ℝ) + 2) / ((n : ℝ) + 1) * (B / T) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h3 : T - T / ((n : ℝ) + 2) = T * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    field_simp; ring
  rw [h3]; field_simp

/-- **Sup bounds from three consecutive `L²` bounds on the nested balls.** -/
theorem sup_of_L2 : ∃ K : ℝ, 0 < K ∧ ∀ (f : R3 → ℝ) (x₀ : R3) (R₀ B M : ℝ) (m : ℕ) (ρ : ℝ),
    ContDiff ℝ ∞ f → R₀ ≤ 1 → Big B → 0 ≤ M → 5 ≤ m →
    (∀ ρ', 0 ≤ ρ' → ρ' < R₀ → ∀ i ≤ 2, LB x₀ f (m + i) ρ' (M * Aq (B / (R₀ - ρ')) (m + i))) →
    0 ≤ ρ → ρ < R₀ → SB x₀ f m ρ (K * 2 ^ 60 * M * Sq (B / (R₀ - ρ)) m) := by
  obtain ⟨K, hK, hSB⟩ := SB_of_LB
  refine ⟨K, hK, fun f x₀ R₀ B M m ρ hf hR₀1 hB hM hm hL hρ0 hρ => ?_⟩
  set T := R₀ - ρ with hT
  have hT0 : 0 < T := by rw [hT]; linarith
  have hT1 : T ≤ 1 := by rw [hT]; linarith
  have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  set h := T / ((m : ℝ) + 3) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by
    rw [hh, div_le_one hm3]; linarith
  have hhT : h < T := by
    rw [hh, div_lt_iff₀ hm3]; nlinarith
  have hρh : ρ + h < R₀ := by linarith
  have hρh0 : 0 ≤ ρ + h := by linarith
  set q := B / T with hq
  have hBq : B ≤ q := by rw [hq, le_div_iff₀ hT0]; nlinarith [hB.pos]
  have hqB : Big q := hB.mono hBq
  have hq0 := hqB.pos
  have hq' : B / (R₀ - (ρ + h)) = ((m : ℝ) + 3) / ((m : ℝ) + 2) * q := by
    have := radius_ratio (B := B) hT0 (m + 1)
    push_cast at this
    rw [show R₀ - (ρ + h) = T - T / ((m : ℝ) + 1 + 2) by rw [hh, hT]; ring]
    rw [this, hq]; congr 1; ring
  set q' := ((m : ℝ) + 3) / ((m : ℝ) + 2) * q with hq'def
  have hq'0 : 0 ≤ q' := by rw [hq'def]; positivity
  have hAq : ∀ n, 0 ≤ Aq q' n := fun n => by linarith [one_le_Aq hq'0 n]
  have hA : ∀ n, 0 ≤ M * Aq q' n := fun n => mul_nonneg hM (hAq n)
  have hL0 := hL (ρ + h) hρh0 hρh 0 (by norm_num)
  have hL1 := hL (ρ + h) hρh0 hρh 1 (by norm_num)
  have hL2 := hL (ρ + h) hρh0 hρh 2 le_rfl
  rw [hq'] at hL0 hL1 hL2
  have hS := hSB f x₀ m ρ h _ _ _ hf hh0 hh1 (hA m) (hA (m + 1)) (hA (m + 2)) hL0 hL1 hL2
  refine hS.mono_bound ?_
  have hinv : 1 / h ≤ ((m : ℝ) + 3) * q := by
    rw [hh, one_div_div, hq]
    rw [div_le_iff₀ hT0]
    have : ((m : ℝ) + 3) * (B / T) * T = ((m : ℝ) + 3) * B := by field_simp
    rw [this]
    nlinarith [hB.one_le]
  have hinv0 : 0 ≤ 1 / h := by positivity
  have htr := sobolev_transfer hqB hm
  have hS1 : hsq q m ≤ Sq q m := by unfold Sq; linarith
  calc K * (M * Aq q' m / h ^ 2 + M * Aq q' (m + 1) / h + M * Aq q' (m + 2)) =
      K * M * ((1 / h) ^ 2 * Aq q' m + (1 / h) * Aq q' (m + 1) + Aq q' (m + 2)) := by
        field_simp
    _ ≤ K * M * ((((m : ℝ) + 3) * q) ^ 2 * Aq q' m + ((m : ℝ) + 3) * q * Aq q' (m + 1) +
        Aq q' (m + 2)) := by
        have hAm := hAq m
        have hAm1 := hAq (m + 1)
        gcongr
    _ = K * M * (((m : ℝ) + 3) ^ 2 * q ^ 2 * Aq q' m + ((m : ℝ) + 3) * q * Aq q' (m + 1) +
        Aq q' (m + 2)) := by ring
    _ ≤ K * M * (2 ^ 60 * hsq q m) := by gcongr
    _ ≤ K * M * (2 ^ 60 * Sq q m) := by gcongr
    _ = K * 2 ^ 60 * M * Sq q m := by ring

theorem Sq_le_factorial {q : ℝ} (hq : 1 ≤ q) (m : ℕ) : Sq q m ≤ 2 * q ^ m * (m.factorial : ℝ) := by
  have hqm : 1 ≤ q ^ m := one_le_pow₀ hq
  have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1 : 1 ≤ q ^ m * (m.factorial : ℝ) := one_le_mul_of_one_le_of_one_le hqm hf
  have h2 : hsq q m ≤ q ^ m * (m.factorial : ℝ) := by
    unfold hsq
    split_ifs
    · have hW : ((m : ℝ) + 3) ^ 2 * Wt (m + 2) ≤ (m.factorial : ℝ) := by
        unfold Wt
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        have hp : (0 : ℝ) < ((m : ℝ) + 2 + 1) ^ 7 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hp]
        have hfm : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hA : ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) ≤ ((m : ℝ) + 3) ^ 2 := by nlinarith
        have hB : ((m : ℝ) + 3) ^ 2 ≤ ((m : ℝ) + 3) ^ 5 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have e : ((m : ℝ) + 2 + 1) = (m : ℝ) + 3 := by ring
        rw [e]
        calc ((m : ℝ) + 3) ^ 2 * (((m : ℝ) + 1 + 1) * (((m : ℝ) + 1) * (m.factorial : ℝ))) =
            ((m : ℝ) + 3) ^ 2 * (((m : ℝ) + 1 + 1) * ((m : ℝ) + 1)) * (m.factorial : ℝ) := by ring
          _ ≤ ((m : ℝ) + 3) ^ 2 * ((m : ℝ) + 3) ^ 5 * (m.factorial : ℝ) := by
              gcongr; linarith
          _ = (m.factorial : ℝ) * ((m : ℝ) + 3) ^ 7 := by ring
      have hq0 : 0 < q := by linarith
      calc q ^ m * ((m : ℝ) + 3) ^ 2 * Wt (m + 2) / q ≤ q ^ m * ((m : ℝ) + 3) ^ 2 * Wt (m + 2) := by
            apply div_le_self (by have := Wt_nonneg (m + 2); positivity) hq
        _ = q ^ m * (((m : ℝ) + 3) ^ 2 * Wt (m + 2)) := by ring
        _ ≤ q ^ m * (m.factorial : ℝ) := by gcongr
    · positivity
  unfold Sq; linarith


/-! ### Quasilinear systems with polynomial nonlinearities -/

section System

variable {J : Type*} [Fintype J]

/-- The coefficients `aⁱʲ(u)` of a quasilinear system with polynomial coefficients. -/
noncomputable def qcoef (A : Fin 3 → Fin 3 → MvPolynomial J ℝ) (u : J → R3 → ℝ) :
    Fin 3 → Fin 3 → R3 → ℝ :=
  fun i j x => MvPolynomial.eval (fun β => u β x) (A i j)

/-- The first-order jet `(u, ∂u)` of a family of functions, indexed by `J ⊕ J × Fin 3`. -/
noncomputable def qatom (u : J → R3 → ℝ) : J ⊕ J × Fin 3 → R3 → ℝ :=
  Sum.elim u fun p => dd p.2 (u p.1)

/-- The polynomial forcing `F_α(u, ∂u)`. -/
noncomputable def qforce (F : J → MvPolynomial (J ⊕ J × Fin 3) ℝ) (u : J → R3 → ℝ) (α : J) :
    R3 → ℝ :=
  fun x => MvPolynomial.eval (fun b => qatom u b x) (F α)

omit [Fintype J] in
theorem contDiff_qatom {u : J → R3 → ℝ} (hu : ∀ α, ContDiff ℝ ∞ (u α)) :
    ∀ b, ContDiff ℝ ∞ (qatom u b)
  | Sum.inl β => hu β
  | Sum.inr p => contDiff_dd (hu p.1) p.2

theorem le_double_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → κ → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (i : ι) (j : κ) : c i j ≤ ∑ i, ∑ j, c i j :=
  (Finset.single_le_sum (f := fun j => c i j) (fun j _ => hc i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, c i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hc i j) (Finset.mem_univ i))

set_option maxHeartbeats 1000000 in
/-- **Analyticity on the half ball** for a globally smooth solution of a quasilinear elliptic
system on `B(x₀, R₀)`, `R₀ ≤ 1`: the nested-ball induction. -/
theorem analyticOnNhd_quasilinear_ball {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (A : Fin 3 → Fin 3 → MvPolynomial J ℝ) (F : J → MvPolynomial (J ⊕ J × Fin 3) ℝ)
    {u : J → R3 → ℝ} (hu : ∀ α, ContDiff ℝ ∞ (u α)) {x₀ : R3} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hR₀1 : R₀ ≤ 1) (heq : ∀ x ∈ ball x₀ R₀, ∀ α, opA (qcoef A u) (u α) x = qforce F u α x)
    (hcl : ∀ x ∈ ball x₀ R₀, CloseToId (qcoef A u) ε x) (α : J) :
    AnalyticOnNhd ℝ (u α) (ball x₀ (R₀ / 2)) := by
  classical
  have ha : ∀ i j, ContDiff ℝ ∞ (qcoef A u i j) := fun i j => contDiff_eval_comp (A i j) hu
  have hat := contDiff_qatom hu
  -- the constants, chosen in order: `M`, `M_S`, the polynomial constants, `B`
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_low_order_bound hu x₀ R₀ 4
  set V := volume.real (ball x₀ R₀) with hV
  set M : ℝ := 1 + M₀ * (1 + √V) with hMdef
  have hsV := Real.sqrt_nonneg V
  have hM1 : 1 ≤ M := by have : 0 ≤ M₀ * (1 + √V) := by positivity
                         linarith
  have hM0 : 0 < M := by linarith
  have hM₀M : M₀ ≤ M := by nlinarith
  obtain ⟨Ks, hKs, hsup⟩ := sup_of_L2
  set MS : ℝ := (Ks * 2 ^ 60 + 1) * M with hMSdef
  have hMMS : M ≤ MS := by
    have : 0 ≤ Ks * 2 ^ 60 * M := by positivity
    nlinarith
  have hMS0 : 0 ≤ MS := by positivity
  have hK55 : (0 : ℝ) ≤ 2 ^ 55 := by norm_num
  have hCA := fun i j => ctrl_eval (A i j) hMS0 hK55 (V := V)
  choose CA hCA0 hCA using hCA
  set CAt := ∑ i, ∑ j, CA i j with hCAt
  have hCAt0 : 0 ≤ CAt := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCA0 i j
  have hCF := fun β => ctrl_eval (F β) hMS0 hK55 (V := V)
  choose CF hCF0 hCF using hCF
  set CFt := ∑ β, CF β with hCFt
  have hCFt0 : 0 ≤ CFt := Finset.sum_nonneg fun β _ => hCF0 β
  obtain ⟨CH, hCH, hHess⟩ := hess_nb_le hε hε1
  set Cx := CFt + 9 * 2 ^ 66 * CAt * MS with hCx
  have hCx0 : 0 ≤ Cx := by positivity
  set c₁ := CH * Cx / M with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set B : ℝ := 2 ^ 28 + 2 ^ 60 * (c₁ + CH + CH) with hBdef
  have hBc : 2 ^ 60 * (c₁ + CH + CH) ≤ B := by
    rw [hBdef]; linarith [(by norm_num : (0 : ℝ) ≤ 2 ^ 28)]
  have hB : Big B := by
    unfold Big; rw [hBdef]; nlinarith
  have hqq : ∀ ρ, 0 ≤ ρ → ρ < R₀ → Big (B / (R₀ - ρ)) ∧ B ≤ B / (R₀ - ρ) := by
    intro ρ hρ0 hρ
    have hT : 0 < R₀ - ρ := by linarith
    have hBq : B ≤ B / (R₀ - ρ) := by
      rw [le_div_iff₀ hT]; nlinarith [hB.pos]
    exact ⟨hB.mono hBq, hBq⟩
  -- the inductive claims
  let P : ℕ → Prop := fun j => ∀ ρ, 0 ≤ ρ → ρ < R₀ → ∀ β,
    LB x₀ (u β) j ρ (M * Aq (B / (R₀ - ρ)) j)
  have hS : ∀ n, (∀ j ≤ n, P j) → ∀ m, (m ≤ 4 ∨ m + 2 ≤ n) → ∀ ρ, 0 ≤ ρ → ρ < R₀ → ∀ β,
      SB x₀ (u β) m ρ (MS * Sq (B / (R₀ - ρ)) m) := by
    intro n hLn m hm ρ hρ0 hρ β
    have hS1 := one_le_Sq (hqq ρ hρ0 hρ).1.pos.le m
    rcases Nat.lt_or_ge m 5 with hm5 | hm5
    · intro l hl x hx
      refine (hM₀ β l (by omega) x (ball_subset_closedBall.trans
        (closedBall_subset_closedBall hρ.le) hx)).trans ?_
      nlinarith
    · have hm2 : m + 2 ≤ n := by omega
      refine (hsup (u β) x₀ R₀ B M m ρ (hu β) hR₀1 hB hM0.le hm5
        (fun ρ' h0 h1 i hi => hLn (m + i) (by omega) ρ' h0 h1 β) hρ0 hρ).mono_bound ?_
      have hSq0 : 0 ≤ Sq (B / (R₀ - ρ)) m := by linarith
      have : Ks * 2 ^ 60 * M ≤ MS := by rw [hMSdef]; nlinarith
      nlinarith
  have hL4 : ∀ j ≤ 4, P j := by
    intro j hj ρ hρ0 hρ β l hl
    have hA1 := one_le_Aq (hqq ρ hρ0 hρ).1.pos.le j
    refine (nb_le_of_abs_le (contDiff_ddl (hu β) l).continuous hM₀0 fun x hx =>
      hM₀ β l (by omega) x (ball_subset_closedBall.trans
        (closedBall_subset_closedBall hρ.le) hx)).trans ?_
    have hv : √(volume.real (ball x₀ ρ)) ≤ √V :=
      Real.sqrt_le_sqrt (volume_ball_le x₀ hρ.le)
    have : M₀ * √(volume.real (ball x₀ ρ)) ≤ M := by
      rw [hMdef]; nlinarith
    nlinarith
  -- the induction step: order `k + 2` from orders `≤ k + 1`
  have hstep : ∀ k, 3 ≤ k → (∀ j ≤ k + 1, P j) → P (k + 2) := by
    intro k hk hL ρ hρ0 hρ β
    have hSk := hS (k + 1) hL
    set T := R₀ - ρ with hT
    have hT0 : 0 < T := by rw [hT]; linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    set δ := T / ((k : ℝ) + 2) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδT : δ < T := by rw [hδ, div_lt_iff₀ hk2]; nlinarith
    set R := ρ + δ with hRdef
    have hR0 : 0 ≤ R := by linarith
    have hRR : R < R₀ := by linarith
    have hRρ : R - ρ = δ := by rw [hRdef]; ring
    set q := B / T with hq
    obtain ⟨hqB, hBq⟩ := hqq ρ hρ0 hρ
    rw [← hT] at hqB hBq
    have hq'e : B / (R₀ - R) = ((k : ℝ) + 2) / ((k : ℝ) + 1) * q := by
      rw [show R₀ - R = T - T / ((k : ℝ) + 2) by rw [hRdef, hδ, hT]; ring]
      exact radius_ratio hT0 k
    obtain ⟨hq'B, -⟩ := hqq R hR0 hRR
    set q' := B / (R₀ - R) with hq'
    have hvol : volume.real (ball x₀ R) ≤ V := volume_ball_le x₀ hRR.le
    have hq'0 := hq'B.pos.le
    have hA1 : ∀ n, 1 ≤ Aq q' n := one_le_Aq hq'0
    have hS1 : ∀ n, 1 ≤ Sq q' n := one_le_Sq hq'0
    have hA0 : ∀ n, 0 ≤ Aq q' n := fun n => zero_le_one.trans (hA1 n)
    have hS0 : ∀ n, 0 ≤ Sq q' n := fun n => zero_le_one.trans (hS1 n)
    have hLR : ∀ j ≤ k + 1, ∀ γ, LB x₀ (u γ) j R (MS * Aq q' j) := fun j hj γ =>
      (hL j hj R hR0 hRR γ).mono_bound (mul_le_mul_of_nonneg_right hMMS (hA0 j))
    have hSR : ∀ m, (m ≤ 4 ∨ m + 2 ≤ k + 1) → ∀ γ, SB x₀ (u γ) m R (MS * Sq q' m) :=
      fun m hm γ => hSk m hm R hR0 hRR γ
    -- atoms at shift `0` (coefficients) and `1` (forcing)
    have hconv0 : ConvOK (fun j => Aq q' j) (fun j => Sq q' j) (2 ^ 55) := by
      simpa using convOK_shift hq'B (e := 0) (by norm_num)
    have hconv1 : ConvOK (fun j => Aq q' (j + 1)) (fun j => Sq q' (j + 1)) (2 ^ 55) :=
      convOK_shift hq'B le_rfl
    have hat0 : ∀ γ, Ctrl x₀ (fun j => Aq q' j) (fun j => Sq q' j) (u γ) k R MS := fun γ =>
      ⟨fun j hj => hLR j (by omega) γ, fun j hj => hSR j (by omega) γ⟩
    have hat1 : ∀ b, Ctrl x₀ (fun j => Aq q' (j + 1)) (fun j => Sq q' (j + 1))
        (qatom u b) k R MS := by
      rintro (γ | ⟨γ, i⟩)
      · refine ⟨fun j hj => (hLR j (by omega) γ).mono_bound ?_,
          fun j hj => (hSR j (by omega) γ).mono_bound ?_⟩
        · exact mul_le_mul_of_nonneg_left (Aq_le_succ hq'B j) hMS0
        · exact mul_le_mul_of_nonneg_left (Sq_le_succ hq'B j) hMS0
      · refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · exact LB.dd (hLR (j + 1) (by omega) γ) i
        · exact SB.dd (hSR (j + 1) (by omega) γ) i
    have hcoefC : ∀ i j, Ctrl x₀ (fun j => Aq q' j) (fun j => Sq q' j) (qcoef A u i j) k R CAt :=
      fun i j => (hCA i j x₀ _ _ k R u hA1 hS1 hconv0 hvol hu hat0).mono hA0 hS0
        (le_double_sum hCA0 i j)
    have hforC : Ctrl x₀ (fun j => Aq q' (j + 1)) (fun j => Sq q' (j + 1)) (qforce F u β) k R
        CFt :=
      (hCF β x₀ _ _ k R (qatom u) (fun j => hA1 (j + 1)) (fun j => hS1 (j + 1)) hconv1 hvol hat
        hat1).mono (fun j => hA0 (j + 1)) (fun j => hS0 (j + 1))
        (Finset.single_le_sum (fun γ _ => hCF0 γ) (Finset.mem_univ β))
    intro L hL'
    obtain ⟨i, j, l', rfl, hl'⟩ : ∃ i j l', L = i :: j :: l' ∧ l'.length = k := by
      rcases L with _ | ⟨i, _ | ⟨j, l'⟩⟩
      · simp at hL'
      · simp at hL'
      · exact ⟨i, j, l', rfl, by simpa using hL'⟩
    set w := ddl l' (u β) with hw
    have hws : ContDiff ℝ ∞ w := contDiff_ddl (hu β) l'
    -- the commutator terms
    have hcomm : ∀ i j, nb x₀ R (commL l' (qcoef A u i j) (dd i (dd j (u β)))) ≤
        CAt * MS * (2 ^ 66 * (((k : ℝ) + 1) * Aq q' (k + 1))) := by
      intro i j
      have hg : ContDiff ℝ ∞ (dd i (dd j (u β))) := contDiff_dd (contDiff_dd (hu β) j) i
      have h := nb_ddl_comm_le (ha i j) hg (k := k) (sf := fun t => CAt * Sq q' t)
        (yf := fun t => CAt * Aq q' t) (sg := fun t => MS * Sq q' (t + 2))
        (yg := fun t => MS * Aq q' (t + 2)) (fun t => mul_nonneg hCAt0 (hS0 t))
        (fun t => mul_nonneg hMS0 (hS0 (t + 2))) (fun t ht => (hcoefC i j).2 t ht)
        (fun t ht => (hcoefC i j).1 t ht)
        (fun t ht => SB.dd (SB.dd (hSR (t + 1 + 1) (by omega) β) j) i)
        (fun t ht => LB.dd (LB.dd (hLR (t + 1 + 1) (by omega) β) j) i) hl'
      refine h.trans ?_
      calc ∑ t ∈ range (k + 1), (k.choose t : ℝ) * (if t = 0 then 0 else
            pterm (fun t => CAt * Sq q' t) (fun t => CAt * Aq q' t)
              (fun t => MS * Sq q' (t + 2)) (fun t => MS * Aq q' (t + 2)) k t) =
          CAt * MS * ∑ t ∈ range (k + 1), (k.choose t : ℝ) * (if t = 0 then 0 else
            (if 2 * t ≤ k then Sq q' t * Aq q' (k - t + 2) else Aq q' t * Sq q' (k - t + 2))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            unfold pterm
            split_ifs <;> ring
        _ ≤ CAt * MS * (2 ^ 66 * (((k : ℝ) + 1) * Aq q' (k + 1))) := by
            gcongr; exact conv_comm hq'B k
    -- the bound for `L w`
    have hX : nb x₀ R (opA (qcoef A u) w) ≤ Cx * (((k : ℝ) + 1) * Aq q' (k + 1)) := by
      have hEq : Set.EqOn (opA (qcoef A u) w) (fun y => ddl l' (qforce F u β) y -
          ∑ i, ∑ j, commL l' (qcoef A u i j) (dd i (dd j (u β))) y) (ball x₀ R) := by
        intro y hy
        have h1 := eqOn_ddl isOpen_ball (fun x hx => heq x (ball_subset_ball hRR.le hx) β) l' hy
        simp only [hw]
        rw [opA_ddl_eq ha (hu β) l' y, h1]
      have hcc : ∀ i j, Continuous (commL l' (qcoef A u i j) (dd i (dd j (u β)))) := fun i j =>
        continuous_commL l' (ha i j) (contDiff_dd (contDiff_dd (hu β) j) i)
      rw [nb_congr hEq]
      refine (nb_sub_le (contDiff_ddl (contDiff_eval_comp (F β) hat) l').continuous
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hcc i j) x₀ R).trans ?_
      have hsum : nb x₀ R (fun y => ∑ i, ∑ j, commL l' (qcoef A u i j) (dd i (dd j (u β))) y) ≤
          9 * (CAt * MS * (2 ^ 66 * (((k : ℝ) + 1) * Aq q' (k + 1)))) := by
        refine (nb_finset_sum_le _ _ (fun i => continuous_finsetSum _ fun j _ => hcc i j) x₀ R).trans ?_
        calc ∑ i, nb x₀ R (fun y => ∑ j, commL l' (qcoef A u i j) (dd i (dd j (u β))) y) ≤
            ∑ i : Fin 3, ∑ j : Fin 3, CAt * MS * (2 ^ 66 * (((k : ℝ) + 1) * Aq q' (k + 1))) :=
              Finset.sum_le_sum fun i _ =>
                (nb_finset_sum_le _ _ (fun j => hcc i j) x₀ R).trans
                  (Finset.sum_le_sum fun j _ => hcomm i j)
          _ = 9 * (CAt * MS * (2 ^ 66 * (((k : ℝ) + 1) * Aq q' (k + 1)))) := by simp; ring
      have hforce : nb x₀ R (ddl l' (qforce F u β)) ≤ CFt * (((k : ℝ) + 1) * Aq q' (k + 1)) := by
        refine (hforC.1 k le_rfl l' hl').trans ?_
        have hk1' : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have := hA0 (k + 1)
        calc CFt * Aq q' (k + 1) = CFt * (1 * Aq q' (k + 1)) := by ring
          _ ≤ CFt * (((k : ℝ) + 1) * Aq q' (k + 1)) := by gcongr
      calc _ ≤ CFt * (((k : ℝ) + 1) * Aq q' (k + 1)) +
            9 * (CAt * MS * (2 ^ 66 * (((k : ℝ) + 1) * Aq q' (k + 1)))) := add_le_add hforce hsum
        _ = Cx * (((k : ℝ) + 1) * Aq q' (k + 1)) := by rw [hCx]; ring
    have hY : ∀ i, nb x₀ R (dd i w) ≤ M * Aq q' (k + 1) := fun i =>
      hL (k + 1) le_rfl R hR0 hRR β (i :: l') (by simp [hl'])
    have hZ : nb x₀ R w ≤ M * Aq q' k := hL k (by omega) R hR0 hRR β l' hl'
    have hmain := hHess (qcoef A u) w x₀ ρ R _ _ _ (fun i j => (ha i j).continuous) hws hρ0
      (by linarith) (fun x hx => hcl x (ball_subset_ball hRR.le hx)) hX hY hZ i j
    refine hmain.trans ?_
    -- the arithmetic: absorption for large `B`
    have hD : 1 / (R - ρ) = ((k : ℝ) + 2) * (q / B) := by
      have hB0 : B ≠ 0 := hB.pos.ne'
      rw [hRρ, hδ, hq]; field_simp
    set D := ((k : ℝ) + 2) * (q / B) with hDdef
    have habs := absorb hB hBq hk hc₁0 hCH.le hCH.le hBc
    rw [← hq'e] at habs
    have hc : M * c₁ = CH * Cx := by rw [hc₁]; field_simp
    have e2 : M * Aq q' (k + 1) / (R - ρ) = M * Aq q' (k + 1) * D := by
      rw [div_eq_mul_one_div, hD]
    have e3 : M * Aq q' k / (R - ρ) ^ 2 = M * Aq q' k * D ^ 2 := by
      rw [div_eq_mul_one_div, ← one_div_pow, hD]
    rw [e2, e3]
    calc CH * (Cx * (((k : ℝ) + 1) * Aq q' (k + 1)) + M * Aq q' (k + 1) * D +
          M * Aq q' k * D ^ 2) =
        M * (c₁ * (((k : ℝ) + 1) * Aq q' (k + 1)) +
          CH * (((k : ℝ) + 2) * (q / B) * Aq q' (k + 1)) +
          CH * (((k : ℝ) + 2) ^ 2 * (q / B) ^ 2 * Aq q' k)) := by
          rw [hDdef]
          linear_combination (-(((k : ℝ) + 1) * Aq q' (k + 1))) * hc
      _ ≤ M * Aq q (k + 2) := mul_le_mul_of_nonneg_left habs hM0.le
  -- all orders
  have hLall : ∀ n, ∀ j ≤ n + 4, P j := by
    intro n
    induction n with
    | zero => exact hL4
    | succ n ih =>
      intro j hj
      rcases Nat.lt_or_ge j (n + 5) with h | h
      · exact ih j (by omega)
      · have hj' : j = n + 3 + 2 := by omega
        rw [hj']
        exact hstep (n + 3) (by omega) fun j hj => ih j (by omega)
  -- uniform factorial bounds on the half ball
  have hρ2 : R₀ / 2 < R₀ := by linarith
  have hSB : ∀ m, SB x₀ (u α) m (R₀ / 2) (MS * Sq (B / (R₀ - R₀ / 2)) m) := fun m =>
    hS (m + 4) (hLall m) m (Or.inr (by omega)) (R₀ / 2) (by positivity) hρ2 α
  set q₀ := B / (R₀ - R₀ / 2) with hq₀
  have hq₀1 : 1 ≤ q₀ := (hqq (R₀ / 2) (by positivity) hρ2).1.one_le
  refine analyticOnNhd_of_iteratedFDeriv_bound (C := 2 * MS) (L := 3 * q₀)
    (fun z _ => (hu α).contDiffAt) fun z hz n => ?_
  refine (norm_iteratedFDeriv_le_of_ddl (hu α) (B := MS * (2 * q₀ ^ n * (n.factorial : ℝ)))
    fun l => ?_).trans (le_of_eq ?_)
  · exact ((hSB n) (List.ofFn l) (by simp) z hz).trans
      (mul_le_mul_of_nonneg_left (Sq_le_factorial hq₀1 n) hMS0)
  · rw [mul_pow]; ring

/-! ### Local versions on open sets -/

omit [Fintype J] in
/-- A finite family smooth on an open set agrees near each point with a globally smooth family. -/
theorem exists_smooth_extension_family {U : Set R3} (hU : IsOpen U) {u : J → R3 → ℝ}
    (hu : ∀ α, ContDiffOn ℝ ∞ (u α) U) {z : R3} (hz : z ∈ U) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ v : J → R3 → ℝ, (∀ α, ContDiff ℝ ∞ (v α)) ∧
      (∀ α, Set.EqOn (v α) (u α) (ball z R₁)) ∧ ball z R₁ ⊆ U := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨K, _, hcut⟩ := exists_cutoff
  obtain ⟨χ, hχ⟩ := hcut z (R / 2) (3 * R / 4) (by positivity) (by linarith)
  refine ⟨R / 2, by positivity, fun α y => χ y * u α y, fun α => ?_, fun α y hy => ?_,
    (ball_subset_ball (by linarith)).trans hRU⟩
  · refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ U
    · exact hχ.smooth.contDiffAt.mul ((hu α).contDiffAt (hU.mem_nhds hy))
    · have hyt : y ∉ tsupport χ := fun h =>
        hy (hRU (ball_subset_ball (by linarith) (hχ.tsupport_sub h)))
      have hev : (fun y => χ y * u α y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hyt] with w hw
        rw [hw]
        simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · simp [hχ.eq_one y (ball_subset_closedBall hy)]

/-- **Analyticity of smooth solutions of quasilinear elliptic systems on open sets**
(autonomous form). -/
theorem analyticOnNhd_of_quasilinear_elliptic_family {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (A : Fin 3 → Fin 3 → MvPolynomial J ℝ) (F : J → MvPolynomial (J ⊕ J × Fin 3) ℝ)
    {U : Set R3} (hU : IsOpen U) {u : J → R3 → ℝ} (hu : ∀ α, ContDiffOn ℝ ∞ (u α) U)
    (heq : ∀ x ∈ U, ∀ α, opA (qcoef A u) (u α) x = qforce F u α x)
    (hcl : ∀ x ∈ U, CloseToId (qcoef A u) ε x) (α : J) : AnalyticOnNhd ℝ (u α) U := by
  intro z hz
  obtain ⟨R₁, hR₁, v, hv, hEq, hsub⟩ := exists_smooth_extension_family hU hu hz
  set R₀ := min R₁ 1 with hR₀
  have hR₀0 : 0 < R₀ := lt_min hR₁ one_pos
  have hR₀1 : R₀ ≤ 1 := min_le_right _ _
  have hball : ∀ x ∈ ball z R₀, x ∈ ball z R₁ := fun x hx => ball_subset_ball (min_le_left _ _) hx
  have hval : ∀ x ∈ ball z R₁, (fun β => v β x) = fun β => u β x := fun x hx =>
    funext fun β => hEq β hx
  have hcoef : ∀ x ∈ ball z R₁, ∀ i j, qcoef A v i j x = qcoef A u i j x := fun x hx i j => by
    simp only [qcoef, hval x hx]
  have hdd : ∀ β i, Set.EqOn (dd i (v β)) (dd i (u β)) (ball z R₁) := fun β i =>
    eqOn_dd isOpen_ball (hEq β) i
  have hdd2 : ∀ β i j, Set.EqOn (dd i (dd j (v β))) (dd i (dd j (u β))) (ball z R₁) :=
    fun β i j => eqOn_dd isOpen_ball (hdd β j) i
  have hatom : ∀ x ∈ ball z R₁, (fun b => qatom v b x) = fun b => qatom u b x := fun x hx =>
    funext fun b => by
      rcases b with β | ⟨β, i⟩
      · exact hEq β hx
      · exact hdd β i hx
  have heqv : ∀ x ∈ ball z R₀, ∀ β, opA (qcoef A v) (v β) x = qforce F v β x := by
    intro x hx β
    have hx1 := hball x hx
    have h1 : opA (qcoef A v) (v β) x = opA (qcoef A u) (u β) x := by
      unfold opA
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hcoef x hx1 i j, hdd2 β i j hx1]
    rw [h1, heq x (hsub hx1) β]
    simp only [qforce, hatom x hx1]
  have hclv : ∀ x ∈ ball z R₀, CloseToId (qcoef A v) ε x := by
    intro x hx
    have h := hcl x (hsub (hball x hx))
    unfold CloseToId at h ⊢
    simpa only [hcoef x (hball x hx)] using h
  have han := analyticOnNhd_quasilinear_ball hε hε1 A F hv hR₀0 hR₀1 heqv hclv α
  have hzA : AnalyticAt ℝ (v α) z := han z (mem_ball_self (by positivity))
  exact hzA.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR₁)) (hEq α))

/-! ### Coordinate-dependent systems -/

/-- The coefficients `aⁱʲ(x, u(x))` of a coordinate-dependent quasilinear system. -/
noncomputable def xcoef (A : Fin 3 → Fin 3 → MvPolynomial (Fin 3 ⊕ J) ℝ) (u : R3 → J → ℝ) :
    Fin 3 → Fin 3 → R3 → ℝ :=
  fun i j x => MvPolynomial.eval (Sum.elim (fun k => x k) (u x)) (A i j)

/-- The forcing `F_α(x, u(x), ∂u(x))` of a coordinate-dependent quasilinear system. -/
noncomputable def xforce (F : J → MvPolynomial (Fin 3 ⊕ J ⊕ J × Fin 3) ℝ) (u : R3 → J → ℝ)
    (α : J) : R3 → ℝ :=
  fun x => MvPolynomial.eval
    (Sum.elim (fun k => x k) (Sum.elim (u x) fun p => dd p.2 (fun y => u y p.1) x)) (F α)

theorem contDiff_coord (k : Fin 3) : ContDiff ℝ ∞ (fun z : R3 => z k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

theorem dd_dd_coord (i j k : Fin 3) (y : R3) : dd i (dd j (fun z : R3 => z k)) y = 0 := by
  have h : dd j (fun z : R3 => z k) = fun _ => kd j k := by
    funext x
    have := dd_coord 0 1 j k x
    simpa using this
  rw [h, dd_const]

/-- **Müller zum Hagen–Morrey analyticity for quasilinear elliptic systems.** Let `U ⊆ ℝ³` be
open and `u : ℝ³ → ℝ^J` smooth on `U`, solving on `U` the diagonal quasilinear system
`Σᵢⱼ aⁱʲ(x, u) ∂ᵢ∂ⱼ u_α = F_α(x, u, ∂u)` with polynomial coefficients `aⁱʲ` that are `ε`-close to
the identity (`ε < 1`) and polynomial forcing `F_α`. Then `u` is real-analytic on `U`. -/
theorem analyticOnNhd_of_quasilinear_elliptic {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (A : Fin 3 → Fin 3 → MvPolynomial (Fin 3 ⊕ J) ℝ)
    (F : J → MvPolynomial (Fin 3 ⊕ J ⊕ J × Fin 3) ℝ) {U : Set R3} (hU : IsOpen U)
    {u : R3 → J → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    (heq : ∀ x ∈ U, ∀ α, opA (xcoef A u) (fun y => u y α) x = xforce F u α x)
    (hcl : ∀ x ∈ U, CloseToId (xcoef A u) ε x) : AnalyticOnNhd ℝ u U := by
  classical
  -- adjoin the coordinates as unknowns
  set u' : J ⊕ Fin 3 → R3 → ℝ := Sum.elim (fun β y => u y β) fun k y => y k with hu'
  set A' : Fin 3 → Fin 3 → MvPolynomial (J ⊕ Fin 3) ℝ :=
    fun i j => MvPolynomial.rename Sum.swap (A i j) with hA'
  set g : Fin 3 ⊕ J ⊕ J × Fin 3 → (J ⊕ Fin 3) ⊕ (J ⊕ Fin 3) × Fin 3 :=
    Sum.elim (fun k => Sum.inl (Sum.inr k))
      (Sum.elim (fun β => Sum.inl (Sum.inl β)) fun p => Sum.inr (Sum.inl p.1, p.2)) with hg
  set F' : J ⊕ Fin 3 → MvPolynomial ((J ⊕ Fin 3) ⊕ (J ⊕ Fin 3) × Fin 3) ℝ :=
    Sum.elim (fun α => MvPolynomial.rename g (F α)) fun _ => 0 with hF'
  have hcoef : ∀ x i j, qcoef A' u' i j x = xcoef A u i j x := fun x i j => by
    simp only [qcoef, hA', MvPolynomial.eval_rename, xcoef]
    have e : ((fun β => u' β x) ∘ Sum.swap) = Sum.elim (fun k => x k) (u x) := by
      funext b
      rcases b with k | β <;> rfl
    rw [e]
  have hcoefF : qcoef A' u' = xcoef A u := funext fun i => funext fun j => funext fun x =>
    hcoef x i j
  have hu'c : ∀ γ, ContDiffOn ℝ ∞ (u' γ) U := by
    rintro (β | k)
    · exact contDiffOn_pi.mp hu β
    · exact (contDiff_coord k).contDiffOn
  have heq' : ∀ x ∈ U, ∀ γ, opA (qcoef A' u') (u' γ) x = qforce F' u' γ x := by
    intro x hx γ
    rw [hcoefF]
    rcases γ with α | k
    · rw [show u' (Sum.inl α) = fun y => u y α from rfl, heq x hx α]
      simp only [xforce, qforce, hF', Sum.elim_inl, MvPolynomial.eval_rename]
      have e : ((fun b => qatom u' b x) ∘ g) =
          Sum.elim (fun k => x k) (Sum.elim (u x) fun p => dd p.2 (fun y => u y p.1) x) := by
        funext b
        rcases b with k | β | ⟨β, i⟩ <;> rfl
      rw [e]
    · simp only [qforce, hF', Sum.elim_inr, map_zero]
      unfold opA
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [show u' (Sum.inr k) = fun y : R3 => y k from rfl, dd_dd_coord, mul_zero]
  have hcl' : ∀ x ∈ U, CloseToId (qcoef A' u') ε x := fun x hx => by
    rw [hcoefF]; exact hcl x hx
  have h := analyticOnNhd_of_quasilinear_elliptic_family hε hε1 A' F' hU hu'c heq' hcl'
  exact analyticOnNhd_pi_iff.mpr fun α => h (Sum.inl α)

/-- **Analyticity at the center of a ball** for smooth solutions of quasilinear elliptic systems
on `B(x₀, R₀)`. -/
theorem analyticAt_of_quasilinear_elliptic {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (A : Fin 3 → Fin 3 → MvPolynomial (Fin 3 ⊕ J) ℝ)
    (F : J → MvPolynomial (Fin 3 ⊕ J ⊕ J × Fin 3) ℝ) {x₀ : R3} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : R3 → J → ℝ} (hu : ContDiffOn ℝ ∞ u (ball x₀ R₀))
    (heq : ∀ x ∈ ball x₀ R₀, ∀ α, opA (xcoef A u) (fun y => u y α) x = xforce F u α x)
    (hcl : ∀ x ∈ ball x₀ R₀, CloseToId (xcoef A u) ε x) :
    AnalyticAt ℝ u x₀ ∧ AnalyticOnNhd ℝ u (ball x₀ R₀) := by
  have h := analyticOnNhd_of_quasilinear_elliptic hε hε1 A F isOpen_ball hu heq hcl
  exact ⟨h x₀ (mem_ball_self hR₀), h⟩

end System

end StationaryEnds.Elliptic
