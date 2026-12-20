module

public import StationaryEnds.Completion.DirichletProblem
public import StationaryEnds.EllipticRegularity.CauchyEstimates

/-!
# The nested-ball Dirichlet contraction and analytic completion (Section 8)

Formalizes the analytic machinery of `sec:analytic` in `Stationary-Ends.tex` (the proof of
Theorem 2, `thm:completion`).

* The Morrey–Nirenberg spaces `X_j(D)`: for `v` smooth on `B₁`,
  `‖v‖_{j,D} = sup_{1/2 ≤ ρ < 1, n ≥ 0} (n+1)² (1-ρ)ⁿ / (Dⁿ n!) · M_{n,j}(v, ρ)` with
  `M_{n,j}(v, ρ) = max_{|β| = n} ‖∂^β v‖_{C^{j,μ}(B̄_ρ)}` (`xNorm`, `Mn`).
* The five structural properties: the `n = 0` embedding `‖v‖_{C^{j,μ}(B₁)} ≤ ‖v‖_{j,D}`
  (`cjNorm_ball_le_xNorm`) and completeness (`xNorm_complete`: Cauchy sequences converge, with
  limit error at most twice the Cauchy rate); the `D`-independent algebra
  bound (`xNorm_mul_le`, constant `8 · 2^j`); `D`-independent bounds for coordinate functions
  (`xNorm_coord_le`); `∂_a : X_{j+1}(D) → X_j(D)` of norm at most one (`xNorm_dd_le`); radial
  averages `(E + c)⁻¹` of norm at most one (`xNorm_radAvg_le`).
* The nested-ball step (`Mn_two_le`) from the scaled interior Schauder estimate
  `interior_schauder` of `PoissonSchauder.lean`, the weight bounds
  `(1 + 1/(2n+1))ⁿ ≤ √e` and `2(n+1)³/(D n³) ≤ 16/D`, and the a priori estimate
  `‖P(f, b)‖_{2,D} ≤ 2 C₀ (‖b‖ + ‖f‖_{0,D})` for a Dirichlet solver whose `n = 0` boundary
  Schauder estimate is the hypothesis bundled in `DirichletSchauderB1`.
* `nested_ball_fixed_point` / `nested_ball_contraction_analytic`: the contraction, its unique
  fixed point, coincidence with the `C^{2,μ}` solution in the uniqueness ball, and real analyticity
  on `B_{1/2}` via the Cauchy-estimate bridge `analyticOnNhd_of_xNorm`.
* Non-vacuity of the nonlinear hypotheses: the cubic radial-gauge model `U ↦ (E+1)⁻¹(U³)`
  satisfies them with `K = 192` (`cubeRad_bounds`, `cubeRad_fixed_point_analytic`).
-/

@[expose] public section

namespace StationaryEnds.Completion

open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal Nat

/-! ### The norms `M_{n,j}` and `‖·‖_{j,D}` -/

section Norms

variable {μ : ℝ}

/-- `M_{n,j}(v, ρ) = max_{|β| = n} ‖∂^β v‖_{C^{j,μ}(B̄_ρ)}`. -/
noncomputable def Mn (μ : ℝ) (n j : ℕ) (v : R3 → ℝ) (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ (l : List (Fin 3)) (_ : l.length = n), cjNorm μ j (closedBall 0 ρ) (ddl l v)

/-- The weight `(n+1)² (1-ρ)ⁿ / (Dⁿ n!)`. -/
noncomputable def wgt (D : ℝ) (n : ℕ) (ρ : ℝ) : ℝ := (n + 1) ^ 2 * (1 - ρ) ^ n / (D ^ n * n !)

/-- The norm `‖v‖_{j,D}` of the space `X_j(D)`. -/
noncomputable def xNorm (μ : ℝ) (j : ℕ) (D : ℝ) (v : R3 → ℝ) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ) (_ : ρ ∈ Ico (1 / 2 : ℝ) 1) (n : ℕ), ENNReal.ofReal (wgt D n ρ) * Mn μ n j v ρ

variable {n j : ℕ} {v : R3 → ℝ} {ρ D : ℝ}

theorem cjNorm_le_Mn {l : List (Fin 3)} (hl : l.length = n) :
    cjNorm μ j (closedBall 0 ρ) (ddl l v) ≤ Mn μ n j v ρ :=
  le_iSup₂_of_le (f := fun (l : List (Fin 3)) (_ : l.length = n) =>
    cjNorm μ j (closedBall 0 ρ) (ddl l v)) l hl le_rfl

theorem Mn_le {c : ℝ≥0∞}
    (h : ∀ l : List (Fin 3), l.length = n → cjNorm μ j (closedBall 0 ρ) (ddl l v) ≤ c) :
    Mn μ n j v ρ ≤ c :=
  iSup₂_le h

theorem Mn_mono {ρ' : ℝ} (hρ : ρ ≤ ρ') : Mn μ n j v ρ ≤ Mn μ n j v ρ' :=
  Mn_le fun _ hl => (cjNorm_mono j (closedBall_subset_closedBall hρ)).trans (cjNorm_le_Mn hl)

theorem Mn_mono_j {k : ℕ} (hjk : j ≤ k) : Mn μ n j v ρ ≤ Mn μ n k v ρ :=
  Mn_le fun _ hl => (cjNorm_mono_j hjk).trans (cjNorm_le_Mn hl)

theorem Mn_zero_eq : Mn μ 0 j v ρ = cjNorm μ j (closedBall 0 ρ) v := by
  refine le_antisymm (Mn_le fun l hl => ?_) (cjNorm_le_Mn (l := []) rfl)
  rw [List.length_eq_zero_iff.1 hl, ddl_nil]

theorem le_xNorm (hρ : ρ ∈ Ico (1 / 2 : ℝ) 1) (n : ℕ) :
    ENNReal.ofReal (wgt D n ρ) * Mn μ n j v ρ ≤ xNorm μ j D v :=
  le_iSup₂_of_le (f := fun (ρ : ℝ) (_ : ρ ∈ Ico (1 / 2 : ℝ) 1) =>
    ⨆ n : ℕ, ENNReal.ofReal (wgt D n ρ) * Mn μ n j v ρ) ρ hρ (le_iSup_of_le n le_rfl)

theorem xNorm_le {c : ℝ≥0∞}
    (h : ∀ ρ ∈ Ico (1 / 2 : ℝ) 1, ∀ n : ℕ, ENNReal.ofReal (wgt D n ρ) * Mn μ n j v ρ ≤ c) :
    xNorm μ j D v ≤ c :=
  iSup₂_le fun ρ hρ => iSup_le fun n => h ρ hρ n

@[simp] theorem wgt_zero : wgt D 0 ρ = 1 := by simp [wgt]

theorem wgt_pos (hD : 0 < D) (hρ : ρ < 1) : 0 < wgt D n ρ := by
  have : 0 < 1 - ρ := by linarith
  unfold wgt; positivity

theorem wgt_nonneg (hD : 0 ≤ D) (hρ : ρ ≤ 1) : 0 ≤ wgt D n ρ := by
  have : 0 ≤ 1 - ρ := by linarith
  unfold wgt; positivity

/-- The `n = 0` term: `‖v‖_{C^{j,μ}(B̄_ρ)} ≤ ‖v‖_{j,D}`. -/
theorem cjNorm_closedBall_le_xNorm (hρ : ρ ∈ Ico (1 / 2 : ℝ) 1) :
    cjNorm μ j (closedBall 0 ρ) v ≤ xNorm μ j D v := by
  have := le_xNorm (μ := μ) (j := j) (v := v) (D := D) hρ 0
  rwa [wgt_zero, ENNReal.ofReal_one, one_mul, Mn_zero_eq] at this

theorem cjNorm_closedBall_le_xNorm' (hρ : ρ < 1) :
    cjNorm μ j (closedBall 0 ρ) v ≤ xNorm μ j D v :=
  (cjNorm_mono j (closedBall_subset_closedBall (le_max_right (1 / 2 : ℝ) ρ))).trans
    (cjNorm_closedBall_le_xNorm ⟨le_max_left _ _, max_lt (by norm_num) hρ⟩)

/-- A `C^{0,μ}` norm on the open unit ball is the supremum of those on the balls `B̄_ρ`. -/
theorem c0N_ball_le {u : R3 → ℝ} {c : ℝ≥0∞}
    (h : ∀ ρ ∈ Ico (1 / 2 : ℝ) 1, c0N μ (closedBall 0 ρ) u ≤ c) : c0N μ (ball 0 1) u ≤ c := by
  have hmem : ∀ x : R3, ‖x‖ < 1 → max (1 / 2 : ℝ) ‖x‖ ∈ Ico (1 / 2 : ℝ) 1 := fun x hx =>
    ⟨le_max_left _ _, max_lt (by norm_num) hx⟩
  let f : Ico (1 / 2 : ℝ) 1 → ℝ≥0∞ := fun ρ => supN (closedBall 0 ρ.1) u
  let g : Ico (1 / 2 : ℝ) 1 → ℝ≥0∞ := fun ρ => holN μ (closedBall 0 ρ.1) u
  have hf : Monotone f := fun a b hab => supN_mono (closedBall_subset_closedBall hab)
  have hg : Monotone g := fun a b hab => holN_mono (closedBall_subset_closedBall hab)
  have h1 : supN (ball 0 1) u ≤ ⨆ ρ, f ρ := supN_le fun x hx => by
    have hx' := mem_ball_zero_iff.1 hx
    exact le_iSup_of_le ⟨_, hmem x hx'⟩
      (le_supN (mem_closedBall_zero_iff.2 (le_max_right _ _)))
  have h2 : holN μ (ball 0 1) u ≤ ⨆ ρ, g ρ := holN_le fun x hx y hy hxy => by
    have hx' := mem_ball_zero_iff.1 hx
    have hy' := mem_ball_zero_iff.1 hy
    refine le_iSup_of_le ⟨max (1 / 2 : ℝ) (max ‖x‖ ‖y‖),
      ⟨le_max_left _ _, max_lt (by norm_num) (max_lt hx' hy')⟩⟩ (le_holN ?_ ?_ hxy)
    · exact mem_closedBall_zero_iff.2 ((le_max_left _ _).trans (le_max_right _ _))
    · exact mem_closedBall_zero_iff.2 ((le_max_right _ _).trans (le_max_right _ _))
  unfold c0N
  calc supN (ball 0 1) u + holN μ (ball 0 1) u ≤ (⨆ ρ, f ρ) + ⨆ ρ, g ρ := add_le_add h1 h2
    _ = ⨆ ρ, (f ρ + g ρ) := ENNReal.iSup_add_iSup_of_monotone hf hg
    _ ≤ c := iSup_le fun ρ => h ρ.1 ρ.2

/-- **Property (1), embedding**: `‖v‖_{C^{j,μ}(B₁)} ≤ ‖v‖_{j,D}`. -/
theorem cjNorm_ball_le_xNorm : cjNorm μ j (ball 0 1) v ≤ xNorm μ j D v :=
  cjNorm_le fun _ hl => c0N_ball_le fun _ hρ =>
    (c0N_le_cjNorm hl).trans (cjNorm_closedBall_le_xNorm hρ)

end Norms

/-! ### Derivatives and radial averages -/

section DerivRadial

variable {μ : ℝ} {U : Set R3}

theorem ddl_dd_eqOn (hU : IsOpen U) {v : R3 → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (a : Fin 3) :
    ∀ l : List (Fin 3), EqOn (ddl l (dd a v)) (dd a (ddl l v)) U
  | [] => fun _ _ => rfl
  | i :: l => by
    intro x hx
    rw [ddl_cons, ddl_cons, dd_eqOn hU (ddl_dd_eqOn hU hv a l) i hx]
    exact dd_comm_on hU (contDiffOn_ddl hU hv l) i a hx

theorem ddl_concat_eq (m : List (Fin 3)) (a : Fin 3) (g : R3 → ℝ) :
    ddl (m ++ [a]) g = ddl m (dd a g) := by
  rw [ddl_append]; rfl

theorem cjNorm_ddl_dd_le {S : Set R3} (hU : IsOpen U) (hSU : S ⊆ U) {v : R3 → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (l : List (Fin 3)) (a : Fin 3) (j : ℕ) :
    cjNorm μ j S (ddl l (dd a v)) ≤ cjNorm μ (j + 1) S (ddl l v) :=
  cjNorm_le fun m hm => by
    have e : EqOn (ddl m (ddl l (dd a v))) (ddl (m ++ [a]) (ddl l v)) S := fun x hx => by
      rw [ddl_concat_eq]
      exact ddl_eqOn hU (ddl_dd_eqOn hU hv a l) m (hSU hx)
    rw [c0N_congr e]
    exact c0N_le_cjNorm (by simp; omega)

/-- **Property (4)**: `∂_a : X_{j+1}(D) → X_j(D)` has norm at most one. -/
theorem xNorm_dd_le {D : ℝ} {j : ℕ} {v : R3 → ℝ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 1))
    (a : Fin 3) : xNorm μ j D (dd a v) ≤ xNorm μ (j + 1) D v :=
  xNorm_le fun _ hρ n => (mul_le_mul' le_rfl (Mn_le fun l hl =>
    (cjNorm_ddl_dd_le isOpen_ball (closedBall_subset_ball hρ.2) hv l a j).trans
      (cjNorm_le_Mn hl))).trans (le_xNorm hρ n)

/-- **Property (5)**: the radial averages `(E + c)⁻¹ v = ∫₀¹ t^{c-1} v(t x) dt` have norm at most
one on every `X_j(D)` (`B̄_ρ` is star-shaped). -/
theorem xNorm_radAvg_le (hμ : 0 ≤ μ) {D : ℝ} {j c : ℕ} (hc : 1 ≤ c) {v : R3 → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 1)) : xNorm μ j D (radAvg c v) ≤ xNorm μ j D v :=
  xNorm_le fun ρ hρ n => (mul_le_mul' le_rfl (Mn_le fun l hl => by
    have hS : closedBall (0 : R3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
    rw [cjNorm_congr isOpen_ball hS ((radAvg_smooth hv hc).2 l)]
    exact (cjNorm_radAvg_le hμ (contDiffOn_ddl isOpen_ball hv l) (by omega) hρ.2 j).trans
      (cjNorm_le_Mn hl))).trans (le_xNorm hρ n)

end DerivRadial

/-! ### Coordinate functions -/

section Coordinates

variable {μ : ℝ}

theorem dd_cproj (a i : Fin 3) : dd i (⇑(cproj a)) = fun _ => if i = a then 1 else 0 := by
  funext x
  unfold dd
  rw [(cproj a).fderiv, cproj_ev]

theorem ddl_cproj_of_two_le (a : Fin 3) {m : List (Fin 3)} (hm : 2 ≤ m.length) :
    ddl m (⇑(cproj a)) = fun _ => 0 := by
  obtain ⟨l, k, rfl⟩ : ∃ l k, m = l ++ [k] := by
    rcases List.eq_nil_or_concat m with h | ⟨l, k, h⟩
    · subst h; simp at hm
    · exact ⟨l, k, by rw [h, List.concat_eq_append]⟩
  have hl : l ≠ [] := by
    rintro rfl; simp at hm
  rw [ddl_concat_eq, dd_cproj]
  exact ddl_const_of_ne_nil _ hl

theorem c0N_const_le {S : Set R3} {c : ℝ} (hc : |c| ≤ 1) :
    c0N μ S (fun _ => c) ≤ 1 := by
  unfold c0N
  have h1 : supN S (fun _ => c) ≤ 1 := supN_le fun _ _ => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc
  have h2 : holN μ S (fun _ => c) = 0 :=
    le_antisymm (holN_le fun _ _ _ _ _ => by simp) zero_le
  rw [h2, add_zero]; exact h1

theorem cjNorm_const_le {S : Set R3} {c : ℝ} (hc : |c| ≤ 1) (j : ℕ) :
    cjNorm μ j S (fun _ => c) ≤ 1 :=
  cjNorm_le fun l _ => by
    rcases List.eq_nil_or_concat l with h | ⟨l', k, h⟩
    · subst h; exact c0N_const_le hc
    · rw [ddl_const_of_ne_nil c (by simp [h])]
      exact c0N_const_le (by simp)

theorem abs_ite_le (p : Prop) [Decidable p] : |(if p then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-- `‖x_a‖_{C^{j,μ}(B̄_ρ)} ≤ 3` for `ρ ≤ 1`. -/
theorem cjNorm_cproj_le (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {ρ : ℝ} (hρ : ρ ≤ 1) (a : Fin 3) (j : ℕ) :
    cjNorm μ j (closedBall 0 ρ) (⇑(cproj a)) ≤ 3 := by
  refine cjNorm_le fun m _ => ?_
  rcases Nat.lt_or_ge m.length 2 with hm | hm
  · rcases m with _ | ⟨i, m⟩
    · -- the coordinate itself
      rw [ddl_nil]
      unfold c0N
      have hsup : supN (closedBall (0 : R3) ρ) (⇑(cproj a)) ≤ ENNReal.ofReal 1 :=
        supN_le_ofReal fun x hx => by
          rw [cproj_apply]
          exact (PiLp.norm_apply_le x a).trans ((mem_closedBall_zero_iff.1 hx).trans hρ)
      have hlip : ∀ x ∈ closedBall (0 : R3) ρ, ∀ y ∈ closedBall (0 : R3) ρ,
          |cproj a x - cproj a y| ≤ 1 * dist x y := fun x _ y _ => by
        rw [← map_sub, one_mul, dist_eq_norm, ← Real.norm_eq_abs]
        exact ((cproj a).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_cproj_le a))
      have hD : ∀ x ∈ closedBall (0 : R3) ρ, ∀ y ∈ closedBall (0 : R3) ρ, dist x y ≤ 2 :=
        fun x hx y hy => by
          have := dist_le_norm_add_norm x y
          rw [mem_closedBall_zero_iff] at hx hy
          linarith
      have hhol := holderOn_of_lipschitz (μ := μ) zero_le_one hμ1 hD hlip
      have h2 : (1 : ℝ) * 2 ^ (1 - μ) ≤ 2 := by
        rw [one_mul]
        calc (2 : ℝ) ^ (1 - μ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have hhN := (holN_le_of_holder hhol).trans (ENNReal.ofReal_le_ofReal h2)
      calc supN (closedBall (0 : R3) ρ) (⇑(cproj a)) + holN μ (closedBall 0 ρ) (⇑(cproj a))
          ≤ ENNReal.ofReal 1 + ENNReal.ofReal 2 := add_le_add hsup hhN
        _ = 3 := by rw [← ENNReal.ofReal_add zero_le_one zero_le_two]; norm_num
    · -- first derivatives are constants
      have hm0 : m = [] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at hm; omega)
      subst hm0
      simp only [ddl_cons, ddl_nil, dd_cproj]
      exact (c0N_const_le (abs_ite_le _)).trans (by norm_num)
  · rw [ddl_cproj_of_two_le a hm]
    exact (c0N_const_le (by simp)).trans (by norm_num)

/-- **Property (3)**: for `D ≥ 1` the coordinate functions have `‖x_a‖_{j,D} ≤ 3`,
independently of `D`. -/
theorem xNorm_coord_le (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {D : ℝ} (hD : 1 ≤ D) (a : Fin 3) (j : ℕ) :
    xNorm μ j D (⇑(cproj a)) ≤ 3 := by
  refine xNorm_le fun ρ hρ n => ?_
  rcases n with _ | _ | n
  · rw [wgt_zero, ENNReal.ofReal_one, one_mul, Mn_zero_eq]
    exact cjNorm_cproj_le hμ0 hμ1 hρ.2.le a j
  · have hM : Mn μ 1 j (⇑(cproj a)) ρ ≤ 1 := Mn_le fun l hl => by
      obtain ⟨i, rfl⟩ : ∃ i, l = [i] := List.length_eq_one_iff.1 hl
      simp only [ddl_cons, ddl_nil, dd_cproj]
      exact cjNorm_const_le (abs_ite_le _) j
    have hw : wgt D 1 ρ ≤ 2 := by
      unfold wgt
      have h1 : 1 - ρ ≤ 1 / 2 := by linarith [hρ.1]
      have h2 : 0 ≤ 1 - ρ := by linarith [hρ.2]
      rw [div_le_iff₀ (by positivity)]
      norm_num
      nlinarith
    calc ENNReal.ofReal (wgt D 1 ρ) * Mn μ 1 j (⇑(cproj a)) ρ ≤ ENNReal.ofReal 2 * 1 :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hw) hM
      _ ≤ 3 := by rw [mul_one]; norm_num
  · have hM : Mn μ (n + 2) j (⇑(cproj a)) ρ = 0 := le_antisymm (Mn_le fun l hl => by
      rw [ddl_cproj_of_two_le a (by omega)]
      refine (cjNorm_le fun m _ => ?_)
      rcases List.eq_nil_or_concat m with h | ⟨m', k, h⟩
      · subst h; unfold c0N
        have h1 : supN (closedBall (0 : R3) ρ) (fun _ => (0 : ℝ)) = 0 :=
          le_antisymm (supN_le fun _ _ => by simp) zero_le
        have h2 : holN μ (closedBall (0 : R3) ρ) (fun _ => (0 : ℝ)) = 0 :=
          le_antisymm (holN_le fun _ _ _ _ _ => by simp) zero_le
        simp [h1, h2]
      · rw [ddl_const_of_ne_nil 0 (by simp [h])]
        unfold c0N
        have h1 : supN (closedBall (0 : R3) ρ) (fun _ => (0 : ℝ)) = 0 :=
          le_antisymm (supN_le fun _ _ => by simp) zero_le
        have h2 : holN μ (closedBall (0 : R3) ρ) (fun _ => (0 : ℝ)) = 0 :=
          le_antisymm (holN_le fun _ _ _ _ _ => by simp) zero_le
        simp [h1, h2]) zero_le
    rw [hM, mul_zero]; exact zero_le

end Coordinates

/-! ### The `D`-independent algebra bound -/

section Algebra

variable {μ : ℝ} {U S : Set R3}

theorem ddl_list_sum_on (hU : IsOpen U) {β : Type*} (L : List β) (h : β → R3 → ℝ)
    (hh : ∀ b ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (h b) U) :
    ∀ m : List (Fin 3), EqOn (ddl m (fun y => (L.map fun b => h b y).sum))
      (fun y => (L.map fun b => ddl m (h b) y).sum) U
  | [] => fun _ _ => rfl
  | i :: m => fun x hx => by
    rw [ddl_cons, dd_eqOn hU (ddl_list_sum_on hU L h hh m) i hx]
    exact dd_list_sum_at L (fun b => ddl m (h b))
      (fun b hb => differentiableAt_ddl hU (hh b hb) m hx) i

theorem cjNorm_list_sum_le (hU : IsOpen U) (hSU : S ⊆ U) {β : Type*} (L : List β)
    (h : β → R3 → ℝ) (hh : ∀ b ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (h b) U) (j : ℕ) :
    cjNorm μ j S (fun y => (L.map fun b => h b y).sum) ≤
      (L.map fun b => cjNorm μ j S (h b)).sum :=
  cjNorm_le fun m hm => by
    rw [c0N_congr fun x hx => ddl_list_sum_on hU L h hh m (hSU hx)]
    exact (c0N_list_sum_le L (fun b => ddl m (h b))).trans
      (List.sum_le_sum fun b _ => c0N_le_cjNorm hm)

theorem ofReal_list_sum {β : Type*} (L : List β) (f : β → ℝ) (hf : ∀ b ∈ L, 0 ≤ f b) :
    ENNReal.ofReal (L.map f).sum = (L.map fun b => ENNReal.ofReal (f b)).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (hf b (by simp)) (List.sum_nonneg fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact hf c (by simp [hc])), ih fun c hc => hf c (by simp [hc])]

theorem sum_inv_sq_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have key : 1 / ((n : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `Σ_{k ≤ n} (n+1)² / ((k+1)² (n-k+1)²) ≤ 8`. -/
theorem convolution_sum_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      ((n : ℝ) + 1) ^ 2 / (((k : ℝ) + 1) ^ 2 * (((n - k : ℕ) : ℝ) + 1) ^ 2) ≤ 8 := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n : ℝ) + 1) ^ 2 / (((k : ℝ) + 1) ^ 2 * (((n - k : ℕ) : ℝ) + 1) ^ 2) ≤
        2 * (1 / ((k : ℝ) + 1) ^ 2) + 2 * (1 / (((n - k : ℕ) : ℝ) + 1) ^ 2) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hkn]
    have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < ((n - k : ℕ) : ℝ) + 1 := by positivity
    have hab : (n : ℝ) + 1 ≤ ((k : ℝ) + 1) + (((n - k : ℕ) : ℝ) + 1) := by rw [hc]; linarith
    rw [div_le_iff₀ (by positivity)]
    have e : (2 * (1 / ((k : ℝ) + 1) ^ 2) + 2 * (1 / (((n - k : ℕ) : ℝ) + 1) ^ 2)) *
        (((k : ℝ) + 1) ^ 2 * (((n - k : ℕ) : ℝ) + 1) ^ 2) =
        2 * (((n - k : ℕ) : ℝ) + 1) ^ 2 + 2 * ((k : ℝ) + 1) ^ 2 := by
      field_simp
    rw [e]
    have h2 : ((n : ℝ) + 1) ^ 2 ≤ (((k : ℝ) + 1) + (((n - k : ℕ) : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hab 2
    nlinarith [sq_nonneg (((k : ℝ) + 1) - (((n - k : ℕ) : ℝ) + 1))]
  have hrefl := Finset.sum_range_reflect (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  calc _ ≤ ∑ k ∈ Finset.range (n + 1),
        (2 * (1 / ((k : ℝ) + 1) ^ 2) + 2 * (1 / (((n - k : ℕ) : ℝ) + 1) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) ^ 2 +
        2 * ∑ k ∈ Finset.range (n + 1), 1 / (((n - k : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 4 * ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) ^ 2 := by rw [hrefl]; ring
    _ ≤ 8 := by
        have := sum_inv_sq_le n
        have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith

/-- The weights match the Leibniz–Vandermonde coefficients:
`w_n · C(n,k) / (w_k w_{n-k}) = (n+1)² / ((k+1)² (n-k+1)²)`. -/
theorem wgt_choose_eq {D ρ : ℝ} (hD : 0 < D) (hρ : ρ < 1) {n k : ℕ} (hk : k ≤ n) :
    wgt D n ρ * ((n.choose k : ℝ) / (wgt D k ρ * wgt D (n - k) ρ)) =
      ((n : ℝ) + 1) ^ 2 / (((k : ℝ) + 1) ^ 2 * (((n - k : ℕ) : ℝ) + 1) ^ 2) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hc : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k) ! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hp : (1 - ρ) ^ n = (1 - ρ) ^ k * (1 - ρ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hDp : D ^ n = D ^ k * D ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  unfold wgt
  rw [hp, hDp, ← hc]
  have : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have : (0 : ℝ) < (n - k) ! := by exact_mod_cast Nat.factorial_pos (n - k)
  have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  field_simp

theorem cjNorm_ddl_le_of_xNorm {j : ℕ} {D ρ a : ℝ} {u : R3 → ℝ} (hD : 0 < D)
    (hρ : ρ ∈ Ico (1 / 2 : ℝ) 1) (hu : xNorm μ j D u ≤ ENNReal.ofReal a) (m : List (Fin 3)) :
    cjNorm μ j (closedBall 0 ρ) (ddl m u) ≤ ENNReal.ofReal (a / wgt D m.length ρ) := by
  have hw := wgt_pos (n := m.length) hD hρ.2
  have h1 := (le_xNorm (μ := μ) (j := j) (v := u) (D := D) hρ m.length).trans hu
  have h2 := cjNorm_le_Mn (μ := μ) (j := j) (v := u) (ρ := ρ) (l := m) rfl
  rw [ENNReal.ofReal_div_of_pos hw, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hw).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul' le_rfl h2).trans h1

/-- **Property (2)**: the algebra bound of `X_j(D)` with the `D`-independent constant
`8 · 2^j`: `‖u v‖_{j,D} ≤ 8 · 2^j ‖u‖_{j,D} ‖v‖_{j,D}`. -/
theorem xNorm_mul_le {D a b : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : R3 → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1)) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 1))
    {j : ℕ} (hua : xNorm μ j D u ≤ ENNReal.ofReal a) (hvb : xNorm μ j D v ≤ ENNReal.ofReal b) :
    xNorm μ j D (fun x => u x * v x) ≤ ENNReal.ofReal (8 * 2 ^ j * a * b) := by
  refine xNorm_le fun ρ hρ n => ?_
  have hS : closedBall (0 : R3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
  have hwp : ∀ k : ℕ, 0 < wgt D k ρ := fun k => wgt_pos hD hρ.2
  set ψw : ℕ → ℕ → ℝ := fun k k' => 2 ^ j * (a / wgt D k ρ) * (b / wgt D k' ρ) with hψ
  have hψ0 : ∀ k k', 0 ≤ ψw k k' := fun k k' => by
    have := hwp k; have := hwp k'; simp only [hψ]; positivity
  have hM : Mn μ n j (fun x => u x * v x) ρ ≤
      ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ψw k (n - k)) := by
    refine Mn_le fun l hl => ?_
    rw [cjNorm_congr isOpen_ball hS (ddl_mul_on isOpen_ball hu hv l)]
    refine (cjNorm_list_sum_le isOpen_ball hS (splits l)
      (fun p y => ddl p.1 u y * ddl p.2 v y)
      (fun p _ => (contDiffOn_ddl isOpen_ball hu p.1).mul (contDiffOn_ddl isOpen_ball hv p.2))
      j).trans ?_
    have hterm : ∀ p ∈ splits l, cjNorm μ j (closedBall 0 ρ)
        (fun y => ddl p.1 u y * ddl p.2 v y) ≤ ENNReal.ofReal (ψw p.1.length p.2.length) := by
      intro p _
      refine (cjNorm_mul_le isOpen_ball hS (contDiffOn_ddl isOpen_ball hu p.1)
        (contDiffOn_ddl isOpen_ball hv p.2) j).trans ?_
      have e : ENNReal.ofReal (ψw p.1.length p.2.length) = 2 ^ j *
          (ENNReal.ofReal (a / wgt D p.1.length ρ) * ENNReal.ofReal (b / wgt D p.2.length ρ)) := by
        have := hwp p.1.length; have := hwp p.2.length
        simp only [hψ]
        rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rw [e]
      exact mul_le_mul' le_rfl (mul_le_mul' (cjNorm_ddl_le_of_xNorm hD hρ hua p.1)
        (cjNorm_ddl_le_of_xNorm hD hρ hvb p.2))
    refine (List.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← ofReal_list_sum _ _ fun p _ => hψ0 _ _, sum_splits_eq ψw l, hl]
  refine (mul_le_mul' le_rfl hM).trans ?_
  rw [← ENNReal.ofReal_mul (wgt_nonneg hD.le hρ.2.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : wgt D n ρ * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ψw k (n - k) =
      2 ^ j * a * b * ∑ k ∈ Finset.range (n + 1),
        ((n : ℝ) + 1) ^ 2 / (((k : ℝ) + 1) ^ 2 * (((n - k : ℕ) : ℝ) + 1) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← wgt_choose_eq hD hρ.2 hkn]
    have := hwp k; have := hwp (n - k)
    simp only [hψ]
    field_simp
  rw [e]
  have h8 := convolution_sum_le n
  have : 0 ≤ 2 ^ j * a * b := by positivity
  calc 2 ^ j * a * b * _ ≤ 2 ^ j * a * b * 8 := mul_le_mul_of_nonneg_left h8 this
    _ = 8 * 2 ^ j * a * b := by ring

end Algebra

/-! ### Weight bounds -/

section Weights

/-- `(1 + 1/(2n+1))ⁿ ≤ √e`. -/
theorem one_add_inv_pow_le (n : ℕ) :
    (1 + 1 / (2 * (n : ℝ) + 1)) ^ n ≤ Real.exp (1 / 2) := by
  have h := Real.add_one_le_exp (1 / (2 * (n : ℝ) + 1))
  calc (1 + 1 / (2 * (n : ℝ) + 1)) ^ n ≤ Real.exp (1 / (2 * (n : ℝ) + 1)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = Real.exp (n * (1 / (2 * (n : ℝ) + 1))) := (Real.exp_nat_mul _ n).symm
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)

theorem exp_half_eq_sqrt : Real.exp (1 / 2) = √(Real.exp 1) := Real.exp_half 1

/-- `2(n+1)³/(D n³) ≤ 16/D` for `n ≥ 1`. -/
theorem weight_ratio_le {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n) :
    2 * ((n : ℝ) + 1) ^ 3 / (D * (n : ℝ) ^ 3) ≤ 16 / D := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hD]
  have : ((n : ℝ) + 1) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
    have : (n : ℝ) + 1 ≤ 2 * n := by linarith
    calc ((n : ℝ) + 1) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * (n : ℝ) ^ 3 := by ring
  nlinarith [pow_pos (by linarith : (0 : ℝ) < n) 3]

/-- The nested-ball step size `h = (1-ρ)/(2N+2)` at derivative order `N`. -/
noncomputable def hstep (N : ℕ) (ρ : ℝ) : ℝ := (1 - ρ) / (2 * (N : ℝ) + 2)

theorem hstep_pos {N : ℕ} {ρ : ℝ} (hρ : ρ < 1) : 0 < hstep N ρ := by
  unfold hstep; have : 0 < 1 - ρ := by linarith
  positivity

theorem hstep_le_one {N : ℕ} {ρ : ℝ} (hρ : ρ ∈ Ico (1 / 2 : ℝ) 1) : hstep N ρ ≤ 1 := by
  unfold hstep
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ N := N.cast_nonneg
  linarith [hρ.1]

theorem add_hstep_mem {N : ℕ} {ρ : ℝ} (hρ : ρ ∈ Ico (1 / 2 : ℝ) 1) :
    ρ + hstep N ρ ∈ Ico (1 / 2 : ℝ) 1 := by
  have hp := hstep_pos (N := N) hρ.2
  refine ⟨by linarith [hρ.1], ?_⟩
  unfold hstep
  have h1 : 0 < 1 - ρ := by linarith [hρ.2]
  have h2 : (1 - ρ) / (2 * (N : ℝ) + 2) < 1 - ρ := by
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith
  linarith

theorem one_sub_eq_hstep {N : ℕ} {ρ : ℝ} :
    1 - ρ = (1 + 1 / (2 * (N : ℝ) + 1)) * (1 - (ρ + hstep N ρ)) := by
  unfold hstep
  field_simp
  ring

/-- **Weight bounds**: with `h = (1-ρ)/(2(n+1)+2)`,
`w_{n+1}(ρ) ≤ √e · w_{n+1}(ρ+h)` and `w_{n+1}(ρ) h⁻¹ ≤ (16 √e / D) · w_n(ρ+h)`. -/
theorem wgt_step {D ρ : ℝ} (hD : 0 < D) (hρ : ρ < 1) (n : ℕ) :
    wgt D (n + 1) ρ ≤ Real.exp (1 / 2) * wgt D (n + 1) (ρ + hstep (n + 1) ρ) ∧
      wgt D (n + 1) ρ * (hstep (n + 1) ρ)⁻¹ ≤
        16 * Real.exp (1 / 2) / D * wgt D n (ρ + hstep (n + 1) ρ) := by
  set h := hstep (n + 1) ρ with hhdef
  set q : ℝ := 1 + 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) with hqdef
  set t := 1 - (ρ + h) with htdef
  have hq1 : 1 ≤ q := by
    have : (0 : ℝ) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [hqdef]; linarith
  have hqe : q ^ (n + 1) ≤ Real.exp (1 / 2) := one_add_inv_pow_le (n + 1)
  have hqe' : q ^ n ≤ Real.exp (1 / 2) :=
    (pow_le_pow_right₀ hq1 (Nat.le_succ n)).trans hqe
  have hkey : 1 - ρ = q * t := one_sub_eq_hstep
  have hhp := hstep_pos (N := n + 1) hρ
  have hρh : ρ + h < 1 := by
    have h2 : h < 1 - ρ := by
      rw [hhdef]; unfold hstep
      rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [show 0 < 1 - ρ by linarith]
    linarith
  have ht : 0 < t := by rw [htdef]; linarith
  have hq0 : 0 < q := by linarith
  have hfac : ((n + 1) ! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have he : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  have hnf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  constructor
  · have e : wgt D (n + 1) ρ = q ^ (n + 1) * wgt D (n + 1) (ρ + h) := by
      unfold wgt; rw [hkey, mul_pow]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hqe (wgt_nonneg hD.le hρh.le)
  · have hinv : h⁻¹ = (2 * ((n : ℝ) + 1) + 2) / (q * t) := by
      rw [hhdef]; unfold hstep; rw [hkey]; push_cast; rw [inv_div]
    have e : wgt D (n + 1) ρ * h⁻¹ =
        (2 * ((n : ℝ) + 2) ^ 3 * q ^ n / (D * ((n : ℝ) + 1) ^ 3)) * wgt D n (ρ + h) := by
      unfold wgt
      rw [hinv, hkey, hfac, ← htdef]
      push_cast
      field_simp
      ring_nf
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (wgt_nonneg hD.le hρh.le)
    have hr := weight_ratio_le hD (n := n + 1) (by omega)
    push_cast at hr
    have e2 : 2 * ((n : ℝ) + 2) ^ 3 * q ^ n / (D * ((n : ℝ) + 1) ^ 3) =
        2 * ((n : ℝ) + 1 + 1) ^ 3 / (D * ((n : ℝ) + 1) ^ 3) * q ^ n := by ring
    rw [e2]
    calc 2 * ((n : ℝ) + 1 + 1) ^ 3 / (D * ((n : ℝ) + 1) ^ 3) * q ^ n ≤
          16 / D * Real.exp (1 / 2) :=
          mul_le_mul hr hqe' (by positivity) (by positivity)
      _ = 16 * Real.exp (1 / 2) / D := by ring

end Weights

/-! ### The nested-ball step -/

section NestedStep

variable {μ : ℝ}

theorem holderOn_of_local_sup {H M δ : ℝ} {S : Set R3} {u : R3 → ℝ} (hμ0 : 0 ≤ μ) (hδ : 0 < δ)
    (hH : 0 ≤ H) (hM : ∀ x ∈ S, |u x| ≤ M)
    (hloc : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → |u x - u y| ≤ H * dist x y ^ μ) :
    HolderOn μ (H + 2 * M * δ ^ (-μ)) S u := by
  intro x hx y hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have hd : 0 ≤ dist x y ^ μ := Real.rpow_nonneg dist_nonneg _
  by_cases hxy : dist x y < δ
  · have h1 := hloc x hx y hy hxy
    have : 0 ≤ 2 * M * δ ^ (-μ) * dist x y ^ μ := by positivity
    nlinarith
  · rw [not_lt] at hxy
    have h1 : |u x - u y| ≤ 2 * M := by
      rw [abs_le]; constructor <;> linarith [abs_le.1 (hM x hx), abs_le.1 (hM y hy)]
    have h2 : 1 ≤ δ ^ (-μ) * dist x y ^ μ := by
      rw [Real.rpow_neg hδ.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hδ _)]
      exact Real.rpow_le_rpow hδ.le hxy hμ0
    have : 0 ≤ H * dist x y ^ μ := by positivity
    nlinarith

theorem Mn_congr {n j : ℕ} {ρ : ℝ} (hρ : ρ < 1) {f g : R3 → ℝ} (h : EqOn f g (ball 0 1)) :
    Mn μ n j f ρ = Mn μ n j g ρ := by
  unfold Mn
  exact iSup_congr fun l => iSup_congr fun _ =>
    cjNorm_congr isOpen_ball (closedBall_subset_ball hρ) (ddl_eqOn isOpen_ball h l)

theorem c0N_data {S : Set R3} {u : R3 → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (h : c0N μ S u ≤ ENNReal.ofReal p) :
    (∀ x ∈ S, |u x| ≤ p) ∧ HolderOn μ p S u :=
  ⟨fun _ hx => abs_le_of_supN_le hx hp (supN_le_c0N.trans h),
    holder_of_holN_le hp (holN_le_c0N.trans h)⟩

theorem mem_closedBall_of_ball {x₀ y : R3} {ρ h : ℝ} (hx₀ : x₀ ∈ closedBall (0 : R3) ρ)
    (hy : y ∈ ball x₀ h) : y ∈ closedBall (0 : R3) (ρ + h) := by
  rw [mem_closedBall_zero_iff] at hx₀ ⊢
  rw [mem_ball] at hy
  have := norm_le_norm_add_norm_sub' y x₀
  rw [← dist_eq_norm] at this
  linarith

/-- **The nested-ball step** (`M_{n,2}(v,ρ) ≤ C(M_{n,0}(Δv,ρ+h) + h⁻¹ M_{n-1,2}(v,ρ+h))`), derived
from the scaled interior Schauder estimate on every ball `B(x₀, h)`, `x₀ ∈ B̄_ρ`. -/
theorem Mn_two_le (hμ0 : 0 < μ) (hμ1 : μ < 1) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ v : R3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 1) → ∀ (n : ℕ) (ρ h : ℝ),
      0 < h → h ≤ 1 → ρ + h < 1 →
      Mn μ (n + 1) 2 v ρ ≤ ENNReal.ofReal C *
        (Mn μ (n + 1) 0 (lapl v) (ρ + h) + ENNReal.ofReal h⁻¹ * Mn μ n 2 v (ρ + h)) := by
  obtain ⟨C₁, hC₁, hint⟩ := interior_schauder hμ0 hμ1
  refine ⟨max 1 (6 * C₁), le_max_left _ _, ?_⟩
  intro v hv n ρ h hh hh1 hρh
  set C := max 1 (6 * C₁) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC6 : 6 * C₁ ≤ C := le_max_right _ _
  set P := Mn μ n 2 v (ρ + h) with hPdef
  set R := Mn μ (n + 1) 0 (lapl v) (ρ + h) with hRdef
  have hCne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hhne : ENNReal.ofReal h⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hh)).ne'
  by_cases hP : P = ⊤
  · rw [hP, ENNReal.mul_top hhne, add_top, ENNReal.mul_top hCne]; exact le_top
  by_cases hR : R = ⊤
  · rw [hR, top_add, ENNReal.mul_top hCne]; exact le_top
  set p := P.toReal with hpdef
  set r := R.toReal with hrdef
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hPp : P = ENNReal.ofReal p := (ENNReal.ofReal_toReal hP).symm
  have hRr : R = ENNReal.ofReal r := (ENNReal.ofReal_toReal hR).symm
  have hhinv : 1 ≤ h⁻¹ := one_le_inv₀ hh |>.2 hh1
  have hRHS : ENNReal.ofReal C * (R + ENNReal.ofReal h⁻¹ * P) =
      ENNReal.ofReal (C * (r + h⁻¹ * p)) := by
    rw [hPp, hRr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hr0 (by positivity),
      ← ENNReal.ofReal_mul (by linarith)]
  rw [hRHS]
  have hB1 : IsOpen (ball (0 : R3) 1) := isOpen_ball
  have hT : closedBall (0 : R3) (ρ + h) ⊆ ball 0 1 := closedBall_subset_ball hρh
  have hρ1 : ρ < 1 := by linarith
  have hS : closedBall (0 : R3) ρ ⊆ closedBall 0 (ρ + h) :=
    closedBall_subset_closedBall (by linarith)
  have hpC : p ≤ C * (r + h⁻¹ * p) := by
    have : p ≤ h⁻¹ * p := le_mul_of_one_le_left hp0 hhinv
    nlinarith
  refine Mn_le fun l hl => ?_
  obtain ⟨a, β', rfl⟩ : ∃ a β', l = a :: β' := by
    cases l with
    | nil => simp at hl
    | cons a β' => exact ⟨a, β', rfl⟩
  have hβ' : β'.length = n := by simpa using hl
  set g := ddl β' v with hgdef
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (ball 0 1) := contDiffOn_ddl hB1 hv β'
  have hcj : cjNorm μ 2 (closedBall 0 (ρ + h)) g ≤ ENNReal.ofReal p := hPp ▸ cjNorm_le_Mn hβ'
  have hdata : ∀ m : List (Fin 3), m.length ≤ 2 →
      (∀ x ∈ closedBall (0 : R3) (ρ + h), |ddl m g x| ≤ p) ∧
        HolderOn μ p (closedBall 0 (ρ + h)) (ddl m g) := fun m hm =>
    c0N_data hp0 ((c0N_le_cjNorm hm).trans hcj)
  have hlap : (∀ x ∈ closedBall (0 : R3) (ρ + h), |ddl (a :: β') (lapl v) x| ≤ r) ∧
      HolderOn μ r (closedBall 0 (ρ + h)) (ddl (a :: β') (lapl v)) :=
    c0N_data hr0 (c0N_le_cjNorm_zero.trans (hRr ▸ cjNorm_le_Mn hl))
  set w := dd a g with hwdef
  have hwdd : ddl (a :: β') v = w := rfl
  rw [hwdd]
  refine cjNorm_le fun m hm => ?_
  rcases Nat.lt_or_ge m.length 2 with hm1 | hm2
  · -- orders at most one are second-order derivatives of `∂^{β'} v`
    rw [hwdef, ← ddl_concat_eq]
    refine (c0N_mono hS).trans (((c0N_le_cjNorm (by simp; omega)).trans hcj).trans ?_)
    exact ENNReal.ofReal_le_ofReal hpC
  · -- second derivatives: the interior Schauder estimate
    obtain ⟨i, k, rfl⟩ : ∃ i k, m = [i, k] := by
      match m, hm, hm2 with
      | [i, k], _, _ => exact ⟨i, k, rfl⟩
    have hball : ∀ x₀ ∈ closedBall (0 : R3) ρ, ball x₀ h ⊆ closedBall 0 (ρ + h) :=
      fun x₀ hx₀ y hy => mem_closedBall_of_ball hx₀ hy
    have hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1) := contDiffOn_dd hB1 hg a
    have hloc : ∀ x₀ ∈ closedBall (0 : R3) ρ,
        HolderOn μ (C₁ * (p / h + r)) (ball x₀ (h / 2)) (dd i (dd k w)) ∧
          ∀ x ∈ ball x₀ (h / 2), |dd i (dd k w) x| ≤ C₁ * h ^ μ * (p / h + r) := by
      intro x₀ hx₀
      refine hint w x₀ h p r hh hp0 hr0 (hw.mono ((hball x₀ hx₀).trans hT)) (fun i' => ?_) ?_ i k
      · have := (hdata [i', a] (by simp)).2
        exact this.weaken (hball x₀ hx₀) le_rfl
      · have heq : EqOn (ddl (a :: β') (lapl v)) (lapl w) (ball 0 1) := fun x hx =>
          ddl_lapl_on hB1 hv (a :: β') hx
        exact (hlap.2.weaken (hball x₀ hx₀) le_rfl).congr fun x hx =>
          heq ((hball x₀ hx₀).trans hT hx)
    set Q := p / h + r with hQdef
    have hQ0 : 0 ≤ Q := by positivity
    have hhμ : h ^ μ ≤ 1 := Real.rpow_le_one hh.le hh1 hμ0.le
    have hhμ0 : 0 < h ^ μ := Real.rpow_pos_of_pos hh μ
    have hsup : ∀ x ∈ closedBall (0 : R3) ρ, |dd i (dd k w) x| ≤ C₁ * h ^ μ * Q := fun x hx =>
      (hloc x hx).2 x (mem_ball_self (by linarith))
    have hhol := holderOn_of_local_sup (H := C₁ * Q) (δ := h / 2) hμ0.le (by linarith)
      (by positivity) hsup (fun x hx y hy hxy => by
        have := (hloc x hx).1 x (mem_ball_self (by linarith)) y
          (by rw [mem_ball, dist_comm]; exact hxy)
        exact this)
    have h2μ : h ^ μ * (h / 2) ^ (-μ) ≤ 2 := by
      rw [Real.rpow_neg (by linarith), Real.div_rpow hh.le zero_le_two, inv_div,
        mul_div_assoc', mul_comm, mul_div_assoc, div_self hhμ0.ne', mul_one]
      calc (2 : ℝ) ^ μ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hμ1.le
        _ = 2 := Real.rpow_one 2
    have hholC : C₁ * Q + 2 * (C₁ * h ^ μ * Q) * (h / 2) ^ (-μ) ≤ 5 * (C₁ * Q) := by
      have e : 2 * (C₁ * h ^ μ * Q) * (h / 2) ^ (-μ) = 2 * (C₁ * Q) * (h ^ μ * (h / 2) ^ (-μ)) := by
        ring
      rw [e]
      have : 0 ≤ C₁ * Q := by positivity
      nlinarith
    have hfin : C₁ * Q + 5 * (C₁ * Q) ≤ C * (r + h⁻¹ * p) := by
      have e : C₁ * Q + 5 * (C₁ * Q) = 6 * C₁ * (r + h⁻¹ * p) := by rw [hQdef]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hC6 (by positivity)
    simp only [ddl_cons, ddl_nil]
    unfold c0N
    calc supN (closedBall 0 ρ) (dd i (dd k w)) + holN μ (closedBall 0 ρ) (dd i (dd k w))
        ≤ ENNReal.ofReal (C₁ * Q) + ENNReal.ofReal (5 * (C₁ * Q)) :=
          add_le_add (supN_le_ofReal fun x hx => (hsup x hx).trans (by
            have : 0 ≤ C₁ * Q := by positivity
            nlinarith))
            ((holN_le_of_holder hhol).trans (ENNReal.ofReal_le_ofReal hholC))
      _ = ENNReal.ofReal (C₁ * Q + 5 * (C₁ * Q)) := (ENNReal.ofReal_add (by positivity)
          (by positivity)).symm
      _ ≤ ENNReal.ofReal (C * (r + h⁻¹ * p)) := ENNReal.ofReal_le_ofReal hfin

end NestedStep

/-! ### The Dirichlet solver and the a priori estimate in `X₂(D)` -/

section Dirichlet

variable {μ : ℝ}

theorem xNorm_congr {j : ℕ} {D : ℝ} {f g : R3 → ℝ} (h : EqOn f g (ball 0 1)) :
    xNorm μ j D f = xNorm μ j D g := by
  unfold xNorm
  exact iSup_congr fun ρ => iSup_congr fun hρ => iSup_congr fun n => by rw [Mn_congr hρ.2 h]

/-- **A priori estimate in `X₂(D)`**: for `D ≥ D₀` (depending only on Schauder constants),
`‖P(f, b)‖_{2,D} ≤ C₂ (‖b‖ + ‖f‖_{0,D})`; here `C₂ = 2 (C₀ + C √e)`, i.e. the paper's
`2 C₀` with `C₀` enlarged by the interior constant. -/
theorem xNorm_apriori (hμ0 : 0 < μ) (hμ1 : μ < 1) (S : DirichletSchauderB1 μ) :
    ∃ D₀ C₂ : ℝ, 1 ≤ D₀ ∧ 0 < C₂ ∧ ∀ D, D₀ ≤ D → ∀ f b, ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1) →
      cjNorm μ 0 (ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
      xNorm μ 2 D (S.sol f b) ≤ ENNReal.ofReal C₂ * (traceNorm μ b + xNorm μ 0 D f) := by
  obtain ⟨C, hC1, hstepC⟩ := Mn_two_le hμ0 hμ1
  set e := Real.exp (1 / 2) with he
  have he0 : 0 < e := Real.exp_pos _
  have hC₀ := S.one_le_C₀
  refine ⟨32 * C * e + 1, 2 * (S.C₀ + C * e), by nlinarith, by positivity, ?_⟩
  intro D hD f b hf hff hb
  have hD0 : 0 < D := by nlinarith
  set v := S.sol f b with hvdef
  have hv := S.smooth f b hff hb hf
  set F := xNorm μ 0 D f with hFdef
  set K := ENNReal.ofReal (2 * (S.C₀ + C * e)) * (traceNorm μ b + F) with hKdef
  have hhalf : ENNReal.ofReal (C * e) * F ≤ ENNReal.ofReal (1 / 2) * K := by
    rw [hKdef, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_add_self
  have hsmall : ENNReal.ofReal (16 * C * e / D) ≤ ENNReal.ofReal (1 / 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hD0]; nlinarith
  have claim : ∀ n : ℕ, ∀ ρ ∈ Ico (1 / 2 : ℝ) 1,
      ENNReal.ofReal (wgt D n ρ) * Mn μ n 2 v ρ ≤ K := by
    intro n
    induction n with
    | zero =>
      intro ρ hρ
      rw [wgt_zero, ENNReal.ofReal_one, one_mul, Mn_zero_eq]
      refine (cjNorm_mono 2 (closedBall_subset_ball hρ.2)).trans ((S.schauder f b hff hb).trans ?_)
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) (add_le_add le_rfl ?_)
      exact cjNorm_ball_le_xNorm
    | succ n ih =>
      intro ρ hρ
      set h := hstep (n + 1) ρ with hhdef
      have hρ' := add_hstep_mem (N := n + 1) hρ
      obtain ⟨hw1, hw2⟩ := wgt_step hD0 hρ.2 n
      have hs := hstepC v hv n ρ h (hstep_pos hρ.2) (hstep_le_one hρ) hρ'.2
      rw [Mn_congr hρ'.2 (S.solves f b hff hb).lapl_eq] at hs
      set Mf := Mn μ (n + 1) 0 f (ρ + h)
      set Mv := Mn μ n 2 v (ρ + h)
      have hF1 : ENNReal.ofReal (wgt D (n + 1) (ρ + h)) * Mf ≤ F := le_xNorm hρ' (n + 1)
      have hK1 : ENNReal.ofReal (wgt D n (ρ + h)) * Mv ≤ K := ih (ρ + h) hρ'
      have hw0 : 0 ≤ wgt D (n + 1) ρ := wgt_nonneg hD0.le hρ.2.le
      have hh0 : 0 ≤ h⁻¹ := inv_nonneg.2 (hstep_pos hρ.2).le
      have hC0 : 0 ≤ C := by linarith
      calc ENNReal.ofReal (wgt D (n + 1) ρ) * Mn μ (n + 1) 2 v ρ
          ≤ ENNReal.ofReal (wgt D (n + 1) ρ) *
              (ENNReal.ofReal C * (Mf + ENNReal.ofReal h⁻¹ * Mv)) := mul_le_mul' le_rfl hs
        _ = ENNReal.ofReal (C * wgt D (n + 1) ρ) * Mf +
              ENNReal.ofReal (C * (wgt D (n + 1) ρ * h⁻¹)) * Mv := by
            rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_mul hC0, ENNReal.ofReal_mul hw0]
            ring
        _ ≤ ENNReal.ofReal (C * (e * wgt D (n + 1) (ρ + h))) * Mf +
              ENNReal.ofReal (C * (16 * e / D * wgt D n (ρ + h))) * Mv := by
            gcongr
        _ = ENNReal.ofReal (C * e) * (ENNReal.ofReal (wgt D (n + 1) (ρ + h)) * Mf) +
              ENNReal.ofReal (16 * C * e / D) * (ENNReal.ofReal (wgt D n (ρ + h)) * Mv) := by
            have e1 : C * (e * wgt D (n + 1) (ρ + h)) = (C * e) * wgt D (n + 1) (ρ + h) := by
              ring
            have e2 : C * (16 * e / D * wgt D n (ρ + h)) = (16 * C * e / D) * wgt D n (ρ + h) := by
              ring
            rw [e1, e2, ENNReal.ofReal_mul (p := C * e) (by positivity),
              ENNReal.ofReal_mul (p := 16 * C * e / D) (by positivity)]
            ring
        _ ≤ ENNReal.ofReal (C * e) * F + ENNReal.ofReal (16 * C * e / D) * K :=
            add_le_add (mul_le_mul' le_rfl hF1) (mul_le_mul' le_rfl hK1)
        _ ≤ ENNReal.ofReal (1 / 2) * K + ENNReal.ofReal (1 / 2) * K :=
            add_le_add hhalf (mul_le_mul' hsmall le_rfl)
        _ = K := by
            rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
  exact xNorm_le fun ρ hρ n => claim n ρ hρ

end Dirichlet

/-! ### Completeness of `X_j(D)` -/

section Completeness

variable {μ : ℝ}

/-- `C^{0,μ}` bounds pass to pointwise limits (with a factor `2`). -/
theorem c0N_le_of_tendsto {S : Set R3} {f : ℕ → R3 → ℝ} {g : R3 → ℝ}
    (hlim : ∀ x ∈ S, Tendsto (fun k => f k x) atTop (𝓝 (g x))) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᶠ k in atTop, c0N μ S (f k) ≤ ENNReal.ofReal c) :
    c0N μ S g ≤ ENNReal.ofReal (2 * c) := by
  have h1 : supN S g ≤ ENNReal.ofReal c := supN_le_ofReal fun x hx => by
    refine le_of_tendsto ((continuous_abs.tendsto _).comp (hlim x hx)) ?_
    filter_upwards [hb] with k hk
    exact abs_le_of_supN_le hx hc (supN_le_c0N.trans hk)
  have h2 : holN μ S g ≤ ENNReal.ofReal c := holN_le fun x hx y hy hxy => by
    refine ENNReal.ofReal_le_ofReal (le_of_tendsto
      ((((hlim x hx).sub (hlim y hy)).abs).div_const _) ?_)
    filter_upwards [hb] with k hk
    have hd : 0 < dist x y ^ μ := Real.rpow_pos_of_pos (dist_pos.2 hxy) _
    rw [div_le_iff₀ hd]
    exact holder_of_holN_le hc (holN_le_c0N.trans hk) x hx y hy
  unfold c0N
  calc supN S g + holN μ S g ≤ ENNReal.ofReal c + ENNReal.ofReal c := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * c) := by rw [← ENNReal.ofReal_add hc hc]; ring_nf

theorem cjNorm_le_of_tendsto {S : Set R3} {j : ℕ} {f : ℕ → R3 → ℝ} {g : R3 → ℝ}
    (hlim : ∀ m : List (Fin 3), m.length ≤ j → ∀ x ∈ S,
      Tendsto (fun k => ddl m (f k) x) atTop (𝓝 (ddl m g x))) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᶠ k in atTop, cjNorm μ j S (f k) ≤ ENNReal.ofReal c) :
    cjNorm μ j S g ≤ ENNReal.ofReal (2 * c) :=
  cjNorm_le fun m hm => c0N_le_of_tendsto (hlim m hm) hc
    (hb.mono fun _ hk => (c0N_le_cjNorm hm).trans hk)

/-- The Cauchy bound behind completeness: `|∂_q (u_k - u_m)| ≤ ε / w_{|q|}(ρ)` on `B̄_ρ`. -/
theorem abs_ddl_sub_le {j : ℕ} {D ρ ε : ℝ} (hD : 0 < D) (hρ : ρ ∈ Ico (1 / 2 : ℝ) 1)
    (hε : 0 ≤ ε) {u w : R3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1))
    (h : xNorm μ j D (fun x => u x - w x) ≤ ENNReal.ofReal ε) (q : List (Fin 3)) {y : R3}
    (hy : y ∈ closedBall (0 : R3) ρ) :
    |ddl q u y - ddl q w y| ≤ ε / wgt D q.length ρ := by
  have hwp := wgt_pos (n := q.length) hD hρ.2
  have h1 := cjNorm_ddl_le_of_xNorm hD hρ h q
  have h2 : supN (closedBall (0 : R3) ρ) (ddl q (fun x => u x - w x)) ≤
      ENNReal.ofReal (ε / wgt D q.length ρ) :=
    supN_le_c0N.trans (c0N_le_cjNorm_zero.trans ((cjNorm_mono_j (Nat.zero_le j)).trans h1))
  have h3 := abs_le_of_supN_le hy (by positivity) h2
  rwa [ddl_sub_on isOpen_ball hu hw q (closedBall_subset_ball hρ.2 hy)] at h3

/-- **Property (1), completeness of `X_j(D)`**: a sequence of smooth functions which is Cauchy in
`‖·‖_{j,D}` (with rate `ε N → 0`) converges in `‖·‖_{j,D}` to a smooth limit. -/
theorem xNorm_complete {j : ℕ} {D : ℝ} (hD : 0 < D) {u : ℕ → R3 → ℝ}
    (hu : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) (ball 0 1)) {ε : ℕ → ℝ} (hε0 : ∀ N, 0 ≤ ε N)
    (hε : Tendsto ε atTop (𝓝 0))
    (hcauchy : ∀ N k m, N ≤ k → N ≤ m → xNorm μ j D (fun x => u k x - u m x) ≤ ENNReal.ofReal (ε N)) :
    ∃ v : R3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 1) ∧
      ∀ N k, N ≤ k → xNorm μ j D (fun x => u k x - v x) ≤ ENNReal.ofReal (2 * ε N) := by
  -- a radius adapted to each point of the ball
  have hrad : ∀ x ∈ ball (0 : R3) 1, max (1 / 2 : ℝ) ((1 + ‖x‖) / 2) ∈ Ico (1 / 2 : ℝ) 1 ∧
      x ∈ ball (0 : R3) (max (1 / 2 : ℝ) ((1 + ‖x‖) / 2)) := fun x hx => by
    have hx' := mem_ball_zero_iff.1 hx
    refine ⟨⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩, ?_⟩
    rw [mem_ball_zero_iff]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  -- pointwise Cauchy bounds
  have hC : ∀ q : List (Fin 3), ∀ ρ ∈ Ico (1 / 2 : ℝ) 1, ∀ y ∈ closedBall (0 : R3) ρ,
      ∀ N k m, N ≤ k → N ≤ m →
        |ddl q (u k) y - ddl q (u m) y| ≤ ε N / wgt D q.length ρ :=
    fun q ρ hρ y hy N k m hk hm =>
      abs_ddl_sub_le hD hρ (hε0 N) (hu k) (hu m) (hcauchy N k m hk hm) q hy
  have hsmall : ∀ q : List (Fin 3), ∀ ρ ∈ Ico (1 / 2 : ℝ) 1, ∀ η > 0, ∃ N,
      ε N / wgt D q.length ρ < η := fun q ρ hρ η hη => by
    have hwp := wgt_pos (n := q.length) hD hρ.2
    have h0 : 0 / wgt D q.length ρ < η := by rw [zero_div]; exact hη
    obtain ⟨N, hN⟩ := ((hε.div_const (wgt D q.length ρ)).eventually (Iio_mem_nhds h0)).exists
    exact ⟨N, hN⟩
  -- the limits
  have hcs : ∀ q : List (Fin 3), ∀ y ∈ ball (0 : R3) 1, CauchySeq fun k => ddl q (u k) y := by
    intro q y hy
    obtain ⟨hρ, hyρ⟩ := hrad y hy
    rw [Metric.cauchySeq_iff']
    intro η hη
    obtain ⟨N, hN⟩ := hsmall q _ hρ η hη
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    exact (hC q _ hρ y (ball_subset_closedBall hyρ) N k N hk le_rfl).trans_lt hN
  set G : List (Fin 3) → R3 → ℝ := fun q y => limUnder atTop fun k => ddl q (u k) y with hG
  have hGlim : ∀ q, ∀ y ∈ ball (0 : R3) 1, Tendsto (fun k => ddl q (u k) y) atTop (𝓝 (G q y)) :=
    fun q y hy => (hcs q y hy).tendsto_limUnder
  have hGbd : ∀ q : List (Fin 3), ∀ ρ ∈ Ico (1 / 2 : ℝ) 1, ∀ y ∈ closedBall (0 : R3) ρ,
      ∀ N k, N ≤ k → |ddl q (u k) y - G q y| ≤ ε N / wgt D q.length ρ := by
    intro q ρ hρ y hy N k hk
    have hy1 : y ∈ ball (0 : R3) 1 := closedBall_subset_ball hρ.2 hy
    refine le_of_tendsto ((continuous_abs.tendsto _).comp
      (tendsto_const_nhds.sub (hGlim q y hy1))) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hC q ρ hρ y hy N k m hk hm
  have hloc : ∀ q, TendstoLocallyUniformlyOn (fun k => ddl q (u k)) (G q) atTop (ball 0 1) := by
    intro q
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη x hx
    obtain ⟨hρ, hxρ⟩ := hrad x hx
    refine ⟨closedBall 0 (max (1 / 2 : ℝ) ((1 + ‖x‖) / 2)), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hxρ) ball_subset_closedBall), ?_⟩
    obtain ⟨N, hN⟩ := hsmall q _ hρ η hη
    filter_upwards [eventually_ge_atTop N] with k hk y hy
    rw [dist_comm, Real.dist_eq]
    exact (hGbd q _ hρ y hy N k hk).trans_lt hN
  obtain ⟨hGs, hGd⟩ := smooth_limit isOpen_ball hu G hloc
  refine ⟨G [], hGs [], fun N k hk => xNorm_le fun ρ hρ n => ?_⟩
  have hwp := wgt_pos (n := n) hD hρ.2
  have hS : closedBall (0 : R3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
  have hM : Mn μ n j (fun x => u k x - G [] x) ρ ≤ ENNReal.ofReal (2 * (ε N / wgt D n ρ)) := by
    refine Mn_le fun l hl => ?_
    refine cjNorm_le_of_tendsto (f := fun m => ddl l (fun x => u k x - u m x))
      (fun m _ x hx => ?_) (div_nonneg (hε0 N) hwp.le) ?_
    · -- pointwise convergence of every derivative
      have hx1 := hS hx
      have e1 : ∀ m', ddl m (ddl l (fun x => u k x - u m' x)) x =
          ddl (m ++ l) (u k) x - ddl (m ++ l) (u m') x := fun m' => by
        rw [← ddl_append]; exact ddl_sub_on isOpen_ball (hu k) (hu m') _ hx1
      have e2 : ddl m (ddl l (fun x => u k x - G [] x)) x =
          ddl (m ++ l) (u k) x - G (m ++ l) x := by
        rw [← ddl_append, ddl_sub_on isOpen_ball (hu k) (hGs []) _ hx1]
        beta_reduce
        rw [hGd (m ++ l) hx1]
      simp only [e1, e2]
      exact tendsto_const_nhds.sub (hGlim (m ++ l) x hx1)
    · filter_upwards [eventually_ge_atTop N] with m hm
      have := cjNorm_ddl_le_of_xNorm hD hρ (hcauchy N k m hk hm) l
      rwa [hl] at this
  calc ENNReal.ofReal (wgt D n ρ) * Mn μ n j (fun x => u k x - G [] x) ρ
      ≤ ENNReal.ofReal (wgt D n ρ) * ENNReal.ofReal (2 * (ε N / wgt D n ρ)) :=
        mul_le_mul' le_rfl hM
    _ = ENNReal.ofReal (2 * ε N) := by
        rw [← ENNReal.ofReal_mul hwp.le]
        congr 1
        field_simp

end Completeness

/-! ### Linear structure of the norms -/

section Linear

variable {μ : ℝ} {U S : Set R3}

theorem c0N_zero : c0N μ S (fun _ => (0 : ℝ)) = 0 := by
  unfold c0N
  have h1 : supN S (fun _ => (0 : ℝ)) = 0 :=
    le_antisymm (supN_le fun _ _ => by simp) zero_le
  have h2 : holN μ S (fun _ => (0 : ℝ)) = 0 :=
    le_antisymm (holN_le fun _ _ _ _ _ => by simp) zero_le
  rw [h1, h2, add_zero]

theorem cjNorm_zero {j : ℕ} : cjNorm μ j S (fun _ => (0 : ℝ)) = 0 :=
  le_antisymm (cjNorm_le fun m _ => by rw [ddl_zero', c0N_zero]) zero_le

theorem xNorm_zero {j : ℕ} {D : ℝ} : xNorm μ j D (fun _ => (0 : ℝ)) = 0 := by
  refine le_antisymm (xNorm_le fun ρ _ n => ?_) zero_le
  have : Mn μ n j (fun _ => (0 : ℝ)) ρ = 0 :=
    le_antisymm (Mn_le fun l _ => by rw [ddl_zero', cjNorm_zero]) zero_le
  rw [this, mul_zero]

theorem cjNorm_add_le' (hU : IsOpen U) (hSU : S ⊆ U) {u v : R3 → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (j : ℕ) :
    cjNorm μ j S (fun x => u x + v x) ≤ cjNorm μ j S u + cjNorm μ j S v :=
  cjNorm_le fun m hm => by
    rw [c0N_congr fun x hx => ddl_add_on hU hu hv m (hSU hx)]
    exact c0N_add_le.trans (add_le_add (c0N_le_cjNorm hm) (c0N_le_cjNorm hm))

theorem cjNorm_sub_le' (hU : IsOpen U) (hSU : S ⊆ U) {u v : R3 → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (j : ℕ) :
    cjNorm μ j S (fun x => u x - v x) ≤ cjNorm μ j S u + cjNorm μ j S v :=
  cjNorm_le fun m hm => by
    rw [c0N_congr fun x hx => ddl_sub_on hU hu hv m (hSU hx)]
    exact c0N_sub_le.trans (add_le_add (c0N_le_cjNorm hm) (c0N_le_cjNorm hm))

theorem cjNorm_sub_comm (hU : IsOpen U) (hSU : S ⊆ U) {u v : R3 → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (j : ℕ) :
    cjNorm μ j S (fun x => u x - v x) = cjNorm μ j S (fun x => v x - u x) := by
  unfold cjNorm
  refine iSup_congr fun m => iSup_congr fun _ => ?_
  have e : EqOn (ddl m (fun x => v x - u x)) (fun x => -1 * ddl m (fun x => u x - v x) x) S :=
    fun x hx => by
      simp only [ddl_sub_on hU hv hu m (hSU hx), ddl_sub_on hU hu hv m (hSU hx)]; ring
  rw [c0N_congr e, c0N_const_mul]
  simp

variable {j : ℕ} {D : ℝ}

theorem xNorm_add_le {u v : R3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 1)) :
    xNorm μ j D (fun x => u x + v x) ≤ xNorm μ j D u + xNorm μ j D v :=
  xNorm_le fun ρ hρ n => by
    have hS : closedBall (0 : R3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
    have hM : Mn μ n j (fun x => u x + v x) ρ ≤ Mn μ n j u ρ + Mn μ n j v ρ :=
      Mn_le fun l hl => by
        rw [cjNorm_congr isOpen_ball hS (ddl_add_on isOpen_ball hu hv l)]
        exact (cjNorm_add_le' isOpen_ball hS (contDiffOn_ddl isOpen_ball hu l)
          (contDiffOn_ddl isOpen_ball hv l) j).trans
          (add_le_add (cjNorm_le_Mn hl) (cjNorm_le_Mn hl))
    calc ENNReal.ofReal (wgt D n ρ) * Mn μ n j (fun x => u x + v x) ρ
        ≤ ENNReal.ofReal (wgt D n ρ) * (Mn μ n j u ρ + Mn μ n j v ρ) := mul_le_mul' le_rfl hM
      _ = ENNReal.ofReal (wgt D n ρ) * Mn μ n j u ρ + ENNReal.ofReal (wgt D n ρ) * Mn μ n j v ρ :=
        mul_add _ _ _
      _ ≤ xNorm μ j D u + xNorm μ j D v := add_le_add (le_xNorm hρ n) (le_xNorm hρ n)

theorem xNorm_sub_comm {u v : R3 → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 1)) :
    xNorm μ j D (fun x => u x - v x) = xNorm μ j D (fun x => v x - u x) := by
  unfold xNorm
  refine iSup_congr fun ρ => iSup_congr fun hρ => iSup_congr fun n => ?_
  have hS : closedBall (0 : R3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
  congr 1
  unfold Mn
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rw [cjNorm_congr isOpen_ball hS (ddl_sub_on isOpen_ball hu hv l),
    cjNorm_congr isOpen_ball hS (ddl_sub_on isOpen_ball hv hu l)]
  exact cjNorm_sub_comm isOpen_ball hS (contDiffOn_ddl isOpen_ball hu l)
    (contDiffOn_ddl isOpen_ball hv l) j

theorem xNorm_sub_triangle {f g h : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (ball 0 1)) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h (ball 0 1)) :
    xNorm μ j D (fun x => f x - h x) ≤
      xNorm μ j D (fun x => f x - g x) + xNorm μ j D (fun x => g x - h x) := by
  have e : (fun x => f x - h x) = fun x => (f x - g x) + (g x - h x) := by funext x; ring
  rw [e]
  exact xNorm_add_le (hf.sub hg) (hg.sub hh)

theorem xNorm_sub_le {f g : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (ball 0 1)) :
    xNorm μ j D (fun x => f x - g x) ≤ xNorm μ j D f + xNorm μ j D g := by
  have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : R3 => (0 : ℝ)) (ball 0 1) := contDiffOn_const
  refine (xNorm_sub_triangle hf h0 hg).trans (le_of_eq ?_)
  rw [xNorm_sub_comm h0 hg]
  simp only [sub_zero]

theorem eqOn_of_xNorm_sub_eq_zero {f g : R3 → ℝ}
    (h : xNorm μ j D (fun x => f x - g x) = 0) : EqOn f g (ball 0 1) := by
  intro x hx
  have hx' := mem_ball_zero_iff.1 hx
  have hρ : max (1 / 2 : ℝ) ‖x‖ ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_max_left _ _, max_lt (by norm_num) hx'⟩
  have h1 := (cjNorm_closedBall_le_xNorm (μ := μ) (j := j) (D := D)
    (v := fun x => f x - g x) hρ).trans h.le
  have h2 : supN (closedBall (0 : R3) (max (1 / 2 : ℝ) ‖x‖)) (fun x => f x - g x) ≤
      ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero]
    exact supN_le_c0N.trans (c0N_le_cjNorm_zero.trans ((cjNorm_mono_j (Nat.zero_le j)).trans h1))
  have h3 := abs_le_of_supN_le (mem_closedBall_zero_iff.2 (le_max_right _ _)) le_rfl h2
  linarith [abs_nonneg (f x - g x), abs_le.1 h3]

theorem eqOn_of_cjNorm_sub_eq_zero {f g : R3 → ℝ}
    (h : cjNorm μ j (ball 0 1) (fun x => f x - g x) = 0) : EqOn f g (ball 0 1) := by
  intro x hx
  have h2 : supN (ball (0 : R3) 1) (fun x => f x - g x) ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero]
    exact supN_le_c0N.trans (c0N_le_cjNorm_zero.trans ((cjNorm_mono_j (Nat.zero_le j)).trans h.le))
  have h3 := abs_le_of_supN_le hx le_rfl h2
  linarith [abs_nonneg (f x - g x), abs_le.1 h3]

theorem eq_zero_of_le_half {x : ℝ≥0∞} (hx : x ≠ ⊤) (h : x ≤ ENNReal.ofReal (1 / 2) * x) :
    x = 0 := by
  have hb : ENNReal.ofReal (1 / 2) * x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx
  have h1 := ENNReal.toReal_mono hb h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  have h2 : x.toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := x)]
  rcases (ENNReal.toReal_eq_zero_iff x).1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 hx

end Linear

/-! ### The analyticity bridge -/

section Analyticity

variable {μ : ℝ}

theorem div_wgt_half_le {D a : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (n : ℕ) :
    a / wgt D n (1 / 2) ≤ a * (2 * D) ^ n * n ! := by
  have hw := wgt_pos (n := n) hD (by norm_num : (1 / 2 : ℝ) < 1)
  rw [div_le_iff₀ hw]
  have e : a * (2 * D) ^ n * n ! * wgt D n (1 / 2) = a * ((n : ℝ) + 1) ^ 2 := by
    unfold wgt
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_pow, div_pow, one_pow]
    have : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    field_simp
  rw [e]
  have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    nlinarith
  nlinarith

/-- **Analyticity bridge**: a finite `X_j(D)` norm gives the factorial bounds
`‖Dⁿ v(z)‖ ≤ ‖v‖_{j,D} (6D)ⁿ n!` on `B_{1/2}`, hence real analyticity there. -/
theorem analyticOnNhd_of_xNorm {j : ℕ} {D a : ℝ} (hD : 0 < D) (ha : 0 ≤ a) {v : R3 → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 1)) (hva : xNorm μ j D v ≤ ENNReal.ofReal a) :
    AnalyticOnNhd ℝ v (ball 0 (1 / 2)) := by
  have hρ : (1 / 2 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine analyticOnNhd_of_iteratedFDeriv_bound (C := a) (L := 6 * D) (fun z hz => ?_)
    (fun z hz n => ?_)
  · exact hv.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz))
  · have hz1 : ‖z‖ < 1 / 2 := mem_ball_zero_iff.1 hz
    have hsub : ball z (1 / 2) ⊆ ball (0 : R3) 1 := fun y hy => by
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y z
      linarith
    set g : R3 → ℝ := fun y => cut z (1 / 2) y * v y with hgdef
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_cut_mul (by norm_num) (hv.mono hsub)
    have heq : EqOn g v (ball z (1 / 4)) := fun y hy => by
      simp only [hgdef]
      rw [cut_eq_one (by norm_num) (ball_subset_closedBall (by
        rw [mem_ball] at hy ⊢; linarith)), one_mul]
    have hev : g =ᶠ[𝓝 z] v :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))) heq
    rw [← (hev.iteratedFDeriv ℝ n).self_of_nhds]
    refine (norm_iteratedFDeriv_le_sum g n z).trans ?_
    have hterm : ∀ l : Fin n → Fin 3,
        |iteratedFDeriv ℝ n g z (fun k => ev (l k))| ≤ a * (2 * D) ^ n * n ! := by
      intro l
      rw [iteratedFDeriv_ev_eq_ddl hg n l z,
        ddl_eqOn isOpen_ball heq (List.ofFn l) (mem_ball_self (by norm_num))]
      have h1 := cjNorm_ddl_le_of_xNorm hD hρ hva (List.ofFn l)
      have h2 := abs_le_of_supN_le (mem_closedBall_zero_iff.2 hz1.le)
        (div_nonneg ha (wgt_pos hD (by norm_num)).le)
        (supN_le_c0N.trans (c0N_le_cjNorm_zero.trans ((cjNorm_mono_j (Nat.zero_le j)).trans h1)))
      rw [List.length_ofFn] at h2
      exact h2.trans (div_wgt_half_le hD ha n)
    calc ∑ l : Fin n → Fin 3, |iteratedFDeriv ℝ n g z (fun k => ev (l k))|
        ≤ ∑ _l : Fin n → Fin 3, a * (2 * D) ^ n * n ! := Finset.sum_le_sum fun l _ => hterm l
      _ = a * (6 * D) ^ n * n ! := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [show (6 * D) ^ n = (2 * D) ^ n * 3 ^ n by rw [← mul_pow]; ring_nf]
        ring

end Analyticity

/-! ### The contraction and its fixed point -/

section Contraction

variable {μ : ℝ}

/-- **Fixed points in `X_j(D)`**: a self-map `T` of the `δ`-ball of `X_j(D)` which halves
distances has a unique fixed point there (Picard iteration and `xNorm_complete`). -/
theorem xNorm_fixed_point {j : ℕ} {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (T : (R3 → ℝ) → R3 → ℝ)
    (hTs : ∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → xNorm μ j D V ≤ ENNReal.ofReal δ →
      ContDiffOn ℝ (⊤ : ℕ∞) (T V) (ball 0 1))
    (hTb : ∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → xNorm μ j D V ≤ ENNReal.ofReal δ →
      xNorm μ j D (T V) ≤ ENNReal.ofReal δ)
    (hTc : ∀ V W, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) W (ball 0 1) →
      xNorm μ j D V ≤ ENNReal.ofReal δ → xNorm μ j D W ≤ ENNReal.ofReal δ →
      xNorm μ j D (fun x => T V x - T W x) ≤
        ENNReal.ofReal (1 / 2) * xNorm μ j D (fun x => V x - W x)) :
    ∃ Ustar : R3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Ustar (ball 0 1) ∧
      xNorm μ j D Ustar ≤ ENNReal.ofReal δ ∧ EqOn (T Ustar) Ustar (ball 0 1) ∧
      ∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → xNorm μ j D V ≤ ENNReal.ofReal δ →
        EqOn (T V) V (ball 0 1) → EqOn V Ustar (ball 0 1) := by
  set U : ℕ → R3 → ℝ := fun k => T^[k] (fun _ => (0 : ℝ)) with hUdef
  have hU0 : U 0 = fun _ => 0 := rfl
  have hUs : ∀ k, U (k + 1) = T (U k) := fun k => Function.iterate_succ_apply' T k _
  have hinv : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (U k) (ball 0 1) ∧
      xNorm μ j D (U k) ≤ ENNReal.ofReal δ := by
    intro k
    induction k with
    | zero => exact ⟨contDiffOn_const, by rw [hU0, xNorm_zero]; exact zero_le⟩
    | succ k ih => rw [hUs]; exact ⟨hTs _ ih.1 ih.2, hTb _ ih.1 ih.2⟩
  have hsm := fun k => (hinv k).1
  have hbd := fun k => (hinv k).2
  have hhalf : ∀ k, (1 / 2 : ℝ) ^ (k + 1) = 1 / 2 * (1 / 2) ^ k := fun k => by ring
  -- consecutive differences
  have hd : ∀ k, xNorm μ j D (fun x => U (k + 1) x - U k x) ≤
      ENNReal.ofReal (δ * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero =>
      have e : (fun x => U (0 + 1) x - U 0 x) = U 1 := by funext x; simp [hU0]
      rw [e, pow_zero, mul_one]; exact hbd 1
    | succ k ih =>
      have e : (fun x => U (k + 1 + 1) x - U (k + 1) x) = fun x => T (U (k + 1)) x - T (U k) x := by
        rw [hUs (k + 1), hUs k]
      rw [e]
      refine (hTc _ _ (hsm _) (hsm _) (hbd _) (hbd _)).trans ?_
      refine (mul_le_mul' le_rfl ih).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by norm_num), hhalf]; ring_nf
  -- telescoping
  have htel : ∀ N k, N ≤ k → xNorm μ j D (fun x => U k x - U N x) ≤
      ENNReal.ofReal (2 * δ * (1 / 2) ^ N - 2 * δ * (1 / 2) ^ k) := by
    intro N k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have e : (fun x => U N x - U N x) = fun _ => (0 : ℝ) := by funext x; ring
      rw [e, xNorm_zero]; exact zero_le
    | succ k hNk ih =>
      refine (xNorm_sub_triangle (hsm _) (hsm k) (hsm N)).trans ?_
      have hpk : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num)
        (by norm_num) hNk
      calc xNorm μ j D (fun x => U (k + 1) x - U k x) + xNorm μ j D (fun x => U k x - U N x)
          ≤ ENNReal.ofReal (δ * (1 / 2) ^ k) +
              ENNReal.ofReal (2 * δ * (1 / 2) ^ N - 2 * δ * (1 / 2) ^ k) := add_le_add (hd k) ih
        _ = ENNReal.ofReal (2 * δ * (1 / 2) ^ N - 2 * δ * (1 / 2) ^ (k + 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by nlinarith), hhalf]
          ring_nf
  have htel' : ∀ N k, N ≤ k → xNorm μ j D (fun x => U k x - U N x) ≤
      ENNReal.ofReal (2 * δ * (1 / 2) ^ N) := fun N k hk =>
    (htel N k hk).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ 2 * δ * (1 / 2 : ℝ) ^ k := by positivity
      linarith))
  have hcauchy : ∀ N k m, N ≤ k → N ≤ m → xNorm μ j D (fun x => U k x - U m x) ≤
      ENNReal.ofReal (4 * δ * (1 / 2) ^ N) := by
    intro N k m hk hm
    refine (xNorm_sub_triangle (hsm k) (hsm N) (hsm m)).trans ?_
    rw [xNorm_sub_comm (hsm N) (hsm m)]
    refine (add_le_add (htel' N k hk) (htel' N m hm)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  have hgeo : ∀ c : ℝ, Tendsto (fun N : ℕ => c * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := fun c => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul c
    rwa [mul_zero] at this
  obtain ⟨Us, hUss, hlim⟩ := xNorm_complete (μ := μ) hD hsm (fun N => by positivity)
    (hgeo (4 * δ)) hcauchy
  have hlim' : ∀ k, xNorm μ j D (fun x => U k x - Us x) ≤ ENNReal.ofReal (8 * δ * (1 / 2) ^ k) :=
    fun k => (hlim k k le_rfl).trans (le_of_eq (by ring_nf))
  -- the limit stays in the ball
  have hUsb : xNorm μ j D Us ≤ ENNReal.ofReal δ := by
    have hle : ∀ k, xNorm μ j D Us ≤ ENNReal.ofReal (δ + 8 * δ * (1 / 2) ^ k) := by
      intro k
      have e : Us = fun x => U k x - (U k x - Us x) := by funext x; ring
      calc xNorm μ j D Us = xNorm μ j D (fun x => U k x - (U k x - Us x)) := by rw [← e]
        _ ≤ xNorm μ j D (U k) + xNorm μ j D (fun x => U k x - Us x) :=
          xNorm_sub_le (hsm k) ((hsm k).sub hUss)
        _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (8 * δ * (1 / 2) ^ k) := add_le_add (hbd k) (hlim' k)
        _ = ENNReal.ofReal (δ + 8 * δ * (1 / 2) ^ k) :=
          (ENNReal.ofReal_add hδ.le (by positivity)).symm
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (δ + 8 * δ * (1 / 2) ^ k)) atTop
        (𝓝 (ENNReal.ofReal δ)) := by
      have := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := δ)).add (hgeo (8 * δ)))
      rwa [add_zero] at this
    exact ge_of_tendsto' ht hle
  -- the limit is a fixed point
  have hfix : EqOn (T Us) Us (ball 0 1) := by
    have hle : ∀ k, xNorm μ j D (fun x => T Us x - Us x) ≤
        ENNReal.ofReal (8 * δ * (1 / 2) ^ k) := by
      intro k
      refine (xNorm_sub_triangle (hTs _ hUss hUsb) (hTs _ (hsm k) (hbd k)) hUss).trans ?_
      have h1 := hTc _ _ hUss (hsm k) hUsb (hbd k)
      rw [xNorm_sub_comm hUss (hsm k)] at h1
      have h2 := hlim' (k + 1)
      rw [hUs k] at h2
      calc xNorm μ j D (fun x => T Us x - T (U k) x) + xNorm μ j D (fun x => T (U k) x - Us x)
          ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (8 * δ * (1 / 2) ^ k) +
              ENNReal.ofReal (8 * δ * (1 / 2) ^ (k + 1)) :=
            add_le_add (h1.trans (mul_le_mul' le_rfl (hlim' k))) h2
        _ = ENNReal.ofReal (8 * δ * (1 / 2) ^ k) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity), hhalf]
          ring_nf
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (8 * δ * (1 / 2) ^ k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hgeo (8 * δ))
      rwa [ENNReal.ofReal_zero] at this
    exact eqOn_of_xNorm_sub_eq_zero (le_antisymm (ge_of_tendsto' ht hle) zero_le)
  refine ⟨Us, hUss, hUsb, hfix, fun V hV hVb hVfix => ?_⟩
  -- uniqueness in the ball
  have hcon : xNorm μ j D (fun x => V x - Us x) ≤
      ENNReal.ofReal (1 / 2) * xNorm μ j D (fun x => V x - Us x) := by
    have e : xNorm μ j D (fun x => V x - Us x) = xNorm μ j D (fun x => T V x - T Us x) :=
      xNorm_congr fun x hx => by rw [hVfix hx, hfix hx]
    rw [e]
    exact (hTc _ _ hV hUss hVb hUsb).trans (le_of_eq (by rw [← e]))
  have hfin : xNorm μ j D (fun x => V x - Us x) ≠ ⊤ :=
    ((xNorm_sub_le hV hUss).trans_lt (ENNReal.add_lt_top.2
      ⟨hVb.trans_lt ENNReal.ofReal_lt_top, hUsb.trans_lt ENNReal.ofReal_lt_top⟩)).ne
  exact eqOn_of_xNorm_sub_eq_zero (eq_zero_of_le_half hfin hcon)

end Contraction

/-! ### The nested-ball contraction and analytic completion -/

section Main

variable {μ : ℝ}

/-- Two fixed points of a map which halves `C^{2,μ}(B₁)` distances coincide on `B₁`. -/
theorem eqOn_of_C2_contraction {T : (R3 → ℝ) → R3 → ℝ} {δu : ℝ} {V W : R3 → ℝ}
    (hV : ContDiffOn ℝ 2 V (ball 0 1)) (hW : ContDiffOn ℝ 2 W (ball 0 1))
    (hVb : cjNorm μ 2 (ball 0 1) V ≤ ENNReal.ofReal δu)
    (hWb : cjNorm μ 2 (ball 0 1) W ≤ ENNReal.ofReal δu)
    (hVfix : EqOn (T V) V (ball 0 1)) (hWfix : EqOn (T W) W (ball 0 1))
    (hcon : cjNorm μ 2 (ball 0 1) (fun x => T V x - T W x) ≤
      ENNReal.ofReal (1 / 2) * cjNorm μ 2 (ball 0 1) (fun x => V x - W x)) :
    EqOn V W (ball 0 1) := by
  have e : cjNorm μ 2 (ball 0 1) (fun x => V x - W x) =
      cjNorm μ 2 (ball 0 1) (fun x => T V x - T W x) :=
    cjNorm_congr isOpen_ball subset_rfl fun x hx => by rw [hVfix hx, hWfix hx]
  have hfin : cjNorm μ 2 (ball 0 1) (fun x => V x - W x) ≠ ⊤ :=
    ((cjNorm_sub_two isOpen_ball hV hW).trans_lt (ENNReal.add_lt_top.2
      ⟨hVb.trans_lt ENNReal.ofReal_lt_top, hWb.trans_lt ENNReal.ofReal_lt_top⟩)).ne
  refine eqOn_of_cjNorm_sub_eq_zero (eq_zero_of_le_half hfin ?_)
  calc cjNorm μ 2 (ball 0 1) (fun x => V x - W x)
      = cjNorm μ 2 (ball 0 1) (fun x => T V x - T W x) := e
    _ ≤ ENNReal.ofReal (1 / 2) * cjNorm μ 2 (ball 0 1) (fun x => V x - W x) := hcon

/-- **The nested-ball contraction** (fixed point and analyticity). Given a Dirichlet solver with
the `n = 0` boundary Schauder estimate, there are `D₀ ≥ 1` and `C₂ > 0` (depending only on
Schauder constants) such that for every `D ≥ D₀`, every nonlinearity `F` with the cubic bounds
`‖F(U)‖_{0,D} ≤ K δ³` and `‖F(U) - F(V)‖_{0,D} ≤ K δ² ‖U - V‖_{2,D}` on the `δ`-ball of
`X₂(D)`, and every boundary trace `b` with `C₂ (‖b‖ + K δ³) ≤ δ` and `C₂ K δ² ≤ 1/2`, the map
`U ↦ P(F(U), b)` has a unique fixed point `U_*` in the `δ`-ball of `X₂(D)`, and `U_*` is real
analytic on `B_{1/2}`. -/
theorem nested_ball_fixed_point (hμ0 : 0 < μ) (hμ1 : μ < 1) (S : DirichletSchauderB1 μ) :
    ∃ D₀ C₂ : ℝ, 1 ≤ D₀ ∧ 0 < C₂ ∧ ∀ D, D₀ ≤ D →
    ∀ (F : (R3 → ℝ) → R3 → ℝ) (b : R3 → ℝ) (K δ β : ℝ), 0 < δ → 0 ≤ K → 0 ≤ β →
      (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) (F U) (ball 0 1)) →
      (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → xNorm μ 2 D U ≤ ENNReal.ofReal δ →
        xNorm μ 0 D (F U) ≤ ENNReal.ofReal (K * δ ^ 3)) →
      (∀ U V, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) →
        xNorm μ 2 D U ≤ ENNReal.ofReal δ → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
        xNorm μ 0 D (fun x => F U x - F V x) ≤
          ENNReal.ofReal (K * δ ^ 2) * xNorm μ 2 D (fun x => U x - V x)) →
      traceNorm μ b ≤ ENNReal.ofReal β → C₂ * (β + K * δ ^ 3) ≤ δ → C₂ * (K * δ ^ 2) ≤ 1 / 2 →
      ∃ Ustar : R3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Ustar (ball 0 1) ∧
        xNorm μ 2 D Ustar ≤ ENNReal.ofReal δ ∧ EqOn (S.sol (F Ustar) b) Ustar (ball 0 1) ∧
        (∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
          EqOn (S.sol (F V) b) V (ball 0 1) → EqOn V Ustar (ball 0 1)) ∧
        AnalyticOnNhd ℝ Ustar (ball 0 (1 / 2)) := by
  obtain ⟨D₀, C₂, hD₀, hC₂, hap⟩ := xNorm_apriori hμ0 hμ1 S
  refine ⟨D₀, C₂, hD₀, hC₂, ?_⟩
  intro D hD F b K δ β hδ hK hβ hFs hF0 hFL hb hsm1 hsm2
  have hD0 : 0 < D := by linarith
  set T : (R3 → ℝ) → R3 → ℝ := fun V => S.sol (F V) b with hTdef
  have hbf : traceNorm μ b ≠ ⊤ := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hff : ∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
      cjNorm μ 0 (ball 0 1) (F V) ≠ ⊤ := fun V hV hVb =>
    (cjNorm_ball_le_xNorm.trans_lt ((hF0 V hV hVb).trans_lt ENNReal.ofReal_lt_top)).ne
  have hTs : ∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
      ContDiffOn ℝ (⊤ : ℕ∞) (T V) (ball 0 1) :=
    fun V hV hVb => S.smooth _ _ (hff V hV hVb) hbf (hFs V hV)
  have hTb : ∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
      xNorm μ 2 D (T V) ≤ ENNReal.ofReal δ := fun V hV hVb => by
    refine (hap D hD (F V) b (hFs V hV) (hff V hV hVb) hbf).trans ?_
    calc ENNReal.ofReal C₂ * (traceNorm μ b + xNorm μ 0 D (F V))
        ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal β + ENNReal.ofReal (K * δ ^ 3)) :=
          mul_le_mul' le_rfl (add_le_add hb (hF0 V hV hVb))
      _ = ENNReal.ofReal (C₂ * (β + K * δ ^ 3)) := by
          rw [← ENNReal.ofReal_add hβ (by positivity), ← ENNReal.ofReal_mul hC₂.le]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hsm1
  have hTc : ∀ V W, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) W (ball 0 1) →
      xNorm μ 2 D V ≤ ENNReal.ofReal δ → xNorm μ 2 D W ≤ ENNReal.ofReal δ →
      xNorm μ 2 D (fun x => T V x - T W x) ≤
        ENNReal.ofReal (1 / 2) * xNorm μ 2 D (fun x => V x - W x) := by
    intro V W hV hW hVb hWb
    have e : xNorm μ 2 D (fun x => T V x - T W x) =
        xNorm μ 2 D (S.sol (fun x => F V x - F W x) (fun _ => 0)) :=
      xNorm_congr ((S.sol_sub (hff V hV hVb) (hff W hW hWb) hbf).mono ball_subset_closedBall)
    rw [e]
    have hfg : cjNorm μ 0 (ball 0 1) (fun x => F V x - F W x) ≠ ⊤ :=
      (cjNorm_sub_zero_order.trans_lt (ENNReal.add_lt_top.2
        ⟨(hff V hV hVb).lt_top, (hff W hW hWb).lt_top⟩)).ne
    refine (hap D hD _ _ ((hFs V hV).sub (hFs W hW)) hfg (by simp [traceNorm_zero])).trans ?_
    rw [traceNorm_zero, zero_add]
    calc ENNReal.ofReal C₂ * xNorm μ 0 D (fun x => F V x - F W x)
        ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (K * δ ^ 2) * xNorm μ 2 D (fun x => V x - W x)) :=
          mul_le_mul' le_rfl (hFL V W hV hW hVb hWb)
      _ = ENNReal.ofReal (C₂ * (K * δ ^ 2)) * xNorm μ 2 D (fun x => V x - W x) := by
          rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]
      _ ≤ ENNReal.ofReal (1 / 2) * xNorm μ 2 D (fun x => V x - W x) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hsm2) le_rfl
  obtain ⟨Us, hUss, hUsb, hfix, huniq⟩ := xNorm_fixed_point hD0 hδ T hTs hTb hTc
  exact ⟨Us, hUss, hUsb, hfix, huniq, analyticOnNhd_of_xNorm hD0 hδ.le hUss hUsb⟩

/-- The zero-boundary estimate controls two classical solutions with the same trace.
Only the difference of their sources needs a finite Hölder norm. -/
theorem DirichletSchauderB1.sub_le (S : DirichletSchauderB1 μ)
    {u v f g b : R3 → ℝ} (hu : SolvesDirichlet u f b) (hv : SolvesDirichlet v g b)
    (hfg : cjNorm μ 0 (ball 0 1) (fun x => f x - g x) ≠ ⊤) :
    cjNorm μ 2 (ball 0 1) (fun x => u x - v x) ≤
      ENNReal.ofReal S.C₀ * cjNorm μ 0 (ball 0 1) (fun x => f x - g x) := by
  have hz : traceNorm μ (fun _ => 0) ≠ ⊤ := by simp [traceNorm_zero]
  have he := (hu.sub hv).unique (S.solves _ _ hfg hz)
  rw [cjNorm_congr isOpen_ball subset_rfl (he.mono ball_subset_closedBall)]
  simpa only [traceNorm_zero, zero_add] using S.schauder _ _ hfg hz

/-- Finite-regularity comparison with a fixed point known only on the open ball.
The competitor is a classical solution of the equation with its own boundary
values. No fixed-point equality or higher regularity is assumed for it. -/
theorem eqOn_of_dirichlet_small (S : DirichletSchauderB1 μ) {u v f g b : R3 → ℝ}
    {A L : ℝ} (hL : 0 ≤ L) (hs : S.C₀ * L ≤ 1 / 2)
    (hu : SolvesDirichlet u f b) (hg : cjNorm μ 0 (ball 0 1) g ≠ ⊤)
    (hb : traceNorm μ b ≠ ⊤) (hv : ContDiffOn ℝ 2 v (ball 0 1))
    (he : EqOn (S.sol g b) v (ball 0 1))
    (hub : cjNorm μ 2 (ball 0 1) u ≤ ENNReal.ofReal A)
    (hvb : cjNorm μ 2 (ball 0 1) v ≤ ENNReal.ofReal A)
    (hfg : cjNorm μ 0 (ball 0 1) (fun x => f x - g x) ≤
      ENNReal.ofReal L * cjNorm μ 2 (ball 0 1) (fun x => u x - v x)) :
    EqOn u v (ball 0 1) := by
  have hfin : cjNorm μ 2 (ball 0 1) (fun x => u x - v x) ≠ ⊤ :=
    ((cjNorm_sub_two isOpen_ball hu.regular hv).trans_lt (ENNReal.add_lt_top.2
      ⟨hub.trans_lt ENNReal.ofReal_lt_top, hvb.trans_lt ENNReal.ofReal_lt_top⟩)).ne
  have hfg' := (hfg.trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin).lt_top).ne
  have h := S.sub_le hu (S.solves _ _ hg hb) hfg'
  have hcong : EqOn (fun x => u x - S.sol g b x) (fun x => u x - v x) (ball 0 1) :=
    fun x hx => congrArg (u x - ·) (he hx)
  rw [cjNorm_congr isOpen_ball subset_rfl hcong] at h
  refine eqOn_of_cjNorm_sub_eq_zero (eq_zero_of_le_half hfin ?_)
  refine h.trans ((mul_le_mul' le_rfl hfg).trans ?_)
  rw [← mul_assoc, mul_comm (ENNReal.ofReal S.C₀), ← ENNReal.ofReal_mul hL, mul_comm L]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hs) le_rfl

/-- **Theorem 2, analytic core (`sec:analytic`)**: the nested-ball contraction together with the
coincidence step. In the setting of `nested_ball_fixed_point`, if `F` is Lipschitz
from the finite `C^{2,μ}` ball of radius `δu ≥ δ` to `C^{0,μ}` with `C₀ L ≤ 1/2`, then
every classical solution of `ΔU_ε = F(U_ε)` with trace `b` in that ball equals the
`X₂(D)` fixed point on `B₁`. In particular it is analytic across zero. -/
theorem nested_ball_contraction_analytic (hμ0 : 0 < μ) (hμ1 : μ < 1) (S : DirichletSchauderB1 μ) :
    ∃ D₀ C₂ : ℝ, 1 ≤ D₀ ∧ 0 < C₂ ∧ ∀ D, D₀ ≤ D →
    ∀ (F : (R3 → ℝ) → R3 → ℝ) (b : R3 → ℝ) (K δ β δu : ℝ), 0 < δ → 0 ≤ K → 0 ≤ β → δ ≤ δu →
      (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) (F U) (ball 0 1)) →
      (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → xNorm μ 2 D U ≤ ENNReal.ofReal δ →
        xNorm μ 0 D (F U) ≤ ENNReal.ofReal (K * δ ^ 3)) →
      (∀ U V, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) →
        xNorm μ 2 D U ≤ ENNReal.ofReal δ → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
        xNorm μ 0 D (fun x => F U x - F V x) ≤
          ENNReal.ofReal (K * δ ^ 2) * xNorm μ 2 D (fun x => U x - V x)) →
      traceNorm μ b ≤ ENNReal.ofReal β → C₂ * (β + K * δ ^ 3) ≤ δ → C₂ * (K * δ ^ 2) ≤ 1 / 2 →
      ∀ L : ℝ, 0 ≤ L → S.C₀ * L ≤ 1 / 2 →
      (∀ V W, ContDiffOn ℝ 2 V (ball 0 1) → ContDiffOn ℝ 2 W (ball 0 1) →
        cjNorm μ 2 (ball 0 1) V ≤ ENNReal.ofReal δu → cjNorm μ 2 (ball 0 1) W ≤ ENNReal.ofReal δu →
        cjNorm μ 0 (ball 0 1) (fun x => F V x - F W x) ≤
          ENNReal.ofReal L * cjNorm μ 2 (ball 0 1) (fun x => V x - W x)) →
      ∃ Ustar : R3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Ustar (ball 0 1) ∧
        xNorm μ 2 D Ustar ≤ ENNReal.ofReal δ ∧ EqOn (S.sol (F Ustar) b) Ustar (ball 0 1) ∧
        (∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
          EqOn (S.sol (F V) b) V (ball 0 1) → EqOn V Ustar (ball 0 1)) ∧
        AnalyticOnNhd ℝ Ustar (ball 0 (1 / 2)) ∧
        ∀ Ueps, SolvesDirichlet Ueps (F Ueps) b →
          cjNorm μ 2 (ball 0 1) Ueps ≤ ENNReal.ofReal δu →
          EqOn Ueps Ustar (ball 0 1) ∧ AnalyticOnNhd ℝ Ueps (ball 0 (1 / 2)) := by
  obtain ⟨D₀, C₂, hD₀, hC₂, hcore⟩ := nested_ball_fixed_point hμ0 hμ1 S
  refine ⟨D₀, C₂, hD₀, hC₂, ?_⟩
  intro D hD F b K δ β δu hδ hK hβ hδu hFs hF0 hFL hb hsm1 hsm2 L hL hs hcontr2
  obtain ⟨Us, hUss, hUsb, hfix, huniq, han⟩ :=
    hcore D hD F b K δ β hδ hK hβ hFs hF0 hFL hb hsm1 hsm2
  refine ⟨Us, hUss, hUsb, hfix, huniq, han, fun Ue hUe hUeb => ?_⟩
  have hUsc : cjNorm μ 2 (ball 0 1) Us ≤ ENNReal.ofReal δu :=
    (cjNorm_ball_le_xNorm (D := D)).trans (hUsb.trans (ENNReal.ofReal_le_ofReal hδu))
  have hfg : cjNorm μ 0 (ball 0 1) (F Us) ≠ ⊤ :=
    (cjNorm_ball_le_xNorm.trans_lt ((hF0 Us hUss hUsb).trans_lt ENNReal.ofReal_lt_top)).ne
  have hUs2 : ContDiffOn ℝ 2 Us (ball 0 1) := hUss.of_le (by simp)
  have heq := eqOn_of_dirichlet_small S hL hs hUe hfg (hb.trans_lt ENNReal.ofReal_lt_top).ne
    hUs2 hfix hUeb hUsc (hcontr2 Ue Us hUe.regular hUs2 hUeb hUsc)
  refine ⟨heq, fun x hx => (han x hx).congr ?_⟩
  exact eventuallyEq_of_mem (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hx))
    fun y hy => (heq hy).symm

end Main

/-! ### A model radial-gauge nonlinearity -/

section Model

variable {μ : ℝ}

theorem xNorm_mono_j {j k : ℕ} {D : ℝ} {v : R3 → ℝ} (hjk : j ≤ k) :
    xNorm μ j D v ≤ xNorm μ k D v :=
  xNorm_le fun _ hρ n => (mul_le_mul' le_rfl (Mn_mono_j hjk)).trans (le_xNorm hρ n)

theorem radAvg_sub {c : ℕ} {f g : R3 → ℝ} (hf : ContinuousOn f (ball 0 1))
    (hg : ContinuousOn g (ball 0 1)) {x : R3} (hx : x ∈ ball (0 : R3) 1) :
    radAvg c (fun y => f y - g y) x = radAvg c f x - radAvg c g x := by
  unfold radAvg
  have hint : ∀ w : R3 → ℝ, ContinuousOn w (ball 0 1) →
      IntervalIntegrable (fun t : ℝ => t ^ (c - 1) * w (t • x)) MeasureTheory.volume 0 1 :=
    fun w hw => by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuous_pow (c - 1)).continuousOn.mul ?_
      refine hw.comp (continuous_id.smul continuous_const).continuousOn ?_
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact smul_mem_ball_zero hx ht.1 ht.2
  rw [← intervalIntegral.integral_sub (hint f hf) (hint g hg)]
  congr 1
  funext t
  ring

/-- A model of the factored radial-gauge operator: the cubic nonlocal map
`U ↦ (E + 1)⁻¹ (U³)`, built from products and a radial average exactly as the factored
operator `𝓕` of Lemma `lem:common`. -/
noncomputable def cubeRad (U : R3 → ℝ) : R3 → ℝ := radAvg 1 (fun x => U x * (U x * U x))

/-- The model operator satisfies the hypotheses of `nested_ball_contraction_analytic` with
`K = 192`, using only the algebra bound (`xNorm_mul_le`) and the radial bound
(`xNorm_radAvg_le`); all constants are independent of `D`. -/
theorem cubeRad_bounds (hμ : 0 ≤ μ) {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ) :
    (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) (cubeRad U) (ball 0 1)) ∧
    (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → xNorm μ 2 D U ≤ ENNReal.ofReal δ →
      xNorm μ 0 D (cubeRad U) ≤ ENNReal.ofReal (192 * δ ^ 3)) ∧
    (∀ U V, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) →
      xNorm μ 2 D U ≤ ENNReal.ofReal δ → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
      xNorm μ 0 D (fun x => cubeRad U x - cubeRad V x) ≤
        ENNReal.ofReal (192 * δ ^ 2) * xNorm μ 2 D (fun x => U x - V x)) := by
  have hcube : ∀ U : R3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => U x * (U x * U x)) (ball 0 1) :=
    fun U hU => hU.mul (hU.mul hU)
  have h0 : ∀ U : R3 → ℝ, xNorm μ 2 D U ≤ ENNReal.ofReal δ → xNorm μ 0 D U ≤ ENNReal.ofReal δ :=
    fun U hU => (xNorm_mono_j (Nat.zero_le 2)).trans hU
  have hsq : ∀ U V : R3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) U (ball 0 1) →
      ContDiffOn ℝ (⊤ : ℕ∞) V (ball 0 1) →
      xNorm μ 2 D U ≤ ENNReal.ofReal δ → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
      xNorm μ 0 D (fun x => U x * V x) ≤ ENNReal.ofReal (8 * δ ^ 2) := fun U V hU hV hUb hVb => by
    refine (xNorm_mul_le hD hδ hδ hU hV (h0 U hUb) (h0 V hVb)).trans (le_of_eq ?_)
    congr 1; ring
  refine ⟨fun U hU => (radAvg_smooth (hcube U hU) le_rfl).1, fun U hU hUb => ?_,
    fun U V hU hV hUb hVb => ?_⟩
  · refine (xNorm_radAvg_le hμ le_rfl (hcube U hU)).trans ?_
    refine (xNorm_mul_le hD hδ (by positivity) hU (hU.mul hU) (h0 U hUb)
      (hsq U U hU hU hUb hUb)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ δ ^ 3 := by positivity
    nlinarith
  · -- `U³ - V³ = (U - V)(U² + UV + V²)`
    set W : R3 → ℝ := fun x => U x * U x + U x * V x + V x * V x with hWdef
    have hW : ContDiffOn ℝ (⊤ : ℕ∞) W (ball 0 1) :=
      ((hU.mul hU).add (hU.mul hV)).add (hV.mul hV)
    have hWb : xNorm μ 0 D W ≤ ENNReal.ofReal (24 * δ ^ 2) := by
      refine (xNorm_add_le ((hU.mul hU).add (hU.mul hV)) (hV.mul hV)).trans ?_
      refine (add_le_add (xNorm_add_le (hU.mul hU) (hU.mul hV)) le_rfl).trans ?_
      refine (add_le_add (add_le_add (hsq U U hU hU hUb hUb) (hsq U V hU hV hUb hVb))
        (hsq V V hV hV hVb hVb)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    have hUV : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => U x - V x) (ball 0 1) := hU.sub hV
    have hfin : xNorm μ 2 D (fun x => U x - V x) ≠ ⊤ :=
      ((xNorm_sub_le hU hV).trans_lt (ENNReal.add_lt_top.2
        ⟨hUb.trans_lt ENNReal.ofReal_lt_top, hVb.trans_lt ENNReal.ofReal_lt_top⟩)).ne
    set A := (xNorm μ 2 D (fun x => U x - V x)).toReal with hAdef
    have hA : xNorm μ 2 D (fun x => U x - V x) = ENNReal.ofReal A :=
      (ENNReal.ofReal_toReal hfin).symm
    have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
    have e : xNorm μ 0 D (fun x => cubeRad U x - cubeRad V x) =
        xNorm μ 0 D (radAvg 1 (fun x => (U x - V x) * W x)) := by
      refine xNorm_congr fun x hx => ?_
      simp only [cubeRad]
      rw [← radAvg_sub (hcube U hU).continuousOn (hcube V hV).continuousOn hx]
      congr 1
      funext y
      simp only [hWdef]
      ring
    rw [e, hA]
    refine (xNorm_radAvg_le hμ le_rfl (hUV.mul hW)).trans ?_
    refine (xNorm_mul_le hD hA0 (by positivity) hUV hW
      ((xNorm_mono_j (Nat.zero_le 2)).trans hA.le) hWb).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end Model

/-! ### Non-vacuity: the model operator closes the contraction -/

section ModelContraction

variable {μ : ℝ}

/-- **Witness**: for the model radial-gauge operator `cubeRad` every hypothesis on the
nonlinearity in `nested_ball_fixed_point` is discharged (with `K = 192` and explicit `δ`, `β`),
so for every sufficiently small boundary trace the fixed point exists, is unique in its ball, and
is real analytic on `B_{1/2}`. Only the Dirichlet solver `S` remains a hypothesis. -/
theorem cubeRad_fixed_point_analytic (hμ0 : 0 < μ) (hμ1 : μ < 1) (S : DirichletSchauderB1 μ) :
    ∃ D₀ δ β : ℝ, 1 ≤ D₀ ∧ 0 < δ ∧ 0 < β ∧ ∀ D, D₀ ≤ D → ∀ b : R3 → ℝ,
      traceNorm μ b ≤ ENNReal.ofReal β →
      ∃ Ustar : R3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Ustar (ball 0 1) ∧
        xNorm μ 2 D Ustar ≤ ENNReal.ofReal δ ∧
        EqOn (S.sol (cubeRad Ustar) b) Ustar (ball 0 1) ∧
        AnalyticOnNhd ℝ Ustar (ball 0 (1 / 2)) := by
  obtain ⟨D₀, C₂, hD₀, hC₂, hcore⟩ := nested_ball_fixed_point hμ0 hμ1 S
  set δ : ℝ := 1 / (384 * C₂ + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one (by positivity)]; nlinarith
  have hCδ : 192 * C₂ * δ ≤ 1 / 2 := by
    rw [hδdef, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨D₀, δ, δ / (2 * C₂), hD₀, hδ, by positivity, fun D hD b hb => ?_⟩
  have hD0 : 0 < D := by linarith
  obtain ⟨hFs, hF0, hFL⟩ := cubeRad_bounds (μ := μ) hμ0.le hD0 hδ.le
  have hsm2 : C₂ * (192 * δ ^ 2) ≤ 1 / 2 := by
    have : C₂ * (192 * δ ^ 2) = (192 * C₂ * δ) * δ := by ring
    rw [this]
    calc 192 * C₂ * δ * δ ≤ 1 / 2 * 1 :=
          mul_le_mul hCδ hδ1 hδ.le (by norm_num)
      _ = 1 / 2 := by ring
  have hsm1 : C₂ * (δ / (2 * C₂) + 192 * δ ^ 3) ≤ δ := by
    have e : C₂ * (δ / (2 * C₂) + 192 * δ ^ 3) = δ / 2 + (192 * C₂ * δ) * δ ^ 2 := by
      field_simp
    rw [e]
    have : (192 * C₂ * δ) * δ ^ 2 ≤ 1 / 2 * δ := by
      calc (192 * C₂ * δ) * δ ^ 2 ≤ 1 / 2 * δ ^ 2 :=
            mul_le_mul_of_nonneg_right hCδ (by positivity)
        _ ≤ 1 / 2 * δ := by nlinarith
    linarith
  obtain ⟨Us, hUss, hUsb, hfix, -, han⟩ := hcore D hD cubeRad b 192 δ (δ / (2 * C₂)) hδ
    (by norm_num) (by positivity) hFs hF0 hFL hb hsm1 hsm2
  exact ⟨Us, hUss, hUsb, hfix, han⟩

end ModelContraction

end StationaryEnds.Completion
