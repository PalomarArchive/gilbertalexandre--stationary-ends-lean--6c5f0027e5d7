module

public import StationaryEnds.EllipticRegularity.Analyticity
public import StationaryEnds.FunctionSurface

/-!
# The real-analyticity converse of Theorem 1

In the inverted radial chart `x ∈ ℝ³` (coordinates `Fin 3 → ℝ`), the moments of a potential
`u` are its rescaled STF Taylor tensors: `stfProj n (∂ⁿu(0)) = ρⁿ⁺¹ Mₙ`.

* `norm_taylorTensor_le`: `‖∂ⁿu(0)‖_HS ≤ 3ⁿ ‖Dⁿu(0)‖`.
* `factorialClass_of_analyticAt`: **analytic completion ⇒ factorial class**: if `u` is analytic at
  the added point, its moments obey `(1.6)` `|Mₙ| ≤ C Lⁿ n!` (Cauchy estimates).
* `factorialClass_iff_analytic_radial_solution`: **Theorem 1 at the level of radial-gauge
  potentials**: STF moment lists `(M, J)` are of factorial class iff they are the moments of a
  radial-gauge Einstein–Ernst fixed point whose two potentials are analytic at the added point.
* `analyticOnNhd_of_flatLap_eq_zero`: smooth solutions of the flat Laplace equation in the
  coordinate chart are real-analytic (the Friedman–Morrey theorem transported from `R3`).
* `factorialClass_of_smooth_harmonic`: **regularity ⇒ analyticity ⇒ factorial moments** for
  smooth harmonic potentials in the completed chart (the linearized, Newtonian end).
* `smooth_harmonic_converse_witness`: the hypotheses are satisfied by a harmonic potential with
  nonzero monopole.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric Nat XSpace
open scoped ContDiff

/-! ### Cauchy estimates for Taylor tensors -/

theorem abs_taylorTensor_apply_le (n : ℕ) (u : (Fin 3 → ℝ) → ℝ) (i : Fin n → Fin 3) :
    |taylorTensor n u i| ≤ ‖iteratedFDeriv ℝ n u 0‖ := by
  have h : taylorTensor n u i = iteratedFDeriv ℝ n u 0 (fun k => Pi.single (i k) 1) := rfl
  rw [h, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ n u 0).le_opNorm _).trans_eq ?_
  simp [Pi.norm_single]

/-- The Hilbert–Schmidt norm of the Taylor tensor is controlled by the Fréchet norm. -/
theorem norm_taylorTensor_le (n : ℕ) (u : (Fin 3 → ℝ) → ℝ) :
    ‖taylorTensor n u‖ ≤ 3 ^ n * ‖iteratedFDeriv ℝ n u 0‖ := by
  set D := ‖iteratedFDeriv ℝ n u 0‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hsq : ‖taylorTensor n u‖ ^ 2 ≤ (3 ^ n * D) ^ 2 := by
    rw [tensor_norm_sq]
    calc ∑ i, taylorTensor n u i ^ 2 ≤ ∑ _i : Fin n → Fin 3, D ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_taylorTensor_apply_le n u i) 2
      _ = 3 ^ n * D ^ 2 := by simp
      _ ≤ (3 ^ n * D) ^ 2 := by
          rw [mul_pow]
          gcongr
          exact le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Analytic completion ⇒ factorial class.** If the potential `u` is real-analytic at the
added point, its radial-gauge moments `stfProj n (∂ⁿu(0)) = ρⁿ⁺¹ Mₙ` satisfy `(1.6)`. -/
theorem factorialClass_of_analyticAt {u : (Fin 3 → ℝ) → ℝ} (hu : AnalyticAt ℝ u 0) {ρ : ℝ}
    (hρ : 0 < ρ) {M : (n : ℕ) → Tensor n}
    (hM : ∀ n, stfProj n (taylorTensor n u) = ρ ^ (n + 1) • M n) : FactorialClass M := by
  obtain ⟨C, L, hC, hL, hb⟩ := hu.exists_iteratedFDeriv_bound
  refine ⟨C / ρ, 3 * L / ρ, fun n => ?_⟩
  rw [abs_norm]
  have hρn : 0 < ρ ^ (n + 1) := by positivity
  have h1 : ‖M n‖ = (ρ ^ (n + 1))⁻¹ * ‖stfProj n (taylorTensor n u)‖ := by
    rw [hM n, norm_smul, Real.norm_of_nonneg hρn.le, ← mul_assoc, inv_mul_cancel₀ hρn.ne',
      one_mul]
  rw [h1]
  have h2 : ‖stfProj n (taylorTensor n u)‖ ≤ 3 ^ n * (C * L ^ n * n !) :=
    (norm_stfProj_le _).trans ((norm_taylorTensor_le n u).trans
      (mul_le_mul_of_nonneg_left (hb n) (by positivity)))
  calc (ρ ^ (n + 1))⁻¹ * ‖stfProj n (taylorTensor n u)‖
      ≤ (ρ ^ (n + 1))⁻¹ * (3 ^ n * (C * L ^ n * n !)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C / ρ * (3 * L / ρ) ^ n * n ! := by
        rw [div_pow, mul_pow, pow_succ]
        field_simp

/-- **Theorem 1 at the level of radial-gauge potentials.** Two lists of STF tensors are of
factorial class `(1.6)` if and only if they are the rescaled moments of a fixed point of the
radial-gauge Einstein–Ernst map whose two potentials are real-analytic at the added point. The
forward direction is the existence theorem `prescribed_moments_einsteinErnst`; the converse is
`factorialClass_of_analyticAt`. -/
theorem factorialClass_iff_analytic_radial_solution {M J : (n : ℕ) → Tensor n}
    (hM : ∀ n, M n ∈ stf n) (hJ : ∀ n, J n ∈ stf n) :
    (FactorialClass M ∧ FactorialClass J) ↔
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, outerMap (harmonicSeed ρ M J) calF U = U ∧
        AnalyticAt ℝ (evalX U.1) 0 ∧ AnalyticAt ℝ (evalX U.2) 0 ∧
        (∀ n, stfProj n (taylorTensor n (evalX U.1)) = ρ ^ (n + 1) • M n) ∧
        (∀ n, stfProj n (taylorTensor n (evalX U.2)) = ρ ^ (n + 1) • J n) := by
  constructor
  · rintro ⟨hFM, hFJ⟩
    obtain ⟨ρ, hρ, U, -, hfix, -, hjM, hjJ, -, hA1, hA2⟩ :=
      prescribed_moments_einsteinErnst hM hJ hFM hFJ
    have h0 : (0 : Fin 3 → ℝ) ∈ {y : Fin 3 → ℝ | ∀ i, |y i| < 1 / 4} := fun i => by norm_num
    exact ⟨ρ, hρ, U, hfix, hA1 0 h0, hA2 0 h0, fun n => by rw [taylorTensor_evalX]; exact hjM n,
      fun n => by rw [taylorTensor_evalX]; exact hjJ n⟩
  · rintro ⟨ρ, hρ, U, -, hA1, hA2, hjM, hjJ⟩
    exact ⟨factorialClass_of_analyticAt hA1 hρ hjM, factorialClass_of_analyticAt hA2 hρ hjJ⟩

/-! ### Transport between `R3` and the coordinate chart -/

/-- The identification of `R3` with the coordinate chart `Fin 3 → ℝ`. -/
noncomputable abbrev eqv : R3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ

theorem eqv_ev (i : Fin 3) : eqv (ev i) = Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp [ev, eqv]
  · simp [ev, eqv, h]

theorem dd_comp_eqv (f : (Fin 3 → ℝ) → ℝ) (i : Fin 3) : dd i (f ∘ eqv) = pd i f ∘ eqv := by
  funext x
  simp only [dd, Function.comp_apply, pd]
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, eqv_ev]

theorem lapl_comp_eqv (f : (Fin 3 → ℝ) → ℝ) (x : R3) : lapl (f ∘ eqv) x = flatLap f (eqv x) := by
  simp only [lapl, flatLap, dd_comp_eqv, Function.comp_apply]

/-- **Smooth flat-harmonic potentials in the coordinate chart are real-analytic.** -/
theorem analyticOnNhd_of_flatLap_eq_zero {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u U) (hlap : ∀ y ∈ U, flatLap u y = 0) :
    AnalyticOnNhd ℝ u U := by
  have hU' : IsOpen (eqv ⁻¹' U) := hU.preimage eqv.continuous
  have hu' : ContDiffOn ℝ ∞ (u ∘ eqv) (eqv ⁻¹' U) :=
    hu.comp_continuousLinearMap (eqv : R3 →L[ℝ] (Fin 3 → ℝ))
  have h := analyticOnNhd_of_lapl_eq_zero hU' hu' fun x hx => by
    rw [lapl_comp_eqv]; exact hlap _ hx
  intro y hy
  have hy' : eqv.symm y ∈ eqv ⁻¹' U := by
    show eqv (eqv.symm y) ∈ U
    rw [eqv.apply_symm_apply]; exact hy
  have hS : AnalyticAt ℝ (eqv.symm : (Fin 3 → ℝ) → R3) y :=
    (eqv.symm : (Fin 3 → ℝ) →L[ℝ] R3).analyticAt y
  have hA := (h _ hy').comp hS
  have he : (u ∘ eqv) ∘ eqv.symm = u := by
    funext z; exact congrArg u (eqv.apply_symm_apply z)
  rwa [he] at hA

/-- **Regularity ⇒ analyticity ⇒ factorial moments** for the flat (Newtonian) end: a smooth
potential harmonic on a neighbourhood of the added point has moments of factorial class. -/
theorem factorialClass_of_smooth_harmonic {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u U) (hlap : ∀ y ∈ U, flatLap u y = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {M : (n : ℕ) → Tensor n}
    (hM : ∀ n, stfProj n (taylorTensor n u) = ρ ^ (n + 1) • M n) : FactorialClass M :=
  factorialClass_of_analyticAt (analyticOnNhd_of_flatLap_eq_zero hU hu hlap 0 h0) hρ hM

/-! ### Non-vacuity -/

/-- The hypotheses of `factorialClass_of_smooth_harmonic` are met by a smooth harmonic potential
on the open cube whose monopole is nonzero. -/
theorem smooth_harmonic_converse_witness :
    ∃ (u : (Fin 3 → ℝ) → ℝ) (ρ : ℝ) (M : (n : ℕ) → Tensor n), 0 < ρ ∧
      ContDiffOn ℝ ∞ u openCube ∧ (∀ y ∈ openCube, flatLap u y = 0) ∧
      (∀ n, stfProj n (taylorTensor n u) = ρ ^ (n + 1) • M n) ∧ M 0 ≠ 0 ∧ FactorialClass M := by
  obtain ⟨M, hM, hF, hM0⟩ := exists_stf_factorialClass
  obtain ⟨ρ, hρ, u, hA, hlap, hjet⟩ := harmonic_potential_function hM hF
  refine ⟨u, ρ, fun n => ρ⁻¹ • M n, hρ, hA.contDiffOn isOpen_openCube.uniqueDiffOn, hlap, fun n => ?_,
    ?_, ?_⟩
  · rw [hjet n, map_smul, stfProj_of_mem (hM n), smul_smul, pow_succ, mul_assoc,
      mul_inv_cancel₀ hρ.ne', mul_one]
  · exact smul_ne_zero (inv_ne_zero hρ.ne') hM0
  · exact factorialClass_of_smooth_harmonic isOpen_openCube zero_mem_openCube
      (hA.contDiffOn isOpen_openCube.uniqueDiffOn) hlap hρ fun n => by
        rw [hjet n, map_smul, stfProj_of_mem (hM n), smul_smul, pow_succ, mul_assoc,
          mul_inv_cancel₀ hρ.ne', mul_one]

/-- The two directions of `factorialClass_iff_analytic_radial_solution` are non-vacuous: the
monopole list with vanishing currents is realized. -/
theorem analytic_radial_solution_witness : ∃ M J : (n : ℕ) → Tensor n,
    (∀ n, M n ∈ stf n) ∧ (∀ n, J n ∈ stf n) ∧ M 0 ≠ 0 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, outerMap (harmonicSeed ρ M J) calF U = U ∧
      AnalyticAt ℝ (evalX U.1) 0 ∧ AnalyticAt ℝ (evalX U.2) 0 ∧
      (∀ n, stfProj n (taylorTensor n (evalX U.1)) = ρ ^ (n + 1) • M n) ∧
      (∀ n, stfProj n (taylorTensor n (evalX U.2)) = ρ ^ (n + 1) • J n) := by
  obtain ⟨M, hM, hF, hM0⟩ := exists_stf_factorialClass
  have hJ : ∀ n, (0 : Tensor n) ∈ stf n := fun n => (stf n).zero_mem
  have hFJ : FactorialClass (fun n => (0 : Tensor n)) := ⟨0, 0, fun n => by simp⟩
  exact ⟨M, fun n => 0, hM, hJ, hM0,
    (factorialClass_iff_analytic_radial_solution hM hJ).mp ⟨hF, hFJ⟩⟩

end StationaryEnds.Elliptic
