module

public import StationaryEnds.VacuumEndComplete
public import StationaryEnds.EllipticRegularity
public import StationaryEnds.RiemannianAppendix
public import StationaryEnds.ExteriorRigidity

/-!
# Theorem 1 (`thm:moments`): realization, converse and uniqueness in one statement

* `theorem1_4d_realization_and_nut`: for every factorial-class STF pair, the dichotomy on the
  current monopole: `J₀ = 0` gives a Ricci-flat, stationary, asymptotically flat four-dimensional
  vacuum end with the prescribed moments (`prescribed_moments_4d_vacuum`); `J₀ ≠ 0` gives the NUT
  obstruction (`prescribed_moments_nut_obstruction`).
* `theorem1_iff_converse`: factorial class `(1.6)` is equivalent to being the moments of an
  analytic radial-gauge Einstein–Ernst solution; it is necessary for the Hansen moments of every
  smooth Einstein–Ernst solution in harmonic coordinates (Müller zum Hagen analyticity,
  `factorialClass_of_smooth_einstein_ernst`); the prescribed-moment fixed point is unique in its
  ball; and asymptotic charts with `γ = I + O(R⁻²)` are unique up to a Euclidean motion
  (`ExteriorChartDecay.transition_rigid`), with the radial Gronwall uniqueness of Section 6.
* `theorem1_witnesses`: Kerr, the zero-mass orthogonal dipoles, the Schwarzschild radial-gauge
  potential (quasilinear converse) and the flat Einstein–Ernst solution.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Set MeasureTheory XSpace Metric
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-- Every rank-zero tensor is a multiple of the unit tensor. -/
theorem tensor0_eq_smul_unit (T : Tensor 0) : T = T Fin.elim0 • unitTensor0 := by
  ext i
  have hi : i = Fin.elim0 := Subsingleton.elim _ _
  subst hi
  simp [unitTensor0]

/-- **Theorem 1 in four dimensions: realization and the NUT dichotomy.** For every pair of STF
moment sequences of factorial class, either `J₀ = 0` and the prescribed-moment potentials define
a Ricci-flat, Lorentzian, stationary, asymptotically flat vacuum metric `-V(dt + α)² + V⁻¹γ` on an
exterior region with ADM mass `ρM₀` and the prescribed rescaled moments; or `J₀ ≠ 0` and the twist
form carries the NUT charge `-2ρJ₀`, so that no `C¹` shift one-form exists on any exterior region. -/
theorem theorem1_4d_realization_and_nut {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) :
    (J 0 = 0 →
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
        (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
        (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
        ∃ Rext K : ℝ, 0 < Rext ∧ 0 ≤ K ∧ ∃ α : E3 → E3 →L[ℝ] ℝ,
          ContDiffOn ℝ 3 α (exterior Rext) ∧
          (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
            (∀ μ ν, ricci (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) μ ν p = 0) ∧
            (vacuumMetric4 U α p)ᵀ = vacuumMetric4 U α p ∧
            IsLorentzian (vacuumMetric4 U α p) ∧ (vacuumMetric4 U α p).det < 0 ∧
            vacuumMetric4 U α p 0 0 < 0 ∧ (kelvinMetric (gEv U) (spat p)).PosDef ∧
            ∀ q : Fin 4 → ℝ, spat q = spat p → vacuumMetric4 U α q = vacuumMetric4 U α p) ∧
          (∀ y ∈ exterior Rext,
            (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = twistFormE3 U y u v) ∧
            α y y = 0 ∧ ‖α y‖ ≤ K / ‖y‖ ^ 2) ∧
          (∀ y : Fin 3 → ℝ, Rext < eucR y → ∀ i, |shiftComp α y i| ≤ K / eucR y ^ 2) ∧
          Tendsto (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) (comap eucR atTop) (𝓝 1) ∧
          Tendsto (vacuumMetric4 U α) (comap (fun p => eucR (spat p)) atTop) (𝓝 eta4) ∧
          ∃ c : ℝ, c • unitTensor0 = ρ • M 0 ∧
            Tendsto (fun y => eucR y * kelvinPot (evalX U.1) y) (comap eucR atTop) (𝓝 c)) ∧
    (J 0 ≠ 0 →
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
        (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
        (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
        ∃ Rext K : ℝ, 0 < Rext ∧ 0 ≤ K ∧
          (∀ y : E3, Rext < ‖y‖ → ∀ u v : E3,
            |twistFormE3 U y u v - (-2 * ρ * J 0 Fin.elim0) / ‖y‖ ^ 3 * triple y u v| ≤
              K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) ∧
          ∀ R₀ : ℝ, Rext ≤ R₀ → ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α (exterior R₀) ∧
            ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u =
              twistFormE3 U y u v) := by
  refine ⟨prescribed_moments_4d_vacuum hM hJ hFM hFJ, fun hJ0 => ?_⟩
  have hJ0' : J 0 Fin.elim0 ≠ 0 := by
    intro h
    apply hJ0
    rw [tensor0_eq_smul_unit (J 0), h, zero_smul]
  exact prescribed_moments_nut_obstruction hM hJ hFM hFJ (tensor0_eq_smul_unit (J 0)) hJ0'

/-- **Theorem 1: the moment problem and its converse.** For every pair of STF moment sequences:

1. **(1.6) ⇔ analytic completion.** `(M, J)` is of factorial class if and only if it is the list of
   rescaled moments of a fixed point of the radial-gauge Einstein–Ernst map whose two potentials
   are real-analytic at the added point.
2. **Regularity ⇒ (1.6).** The Hansen moments of every smooth solution of the stationary
   Einstein–Ernst system in harmonic coordinates near the added point with `γ(0) = I` are of
   factorial class (Müller zum Hagen analyticity).
3. **Uniqueness of the potentials.** For factorial-class data the prescribed-moment fixed point is
   unique in the `δ₀`-ball.
4. **Uniqueness of the chart.** Two exterior asymptotic charts with `γ = I + O(R⁻²)` related by a
   `C²` isometric transition of linear growth differ by a Euclidean motion up to `O(R⁻¹)`.
5. **Radial uniqueness.** A ray difference with `a = O(R⁻¹)`, `a' = O(R⁻²)` obeying the linearized
   radial equation vanishes on every tail `R ≥ T` with `T² > C`. -/
theorem theorem1_iff_converse {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) :
    ((FactorialClass M ∧ FactorialClass J) ↔
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, outerMap (harmonicSeed ρ M J) calF U = U ∧
        AnalyticAt ℝ (evalX U.1) 0 ∧ AnalyticAt ℝ (evalX U.2) 0 ∧
        (∀ n, stfProj n (taylorTensor n (evalX U.1)) = ρ ^ (n + 1) • M n) ∧
        (∀ n, stfProj n (taylorTensor n (evalX U.2)) = ρ ^ (n + 1) • J n)) ∧
    (∀ (Q : Fin 3 → Fin 3 → MvPolynomial Elliptic.QIdx ℝ) (V : Set Elliptic.R3)
      (γ ι : Fin 3 → Fin 3 → Elliptic.R3 → ℝ) (Y : Fin 3 → Elliptic.R3 → ℝ) (ρ : ℝ),
      IsOpen V → (0 : Elliptic.R3) ∈ V → Elliptic.EinsteinErnstHarmonic Q V γ ι Y →
      (∀ i j, γ i j 0 = Elliptic.kd i j) → 0 < ρ →
      (∀ n, stfProj n (taylorTensor n (Y 0 ∘ Elliptic.eqv.symm)) = ρ ^ (n + 1) • M n) →
      (∀ n, stfProj n (taylorTensor n (Y 1 ∘ Elliptic.eqv.symm)) = ρ ^ (n + 1) • J n) →
      FactorialClass M ∧ FactorialClass J) ∧
    (FactorialClass M → FactorialClass J →
      ∃ ρ > 0, ∃ U : Pot2, ‖U‖ ≤ delta0 ∧ outerMap (harmonicSeed ρ M J) calF U = U ∧
        (∀ V : Pot2, ‖V‖ ≤ delta0 → outerMap (harmonicSeed ρ M J) calF V = V → V = U) ∧
        (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
        (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n)) ∧
    (∀ (A B : RiemannianAppendix.ExteriorChartDecay) (F : E3 → E3) (c₀ C₂ : ℝ), 0 < c₀ →
      (∀ y, max A.R₀ B.R₀ ≤ ‖y‖ → DifferentiableAt ℝ F y) →
      (∀ y, max A.R₀ B.R₀ ≤ ‖y‖ → DifferentiableAt ℝ (fderiv ℝ F) y) →
      (∀ y, max A.R₀ B.R₀ ≤ ‖y‖ → ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ C₂ / ‖y‖ ^ 3) →
      (∀ y, max A.R₀ B.R₀ ≤ ‖y‖ → c₀ * ‖y‖ ≤ ‖F y‖) →
      (∀ y, max A.R₀ B.R₀ ≤ ‖y‖ →
        (fderiv ℝ F y).adjoint ∘L (B.γ (F y) ∘L fderiv ℝ F y) = A.γ y) →
      ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ ∃ c : E3, ∃ K : ℝ,
        ∀ y, 4 * max A.R₀ B.R₀ ≤ ‖y‖ →
          ‖fderiv ℝ F y - O‖ ≤ K / ‖y‖ ^ 2 ∧ ‖F y - (O y + c)‖ ≤ K / ‖y‖) ∧
    (∀ (a a' a'' : ℝ → E3) (T₀ Mb C : ℝ), 0 < T₀ → 0 ≤ C →
      (∀ R, T₀ ≤ R → HasDerivAt a (a' R) R) → (∀ R, T₀ ≤ R → HasDerivAt a' (a'' R) R) →
      (∀ R, T₀ ≤ R → ‖a R‖ ≤ Mb / R) → (∀ R, T₀ ≤ R → ‖a' R‖ ≤ Mb / R ^ 2) →
      (∀ R, T₀ ≤ R → ‖a'' R‖ ≤ C * (‖a R‖ / R ^ 4 + ‖a' R‖ / R ^ 3)) →
      ∀ T, T₀ ≤ T → C < T ^ 2 → ∀ R, T ≤ R → a R = 0) := by
  refine ⟨Elliptic.factorialClass_iff_analytic_radial_solution hM hJ,
    fun Q V γ ι Y ρ hV h0 hEE hγ0 hρ hYM hYJ =>
      Elliptic.factorialClass_of_smooth_einstein_ernst hV h0 hEE hγ0 hρ hYM hYJ,
    fun hFM hFJ => ?_,
    fun A B F c₀ C₂ hc₀ hF hDF hD2 hgrow hpull =>
      A.transition_rigid B hc₀ hF hDF hD2 hgrow hpull,
    fun a a' a'' T₀ Mb C hT₀ hC ha ha' hM hM' hode T hT hTC =>
      radial_gronwall_uniqueness hT₀ hC ha ha' hM hM' hode hT hTC⟩
  obtain ⟨⟨ρ, hρ, U, hU, hfix, huniq, hjM, hjJ, -⟩, -⟩ := thm_moments_complete hM hJ hFM hFJ
  exact ⟨ρ, hρ, U, hU, hfix, huniq, hjM, hjJ⟩

/-- **Non-vacuity of Theorem 1.** The four-dimensional realization applies to Kerr (`M₀ = 1`,
`a = 1/2`) and to the zero-mass orthogonal dipoles; the quasilinear converse applies to the
radial-gauge Schwarzschild potential `m / (1 - m²|x|²)` of every mass `m` (analytic, with
factorial-class moments and monopole `m`); and the Einstein–Ernst hypotheses are met by the flat
solution. -/
theorem theorem1_witnesses :
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧ U.1 ≠ 0 ∧ U.2 ≠ 0 ∧ evalX U.1 0 = ρ ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • kerrMm 1 (1 / 2) n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • kerrJm 1 (1 / 2) n) ∧
      ∃ Rext : ℝ, 0 < Rext ∧ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 3 α (exterior Rext) ∧
        ∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (vacuumMetric4 U α p) ∧ (vacuumMetric4 U α p).det < 0) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧ U.1 ≠ 0 ∧ U.2 ≠ 0 ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • dipoleM n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • dipoleJ n) ∧
      ∃ Rext : ℝ, 0 < Rext ∧ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 3 α (exterior Rext) ∧
        ∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (vacuumMetric4 U α p) ∧ (vacuumMetric4 U α p).det < 0) ∧
    (∀ m : ℝ, AnalyticOnNhd ℝ (Elliptic.schwPot m) (ball (0 : Elliptic.R3) (Elliptic.schwRad m)) ∧
      (∀ x ∈ ball (0 : Elliptic.R3) (Elliptic.schwRad m), Elliptic.lapl (Elliptic.schwPot m) x =
        8 * Elliptic.schwPot m x ^ 3 - 2 * m * Elliptic.schwPot m x ^ 2) ∧
      ∃ Mo : (n : ℕ) → Tensor n,
        (∀ n, stfProj n (taylorTensor n (Elliptic.schwPot m ∘ Elliptic.eqv.symm)) =
          (1 : ℝ) ^ (n + 1) • Mo n) ∧ Mo 0 Fin.elim0 = m ∧ FactorialClass Mo) ∧
    (∃ (Q : Fin 3 → Fin 3 → MvPolynomial Elliptic.QIdx ℝ) (γ ι : Fin 3 → Fin 3 → Elliptic.R3 → ℝ)
      (Y : Fin 3 → Elliptic.R3 → ℝ), Elliptic.EinsteinErnstHarmonic Q Set.univ γ ι Y ∧
      (∀ i j, γ i j 0 = Elliptic.kd i j) ∧ Y 2 0 = 1 / 2) := by
  refine ⟨kerr_4d_vacuum_witness, zero_mass_dipole_4d_vacuum_witness, fun m => ?_,
    Elliptic.einstein_ernst_minkowski_witness⟩
  obtain ⟨-, hlap, han, Mo, hMo, hMo0, hF⟩ := Elliptic.schwarzschild_potential_witness m
  exact ⟨han, hlap, Mo, hMo, hMo0, hF⟩

end StationaryEnds
