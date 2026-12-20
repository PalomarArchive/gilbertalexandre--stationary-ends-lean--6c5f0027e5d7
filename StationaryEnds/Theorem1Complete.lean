module

public import StationaryEnds.STFNullComplete
public import StationaryEnds.ExteriorRigidity
public import StationaryEnds.ShiftPrimitive
public import StationaryEnds.NutObstruction
public import StationaryEnds.OrbitConservation
public import StationaryEnds.InnerContraction

/-!
# Theorem 1 (`thm:moments`): the assembled statement and its non-vacuity

This module assembles the formalized content of Theorem 1 of `Stationary-Ends.tex` for arbitrary
STF moment data of factorial class, with no sign condition on the mass `M₀` (zero mass included).

* `thm_moments_complete`, for every STF pair `(M, J)` of factorial class:
  (a) Proposition 11 for the actual Einstein–Ernst operator (`prescribed_moments_einsteinErnst`):
  a dilation `ρ > 0` and a unique small potential pair with STF jets `ρⁿ⁺¹ Mₙ`, `ρⁿ⁺¹ Jₙ`, solving
  `ΔU = ℱ(U)` and real analytic on the quarter-cube; (b) unique origin centering at every occupied
  rank (`unique_origin_centering_general_rank`); (c) in the centered unit-mass gauge
  (`M₀ = 1`, `J₀ = 0`, `M₁ = 0`), the rank-graded factorial-class null data of Proposition 18 and
  their inversion (`prop_null_stf_complete` through `momentSeries`); (d) the exterior package
  `SectionSixPackage` on `ℝ³`.
* `SectionSixPackage`: the flat conservation law `div (T - ½ λ δ) = 0` on the Ernst hyperboloid
  (`flat_conservation_law`), the global shift primitive (`exists_shift_primitive`), the NUT
  obstruction for `J₀ ≠ 0` (`nut_flux_obstruction`), radial Gronwall chart uniqueness
  (`radial_gronwall_uniqueness`), the escaping-flow invariant (`escaping_invariant`), and the
  Killing-algebra eliminations (`lorentz_generator_eq_zero_of_bounded`,
  `timelike_rotation_eq_zero`).
* Non-vacuity: `kerr_stationary_end_witness` (Kerr with `M₀ = m > 0`, `a ≠ 0`, i.e. the moments
  `m Mₙ^{Kerr}(a)`, `m Jₙ^{Kerr}(a)`) and `zero_mass_orthogonal_dipole_witness` (`M₀ = J₀ = 0`,
  orthogonal non-parallel dipoles `M₁ = e₀`, `J₁ = e₁`, all other moments zero), each with a
  nonzero prescribed-moment potential pair.

The curved-metric conservation law and the radial Jacobi identity (`CurvedConservation`), the
ADM flux and the linearization `DF → O` of chart-uniqueness Step 1 (`AsymptoticChart`), and the
Kaluza–Klein reconstruction with the explicit exterior metric (`CurvedSpacetimeLift`) are
formalized downstream of this module. Not formalized: the contracted Bianchi identity, the
four-dimensional Kaluza–Klein Ricci reduction, and the derivation of the monopole asymptotics of
`F` from `ω = 2J₀/R + O(R⁻²)`; the analytic statements above take the decay and monopole
asymptotics of `F`, the ray ODE inequality and the asymptotic form of a Killing field as
hypotheses.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Set Matrix XSpace

/-! ### Scalar multiples and dipole sequences -/

theorem factorialClass_smul {T : (n : ℕ) → Tensor n} (c : ℝ) (hT : FactorialClass T) :
    FactorialClass (fun n => c • T n) := by
  obtain ⟨C, L, h⟩ := hT
  refine ⟨|c| * C, L, fun n => ?_⟩
  have h1 := h n
  rw [abs_of_nonneg (norm_nonneg _)] at h1 ⊢
  rw [norm_smul, Real.norm_eq_abs]
  calc |c| * ‖T n‖ ≤ |c| * (C * L ^ n * n.factorial) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ = |c| * C * L ^ n * n.factorial := by ring

/-- The unit vector `e₁`. -/
noncomputable abbrev e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

/-- The moment sequence whose only nonzero entry is the dipole `M₁ = v`. -/
noncomputable def dipoleSeq (v : EuclideanSpace ℝ (Fin 3)) : (n : ℕ) → Tensor n
  | 0 => 0
  | 1 => vecToTensor1 v
  | _ + 2 => 0

theorem dipoleSeq_mem_stf (v : EuclideanSpace ℝ (Fin 3)) (n : ℕ) : dipoleSeq v n ∈ stf n := by
  match n with
  | 0 => exact (stf 0).zero_mem
  | 1 => exact mem_stf_one _
  | _ + 2 => exact (stf _).zero_mem

theorem factorialClass_dipoleSeq (v : EuclideanSpace ℝ (Fin 3)) : FactorialClass (dipoleSeq v) := by
  refine ⟨‖vecToTensor1 v‖, 1, fun n => ?_⟩
  match n with
  | 0 => simp [dipoleSeq]
  | 1 => simp [dipoleSeq]
  | k + 2 =>
    simp only [dipoleSeq, norm_zero, abs_zero, one_pow, mul_one]
    positivity

theorem vecToTensor1_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) : vecToTensor1 v ≠ 0 := by
  intro h
  apply hv
  ext a
  have := congrArg (fun T : Tensor 1 => T (fun _ => a)) h
  simpa [vecToTensor1] using this

theorem inner_vecToTensor1 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (vecToTensor1 u) (vecToTensor1 v) = inner ℝ u v := by
  simp only [PiLp.inner_apply, vecToTensor1]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ (fun _ => rfl)

/-- The zero-mass dipole data `M₁ = e₀`, all other mass moments zero. -/
noncomputable def dipoleM : (n : ℕ) → Tensor n := dipoleSeq e0

/-- The zero-mass dipole data `J₁ = e₁`, all other current moments zero. -/
noncomputable def dipoleJ : (n : ℕ) → Tensor n := dipoleSeq e1

/-! ### Nonvanishing of the prescribed potential -/

theorem pot_ne_zero_of_jet {ρ : ℝ} (hρ : 0 < ρ) {U : Pot2} {n : ℕ} {T : Tensor n}
    (hT : T ≠ 0) (h : stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • T) : U ≠ 0 := by
  rintro rfl
  have h0 : jetAtZero n (0 : Pot2).1 = 0 := map_zero (jetL 2 n)
  rw [h0, map_zero] at h
  exact hT ((smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hρ.ne'))

theorem pot_ne_zero_of_jet' {ρ : ℝ} (hρ : 0 < ρ) {U : Pot2} {n : ℕ} {T : Tensor n}
    (hT : T ≠ 0) (h : stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • T) : U ≠ 0 := by
  rintro rfl
  have h0 : jetAtZero n (0 : Pot2).2 = 0 := map_zero (jetL 2 n)
  rw [h0, map_zero] at h
  exact hT ((smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hρ.ne'))

/-! ### Null data of centered unit-mass moment lists -/

section NullData

open PowerSeries SeriesL1

/-- **Proposition 18 for tensor moment lists**: centered unit-mass STF data of factorial class
have rank-graded factorial-class null data, mapped back to the moments by `pairBwd`. -/
theorem null_data_of_moments {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J)
    (hM0 : M 0 = unitT) (hJ0 : J 0 = 0) (hM1 : M 1 = 0) :
    HasShift 0 (pairFwd (momentSeries M) (momentSeries J)).1 ∧
      HasShift 2 (pairFwd (momentSeries M) (momentSeries J)).2 ∧
      FactClass (psJet (pairFwd (momentSeries M) (momentSeries J)).1) ∧
      FactClass (psJet (pairFwd (momentSeries M) (momentSeries J)).2) ∧
      coeff 0 (pairFwd (momentSeries M) (momentSeries J)).1 = 0 ∧
      pairBwd (pairFwd (momentSeries M) (momentSeries J)).1
        (pairFwd (momentSeries M) (momentSeries J)).2 = (momentSeries M, momentSeries J) :=
  prop_null_stf_complete.1 _ _ (momentSeries_coeff_zero hM0) (momentSeries_coeff_eq_zero hJ0)
    (momentSeries_coeff_eq_zero hM1) (hasShift_momentSeries _) (hasShift_momentSeries _)
    ((factClass_momentSeries_iff hM).mpr hFM) ((factClass_momentSeries_iff hJ).mpr hFJ)

end NullData

/-! ### The exterior package of Section 6 on `ℝ³` -/

/-- The formalized exterior steps of Sections 3 and 6 on `ℝ³`: the flat conservation law on the
Ernst hyperboloid, the global shift primitive, the NUT obstruction, radial Gronwall uniqueness of
the chart, the
escaping-flow invariant, and the Killing-algebra eliminations. -/
def SectionSixPackage : Prop :=
  (∀ (U : Set (Fin 3 → ℝ)) (Y : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ), IsOpen U →
    ContDiffOn ℝ 2 Y U → (∀ y ∈ U, minkowski21L (Y y) (Y y) = -1 / 4) → x ∈ U →
    flatLap Y x = (2 * stressTrace minkowski21L Y x) • Y x → ∀ j : Fin 3,
      ∑ i, pd i (stressT minkowski21L Y i j) x - (1 / 2) * pd j (stressTrace minkowski21L Y) x =
        0) ∧
  (∀ (F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (R₀ K : ℝ), DecayingClosedForm F R₀ K →
    ∃ α : E3 → E3 →L[ℝ] ℝ, ∀ y ∈ exterior R₀, DifferentiableAt ℝ α y ∧
      (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) ∧ α y y = 0 ∧
      ‖α y‖ ≤ K / ‖y‖ ^ 2) ∧
  (∀ (F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (R₀ c K : ℝ), c ≠ 0 → 0 ≤ K →
    (∀ y : E3, R₀ < ‖y‖ → ∀ u v,
      |F y u v - c / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) →
    ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α (exterior R₀) ∧
      ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) ∧
  (∀ (a a' a'' : ℝ → E3) (T₀ M C T : ℝ), 0 < T₀ → 0 ≤ C →
    (∀ R, T₀ ≤ R → HasDerivAt a (a' R) R) → (∀ R, T₀ ≤ R → HasDerivAt a' (a'' R) R) →
    (∀ R, T₀ ≤ R → ‖a R‖ ≤ M / R) → (∀ R, T₀ ≤ R → ‖a' R‖ ≤ M / R ^ 2) →
    (∀ R, T₀ ≤ R → ‖a'' R‖ ≤ C * (‖a R‖ / R ^ 4 + ‖a' R‖ / R ^ 3)) →
    T₀ ≤ T → C < T ^ 2 → ∀ R, T ≤ R → a R = 0) ∧
  (∀ (R₀ : ℝ) (c : E3) (b : E3 → E3) (γ : ℝ → E3) (S : E3 → ℝ) (Sinf : ℝ), 0 < R₀ → c ≠ 0 →
    (∀ y, R₀ ≤ ‖y‖ → ‖b y - c‖ ≤ ‖c‖ / 2) → 6 * R₀ < ‖γ 0‖ →
    (∀ t, 0 ≤ t →
      HasDerivAt γ ((if 0 ≤ inner ℝ (γ 0) c then (1 : ℝ) else -1) • b (γ t)) t) →
    Tendsto S (comap (fun y => ‖y‖) atTop) (𝓝 Sinf) → (∀ t, 0 ≤ t → S (γ t) = S (γ 0)) →
    S (γ 0) = Sinf) ∧
  (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (Y Err : (Fin 3 → ℝ) → (Fin 4 → ℝ)) (β C K R₁ : ℝ),
    IsLorentzSkew A → 0 < β → (∀ y, R₁ ≤ ‖y‖ → Y y = A *ᵥ spatial y + Err y) →
    (∀ y, R₁ ≤ ‖y‖ → ‖Err y‖ ≤ C * ‖y‖ ^ (1 - β)) → (∀ y, R₁ ≤ ‖y‖ → ‖Y y‖ ≤ K) → A = 0) ∧
  (∀ (Ω : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : ℝ) (c : Fin 3 → ℝ)
    (g : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (Y Err : (Fin 3 → ℝ) → (Fin 4 → ℝ))
    (β C R₁ : ℝ), 0 < β →
    (∀ y, R₁ ≤ ‖y‖ → ∀ i j, |g y i j - minkowski4 i j| ≤ C * ‖y‖ ^ (-β)) →
    (∀ y, R₁ ≤ ‖y‖ → Y y = Pi.single 0 c₀ + spatial (Ω *ᵥ y + c) + Err y) →
    (∀ y, R₁ ≤ ‖y‖ → ‖Err y‖ ≤ C * ‖y‖ ^ (1 - β)) →
    (∀ y, R₁ ≤ ‖y‖ → Y y ⬝ᵥ (g y *ᵥ Y y) < 0) → Ω = 0)

theorem sectionSixPackage : SectionSixPackage :=
  ⟨fun _ _ _ hU hY hc hx hharm j =>
      flat_conservation_law minkowski21L_symm hU hY hc hx hharm j,
    fun _ _ _ hF => exists_shift_primitive hF,
    fun _ _ _ _ hc hK hF => nut_flux_obstruction hc hK hF,
    fun _ _ _ _ _ _ _ hT₀ hC ha ha' hM hM' hode hT hTC =>
      radial_gronwall_uniqueness hT₀ hC ha ha' hM hM' hode hT hTC,
    fun _ _ _ _ _ _ hR₀ hc hb hγ0 hγ hS hinv => escaping_invariant hR₀ hc hb hγ0 hγ hS hinv,
    fun _ _ _ _ _ _ _ hA hβ hY hE hK => lorentz_generator_eq_zero_of_bounded hA hβ hY hE hK,
    fun _ _ _ _ _ _ _ _ _ hβ hg hY hE htime => timelike_rotation_eq_zero hβ hg hY hE htime⟩

/-! ### Theorem 1 -/

section Theorem1

open PowerSeries SeriesL1

/-- **Theorem 1 (`thm:moments`), formalized content.** For every pair of STF moment sequences of
factorial class, with any value of the mass `M₀` (zero included): (a) Proposition 11 for the
Einstein–Ernst operator produces the prescribed-moment potential pair; (b) every occupied rank has
a unique origin centering; (c) centered unit-mass data have rank-graded factorial-class null data
inverting back to the moments; (d) the exterior steps of Sections 3 and 6 hold on `ℝ³`. -/
theorem thm_moments_complete {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) :
    (∃ ρ > 0, ∃ U : Pot2, ‖U‖ ≤ delta0 ∧ outerMap (harmonicSeed ρ M J) calF U = U ∧
      (∀ V : Pot2, ‖V‖ ≤ delta0 → outerMap (harmonicSeed ρ M J) calF V = V → V = U) ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
      (∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
        ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
          evalX (calF U).1 x ∧
        ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
          evalX (calF U).2 x) ∧
      AnalyticOnNhd ℝ (evalX U.1) {y | ∀ i, |y i| < 1 / 4} ∧
      AnalyticOnNhd ℝ (evalX U.2) {y | ∀ i, |y i| < 1 / 4}) ∧
    (∀ ℓ, (M ℓ ≠ 0 ∨ J ℓ ≠ 0) → ∀ a_coeff : ℝ, a_coeff ≠ 0 →
      ∀ P_next : WithLp 2 (Tensor (1 + ℓ) × Tensor (1 + ℓ)),
        ∃! v : EuclideanSpace ℝ (Fin 3), ∀ u : EuclideanSpace ℝ (Fin 3),
          inner ℝ (centeringMap (M ℓ) (J ℓ) u)
            (P_next - a_coeff • centeringMap (M ℓ) (J ℓ) v) = 0) ∧
    (M 0 = unitT → J 0 = 0 → M 1 = 0 →
      HasShift 0 (pairFwd (momentSeries M) (momentSeries J)).1 ∧
      HasShift 2 (pairFwd (momentSeries M) (momentSeries J)).2 ∧
      FactClass (psJet (pairFwd (momentSeries M) (momentSeries J)).1) ∧
      FactClass (psJet (pairFwd (momentSeries M) (momentSeries J)).2) ∧
      coeff 0 (pairFwd (momentSeries M) (momentSeries J)).1 = 0 ∧
      pairBwd (pairFwd (momentSeries M) (momentSeries J)).1
        (pairFwd (momentSeries M) (momentSeries J)).2 = (momentSeries M, momentSeries J)) ∧
    SectionSixPackage :=
  ⟨prescribed_moments_einsteinErnst hM hJ hFM hFJ,
    fun ℓ hMJ a_coeff ha P_next =>
      unique_origin_centering_general_rank (hM ℓ) (hJ ℓ) hMJ a_coeff ha P_next,
    fun hM0 hJ0 hM1 => null_data_of_moments hM hJ hFM hFJ hM0 hJ0 hM1,
    sectionSixPackage⟩

end Theorem1

/-! ### Non-vacuity -/

/-- The Kerr mass moments with mass `m`: `m Mₙ^{Kerr}(a)`. -/
noncomputable def kerrMm (m a : ℝ) (n : ℕ) : Tensor n := m • kerrM a n

/-- The Kerr current moments with mass `m`: `m Jₙ^{Kerr}(a)`. -/
noncomputable def kerrJm (m a : ℝ) (n : ℕ) : Tensor n := m • kerrJ a n

section Witnesses

open PowerSeries SeriesL1

/-- **Non-vacuity of Theorem 1: Kerr** (`M₀ = m > 0`, `a ≠ 0`). The moments `m Mₙ^{Kerr}(a)`,
`m Jₙ^{Kerr}(a)` are STF, of factorial class and centered (`J₀ = 0`, `M₁ = 0`) with positive mass
and nonzero spin dipole; Theorem 1 produces a nonzero prescribed-moment potential pair; and the
unit-mass Kerr moments have nonzero rank-graded null data inverting back to them. -/
theorem kerr_stationary_end_witness {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0) :
    (∀ n, kerrMm m a n ∈ stf n) ∧ (∀ n, kerrJm m a n ∈ stf n) ∧
      FactorialClass (kerrMm m a) ∧ FactorialClass (kerrJm m a) ∧
      kerrMm m a 0 = m • unitTensor0 ∧ kerrMm m a 0 ≠ 0 ∧ kerrJm m a 0 = 0 ∧
      kerrMm m a 1 = 0 ∧ kerrJm m a 1 ≠ 0 ∧
      (∃ ρ > 0, ∃ U : Pot2, U ≠ 0 ∧ ‖U‖ ≤ delta0 ∧
        outerMap (harmonicSeed ρ (kerrMm m a) (kerrJm m a)) calF U = U ∧
        (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • kerrMm m a n) ∧
        (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • kerrJm m a n)) ∧
      (∀ a_coeff : ℝ, a_coeff ≠ 0 → ∀ P_next : WithLp 2 (Tensor (1 + 0) × Tensor (1 + 0)),
        ∃! v : EuclideanSpace ℝ (Fin 3), ∀ u : EuclideanSpace ℝ (Fin 3),
          inner ℝ (centeringMap (kerrMm m a 0) (kerrJm m a 0) u)
            (P_next - a_coeff • centeringMap (kerrMm m a 0) (kerrJm m a 0) v) = 0) ∧
      HasShift 0 (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).1 ∧
      HasShift 2 (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).2 ∧
      (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).1 ≠ 0 ∧
      pairBwd (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).1
        (pairFwd (momentSeries (kerrM a)) (momentSeries (kerrJ a))).2 =
        (momentSeries (kerrM a), momentSeries (kerrJ a)) := by
  obtain ⟨hM0, hJ0, hM1, hJ1⟩ := kerr_centered a ha
  have hM : ∀ n, kerrMm m a n ∈ stf n := fun n => (stf n).smul_mem _ (kerr_mem_stf a n).1
  have hJ : ∀ n, kerrJm m a n ∈ stf n := fun n => (stf n).smul_mem _ (kerr_mem_stf a n).2
  have hFM : FactorialClass (kerrMm m a) := factorialClass_smul m (factorialClass_kerr a).1
  have hFJ : FactorialClass (kerrJm m a) := factorialClass_smul m (factorialClass_kerr a).2
  have hMm0 : kerrMm m a 0 = m • unitTensor0 := by rw [kerrMm, hM0]
  have hMm0' : kerrMm m a 0 ≠ 0 := by
    rw [hMm0]; exact smul_ne_zero hm.ne' unitTensor0_ne_zero
  have hJm0 : kerrJm m a 0 = 0 := by rw [kerrJm, hJ0, smul_zero]
  have hMm1 : kerrMm m a 1 = 0 := by rw [kerrMm, hM1, smul_zero]
  have hJm1 : kerrJm m a 1 ≠ 0 := by rw [kerrJm]; exact smul_ne_zero hm.ne' hJ1
  obtain ⟨⟨ρ, hρ, U, hU, hfix, -, hjM, hjJ, -⟩, hcent, -, -⟩ :=
    thm_moments_complete hM hJ hFM hFJ
  obtain ⟨h1, h2, -, -, h5, h6⟩ := prop_null_kerr_witness a ha
  exact ⟨hM, hJ, hFM, hFJ, hMm0, hMm0', hJm0, hMm1, hJm1,
    ⟨ρ, hρ, U, pot_ne_zero_of_jet hρ hMm0' (hjM 0), hU, hfix, hjM, hjJ⟩,
    hcent 0 (Or.inl hMm0'), h1, h2, h5, h6⟩

/-- **Non-vacuity of Theorem 1 at zero mass: orthogonal dipoles.** The data `M₀ = J₀ = 0`,
`M₁ = e₀`, `J₁ = e₁` (all other moments zero) are STF and of factorial class, the dipoles are
nonzero, orthogonal and not parallel (so the data are not axisymmetric about a common axis),
Theorem 1 produces a nonzero prescribed-moment potential pair, and the least occupied rank `1` has
a unique origin centering. -/
theorem zero_mass_orthogonal_dipole_witness :
    (∀ n, dipoleM n ∈ stf n) ∧ (∀ n, dipoleJ n ∈ stf n) ∧
      FactorialClass dipoleM ∧ FactorialClass dipoleJ ∧
      dipoleM 0 = 0 ∧ dipoleJ 0 = 0 ∧ dipoleM 1 ≠ 0 ∧ dipoleJ 1 ≠ 0 ∧
      inner ℝ (dipoleM 1) (dipoleJ 1) = 0 ∧ (∀ c : ℝ, dipoleJ 1 ≠ c • dipoleM 1) ∧
      (∀ n, 2 ≤ n → dipoleM n = 0 ∧ dipoleJ n = 0) ∧
      (∃ ρ > 0, ∃ U : Pot2, U ≠ 0 ∧ ‖U‖ ≤ delta0 ∧
        outerMap (harmonicSeed ρ dipoleM dipoleJ) calF U = U ∧
        (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • dipoleM n) ∧
        (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • dipoleJ n)) ∧
      (∀ a_coeff : ℝ, a_coeff ≠ 0 → ∀ P_next : WithLp 2 (Tensor (1 + 1) × Tensor (1 + 1)),
        ∃! v : EuclideanSpace ℝ (Fin 3), ∀ u : EuclideanSpace ℝ (Fin 3),
          inner ℝ (centeringMap (dipoleM 1) (dipoleJ 1) u)
            (P_next - a_coeff • centeringMap (dipoleM 1) (dipoleJ 1) v) = 0) := by
  have hM : ∀ n, dipoleM n ∈ stf n := dipoleSeq_mem_stf e0
  have hJ : ∀ n, dipoleJ n ∈ stf n := dipoleSeq_mem_stf e1
  have hFM : FactorialClass dipoleM := factorialClass_dipoleSeq e0
  have hFJ : FactorialClass dipoleJ := factorialClass_dipoleSeq e1
  have he0 : (e0 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h; simp at this
  have he1 : (e1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h; simp at this
  have hM1 : dipoleM 1 ≠ 0 := vecToTensor1_ne_zero he0
  have hJ1 : dipoleJ 1 ≠ 0 := vecToTensor1_ne_zero he1
  have horth : inner ℝ (dipoleM 1) (dipoleJ 1) = 0 := by
    show inner ℝ (vecToTensor1 e0) (vecToTensor1 e1) = 0
    rw [inner_vecToTensor1]
    simp [EuclideanSpace.inner_single_left]
  have hpar : ∀ c : ℝ, dipoleJ 1 ≠ c • dipoleM 1 := fun c h => by
    have := congrArg (fun T : Tensor 1 => T (fun _ => 1)) h
    simp [dipoleJ, dipoleM, dipoleSeq, vecToTensor1] at this
  have hhigh : ∀ n, 2 ≤ n → dipoleM n = 0 ∧ dipoleJ n = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact ⟨rfl, rfl⟩
  obtain ⟨⟨ρ, hρ, U, hU, hfix, -, hjM, hjJ, -⟩, hcent, -, -⟩ :=
    thm_moments_complete hM hJ hFM hFJ
  exact ⟨hM, hJ, hFM, hFJ, rfl, rfl, hM1, hJ1, horth, hpar, hhigh,
    ⟨ρ, hρ, U, pot_ne_zero_of_jet hρ hM1 (hjM 1), hU, hfix, hjM, hjJ⟩, hcent 1 (Or.inl hM1)⟩

end Witnesses

end StationaryEnds
