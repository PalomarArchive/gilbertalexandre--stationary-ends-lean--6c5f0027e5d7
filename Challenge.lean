module

public import Mathlib

/-!
# Advertised statements for `StationaryEnds`

Trusted statement surface of `StationaryEnds`, companion to *Stationary vacuum ends and their
multipole moments* (<https://doi.org/10.5281/zenodo.25266611>, Hexagon `2612.03416`). Imports only
Mathlib; every definition is a proof-free `def` or `abbrev`, repeated verbatim in `Solution.lean`.

The ten flagship theorems span three result groups:
* **`O(3)`-equivariant graded `ℓ¹` STF Banach algebra & projected jet calculus** (`STF`,
  `Normalization`, Appendix B, eq. (1.6)): projection absorption, commutativity and associativity
  of the 3D STF product, rank-wise contractivity and truncated `ℓ¹` Cauchy-convolution
  submultiplicativity, `O(3)` isometric algebra automorphisms preserving the `(M1)` factorial
  growth class, and the commutator-free iterated projected Leibniz rule.
* **Quotient-binomial norm algebra & flat Laplace right-inverse constants** (`QuotientBinomial`,
  Lemma 5, eq. (3.1)): Vandermonde submultiplicativity (constant `1`), polynomial radial lift
  identity over any commutative `ℝ`-algebra with three coordinate derivations, exact lift ratios
  `3/4`, `8/15`, `≤ 25/48` (degree `≥ 4`), trace-defect contraction `< 1/4`, and Neumann sum
  `≤ 25/36 < 3/4`.
* **Null-geodesic differential-algebra recurrences & Kerr ray invariant** (`Recurrence`,
  `Inversion`, Proposition 18, Appendix B): `(M3)` formal-power recurrence with curvature
  cancellation, `(M4)` Ricci-data inversion, and constancy `4 a²` of the Kerr ray invariant.

Supporting radial-gauge, centering, and one-dimensional logarithmic-capacity / weighted-integral
lemmas (`RadialGauge`, `PhysicalCompleteness`) live in the library. Infinite-dimensional Banach
fixed points, 3D elliptic integration by parts, Schauder/Morrey–Nirenberg regularity, Killing
Gronwall bounds, and the 3D Riemannian geometry of Section 9.2 and Appendix A remain in the paper
and are not formalized here.
-/

@[expose] public section

namespace StationaryEnds.Challenge
open Finset

/-! ## `O(3)`-equivariant graded `ℓ¹` STF tensor algebra and projected jet calculus -/

/-- Real covariant rank-`n` tensors on `ℝ³` (`Fin n → Fin 3`) with the Frobenius `L²` norm. -/
abbrev Tensor (n : ℕ) := EuclideanSpace ℝ (Fin n → Fin 3)
/-- Tensor product `(a ⊗ b)_{IJ} = a_I b_J` (first `n` slots belong to `a`). -/
def tprod {n m : ℕ} (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  WithLp.toLp 2 (fun i => a (i ∘ Fin.castAdd m) * b (i ∘ Fin.natAdd n))
/-- Slot relabelling along a bijection `e`: `(reindex e T)_i = T_{i ∘ e}`. -/
def reindex {p q : ℕ} (e : Fin p ≃ Fin q) (T : Tensor p) : Tensor q :=
  WithLp.toLp 2 (fun i => T (i ∘ e))
/-- Symmetry under every slot permutation. -/
def IsSymm {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n → Fin 3), T (i ∘ σ) = T i
/-- Vanishing Euclidean trace over every pair of distinct slots. -/
def IsTraceFree {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (i : Fin n → Fin 3) (p q : Fin n), p ≠ q →
    ∑ c : Fin 3, T (Function.update (Function.update i p c) q c) = 0
/-- Subspace of symmetric trace-free (STF) rank-`n` tensors. -/
def stf (n : ℕ) : Submodule ℝ (Tensor n) :=
  Submodule.span ℝ {T | IsSymm T ∧ IsTraceFree T}
/-- Orthogonal projection onto the rank-`n` STF subspace. -/
noncomputable def stfProj (n : ℕ) : Tensor n →L[ℝ] Tensor n := (stf n).starProjection
/-- STF product: tensor product followed by orthogonal STF projection. -/
noncomputable def stfMul {n m : ℕ} (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  stfProj (n + m) (tprod a b)
/-- Simultaneous `3 × 3` matrix action `(R · T)_{i₁…iₙ} = ∑_j R_{i₁j₁} ⋯ R_{iₙjₙ} T_{j₁…jₙ}`. -/
def rot {n : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) : Tensor n :=
  WithLp.toLp 2 (fun i => ∑ j, (∏ k, R (i k) (j k)) * T j)
/-- Moment growth bound `|T n| ≤ C Lⁿ n!` of (M1). -/
def FactorialBound (T : ℕ → ℝ) : Prop := ∃ C L : ℝ, ∀ n, |T n| ≤ C * L ^ n * n.factorial
/-- Sequence of rank-`n` tensors whose Hilbert norms satisfy `FactorialBound`. -/
def FactorialClass (T : (n : ℕ) → Tensor n) : Prop := FactorialBound (fun n => ‖T n‖)

/-- **Projection absorption, commutativity, and associativity of the 3D STF product** across all
ranks up to canonical slot bijections. -/
theorem stfMul_comm_assoc :
    (∀ {n m : ℕ} (a : Tensor n) (b : Tensor m), stfMul (stfProj n a) b = stfMul a b) ∧
    (∀ {n m : ℕ} (a : Tensor n) (b : Tensor m), stfMul b a = reindex finAddFlip (stfMul a b)) ∧
    (∀ {n m k : ℕ} (a : Tensor n) (b : Tensor m) (c : Tensor k),
      stfMul (stfMul a b) c = reindex (finCongr (add_assoc n m k).symm) (stfMul a (stfMul b c))) := by sorry

/-- **Contractivity and truncated `ℓ¹` graded Banach-algebra inequality** for the Cauchy STF
product over `Finset.antidiagonal` (submultiplicative with constant `1` at every truncation `N`). -/
theorem l1_norm_gmul_le :
    (∀ {n m : ℕ} (a : Tensor n) (b : Tensor m), ‖stfMul a b‖ ≤ ‖a‖ * ‖b‖) ∧
    (∀ (a b : (n : ℕ) → Tensor n) (N : ℕ),
      ∑ n ∈ range N,
        ‖∑ p ∈ (antidiagonal n).attach,
          reindex (finCongr (Finset.HasAntidiagonal.mem_antidiagonal.mp p.2))
            (stfMul (a p.1.1) (b p.1.2))‖ ≤
        (∑ n ∈ range N, ‖a n‖) * ∑ n ∈ range N, ‖b n‖) := by sorry

/-- **`O(3)` isometric STF algebra automorphisms and `(M1)` factorial growth invariance.** Every
orthogonal `3 × 3` matrix acts isometrically in all ranks, commutes with `stfProj`, distributes
over `stfMul`, and preserves `FactorialClass`. -/
theorem rot_stf_equivariance (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) :
    (∀ {n : ℕ} (T : Tensor n), ‖rot R T‖ = ‖T‖) ∧
    (∀ {n : ℕ} (T : Tensor n), rot R (stfProj n T) = stfProj n (rot R T)) ∧
    (∀ {n m : ℕ} (a : Tensor n) (b : Tensor m),
      rot R (stfMul a b) = stfMul (rot R a) (rot R b)) ∧
    (∀ T : (n : ℕ) → Tensor n, FactorialClass (fun n => rot R (T n)) ↔ FactorialClass T) := by sorry

/-- **Iterated projected Leibniz rule** for `D = pr ∘ nab` on `a ⋆ b = pr (a * b)` when `pr` is an
idempotent projection absorbing inner projections and `pr ∘ nab ∘ pr = pr ∘ nab`. -/
theorem projected_leibniz_iterate {A : Type*} [NonUnitalNonAssocRing A] (pr nab : A →+ A)
    (hidem : ∀ a, pr (pr a) = pr a) (hmul : ∀ a b, pr (a * b) = pr (pr a * pr b))
    (hder : ∀ a b, nab (a * b) = nab a * b + a * nab b)
    (hcomm : ∀ a, pr (nab (pr a)) = pr (nab a)) (a b : A) (j : ℕ) :
    (⇑(pr.comp nab))^[j] (pr (a * b)) =
      ∑ i ∈ range (j + 1),
        j.choose i • pr ((⇑(pr.comp nab))^[i] a * (⇑(pr.comp nab))^[j - i] b) := by sorry

/-! ## Quotient-binomial weights and the flat Laplace inverse (Lemma 5) -/

/-- Quotient-binomial weight `(n + 1)^p / C(n, j)` for the `s^j` term in degree `n` (`s = |x|²`). -/
noncomputable def qWeight (p n j : ℕ) : ℝ := ((n + 1 : ℝ) ^ p) / (n.choose j : ℝ)

/-- **Vandermonde submultiplicativity** of the quotient-binomial weights (constant `1`). -/
theorem qWeight_submul {p n m j k : ℕ} (hj : j ≤ n) (hk : k ≤ m) :
    qWeight p (n + m) (j + k) ≤ qWeight p n j * qWeight p m k := by sorry

/-- Squared radius `s = x₀² + x₁² + x₂²` in a commutative ring. -/
def sqRadius {A : Type*} [CommRing A] (x : Fin 3 → A) : A := ∑ i : Fin 3, x i ^ 2
/-- Flat Laplacian `Δ = ∑ᵢ Dᵢ Dᵢ` from three derivations. -/
def laplacian {A : Type*} [CommRing A] [Algebra ℝ A] (D : Fin 3 → Derivation ℝ A A) (f : A) : A :=
  ∑ i : Fin 3, D i (D i f)
/-- Euler homogeneity operator `∑ᵢ xᵢ Dᵢ`. -/
def eulerOp {A : Type*} [CommRing A] [Algebra ℝ A] (D : Fin 3 → Derivation ℝ A A)
    (x : Fin 3 → A) (f : A) : A := ∑ i : Fin 3, x i * D i f

/-- **Radial lift identity, eq. (3.1):** for `Dᵢ xₖ = δᵢₖ`, `P` homogeneous of degree `ℓ`, and
`1 ≤ j`, `Δ (s^j P) = 2j(2ℓ + 2j + 1) s^(j-1) P + s^j Δ P`. -/
theorem lap_radial_power_mul {A : Type*} [CommRing A] [Algebra ℝ A]
    (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) {ℓ j : ℕ} (hj : 1 ≤ j) (P : A)
    (hP : eulerOp D x P = (ℓ : ℝ) • P) :
    laplacian D (sqRadius x ^ j * P) =
      (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1)) • (sqRadius x ^ (j - 1) * P) +
        sqRadius x ^ j * laplacian D P := by sorry

/-- Quotient-binomial cost ratio of one flat-Laplacian lift step from `ℓ + 2j - 2` to `ℓ + 2j`. -/
noncomputable def liftRatio (ℓ j : ℕ) : ℝ :=
  (qWeight 2 (ℓ + 2 * j) j / (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1))) /
    qWeight 0 (ℓ + 2 * j - 2) (j - 1)

/-- **Scalar bounds behind the flat Laplace inverse norm `3/4` (Lemma 5):** first lifts `3/4` and
`8/15`, degree `≥ 4` lifts `≤ 25/48`, trace-defect ratios `< 1/4`, and Neumann sum `≤ 25/36 < 3/4`
(analytic-germ operator assembly remains in the paper). -/
theorem laplace_lift_ratios :
    liftRatio 0 1 = 3 / 4 ∧ liftRatio 1 1 = 8 / 15 ∧
    (∀ ℓ j : ℕ, 1 ≤ j → 4 ≤ ℓ + 2 * j → liftRatio ℓ j ≤ 25 / 48) ∧
    (∀ ℓ j : ℕ, 2 ≤ ℓ → 1 ≤ j →
      ((ℓ : ℝ) * (ℓ - 1) / (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1))) *
        (qWeight 0 (ℓ + 2 * j - 2) j / qWeight 0 (ℓ + 2 * j - 2) (j - 1)) < 1 / 4) ∧
    (∀ M : ℕ, ∑ k ∈ range M, (25 / 48 : ℝ) * (1 / 4 : ℝ) ^ k ≤ 25 / 36) ∧
    (25 / 36 : ℝ) < 3 / 4 := by sorry

/-! ## Null-geodesic differential-algebra recurrences and Kerr ray invariant (Appendix B) -/

/-- Triangular `(M3)` coefficients `c n k = C(n, k) ∏_{j=k}^{n-1} (j + 1/2)`. -/
def m3Coeff (n k : ℕ) : ℚ := (n.choose k : ℚ) * ∏ j ∈ Ico k n, ((j : ℚ) + 1 / 2)

/-- **(M3) formal-power recurrence:** `(A² D)ⁿ (E₀ P₀) = E n ∑ₖ c n k b^(n-k) P_k`. -/
theorem m3_formal_powers {R : Type*} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)
    (b ρ A2 : R) (P Y E : ℕ → R) (hb : D b = -ρ - b ^ 2)
    (hP : ∀ k, D (P k) = P (k + 1) + algebraMap ℚ R ((k : ℚ) * ((k : ℚ) - 1 / 2)) * ρ * P (k - 1))
    (hY0 : Y 0 = P 0)
    (hY : ∀ n, Y (n + 1) = D (Y n) + algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * Y n)
    (hE : ∀ n, D (E n) = algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * E n)
    (hA : ∀ n, A2 * E n = E (n + 1)) (n : ℕ) :
    (fun x => A2 * D x)^[n] (E 0 * P 0) =
      E n * ∑ k ∈ range (n + 1), algebraMap ℚ R (m3Coeff n k) * b ^ (n - k) * P k := by sorry

/-- **(M4) Ricci-data inversion:** for `A = F(w)` and `w' = A⁻²`, `-A'' / A = (2 F₁² - A F₂) / A⁶`. -/
theorem m4_inversion {K : Type*} [Field K] (D : Derivation ℤ K K) (A F₁ F₂ w : K)
    (hA : D A = F₁ * D w) (hF : D F₁ = F₂ * D w) (hw : D w * A ^ 2 = 1) (hA0 : A ≠ 0) :
    -(D (D A)) / A = (2 * F₁ ^ 2 - A * F₂) / A ^ 6 := by sorry

/-- **Kerr ray identity:** for `F(w) = (1 + 4a²w²)^(-1/2)`, `(2 F'² - F F'') / F⁶ = 4 a²` (real `w`;
complexified null-ray continuation in Appendix B is not formalized). -/
theorem kerr_ray_ricci (a w : ℝ) :
    let F : ℝ → ℝ := fun w => (Real.sqrt (1 + 4 * a ^ 2 * w ^ 2))⁻¹
    (2 * deriv F w ^ 2 - F w * deriv (deriv F) w) / F w ^ 6 = 4 * a ^ 2 := by sorry

end StationaryEnds.Challenge
