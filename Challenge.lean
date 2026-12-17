module

public import Mathlib

/-!
# Advertised statements for `StationaryEnds`

Trusted statement surface of `StationaryEnds`, companion to *Stationary vacuum ends and their
multipole moments* (<https://doi.org/10.5281/zenodo.25266611>). Imports only Mathlib; every
definition is a proof-free `def` or `abbrev`, repeated verbatim in `Solution.lean`.

The eighteen theorems cover all seven library modules:
* **STF tensor algebra** (`STF`): contractivity, commutativity, associativity, and projected Leibniz.
* **Quotient-binomial norms & flat Laplace inverse** (`QuotientBinomial`, Lemma 5, eq. (3.1)):
  Vandermonde submultiplicativity, radial Laplacian lift, lift ratios `3/4`, `8/15`, `≤ 25/48`,
  defect contraction `< 1/4`, and Neumann sum `≤ 25/36 < 3/4`.
* **Radial gauge algebra** (`RadialGauge`, Lemmas 9–10, eq. (1.7)): Ernst hyperboloid pullback,
  factored radial metric algebra, Hansen recursion structure, and unique origin centering.
* **Physical completeness** (`PhysicalCompleteness`, Lemma 15, Theorem 3(a)): ramp test budget
  `log (b / a) / 4 + 3`, logarithmic lapse oscillation, `q`-length obstruction, `|p| < 2` sharpness.
* **Normalization & Null data** (`Normalization`, `Recurrence`, `Inversion`, Appendix B): `O(3)`
  invariance of the factorial class, `(M3)` formal powers, `(M4)` inversion, and Kerr ray `4 a²`.

Infinite-dimensional Banach fixed points, elliptic regularity, Killing Gronwall bounds, and the 3D
Riemannian arguments of Section 9.2 and Appendix A remain in the paper and are not formalized here.
-/

@[expose] public section

namespace StationaryEnds.Challenge
open Finset

/-! ## Symmetric trace-free tensors on `ℝ³` -/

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

/-- **Contractivity of the STF product** (`‖a ⋆ b‖ ≤ ‖a‖ ‖b‖` in all ranks). -/
theorem stfMul_norm_le {n m : ℕ} (a : Tensor n) (b : Tensor m) :
    ‖stfMul a b‖ ≤ ‖a‖ * ‖b‖ := by sorry

/-- **Commutativity and associativity of the STF product** up to canonical slot bijections. -/
theorem stfMul_comm_assoc :
    (∀ {n m : ℕ} (a : Tensor n) (b : Tensor m), stfMul b a = reindex finAddFlip (stfMul a b)) ∧
    (∀ {n m k : ℕ} (a : Tensor n) (b : Tensor m) (c : Tensor k),
      stfMul (stfMul a b) c = reindex (finCongr (add_assoc n m k).symm) (stfMul a (stfMul b c))) := by sorry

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

/-! ## Radial gauge algebra (Sections 2, 4–6) -/

/-- **Ernst hyperboloid reduction:** on `Z_M² + Z_J² - χ² = -1/4`, `(dV² + dω²) / (2V²)` for
`V = 1 / (2(χ + Z_M))`, `ω = 2 Z_J V` pulls back to twice the Minkowski metric. -/
theorem ernst_hyperboloid_metric_pullback {ZM ZJ chi dZM dZJ dchi : ℝ}
    (h_hyp : ZM ^ 2 + ZJ ^ 2 - chi ^ 2 = -1 / 4) (h_tan : ZM * dZM + ZJ * dZJ - chi * dchi = 0)
    (hB : 2 * (chi + ZM) ≠ 0) :
    let B := 2 * (chi + ZM)
    let V := 1 / B
    let dB := 2 * (dchi + dZM)
    let dV := -dB / B ^ 2
    let domega := (2 * dZJ * B - 2 * ZJ * dB) / B ^ 2
    (dV ^ 2 + domega ^ 2) / (2 * V ^ 2) = 2 * (dZM ^ 2 + dZJ ^ 2 - dchi ^ 2) := by sorry

/-- Squared Euclidean radius `|x|²`. -/
def radS (x : Fin 3 → ℝ) : ℝ := dotProduct x x
/-- Radial rank-one matrix `x xᵀ`. -/
def radXXT (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec x x
/-- Factored radial matrix `W = |x|² A + z x xᵀ` of Lemma 10. -/
def factoredW (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  radS x • A + z • radXXT x

/-- **Factored radial metric algebra (Lemma 10):** if symmetric `A` has `A x = -z x` and symmetric
`gi` fixes `x`, then `W x = 0` and `W gi W = |x|⁴ A gi A - |x|² z² x xᵀ`. -/
theorem factored_radial_algebra (A gi : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) (x : Fin 3 → ℝ)
    (hA : A.mulVec x = (-z) • x) (hAsym : A.IsSymm) (hgi : gi.mulVec x = x) (hgisym : gi.IsSymm) :
    (factoredW A z x).mulVec x = 0 ∧
      factoredW A z x * gi * factoredW A z x =
        (radS x ^ 2) • (A * gi * A) - (radS x * z ^ 2) • radXXT x := by sorry

/-- Geroch–Hansen recursion `P₀ = φ`, `P₁ = C(D φ)`,
`P_{s+2} = C(D P_{s+1} - ½(s+1)(2s+1) Rm P_s)` on a `ℚ`-module. -/
def hansenSeq {V : Type*} [AddCommGroup V] [Module ℚ V] (C D Rm : V →ₗ[ℚ] V) (φ : V) : ℕ → V
  | 0 => φ
  | 1 => C (D φ)
  | (s + 2) => C (D (hansenSeq C D Rm φ (s + 1)) -
      ((1 / 2 : ℚ) * ((s + 1 : ℕ) : ℚ) * (2 * ((s + 1 : ℕ) : ℚ) - 1)) • Rm (hansenSeq C D Rm φ s))

/-- **Hansen recursion structure (Lemma 9):** potential reflection equivariance and `Rm = 0` collapse. -/
theorem hansen_recursion {V : Type*} [AddCommGroup V] [Module ℚ V] (C D Rm : V →ₗ[ℚ] V) :
    (∀ (φ : V) (s : ℕ), hansenSeq C D Rm (-φ) s = -hansenSeq C D Rm φ s) ∧
    (∀ (φ : V) (n : ℕ), hansenSeq C D 0 φ n = (fun v => C (D v))^[n] φ) := by sorry

/-- **Unique origin centering, eq. (1.7):** for injective `L : ℝ³ →ₗ W` and `a_coeff ≠ 0`, a unique
shift `v` makes `P_next - a_coeff • L v` orthogonal to `im L`. -/
theorem unique_origin_centering {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] W) (a_coeff : ℝ) (ha : a_coeff ≠ 0) (P_next : W)
    (hL : Function.Injective L) :
    ∃! v : EuclideanSpace ℝ (Fin 3), ∀ u : EuclideanSpace ℝ (Fin 3),
      inner ℝ (L u) (P_next - a_coeff • L v) = 0 := by sorry

/-! ## Physical completeness (Section 9.1, Lemma 15) -/

/-- Piecewise ramp test function supported on `[a/2, 2b]` and equal to `√x` on `[a, b]`. -/
noncomputable def rampF (a b x : ℝ) : ℝ :=
  if x ≤ a / 2 then 0 else if x < a then (2 / Real.sqrt a) * (x - a / 2)
  else if x ≤ b then Real.sqrt x else if x < 2 * b then (1 / Real.sqrt b) * (2 * b - x) else 0

/-- **Ramp test function and Dirichlet budget `log (b / a) / 4 + 3` (Lemma 15)** (piecewise slopes
and antiderivative ingredients; integral assembly is in the paper). -/
theorem ramp_dirichlet_budget {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ x, 0 ≤ rampF a b x) ∧ rampF a b (a / 2) = 0 ∧
    (∀ x, a ≤ x → x ≤ b → rampF a b x = Real.sqrt x) ∧ rampF a b (2 * b) = 0 ∧
    (a - a / 2) * (2 / Real.sqrt a) ^ 2 = 2 ∧
    (∀ x, 0 < x →
      HasDerivAt (fun t => (1 / 4 : ℝ) * Real.log t) ((1 / (2 * Real.sqrt x)) ^ 2) x) ∧
    (2 * b - b) * (-1 / Real.sqrt b) ^ 2 = 1 ∧
    2 + ((1 / 4 : ℝ) * Real.log b - (1 / 4 : ℝ) * Real.log a) + 1
      = Real.log (b / a) / 4 + 3 := by sorry

/-- **Logarithmic lapse oscillation bound, eq. (9.2)** from the Cauchy–Schwarz ramp estimate. -/
theorem lapse_log_oscillation_bound {a b la lb : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcs : (lb - la) ^ 2 ≤ Real.log (b / a) * (Real.log (b / a) / 4 + 3)) :
    |lb - la| ≤ Real.log (b / a) / 2 + 3 := by sorry

/-- **`q`-completeness forces `γ`-completeness (Theorem 3(a)):** `qLen a ≤ C √b (2√b - 2√a)` cannot
diverge as `a → 0`. -/
theorem gamma_completeness_of_q_completeness {b lb : ℝ} (hb : 0 < b) (qLen : ℝ → ℝ)
    (hq_bound : ∀ a, 0 < a → a ≤ b →
      qLen a ≤ (Real.exp (3 - lb) * Real.sqrt b) * (2 * Real.sqrt b - 2 * Real.sqrt a))
    (hq_inf : ∀ M : ℝ, ∃ a, 0 < a ∧ a ≤ b ∧ M < qLen a) : False := by sorry

/-- **Sharpness of `|p| < 2`:** `e^{-pλ} ≤ C (b / x)^{p/2}` under logarithmic lapse oscillation,
while at `p = 2` the integral `log (b / a)` diverges as `a → 0`. -/
theorem completeness_exponent_sharpness :
    (∀ p b x lx lb : ℝ, 0 ≤ p → 0 < x → x ≤ b → |lb - lx| ≤ Real.log (b / x) / 2 + 3 →
      Real.exp (-p * lx) ≤ Real.exp (p * (3 - lb)) * (b / x) ^ (p / 2)) ∧
    (∀ b : ℝ, 0 < b → ∀ M : ℝ, ∃ a, 0 < a ∧ a ≤ b ∧ M < Real.log (b / a)) := by sorry

/-! ## Normalization and null data (Appendix B) -/

/-- Moment growth bound `|T n| ≤ C Lⁿ n!` of (M1). -/
def FactorialBound (T : ℕ → ℝ) : Prop := ∃ C L : ℝ, ∀ n, |T n| ≤ C * L ^ n * n.factorial
/-- Sequence of rank-`n` tensors whose Hilbert norms satisfy `FactorialBound`. -/
def FactorialClass (T : (n : ℕ) → Tensor n) : Prop := FactorialBound (fun n => ‖T n‖)
/-- Simultaneous `3 × 3` matrix action `(R · T)_{i₁…iₙ} = ∑_j R_{i₁j₁} ⋯ R_{iₙjₙ} T_{j₁…jₙ}`. -/
def rot {n : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) : Tensor n :=
  WithLp.toLp 2 (fun i => ∑ j, (∏ k, R (i k) (j k)) * T j)

/-- **`O(3)` invariance of the factorial moment growth class.** -/
theorem factorialClass_rot (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (T : (n : ℕ) → Tensor n) : FactorialClass (fun n => rot R (T n)) ↔ FactorialClass T := by sorry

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
