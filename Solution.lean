module

public import StationaryEnds

/-!
# Proved statements for `StationaryEnds`

This module repeats the definitions of `Challenge.lean` verbatim and proves each advertised
theorem from the library `StationaryEnds`. Short bridge lemmas (suffix `_eq_lib`) identify the
self-contained Challenge vocabulary with the corresponding library definitions; Comparator checks
that every advertised statement agrees exactly with its counterpart in `Challenge.lean` and that
only the axioms `propext`, `Quot.sound` and `Classical.choice` are used.
-/

@[expose] public section

namespace StationaryEnds.Challenge

open Finset

/-! ## Symmetric trace-free tensors on `ℝ³` -/

/-- Real covariant tensors of rank `n` on `ℝ³`, as functions of multi-indices
`Fin n → Fin 3`, carrying the Hilbert (Frobenius) norm of an orthonormal frame. -/
abbrev Tensor (n : ℕ) := EuclideanSpace ℝ (Fin n → Fin 3)

/-- The tensor product `(a ⊗ b)_{IJ} = a_I b_J` of a rank-`n` and a rank-`m` tensor; the first
`n` slots of the result belong to `a`. -/
def tprod {n m : ℕ} (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  WithLp.toLp 2 (fun i => a (i ∘ Fin.castAdd m) * b (i ∘ Fin.natAdd n))

/-- Relabelling of tensor slots along a bijection `e` of slot sets:
`(reindex e T)_i = T_{i ∘ e}`. -/
def reindex {p q : ℕ} (e : Fin p ≃ Fin q) (T : Tensor p) : Tensor q :=
  WithLp.toLp 2 (fun i => T (i ∘ e))

/-- A tensor is symmetric if it is invariant under every permutation of its slots. -/
def IsSymm {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n → Fin 3), T (i ∘ σ) = T i

/-- A tensor is trace-free if its Euclidean trace over every pair of distinct slots vanishes. -/
def IsTraceFree {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (i : Fin n → Fin 3) (p q : Fin n), p ≠ q →
    ∑ c : Fin 3, T (Function.update (Function.update i p c) q c) = 0

/-- The subspace of symmetric trace-free (STF) tensors of rank `n`. Both conditions are linear,
so this span is exactly the set of symmetric trace-free tensors. -/
def stf (n : ℕ) : Submodule ℝ (Tensor n) :=
  Submodule.span ℝ {T | IsSymm T ∧ IsTraceFree T}

/-- The orthogonal projection of rank-`n` tensors onto the STF subspace. -/
noncomputable def stfProj (n : ℕ) : Tensor n →L[ℝ] Tensor n :=
  (stf n).starProjection

/-- The STF product of the paper: the tensor product followed by the orthogonal projection onto
symmetric trace-free tensors. -/
noncomputable def stfMul {n m : ℕ} (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  stfProj (n + m) (tprod a b)

/-- Bridge: the Challenge STF subspace is the library STF subspace. -/
theorem stf_eq_lib (n : ℕ) : stf n = StationaryEnds.stf n :=
  Submodule.span_eq (StationaryEnds.stf n)

/-- Bridge: the Challenge STF projection is the library STF projection. -/
theorem stfProj_eq_lib (n : ℕ) : stfProj n = StationaryEnds.stfProj n := by
  have key : ∀ (K K' : Submodule ℝ (Tensor n)) [K.HasOrthogonalProjection]
      [K'.HasOrthogonalProjection], K = K' → K.starProjection = K'.starProjection := by
    intro K K' _ _ h
    subst h
    rfl
  exact key _ _ (stf_eq_lib n)

/-- Bridge: the Challenge STF product is the library STF product. -/
theorem stfMul_eq_lib {n m : ℕ} (a : Tensor n) (b : Tensor m) :
    stfMul a b = StationaryEnds.stfMul a b := by
  show stfProj (n + m) (tprod a b) = StationaryEnds.stfProj (n + m) (StationaryEnds.tprod a b)
  rw [stfProj_eq_lib]
  rfl

/-- **Contractivity of the STF product.** The projected product is submultiplicative for the
Hilbert norm with constant one in every pair of ranks. -/
theorem stfMul_norm_le {n m : ℕ} (a : Tensor n) (b : Tensor m) :
    ‖stfMul a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [stfMul_eq_lib]
  exact StationaryEnds.norm_stfMul_le a b

/-- **Commutativity and associativity of the STF product**, up to the canonical identifications
of the slot sets `Fin (n + m) ≃ Fin (m + n)` and `Fin (n + (m + k)) ≃ Fin (n + m + k)`. -/
theorem stfMul_comm_assoc :
    (∀ {n m : ℕ} (a : Tensor n) (b : Tensor m), stfMul b a = reindex finAddFlip (stfMul a b)) ∧
    (∀ {n m k : ℕ} (a : Tensor n) (b : Tensor m) (c : Tensor k),
      stfMul (stfMul a b) c = reindex (finCongr (add_assoc n m k).symm) (stfMul a (stfMul b c))) := by
  refine ⟨fun a b => ?_, fun a b c => ?_⟩
  · simp only [stfMul_eq_lib]
    exact StationaryEnds.stfMul_comm a b
  · simp only [stfMul_eq_lib]
    exact StationaryEnds.stfMul_assoc a b c

/-- **Iterated projected Leibniz rule.** Let `pr` be an idempotent additive projection on a
non-unital ring that absorbs inner projections, `pr (a * b) = pr (pr a * pr b)`, and let `nab` be
a derivation with `pr ∘ nab ∘ pr = pr ∘ nab`. Then `D = pr ∘ nab` satisfies the binomial Leibniz
rule for the projected product `a ⋆ b = pr (a * b)`, with no commutator terms:
`Dʲ (a ⋆ b) = ∑ᵢ (j choose i) • (Dⁱ a ⋆ Dʲ⁻ⁱ b)`. -/
theorem projected_leibniz_iterate {A : Type*} [NonUnitalNonAssocRing A] (pr nab : A →+ A)
    (hidem : ∀ a, pr (pr a) = pr a)
    (hmul : ∀ a b, pr (a * b) = pr (pr a * pr b))
    (hder : ∀ a b, nab (a * b) = nab a * b + a * nab b)
    (hcomm : ∀ a, pr (nab (pr a)) = pr (nab a)) (a b : A) (j : ℕ) :
    (⇑(pr.comp nab))^[j] (pr (a * b)) =
      ∑ i ∈ range (j + 1),
        j.choose i • pr ((⇑(pr.comp nab))^[i] a * (⇑(pr.comp nab))^[j - i] b) := by
  exact StationaryEnds.projected_leibniz_iterate pr nab hidem hmul hder hcomm a b j

/-! ## Quotient-binomial weights and the flat Laplace inverse (Lemma 5) -/

/-- The quotient-binomial weight `(n + 1)^p / C(n, j)` attached to the coefficient of `s^j` in a
degree-`n` polynomial, where `s = |x|²`. -/
noncomputable def qWeight (p n j : ℕ) : ℝ := ((n + 1 : ℝ) ^ p) / (n.choose j : ℝ)

/-- **Vandermonde submultiplicativity** of the quotient-binomial weights: the weighted `ℓ¹` norm
is an algebra norm with constant `1`. -/
theorem qWeight_submul {p n m j k : ℕ} (hj : j ≤ n) (hk : k ≤ m) :
    qWeight p (n + m) (j + k) ≤ qWeight p n j * qWeight p m k := by
  exact StationaryEnds.qWeight_submul hj hk

/-- The squared radius `s = x₀² + x₁² + x₂²` of coordinates `x` in a commutative ring. -/
def sqRadius {A : Type*} [CommRing A] (x : Fin 3 → A) : A := ∑ i : Fin 3, x i ^ 2

/-- The flat Laplacian `Δ = ∑ᵢ Dᵢ Dᵢ` built from three derivations. -/
def laplacian {A : Type*} [CommRing A] [Algebra ℝ A] (D : Fin 3 → Derivation ℝ A A) (f : A) :
    A :=
  ∑ i : Fin 3, D i (D i f)

/-- The Euler operator `∑ᵢ xᵢ Dᵢ`. -/
def eulerOp {A : Type*} [CommRing A] [Algebra ℝ A] (D : Fin 3 → Derivation ℝ A A)
    (x : Fin 3 → A) (f : A) : A :=
  ∑ i : Fin 3, x i * D i f

/-- **Radial lift identity, eq. (3.1).** Let `A` be a commutative `ℝ`-algebra with three
derivations `Dᵢ` dual to coordinates `xₖ` (`Dᵢ xₖ = δᵢₖ`). If `P` is homogeneous of degree `ℓ`
(`∑ xᵢ Dᵢ P = ℓ P`) and `1 ≤ j`, then
`Δ (s^j P) = 2j(2ℓ + 2j + 1) s^(j-1) P + s^j Δ P`. -/
theorem lap_radial_power_mul {A : Type*} [CommRing A] [Algebra ℝ A]
    (D : Fin 3 → Derivation ℝ A A) (x : Fin 3 → A)
    (hDx : ∀ i k, D i (x k) = if i = k then 1 else 0) {ℓ j : ℕ} (hj : 1 ≤ j) (P : A)
    (hP : eulerOp D x P = (ℓ : ℝ) • P) :
    laplacian D (sqRadius x ^ j * P) =
      (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1)) • (sqRadius x ^ (j - 1) * P) +
        sqRadius x ^ j * laplacian D P := by
  exact StationaryEnds.lap_radial_power_mul D x hDx hj P hP

/-- The cost ratio of one right-inverse lift step of the flat Laplacian from degree
`ℓ + 2j - 2` to degree `ℓ + 2j`, measured in quotient-binomial weights. -/
noncomputable def liftRatio (ℓ j : ℕ) : ℝ :=
  (qWeight 2 (ℓ + 2 * j) j / (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1))) /
    qWeight 0 (ℓ + 2 * j - 2) (j - 1)

/-- **Scalar bounds behind the flat Laplace inverse norm `3/4` (Lemma 5).** The first lift costs
exactly `3/4` (degree `2`) or `8/15` (degree `3`), every lift into degree `≥ 4` costs at most
`25/48`, each trace-defect correction ratio is less than `1/4`, and the geometric Neumann sum is
bounded by `25/36 < 3/4`. The assembly of these ratios into an operator-norm bound on analytic
germs is carried out in the paper, not here. -/
theorem laplace_lift_ratios :
    liftRatio 0 1 = 3 / 4 ∧ liftRatio 1 1 = 8 / 15 ∧
    (∀ ℓ j : ℕ, 1 ≤ j → 4 ≤ ℓ + 2 * j → liftRatio ℓ j ≤ 25 / 48) ∧
    (∀ ℓ j : ℕ, 2 ≤ ℓ → 1 ≤ j →
      ((ℓ : ℝ) * (ℓ - 1) / (2 * (j : ℝ) * (2 * (ℓ : ℝ) + 2 * (j : ℝ) + 1))) *
        (qWeight 0 (ℓ + 2 * j - 2) j / qWeight 0 (ℓ + 2 * j - 2) (j - 1)) < 1 / 4) ∧
    (∀ M : ℕ, ∑ k ∈ range M, (25 / 48 : ℝ) * (1 / 4 : ℝ) ^ k ≤ 25 / 36) ∧
    (25 / 36 : ℝ) < 3 / 4 := by
  exact ⟨StationaryEnds.liftRatio_n2, StationaryEnds.liftRatio_n3,
    fun ℓ j hj hn => StationaryEnds.liftRatio_ge4 hj hn,
    fun ℓ j hℓ hj => StationaryEnds.defect_ratio_lt_quarter hℓ hj,
    fun M => (StationaryEnds.neumann_laplace_bound M).1, (StationaryEnds.neumann_laplace_bound 0).2⟩

/-! ## Radial gauge algebra (Sections 2, 4–6) -/

/-- **Ernst hyperboloid reduction.** On the hyperboloid `Z_M² + Z_J² - χ² = -1/4`, for a tangent
vector `(dZ_M, dZ_J, dχ)`, the Ernst metric `(dV² + dω²) / (2V²)` in the variables
`V = 1 / (2(χ + Z_M))`, `ω = 2 Z_J V` is twice the ambient Minkowski metric. -/
theorem ernst_hyperboloid_metric_pullback {ZM ZJ chi dZM dZJ dchi : ℝ}
    (h_hyp : ZM ^ 2 + ZJ ^ 2 - chi ^ 2 = -1 / 4)
    (h_tan : ZM * dZM + ZJ * dZJ - chi * dchi = 0)
    (hB : 2 * (chi + ZM) ≠ 0) :
    let B := 2 * (chi + ZM)
    let V := 1 / B
    let dB := 2 * (dchi + dZM)
    let dV := -dB / B ^ 2
    let domega := (2 * dZJ * B - 2 * ZJ * dB) / B ^ 2
    (dV ^ 2 + domega ^ 2) / (2 * V ^ 2) = 2 * (dZM ^ 2 + dZJ ^ 2 - dchi ^ 2) := by
  exact StationaryEnds.ernst_hyperboloid_metric_pullback h_hyp h_tan hB

/-- The squared Euclidean radius `|x|²`. -/
def radS (x : Fin 3 → ℝ) : ℝ := dotProduct x x

/-- The radial matrix `x xᵀ`. -/
def radXXT (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec x x

/-- The factored radial matrix `W = |x|² A + z x xᵀ` of Lemma 10. -/
def factoredW (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  radS x • A + z • radXXT x

/-- **Factored radial metric algebra (Lemma 10).** If the symmetric matrix `A` has `x` as an
eigenvector with eigenvalue `-z`, and the symmetric matrix `gi` fixes `x`, then
`W = |x|² A + z x xᵀ` annihilates `x`, and `W gi W = |x|⁴ A gi A - |x|² z² x xᵀ`. -/
theorem factored_radial_algebra (A gi : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) (x : Fin 3 → ℝ)
    (hA : A.mulVec x = (-z) • x) (hAsym : A.IsSymm) (hgi : gi.mulVec x = x)
    (hgisym : gi.IsSymm) :
    (factoredW A z x).mulVec x = 0 ∧
      factoredW A z x * gi * factoredW A z x =
        (radS x ^ 2) • (A * gi * A) - (radS x * z ^ 2) • radXXT x := by
  exact ⟨StationaryEnds.factoredW_mulVec_self A z x hA,
    StationaryEnds.factoredW_quad_eq A gi z x hA hAsym hgi hgisym⟩

/-- The Geroch–Hansen recursion `P₀ = φ`, `P₁ = C (D φ)`,
`P_{s+2} = C (D P_{s+1} - ½ (s+1)(2(s+1) - 1) Rm P_s)`, with `C` the STF projection, `D` the
covariant derivative and `Rm` multiplication by the Ricci tensor, all acting on a common graded
`ℚ`-vector space. -/
def hansenSeq {V : Type*} [AddCommGroup V] [Module ℚ V] (C D Rm : V →ₗ[ℚ] V) (φ : V) : ℕ → V
  | 0 => φ
  | 1 => C (D φ)
  | (s + 2) => C (D (hansenSeq C D Rm φ (s + 1)) -
      ((1 / 2 : ℚ) * ((s + 1 : ℕ) : ℚ) * (2 * ((s + 1 : ℕ) : ℚ) - 1)) • Rm (hansenSeq C D Rm φ s))

/-- Bridge: the Challenge Hansen recursion is the library Hansen recursion. -/
theorem hansenSeq_eq_lib {V : Type*} [AddCommGroup V] [Module ℚ V] (C D Rm : V →ₗ[ℚ] V) (φ : V) :
    ∀ s, hansenSeq C D Rm φ s = StationaryEnds.hansenSeq C D Rm φ s
  | 0 => rfl
  | 1 => rfl
  | (s + 2) => by
    simp only [hansenSeq, StationaryEnds.hansenSeq, hansenSeq_eq_lib C D Rm φ (s + 1),
      hansenSeq_eq_lib C D Rm φ s]

/-- **Structure of the Hansen recursion (Lemma 9).** Reflecting the potential reflects every
moment, and when the Ricci term vanishes the recursion collapses to the iterate of `C ∘ D`. -/
theorem hansen_recursion {V : Type*} [AddCommGroup V] [Module ℚ V] (C D Rm : V →ₗ[ℚ] V) :
    (∀ (φ : V) (s : ℕ), hansenSeq C D Rm (-φ) s = -hansenSeq C D Rm φ s) ∧
    (∀ (φ : V) (n : ℕ), hansenSeq C D 0 φ n = (fun v => C (D v))^[n] φ) := by
  refine ⟨fun φ s => ?_, fun φ n => ?_⟩
  · simp only [hansenSeq_eq_lib]
    exact StationaryEnds.hansenSeq_neg C D Rm φ s
  · simp only [hansenSeq_eq_lib]
    exact StationaryEnds.hansenSeq_zero_ricci C D φ n

/-- **Unique origin centering, eq. (1.7).** Let `L` be an injective linear map from `ℝ³` (standing
for the Euclidean shift acting on the first nonzero moment) into a real inner-product space,
`P_next` the next moment and `a_coeff ≠ 0`. Then there is exactly one shift `v` for which
`P_next - a_coeff • L v` is orthogonal to the image of `L`. -/
theorem unique_origin_centering {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] W) (a_coeff : ℝ) (ha : a_coeff ≠ 0) (P_next : W)
    (hL : Function.Injective L) :
    ∃! v : EuclideanSpace ℝ (Fin 3), ∀ u : EuclideanSpace ℝ (Fin 3),
      inner ℝ (L u) (P_next - a_coeff • L v) = 0 := by
  exact StationaryEnds.unique_origin_centering L a_coeff ha P_next hL

/-! ## Physical completeness (Section 9.1, Lemma 15) -/

/-- The piecewise ramp test function: zero up to `a / 2`, linear up to `√a` at `a`, equal to `√x`
on `[a, b]`, linear down to `0` at `2 b`, and zero afterwards. -/
noncomputable def rampF (a b x : ℝ) : ℝ :=
  if x ≤ a / 2 then 0
  else if x < a then (2 / Real.sqrt a) * (x - a / 2)
  else if x ≤ b then Real.sqrt x
  else if x < 2 * b then (1 / Real.sqrt b) * (2 * b - x)
  else 0

/-- **Ramp test function and its Dirichlet budget (Lemma 15).** For `0 < a ≤ b` the ramp is
nonnegative, vanishes at `a / 2` and `2 b`, and equals `√x` on `[a, b]`. Its linear pieces have
slopes `2 / √a` (over length `a / 2`) and `-1 / √b` (over length `b`), whose energies
`length × slope²` are `2` and `1`; on `[a, b]` the energy density `((√x)')² = 1 / (4x)` has
antiderivative `(1/4) log x`; and the three pieces add up to `log (b / a) / 4 + 3`. The
statement records these ingredients; the Dirichlet integral itself is assembled in the paper. -/
theorem ramp_dirichlet_budget {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ x, 0 ≤ rampF a b x) ∧ rampF a b (a / 2) = 0 ∧
    (∀ x, a ≤ x → x ≤ b → rampF a b x = Real.sqrt x) ∧ rampF a b (2 * b) = 0 ∧
    (a - a / 2) * (2 / Real.sqrt a) ^ 2 = 2 ∧
    (∀ x, 0 < x →
      HasDerivAt (fun t => (1 / 4 : ℝ) * Real.log t) ((1 / (2 * Real.sqrt x)) ^ 2) x) ∧
    (2 * b - b) * (-1 / Real.sqrt b) ^ 2 = 1 ∧
    2 + ((1 / 4 : ℝ) * Real.log b - (1 / 4 : ℝ) * Real.log a) + 1
      = Real.log (b / a) / 4 + 3 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  exact ⟨StationaryEnds.rampF_nonneg ha hab, StationaryEnds.rampF_half_left,
    fun x hax hxb => StationaryEnds.rampF_eq_sqrt ha hax hxb,
    StationaryEnds.rampF_two_mul_right ha hab, StationaryEnds.left_ramp_energy ha,
    fun x hx => StationaryEnds.middle_energy_antideriv hx, StationaryEnds.right_ramp_energy hb,
    StationaryEnds.total_ramp_dirichlet_budget ha hb⟩

/-- **Logarithmic lapse oscillation bound, eq. (9.2).** Given the Cauchy–Schwarz estimate of the
lapse difference against the ramp budget, `(l_b - l_a)² ≤ log (b/a) (log (b/a) / 4 + 3)` (a
hypothesis here, derived in the paper from the lapse equation), it follows that
`|l_b - l_a| ≤ log (b/a) / 2 + 3`. -/
theorem lapse_log_oscillation_bound {a b la lb : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hcs : (lb - la) ^ 2 ≤ Real.log (b / a) * (Real.log (b / a) / 4 + 3)) :
    |lb - la| ≤ Real.log (b / a) / 2 + 3 := by
  exact StationaryEnds.lapse_log_oscillation_bound ha hab hcs

/-- **`q`-completeness forces `γ`-completeness (Theorem 3(a)).** If the `q`-length `qLen a` of the
segment from `a` to `b` is bounded by the integral `C √b (2√b - 2√a)` of the density bound
`e^{-λ} ≤ C √b / √x` with `C = e^{3 - λ(b)}`, then it cannot be unbounded as `a → 0`. -/
theorem gamma_completeness_of_q_completeness {b lb : ℝ} (hb : 0 < b) (qLen : ℝ → ℝ)
    (hq_bound : ∀ a, 0 < a → a ≤ b →
      qLen a ≤ (Real.exp (3 - lb) * Real.sqrt b) * (2 * Real.sqrt b - 2 * Real.sqrt a))
    (hq_inf : ∀ M : ℝ, ∃ a, 0 < a ∧ a ≤ b ∧ M < qLen a) : False := by
  exact StationaryEnds.gamma_completeness_of_q_completeness hb qLen hq_bound hq_inf

/-- **Sharpness of `|p| < 2`.** Under the lapse oscillation bound the weight `e^{-pλ}` is
dominated by `C (b / x)^{p/2}` for every `p ≥ 0` (a weight with finite integral near `0` when
`p < 2`, a calculus fact used in the paper but not formalized here); at the borderline `p = 2`
the integral `log (b / a)` of `b / x` is unbounded as `a → 0`. -/
theorem completeness_exponent_sharpness :
    (∀ p b x lx lb : ℝ, 0 ≤ p → 0 < x → x ≤ b → |lb - lx| ≤ Real.log (b / x) / 2 + 3 →
      Real.exp (-p * lx) ≤ Real.exp (p * (3 - lb)) * (b / x) ^ (p / 2)) ∧
    (∀ b : ℝ, 0 < b → ∀ M : ℝ, ∃ a, 0 < a ∧ a ≤ b ∧ M < Real.log (b / a)) := by
  exact ⟨fun p b x lx lb hp hx hxb hosc => StationaryEnds.general_p_density_bound hp hx hxb hosc,
    fun b hb M => StationaryEnds.exponent_two_unbounded hb M⟩

/-! ## Normalization: the factorial growth class -/

/-- The growth class `|T n| ≤ C Lⁿ n!` of the moment bound (M1). -/
def FactorialBound (T : ℕ → ℝ) : Prop :=
  ∃ C L : ℝ, ∀ n, |T n| ≤ C * L ^ n * n.factorial

/-- A sequence of tensors, one of each rank, lies in the factorial class when its Hilbert norms
do. -/
def FactorialClass (T : (n : ℕ) → Tensor n) : Prop := FactorialBound (fun n => ‖T n‖)

/-- The action of a `3 × 3` matrix `R` on rank-`n` tensors,
`(R · T)_{i₁…iₙ} = ∑_j R_{i₁j₁} ⋯ R_{iₙjₙ} T_{j₁…jₙ}`. -/
def rot {n : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) : Tensor n :=
  WithLp.toLp 2 (fun i => ∑ j, (∏ k, R (i k) (j k)) * T j)

/-- **`O(3)` invariance of the factorial class.** An orthogonal matrix acting simultaneously in
every rank preserves the factorial growth class in both directions. -/
theorem factorialClass_rot (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (T : (n : ℕ) → Tensor n) :
    FactorialClass (fun n => rot R (T n)) ↔ FactorialClass T := by
  exact StationaryEnds.factorialClass_rot R hR T

/-! ## Null data: the (M3) and (M4) recurrences and the Kerr ray (Appendix B) -/

/-- The (M3) triangular coefficients `c n k = C(n, k) ∏_{j=k}^{n-1} (j + 1/2)`. -/
def m3Coeff (n k : ℕ) : ℚ := (n.choose k : ℚ) * ∏ j ∈ Ico k n, ((j : ℚ) + 1 / 2)

/-- **(M3) with formal powers.** In a commutative `ℚ`-algebra with a derivation `D` (standing for
`∂ₛ`), suppose `D b = -ρ - b²`, `D P_k = P_{k+1} + k(k - 1/2) ρ P_{k-1}`, the sequence `Y` obeys
`Y₀ = P₀`, `Y_{n+1} = D Y_n + (2n + 1/2) b Y_n`, and `E n` behaves like `A^(2n+1/2)`, i.e.
`D (E n) = (2n + 1/2) b E n` and `A² E n = E (n+1)`. Then
`(A² D)ⁿ (E₀ P₀) = E n ∑ₖ c n k b^(n-k) P_k`. -/
theorem m3_formal_powers {R : Type*} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)
    (b ρ A2 : R) (P Y E : ℕ → R)
    (hb : D b = -ρ - b ^ 2)
    (hP : ∀ k, D (P k) = P (k + 1) + algebraMap ℚ R ((k : ℚ) * ((k : ℚ) - 1 / 2)) * ρ * P (k - 1))
    (hY0 : Y 0 = P 0)
    (hY : ∀ n, Y (n + 1) = D (Y n) + algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * Y n)
    (hE : ∀ n, D (E n) = algebraMap ℚ R (2 * (n : ℚ) + 1 / 2) * b * E n)
    (hA : ∀ n, A2 * E n = E (n + 1)) (n : ℕ) :
    (fun x => A2 * D x)^[n] (E 0 * P 0) =
      E n * ∑ k ∈ range (n + 1), algebraMap ℚ R (m3Coeff n k) * b ^ (n - k) * P k := by
  exact StationaryEnds.m3_formal_powers D b ρ A2 P Y E hb hP hY0 hY hE hA n

/-- **The (M4) Ricci-data inversion formula.** Over a field with a derivation `D` (standing for
`∂ₛ`), if `A = F(w)` with `D A = F₁ D w`, `D F₁ = F₂ D w` and `w' = A⁻²`, then the trace-free
Ricci jet `-A''/A` equals `(2 F₁² - A F₂) / A⁶`. -/
theorem m4_inversion {K : Type*} [Field K] (D : Derivation ℤ K K) (A F₁ F₂ w : K)
    (hA : D A = F₁ * D w) (hF : D F₁ = F₂ * D w) (hw : D w * A ^ 2 = 1) (hA0 : A ≠ 0) :
    -(D (D A)) / A = (2 * F₁ ^ 2 - A * F₂) / A ^ 6 := by
  exact StationaryEnds.m4_inversion D A F₁ F₂ w hA hF hw hA0

/-- **Kerr ray identity.** For the Kerr profile `F(w) = (1 + 4a²w²)^(-1/2)` along a null ray
(with `a` standing for `a N_z`), the (M4) expression `(2 F'(w)² - F(w) F''(w)) / F(w)⁶` built
from the genuine first and second derivatives of `F` equals the constant `4 a²` at every real
`w`. The complexified null-ray evaluation of Appendix B is not formalized. -/
theorem kerr_ray_ricci (a w : ℝ) :
    let F : ℝ → ℝ := fun w => (Real.sqrt (1 + 4 * a ^ 2 * w ^ 2))⁻¹
    (2 * deriv F w ^ 2 - F w * deriv (deriv F) w) / F w ^ 6 = 4 * a ^ 2 := by
  intro F
  have h1 : deriv F = StationaryEnds.kerrFw a :=
    funext fun w => (StationaryEnds.kerrF_hasDerivAt a w).deriv
  have h2 : deriv (deriv F) w = StationaryEnds.kerrFww a w := by
    rw [h1]
    exact (StationaryEnds.kerrFw_hasDerivAt a w).deriv
  rw [h2, h1]
  exact StationaryEnds.kerr_ray_ricci a w

end StationaryEnds.Challenge
