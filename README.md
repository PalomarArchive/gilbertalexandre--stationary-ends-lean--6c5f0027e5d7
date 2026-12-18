# StationaryEnds

Lean 4 (`v4.36.0`) / Mathlib formalization accompanying the preprint *Stationary vacuum ends and their multipole moments* by Gilbert Alexandre ([doi:10.5281/zenodo.25266611](https://doi.org/10.5281/zenodo.25266611), [Hexagon 2612.03416](https://hexagonmath.org/abs/2612.03416)).

To submit this repository to the Palomar Registry, use the submission form at <https://submit.palomar-registry.org/>.

## Mathematical overview

The paper proves three results on four-dimensional strictly stationary vacuum ends outside a compact set, across positive, negative and zero total mass:

1. **Theorem 1.** Factorial-bounded sequences of symmetric trace-free (STF) tensors with vanishing current monopole are the Geroch–Hansen multipole moments of analytic stationary vacuum ends; after a canonical origin centering (eq. (1.7)), the moments modulo rotations classify the ends.
2. **Theorem 2.** An end with an asymptotically flat radial chart admits a real-analytic conformal completion at spatial infinity without dividing by the mass.
3. **Theorem 3.** Rest-space, conformal-orbit, spacetime-geodesic and `u^{-2p}γ` completeness (sharp range `|p| < 2`) are equivalent; on spherical exteriors completeness yields the radial chart.

From Lean's standard axioms only and under the stated hypotheses of each theorem, this library formalizes the finite-dimensional algebraic and one-dimensional analytic core of those proofs in **114 named `theorem` declarations** (plus supporting lemmas) across seven modules, with no `sorry`, no `native_decide` and no custom axioms. Every named `theorem` declaration is guarded at build time in `StationaryEnds/AxiomAudit.lean` (included in Lake's `defaultTargets`) to depend only on `propext`, `Classical.choice` and `Quot.sound`.

| Module | Content |
|---|---|
| `StationaryEnds.STF` | Real STF tensors on ℝ³ (`Tensor n`), orthogonal projection `stfProj`, projection-absorbing contractive commutative associative product `stfMul`, truncated ℓ¹ graded convolution bound `l1_norm_gmul_le`, iterated projected Leibniz rule |
| `StationaryEnds.QuotientBinomial` | Lemma 5: weights `(n+1)^p / C(n,j)`, Vandermonde submultiplicativity (constant `1`), derivative and `(E-1)⁻¹` costs `≤ 3`, radial lift identity eq. (3.1), lift ratios `3/4`, `8/15`, `≤ 25/48` (`n ≥ 4`), defect `< 1/4`, Neumann sum `≤ 25/36 < 3/4` |
| `StationaryEnds.RadialGauge` | Supporting pointwise identities: Ernst hyperboloid pullback, factored radial matrix algebra (Lemma 10), zero-Ricci Hansen collapse (Lemma 9), abstract orthogonal origin centering (eq. (1.7)) |
| `StationaryEnds.PhysicalCompleteness` | Supporting 1D capacity & integral lemmas (Lemma 15 & Section 9.1): continuous compactly supported ramp cutoff `rampF`, integrated Dirichlet energy `∫_{(a/2)..(2b)} (rampF')² = log(b/a)/4 + 3`, lapse oscillation eq. (9.2), integrated `q`-length and subcritical `0 ≤ p < 2` weighted integral bounds, critical `p = 2` majorant integral `b log(b/a)` and divergence as `a → 0⁺` |
| `StationaryEnds.Normalization` | `O(3)` isometric STF algebra automorphisms (`rot_stfProj`, `rot_stfMul`), factorial growth class under scalings and `O(3)`, sharpness of `n!` rescaling, Hansen linearity/sign equivariance, Hilbert–Schmidt vs. max norm |
| `StationaryEnds.Recurrence` | Appendix B: `(M3)` curvature-cancellation and diagonal coefficient recurrences (`k ≥ 1` and `k = 0`) and formal-power identity over any commutative `ℚ`-algebra |
| `StationaryEnds.Inversion` | Appendix B: `(M4)` inversion `-(A''/A) = (2F'² - F F'')/F⁶` over any differential field and the Kerr ray invariant `4a²` |

## Challenge statements

`Challenge.lean` imports only `Mathlib`. It defines a small, proof-free vocabulary (no new `structure` or `inductive` types) and states ten flagship theorems across three result groups in the namespace `StationaryEnds.Challenge`, each with `sorry`. `Solution.lean` repeats the definitions verbatim and proves every statement from the library. `comparator.json` lists all ten theorem names in order, with no definition holes and permitted axioms `propext`, `Quot.sound` and `Classical.choice`.

| Theorem (`StationaryEnds.Challenge.*`) | Paper | Library source |
|---|---|---|
| `stfMul_comm_assoc` | Appendix B, algebra 𝓗 | `stfMul_stfProj_left`, `stfMul_comm`, `stfMul_assoc` |
| `l1_norm_gmul_le` | Appendix B, algebra 𝓗 | `norm_stfMul_le`, `l1_norm_gmul_le` |
| `rot_stf_equivariance` | eq. (1.6), Appendix B | `norm_rot`, `rot_stfProj`, `rot_stfMul`, `factorialClass_rot` |
| `projected_leibniz_iterate` | Appendix B | `projected_leibniz_iterate` |
| `qWeight_submul` | Lemma 5 | `qWeight_submul` |
| `lap_radial_power_mul` | eq. (3.1) | `lap_radial_power_mul` |
| `laplace_lift_ratios` | Lemma 5 | `liftRatio_n2`, `liftRatio_n3`, `liftRatio_ge4`, `defect_ratio_lt_quarter`, `neumann_laplace_bound` |
| `m3_formal_powers` | Proposition 18 | `m3_formal_powers` |
| `m4_inversion` | Proposition 18 | `m4_inversion` |
| `kerr_ray_ricci` | Appendix B | `kerrF_hasDerivAt`, `kerrFw_hasDerivAt`, `kerr_ray_ricci` |

`kerr_ray_ricci` is stated directly with Mathlib's `deriv`; `Solution.lean` identifies `deriv F` and `deriv (deriv F)` with the explicit derivative formulas verified via `HasDerivAt` in `StationaryEnds.Inversion`.

## Formalization boundary

Formalized: the ten flagship theorems above and the remaining library theorems (including the supporting pointwise radial-gauge and centering lemmas in `StationaryEnds.RadialGauge` and the 1D logarithmic-capacity cutoff and weighted-integral bounds in `StationaryEnds.PhysicalCompleteness`), as exact algebraic identities, norm inequalities and one-dimensional calculus/integral estimates. Tensors are real arrays in an orthonormal frame of flat ℝ³ with truncated `ℓ¹` Cauchy convolution bounds; the projected Leibniz rule uses an abstract idempotent projection and compatible derivation; `StationaryEnds.PhysicalCompleteness` takes the Cauchy–Schwarz ramp oscillation inequality from the lapse PDE as a hypothesis, establishes uniform 1D integral bounds for `0 ≤ p < 2`, and proves logarithmic divergence of the critical `p = 2` upper majorant (which shows where the oscillation-majorant bound breaks down rather than geometric incompleteness of a specific solution); and `kerr_ray_ricci` proves the real scalar identity behind the complexified null-ray evaluation.

Not formalized (prose proofs in the paper, with numerical and symbolic checks in its Python verifiers): infinite-dimensional Banach contraction assemblies (Proposition 11, Section 8), Killing-field Gronwall ODE estimates (Lemma 13), 3D elliptic integration by parts of the stationary lapse equation and interior/boundary Schauder/Morrey–Nirenberg regularity (Sections 7–9), the Bochner curvature-decay bootstrap (Section 9.2), and 3D Riemannian curve-length, volume-growth and rescaled-annulus geometry (Section 9, Appendix A, Theorem 16, Proposition 17). Theorems 1–3 and Corollary 4 are therefore not formalized end to end. `formalization.yaml` records these boundaries item by item.

## Reproduction

```sh
python3 scripts/check-lean-sources.py        # module headers and file-size limits
lake exe cache get                           # precompiled Mathlib
lake build                                   # StationaryEnds, AxiomAudit, Challenge, Solution
lake env lean StationaryEnds/AxiomAudit.lean # standalone axiom check of all 114 named theorems

# Local multi-kernel statement check replayed through all six kernels bundled with
# Lean v4.36.0 (Lean, leanchecker-paranoid, lean4lean, nanoda_bin, con-leche, con-ron):
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator.json --paranoid
# On Linux CI, scripts/verify-comparator.sh runs sandboxed lake comparator (bwrap)
# with nanoda_bin and con-ron as a submitter pre-check; authoritative verification
# is performed by Palomar's protected intake pipeline.

# API documentation
(cd docbuild && MATHLIB_NO_CACHE_ON_UPDATE=1 DISABLE_EQUATIONS=1 DOCGEN_SRC=github lake build StationaryEnds:docs)

# Metadata
ruby scripts/validate-formalization.rb
ruby test/validate_formalization_test.rb
```

`lake comparator` runs its build inside a `bubblewrap` sandbox, which is Linux-only; on macOS add `--inadvisably-no-sandbox` for a local, non-authoritative run.

## Licence

Apache-2.0; see `LICENSE`. The preprint is distributed under CC-BY-4.0.
