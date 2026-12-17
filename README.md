# StationaryEnds

Lean 4 (`v4.36.0`) / Mathlib formalization accompanying the preprint *Stationary vacuum ends and their multipole moments* by Gilbert Alexandre ([doi:10.5281/zenodo.25266611](https://doi.org/10.5281/zenodo.25266611)).

To submit this repository to the Palomar Registry, use the submission form at <https://submit.palomar-registry.org/>.

## Mathematical overview

The paper proves three results on four-dimensional strictly stationary vacuum ends outside a compact set, across positive, negative and zero total mass:

1. **Theorem 1.** Factorial-bounded sequences of symmetric trace-free (STF) tensors with vanishing current monopole are exactly the Geroch–Hansen multipole moments of analytic stationary vacuum ends; after a canonical origin centering (eq. (1.7)), the moments modulo rotations classify the ends.
2. **Theorem 2.** An end with an asymptotically flat radial chart has a real-analytic conformal completion at spatial infinity, without dividing by the mass.
3. **Theorem 3.** Rest-space, conformal-orbit, spacetime-geodesic and `u^{-2p}γ` completeness (sharp range `|p| < 2`) are equivalent; on spherical exteriors completeness yields the radial chart.

This library formalizes the finite-dimensional algebraic and elementary analytic core of those proofs: **101 theorems** in seven modules, with no `sorry`, no `native_decide` and no custom axioms. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, which `StationaryEnds/AxiomAudit.lean` enforces with `#guard_msgs in #print axioms`.

| Module | Content |
|---|---|
| `StationaryEnds.STF` | Real STF tensors on ℝ³ (`Tensor n`), orthogonal projection `stfProj`, projected product `stfMul` (`‖stfMul a b‖ ≤ ‖a‖ * ‖b‖`, commutative, associative), ℓ¹ graded bound `l1_norm_gmul_le`, iterated projected Leibniz rule |
| `StationaryEnds.QuotientBinomial` | Lemma 5: weights `(n+1)^p / C(n,j)`, Vandermonde submultiplicativity (constant `1`), derivative and `(E-1)⁻¹` costs `≤ 3`, radial lift identity eq. (3.1), lift ratios `3/4`, `8/15`, `≤ 25/48`, defect `< 1/4`, Neumann sum `≤ 25/36 < 3/4` |
| `StationaryEnds.RadialGauge` | Ernst hyperboloid pullback, factored radial metric algebra (Lemma 10), zero-Ricci Hansen collapse (Lemma 9), unique origin centering (eq. (1.7)) |
| `StationaryEnds.PhysicalCompleteness` | Lemma 15: ramp test function, Dirichlet budget `log(b/a)/4 + 3`, lapse bound eq. (9.2), finite `q`-length contradiction, divergence at `|p| = 2` |
| `StationaryEnds.Normalization` | Linearity and mass-reflection equivariance of the Hansen recursion, factorial class under scalings and `O(3)`, Hilbert–Schmidt vs. max norm |
| `StationaryEnds.Recurrence` | Appendix B: `(M3)` coefficient recurrences and formal-power identity over any commutative `ℚ`-algebra |
| `StationaryEnds.Inversion` | Appendix B: `(M4)` inversion `-(A''/A) = (2F'² - F F'')/F⁶` and the Kerr ray constant `4a²` |

## Challenge statements

`Challenge.lean` imports only `Mathlib`. It defines a small, proof-free vocabulary (no new `structure` or `inductive` types) and states eighteen flagship theorems in the namespace `StationaryEnds.Challenge`, each with `sorry`. `Solution.lean` repeats the definitions verbatim and proves every statement from the library in a few lines. `comparator.json` lists all eighteen names, with no definition holes and permitted axioms `propext`, `Quot.sound` and `Classical.choice`.

| Theorem (`StationaryEnds.Challenge.*`) | Paper | Library source |
|---|---|---|
| `stfMul_norm_le` | Appendix B, algebra 𝓗 | `norm_stfMul_le` |
| `stfMul_comm_assoc` | Appendix B, algebra 𝓗 | `stfMul_comm`, `stfMul_assoc` |
| `projected_leibniz_iterate` | Appendix B | `projected_leibniz_iterate` |
| `qWeight_submul` | Lemma 5 | `qWeight_submul` |
| `lap_radial_power_mul` | eq. (3.1) | `lap_radial_power_mul` |
| `laplace_lift_ratios` | Lemma 5 | `liftRatio_n2`, `liftRatio_n3`, `liftRatio_ge4`, `defect_ratio_lt_quarter`, `neumann_laplace_bound` |
| `ernst_hyperboloid_metric_pullback` | Section 2 | `ernst_hyperboloid_metric_pullback` |
| `factored_radial_algebra` | Lemma 10 | `factoredW_mulVec_self`, `factoredW_quad_eq` |
| `hansen_recursion` | eq. (1.5), Lemma 9 | `hansenSeq_neg`, `hansenSeq_zero_ricci` |
| `unique_origin_centering` | eq. (1.7) | `unique_origin_centering` |
| `ramp_dirichlet_budget` | Lemma 15 | `rampF_*`, `*_ramp_energy`, `middle_energy_antideriv`, `total_ramp_dirichlet_budget` |
| `lapse_log_oscillation_bound` | eq. (9.2) | `lapse_log_oscillation_bound` |
| `gamma_completeness_of_q_completeness` | Theorem 3(a) | `gamma_completeness_of_q_completeness` |
| `completeness_exponent_sharpness` | Theorem 3(a) | `general_p_density_bound`, `exponent_two_unbounded` |
| `factorialClass_rot` | eq. (1.6) | `factorialClass_rot` |
| `m3_formal_powers` | Proposition 18 | `m3_formal_powers` |
| `m4_inversion` | Proposition 18 | `m4_inversion` |
| `kerr_ray_ricci` | Appendix B | `kerrF_hasDerivAt`, `kerrFw_hasDerivAt`, `kerr_ray_ricci` |

`kerr_ray_ricci` is stated with Mathlib's `deriv` of `F(w) = (1 + 4a²w²)^(-1/2)`, so it does not depend on hand-written derivative formulas.

## Formalization boundary

Formalized: the statements above and the remaining library lemmas, as exact algebraic identities, inequalities and one-dimensional real-analysis facts. Several of them are abstractions of the paper's objects: tensors are real arrays in an orthonormal frame of flat ℝ³; the Hansen recursion and the projected Leibniz rule use abstract linear maps satisfying stated hypotheses; origin centering abstracts the shift action as an injective linear map; the Lemma 15 estimates take the Cauchy–Schwarz and density-integral bounds as hypotheses and treat `p ≥ 0`; the Kerr identity is the real scalar identity behind the complexified null-ray computation.

Not formalized (prose proofs in the paper, with numerical and symbolic checks in its Python verifiers): the infinite-dimensional Banach contraction assemblies of Proposition 11 and Section 8, the Killing-field Gronwall estimates of Lemma 13, interior and boundary Schauder/Morrey–Nirenberg regularity in Sections 7–8, the Bochner curvature-decay bootstrap of Section 9.2, and the three-dimensional Riemannian volume-growth and rescaled-annulus theorems of Appendix A (Theorem 16, Proposition 17). Theorems 1–3 and Corollary 4 are therefore not formalized end to end. `formalization.yaml` records these divergences item by item.

## Reproduction

```sh
python3 scripts/check-lean-sources.py        # module headers and file-size limits
lake exe cache get                           # precompiled Mathlib
lake build                                   # StationaryEnds, Challenge, Solution
lake env lean StationaryEnds/AxiomAudit.lean # axiom footprint of all 101 theorems

# Statement check, replayed through every kernel bundled with the toolchain
# (Lean, leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron).
# The toolchain's bin directory must be on PATH for the external kernels.
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator.json --paranoid
# On Linux CI, scripts/verify-comparator.sh runs the sandboxed check as Palomar does.

# API documentation
(cd docbuild && MATHLIB_NO_CACHE_ON_UPDATE=1 DISABLE_EQUATIONS=1 DOCGEN_SRC=github lake build StationaryEnds:docs)

# Metadata
ruby scripts/validate-formalization.rb
ruby test/validate_formalization_test.rb
```

`lake comparator` runs its build inside a `bubblewrap` sandbox, which is Linux-only; on macOS add `--inadvisably-no-sandbox` for a local, non-authoritative run.

## Licence

Apache-2.0; see `LICENSE`. The preprint is distributed under CC-BY-4.0.
