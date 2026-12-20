# StationaryEnds

Lean 4 and Mathlib v4.36.0 companion to [Stationary vacuum ends and their multipole moments](https://doi.org/10.5281/zenodo.25266611)
([Hexagon 2612.03416](https://hexagonmath.org/abs/2612.03416)).

[Gilbert Alexandre](https://orcid.org/0009-0000-3969-6226) · [Metadata](formalization.yaml) · [Palomar submission portal](https://submit.palomar-registry.org/)

## What is classified

With the normalized stationary field, origin and frame marked, the complete
invariant of an analytic end is the pair of Geroch–Hansen mass and current
sequences. The range consists of symmetric trace-free tensors with a bound
C Lⁿ n! and vanishing current monopole. There is no lower bound on the mass.

Read `CompletedEnd.Valid` and `MarkedClassification` in
[Challenge](Challenge.lean). A representative gives the physical orbit
metric, lapse variable, shift and twist potential in a global time section,
together with analytic compact data. The metric at the added point can
be any positive definite matrix. A positively oriented orthonormal frame
there identifies the multipole components. The proof recovers the limiting
normalization of the potentials, Lorentz signature and the equivalence
between vanishing four-dimensional curvature on a tail and vanishing
moments. [PhysicalMoments](StationaryEnds/PhysicalMoments.lean) identifies
the tensor recursion in that frame with the metric STF prescription.

A marked isometry preserves the generator and the frame. The logarithmic
change in defining function has zero first jet. For a bare isometry
`CompletedEnd.Isometry`, the input only specifies smooth maps inverse
to one another sufficiently far out, tending to the added points, with
the pullback identity for the four-metric. The first theorem proves
`CenteredClassification` for such maps. The first occupied multipole rank
is invariant, and every nonflat germ has a unique centering differential.
After centering, oriented and time-oriented equivalence is exactly
agreement up to a rotation. With both signs free the spatial action is
orthogonal, and the currents acquire the product of the time sign and
the determinant. See [BareIsometry](StationaryEnds/BareIsometry.lean),
[UnmarkedClassification](StationaryEnds/UnmarkedClassification.lean)
and [PhysicalClassification](StationaryEnds/PhysicalClassification.lean).

The same declaration constructs an end for each admissible list. It
identifies the actual covariant moments and the STF Taylor tensors after
undoing the construction's dilation. It proves the coordinate vacuum
equations, signature, lapse and shift bounds, completeness toward infinity
and fluxes. The induced metric on a constant-time slice includes the shift
term. Its ADM energy tends to the mass monopole and all three linear
momentum components tend to zero. [IntegrableCharges](StationaryEnds/VacuumEnd/IntegrableCharges.lean)
proves that both iterated angular integrals exist on all sufficiently large
spheres for the rest metric and every constant-time slice, including at
zero mass. The examples include all pairs of nonzero dipoles with zero
monopoles. For nonparallel dipoles, [DipoleSymmetry](StationaryEnds/DipoleSymmetry.lean)
proves that every symmetry preserving both orientations is a time
translation. Even a change of orientations cannot turn the potentials
into a constant rotation of a static pair.
[KerrSpacetime](StationaryEnds/Completion/KerrSpacetime.lean)
identifies the Kerr metric on an exterior and proves regularity at the
axis. The first statement specifies its compact coordinates and all
moments for every real mass and spin parameter.

For centered marked data at fixed nonzero mass, `NullClassification`
also uses the two lists in Appendix B. [NullLists](StationaryEnds/Completion/NullLists.lean)
takes covariant derivatives of the spin potential and trace-free Ricci
tensor in the canonical conformal metric. The two STF lists determine the
germ, and every factorially bounded pair with vanishing spin monopole occurs.
`NullEquations` gives both changes of parameter and the forward and inverse
series equations in the complete graded tensor algebra. `NullEstimate`
bounds both lists, including the dependence on the absolute mass.
[NullEquivariance](StationaryEnds/NullEquivariance.lean) also gives the
analytic realization and covariance under frame changes.

## Relation to the multipole problem

[Geroch](https://doi.org/10.1063/1.1665427) defined the static multipoles.
[Hansen](https://doi.org/10.1063/1.1666501) extended the recursion to the mass
and angular momentum moments of stationary spacetimes. The uniqueness
direction has a long history. Beig and Simon proved that the
[static moments determine the geometry](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-78/issue-1/Proof-of-a-multipole-conjecture-due-to-Geroch/cmp/1103908502.pdf).
For [stationary vacuum fields](https://doi.org/10.1098/rspa.1981.0095)
they derived analyticity at spatial infinity and showed that the moments
determine the expansion. [Kundu](https://doi.org/10.1063/1.525148)
also established analyticity for stationary fields. The conformal factors
in those proofs require a nonzero monopole. With the current monopole
zero, this excludes the zero-mass case of Theorem 2 here.

On the existence side, [Friedrich](https://arxiv.org/abs/gr-qc/0606133)
characterized convergence for static vacuum fields in terms of null data.
[Bäckdahl and Herberthson](https://arxiv.org/abs/gr-qc/0606115)
proved a necessary convergence bound for stationary multipoles.
[Bäckdahl](https://arxiv.org/abs/gr-qc/0612043) proved sufficiency in
the axisymmetric stationary problem, and
[Herberthson](https://arxiv.org/abs/0906.4247) proved the static case.
[Aceña](https://arxiv.org/abs/0810.4256) gives a stationary expansion
in terms of two sequences of null data, with nonzero mass in Theorem 1.1.
`UniversalRadius` supplies a single radius constant for all growth bounds.
It gives the Taylor sums and positivity throughout the corresponding ball.
`NullProjectedJets` identifies the two canonical lists with iterated
trace-free symmetrization after each covariant derivative.

The first selected theorem starts directly from mass and current STF
tensors. It constructs convergent solutions allowing general angular
dependence and zero mass. For unmarked ends the classification also
centers at the first nonzero tensor rank and tracks the residual frame and
time-orientation choices. The factorial bound uses unscaled derivatives
of the potentials. Dividing the rank n tensor by n! gives the corresponding
Taylor convention.

For the passage from completeness toward infinity to asymptotic flatness
(Theorem 3, Corollary 4 and Appendix A), [Reiris, *Stationary solutions and
asymptotic flatness I*](https://doi.org/10.1088/0264-9381/31/15/155012)
(§1.1, after Corollary 1) noted that completeness of the conformal orbit
metric can replace a prior positive lower bound on the lapse and asked
whether asymptotic flatness follows from rest-space completeness without
that lower bound. [Reiris, *II*](https://doi.org/10.1088/0264-9381/31/15/155013)
analyzed the reduced orbit system directly via Euclidean annular limits, and
[Reiris (2015)](https://doi.org/10.4310/jdg/1421415565) proved positive cubic
volume growth on `ℝ³ \ B` under nonnegative Ricci curvature and quadratic
curvature decay using torus level-set cuts. Here Theorem 3(a) proves the
equivalence of conformal-orbit, rest-space and spacetime geodesic
completeness toward infinity on arbitrary stationary products (together with
the sharp rescaled-metric threshold `|p| < 2`) without topological or decay
assumptions. On a ball exterior, `VacuumDerivatives` derives all-order
curvature-derivative decay of the conformal orbit metric from the
harmonic-map Bochner inequality (no priority is claimed for quadratic
stationary curvature decay itself, where coverage of earlier curvature-decay
literature is not exhaustive). Appendix A gives a self-contained proof of
positive cubic volume growth and overlapping dyadic Euclidean annuli under
those all-order curvature bounds without external collapse or fibration
theorems, and Theorem 3(b) and Corollary 4 continue to a normalized analytic
completion and the full multipole classification on the original unfilled
exterior, including at zero mass.

## Reading the selected proofs

| Manuscript result | Lean declarations and modules |
| --- | --- |
| Theorem 1 | `prescribed_moments_4d_vacuum`, `MarkedClassification`, `CenteredClassification`, `NullClassification`, `PhysicalClassification`, `MarkedFlat`, `Theorem1Full4D`, `VacuumEnd/SliceCharges` |
| NUT obstruction | `prescribed_moments_nut_obstruction` derives the flux 8πJ₀ from the twist two-form |
| Radial classification | `factorial_class_iff_analytic_radial_solution`, `Theorem1Classification`, `RadialReduction` |
| Analyticity for a polynomial elliptic system | `quasilinear_elliptic_real_analyticity` |
| Harmonic-coordinate Einstein–Ernst equations | `harmonic_ernst_analyticity_and_jet_bounds` with rescaled derivative bounds and both signs of the Schwarzschild mass |
| Choice of origin and frame | `origin_centering_and_chart_rigidity`, `EikonalGerms`, `EikonalDistance`, `MomentTranslation`, `OriginFrame`, `IntrinsicFrame`, `FrameComparison` |
| Theorem 2 | `completion_straightening_and_nested_ball_analyticity`, especially its first two conclusions `PhysicalCompletion` and `SmoothComparison` |
| Theorem 3(a) | `AtlasCompleteness`, `PhysicalCompleteness`, `PhysicalSharpness` in the same declaration |
| Theorem 3(b) and Corollary 4 | `FullClassification` gives the normalized completion and classification on the original exterior |
| Appendix A | `CubicGrowth` gives the volume limit, lower bounds for moving balls and a single smooth chart on all large annuli with decay at all orders |

The [curved eikonal example](StationaryEnds/EikonalCurvedFix.lean) verifies
the radial identity h⁻¹x = x. [CompletionComparison](StationaryEnds/CompletionComparison.lean)
proves that a punctured orbit isometry of smooth compact metrics with C²
defining factors extends smoothly across the added points. Its conformal
multiplier equals one there. [NeighborhoodComparison](StationaryEnds/NeighborhoodComparison.lean)
proves smoothness on a single neighborhood common to all derivative orders.
[SchwarzschildHigher](StationaryEnds/EllipticRegularity/SchwarzschildHigher.lean)
proves that every positive-rank STF moment of the radial potential vanishes. In [MarkedFlat](StationaryEnds/MarkedFlat.lean)
the four-dimensional Riemann tensor vanishes on a tail exactly when all
multipoles vanish.

## Physical completion

Theorem 2 takes a stationary four-metric with vanishing Ricci tensor.
Write γ for the conformal orbit metric, v for the norm potential and α for
the shift one-form. The exterior bounds are γ − I = Oₙ(R⁻³ᐟ²),
v − 1 = Oₙ(R⁻¹) and dα = Oₙ₋₁(R⁻²). Take n = 5 in a radial chart with
γy = y, or n = 7 for smooth γ in Cartesian coordinates.

`PhysicalCompletion` recovers the normalized twist w, its signed differential
equation and its Oₙ(R⁻¹) decay. [FiniteVacuum](StationaryEnds/Completion/FiniteVacuum.lean)
proves `raw_iff_vacuumExterior`, relating these hypotheses to the manuscript's
bounds on the Hansen fields. The conclusion gives a smooth cofinal chart
and its inverse, analytic radial fields across the added point and the
spacetime pullback. The proof derives a negative Jacobian determinant
and the corresponding change of sign in the twist equation. In the radial
case the chart is Kelvin inversion. For a smooth shift the pulled-back
fields satisfy `CompletedEnd.Valid`, the input to the first theorem.

The [Completion](StationaryEnds/Completion) directory contains the proof.

* `VacuumExterior`, `GeodesicStraightening`, `KelvinEntry` and
  `ExteriorSpacetime` connect the physical equations, the outgoing chart,
  the punctured fields and the four-metric.
* `SolvesDirichlet` requires continuity on the closed unit ball, the
  boundary trace and the interior Poisson equation. `DirichletBall` and
  `DirichletRegularity` supply a solver with the boundary Schauder bound.
  In `NestedBallContraction`, `eqOn_of_dirichlet_small` compares two
  solutions at finite C²,μ regularity. The analytic fixed point thus
  agrees with the original solution under the stated smallness estimate.
* `PuncturedCompletion`, `EinsteinErnstComparison` and `AnalyticEnd` apply
  the estimates to the coupled physical system. `RecoveredMoments`
  identifies the recovered moments of the constructed solutions.

## Completeness and volume growth

Theorem 3 asks for completeness equivalences on general manifolds and
entry into the decay regime from completeness alone on a ball exterior.
[PhysicalCompleteness](StationaryEnds/PhysicalCompleteness.lean) treats
the weighted one-dimensional estimates. [VacuumCompleteness](StationaryEnds/Completeness/VacuumCompleteness.lean)
proves equivalence of rest and orbit completeness on a smooth filled
three-dimensional chart with the vacuum equations on the exterior.
`PhysicalCompleteness` includes affine geodesics of the stationary
spacetime for all initial events and velocities. The two-sided range
for v⁻ᵖγ is |p| < 2. The forward implication includes both endpoints.
[Sharpness](StationaryEnds/Completeness/Sharpness.lean) constructs
Schwarzschild counterexamples to the converse for every |p| ≥ 2.

[AtlasCompleteness](Solution.lean) gives the result on arbitrary stationary
products with smooth local extensions at a compact boundary. Its inputs
include an atlas with compatible metric and shift, a positive lapse and the
four-dimensional vacuum equations in each chart. Completeness at infinity
excludes escaping unit-speed curves of finite length. The proof treats
both affine ends of a spacetime geodesic. At each finite endpoint the
geodesic reaches the compact boundary or extends through the endpoint.
See [ClosedSharpness](StationaryEnds/Completeness/ClosedSharpness.lean)
and the preceding modules for the chart-independent argument.

In the [Riemannian appendix](StationaryEnds/RiemannianAppendix), the
comparison proof takes a smooth metric, the associated volume and the
intrinsic length distance on a proper space in global three-dimensional
coordinates. `LeviCivita` constructs the connection. `MinimizingReach`
gives a minimizing geodesic between any two points. `VacuumDerivatives`
derives curvature decay in the stationary exterior. The exterior
Ricci sign and curvature decay are the inputs to
[AppendixGrowth](StationaryEnds/RiemannianAppendix/AppendixGrowth.lean).
Its `cubic_growth` proves positivity of the limiting volume ratio
and two-sided cubic bounds. The proof constructs the comparison geometry
from geodesic variations. If the limit were zero, conformal tori would
admit short loops. [CalibrationDetection](StationaryEnds/RiemannianAppendix/CalibrationDetection.lean)
proves period detection on the compact side. [SpinSurvival](StationaryEnds/RiemannianAppendix/SpinSurvival.lean)
gives the complementary obstruction on the exterior side.

For the ball exterior with a smooth filling, `PhysicalCompleteness`
starts with the spacetime Ricci equation on a tail. Orbit completeness
gives a finite volume on each ball and a positive limit of volume
divided by the cube of the radius. The ball uses the coordinate path
distance at cutoff zero. [IntrinsicBalls](StationaryEnds/Completion/IntrinsicBalls.lean)
identifies that distance and the volume density with the metric ones.
[BlowdownVacuumAnnuli](StationaryEnds/RiemannianAppendix/BlowdownVacuumAnnuli.lean)
constructs exterior charts from this limit and the vacuum hypotheses.
The conclusion includes an analytic completion, a positive clock scale
fixed by the lapse at infinity and inverse spacetime charts with the
orientation sign of inversion.

[HarmonicChart](StationaryEnds/RiemannianAppendix/HarmonicChart.lean)
uses the stationary orbit equations to obtain the Euclidean value 4π/3
for the volume limit, uniformly over all centers. It constructs one
smooth chart on the exterior with decay of the metric at every order.
[RayCartesian](StationaryEnds/Completion/RayCartesian.lean) proves the
equivalence of the orbit equations and the coupled radial equations,
including convergence of the integral that recovers the metric.

[ExteriorClassification](StationaryEnds/Completion/ExteriorClassification.lean)
starts on a ball exterior with either orbit or rest completeness.
Only the tail must be smooth and solve the vacuum equations. The
proof constructs a filling and transfers the conclusion back to
the original metric. The `FullClassification` clause classifies
these ends by their centered moment pairs modulo rotations.
All classes occur. Two ends admit an isometry preserving both
orientations exactly when the classes agree. The zero class
characterizes the Minkowski end. The arbitrary-atlas statement
covers the completeness equivalences.

## Reproducing the checks

From this directory with the pinned toolchain and Comparator installed, run

```fish
lake exe cache get
lake build --wfail
lake build Challenge
lake comparator --paranoid
```

The default build checks the library, Solution and the guarded axiom prints.
The separate Mathlib-only [Challenge](Challenge.lean) contains seven statement
placeholders as permitted by Palomar Policy v10. It is never imported by the
proofs. [Comparator](comparator.json) compares each statement to its proof in
[Solution](Solution.lean) and permits only `propext`, `Classical.choice` and
`Quot.sound`. The sharded `AxiomAudit` modules check library exports. Solution
checks its own exports. In the full source checkout, run
`python3 -B ../../audit_lean_exports.py` after building to compare the guarded
names with the Lean environment.

Lean 4.36 follows the constants used by each statement and compares their
definitions recursively (`Lake.Check.Compare.loop`). The comparator's
`definition_names` field lists definition holes. It is empty because the
statement file supplies all its definitions.

Sandboxed Comparator needs Linux namespaces. For local six-kernel checks,
the supplied preflight harness adds Nanoda and Con-Ron to its temporary
configuration and runs without OS sandboxing. Only use that mode on trusted
inputs.
