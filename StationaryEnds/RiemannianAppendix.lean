module

public import StationaryEnds.RiemannianAppendix.GeodesicsAndComparison
public import StationaryEnds.RiemannianAppendix.ShortLoopAndTransport
public import StationaryEnds.RiemannianAppendix.AnnularCoverageAndChart

/-!
# Section 9.2 and Appendix A: cubic growth and the asymptotic chart without Reiris

Aggregator for the formalization of the independent cubic-volume-growth and single-asymptotic-
chart argument of `Stationary-Ends.tex` (Section 9.2, Theorem A.1, Proposition A.2).

* `GeodesicsAndComparison`: traced Riccati inequality, concavity of `√J`, ratio monotonicity,
  Laplacian comparison, Bishop–Gromov, the `PolarComparisonData` interface (Euclidean and curved
  Schwarzschild witnesses, `v_∞ = 4π/3`), packing, proper-space (Hopf–Rinow) consequences and the
  Grönwall bound for Jacobi fields.
* `ShortLoopAndTransport`: transport deviation, radial-gauge holonomy bounds under curvature
  decay, SO(3) pigeonhole, rejoining length, the mod-`2` / Gauss–Bonnet / Lagrangian algebra of
  short-loop survival, and the injectivity-radius bound.
* `AnnularCoverageAndChart`: curvature-decay algebra, cubic growth for the witnesses, dyadic band
  arithmetic, cone rigidity, the `DyadicAnnularAtlas` gluing with `|y| / r → 1` (Euclidean and
  Schwarzschild witnesses), single-sheetedness of coverings of simply connected spaces, radial
  barriers, and the link `ExteriorChartDecay.transition_rigid` to `chart_step_one`.

Everything is proved from Mathlib; manifold-level inputs that Mathlib cannot yet express
(polar normal coordinates, the matrix Riccati equation, the charts of Proposition A.2(b)) enter
only through the fields of `PolarComparisonData` and `DyadicAnnularAtlas`, each inhabited by
compiled Euclidean and Schwarzschild witnesses.
-/
