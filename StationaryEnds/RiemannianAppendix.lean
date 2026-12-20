module

public import StationaryEnds.RiemannianAppendix.GeodesicsAndComparison
public import StationaryEnds.RiemannianAppendix.ShortLoopAndTransport
public import StationaryEnds.RiemannianAppendix.AnnularCoverageAndChart

/-!
# Cubic volume growth and the asymptotic chart

This module collects the elementary comparison, transport, packing and
gluing estimates from Appendix A. The records `PolarComparisonData` and
`DyadicAnnularAtlas` are useful for the explicit examples. The geometric
derivations are in the other modules of this directory.

* `GeodesicComparison` derives exterior comparison from metric geodesics
  and the Ricci tensor. `ExteriorVolume` constructs the volume ratio limit.
* `TreeObstruction` excludes collapse given the quantitative short loops
  and their transport through the decomposition.
* `BlowdownMeasured` obtains annuli from measured limits. The annular
  alignment and gluing modules construct the exterior coordinates.
-/
