module

public import StationaryEnds.STF
public import StationaryEnds.Recurrence
public import StationaryEnds.Inversion
public import StationaryEnds.Normalization
public import StationaryEnds.QuotientBinomial
public import StationaryEnds.PhysicalCompleteness
public import StationaryEnds.RadialGauge
public import StationaryEnds.QuotientBanach
public import StationaryEnds.HarmonicSeries
public import StationaryEnds.FactoredContraction
public import StationaryEnds.NullDataConvergence
public import StationaryEnds.InnerContraction
public import StationaryEnds.NullDataBijection
public import StationaryEnds.OrbitEquations
public import StationaryEnds.STFAlgebra
public import StationaryEnds.STFNullComplete
public import StationaryEnds.ExteriorRigidity
public import StationaryEnds.ShiftPrimitive
public import StationaryEnds.NutObstruction
public import StationaryEnds.OrbitConservation
public import StationaryEnds.Theorem1Complete
public import StationaryEnds.CurvedConservation
public import StationaryEnds.AsymptoticChart
public import StationaryEnds.CurvedSpacetimeLift
public import StationaryEnds.TaylorJets
public import StationaryEnds.EvaluatedEinsteinErnst
public import StationaryEnds.FunctionSurface
public import StationaryEnds.Bianchi
public import StationaryEnds.ConformalCurvature
public import StationaryEnds.BianchiAndClosure
public import StationaryEnds.DiffeoCurvature
public import StationaryEnds.TwistAndMonopole
public import StationaryEnds.FourDRicci
public import StationaryEnds.VacuumEnd.CompactPrimitive
public import StationaryEnds.VacuumEnd.PhysicalTwist
public import StationaryEnds.VacuumEnd.ScaledTwist
public import StationaryEnds.VacuumEnd.TwistAsymptotics
public import StationaryEnds.VacuumEndComplete
public import StationaryEnds.EllipticRegularity.CauchyEstimates
public import StationaryEnds.EllipticRegularity.Caccioppoli
public import StationaryEnds.EllipticRegularity.Sobolev
public import StationaryEnds.EllipticRegularity.Bootstrap
public import StationaryEnds.EllipticRegularity.FriedmanRecursion
public import StationaryEnds.EllipticRegularity.Analyticity
public import StationaryEnds.EllipticRegularity.StationaryConverse
public import StationaryEnds.EllipticRegularity.Leibniz
public import StationaryEnds.EllipticRegularity.ScaledSobolev
public import StationaryEnds.EllipticRegularity.Majorants
public import StationaryEnds.EllipticRegularity.Controlled
public import StationaryEnds.EllipticRegularity.QuasilinearAnalyticity
public import StationaryEnds.EllipticRegularity.EinsteinErnstAnalyticity
public import StationaryEnds.EllipticRegularity
public import StationaryEnds.RiemannianAppendix.GeodesicsAndComparison
public import StationaryEnds.RiemannianAppendix.ShortLoopAndTransport
public import StationaryEnds.RiemannianAppendix.AnnularCoverageAndChart
public import StationaryEnds.RiemannianAppendix
public import StationaryEnds.Theorem1Unified
public import StationaryEnds.UndilatedAndADM
public import StationaryEnds.EikonalCurvedFix
public import StationaryEnds.UnrestrictedUniqueness
public import StationaryEnds.CoordinateHansen
public import StationaryEnds.HarmonicRicciExact
public import StationaryEnds.Theorem1Classification
public import StationaryEnds.Theorem1Full4D
public import StationaryEnds.Completion.GeodesicStraightening
public import StationaryEnds.Completion.RemovableSingularity
public import StationaryEnds.Completion.HolderSpaces
public import StationaryEnds.Completion.PoissonSchauder
public import StationaryEnds.Completion.NestedBallContraction

/-!
# Complete axiom audit (StationaryEnds, shard 1/3)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `StationaryEnds/AsymptoticChart.lean` -/

/--
info: 'StationaryEnds.norm_ge_of_mem_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_ge_of_mem_segment
/--
info: 'StationaryEnds.norm_sub_le_of_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sub_le_of_chord
/--
info: 'StationaryEnds.norm_ray_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_ray_sub_le
/--
info: 'StationaryEnds.exists_limit_of_deriv_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_limit_of_deriv_decay
/--
info: 'StationaryEnds.norm_single_e3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_single_e3
/--
info: 'StationaryEnds.inner_single_e3_01' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inner_single_e3_01
/--
info: 'StationaryEnds.orthogonal_matrix_of_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.orthogonal_matrix_of_adjoint
/--
info: 'StationaryEnds.chart_step_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chart_step_one
/--
info: 'StationaryEnds.chart_uniqueness_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chart_uniqueness_chain
/--
info: 'StationaryEnds.norm_sq_e3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sq_e3
/--
info: 'StationaryEnds.abs_epd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_epd_le
/--
info: 'StationaryEnds.hasFDerivAt_c_div_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_c_div_norm
/--
info: 'StationaryEnds.epd_c_div_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.epd_c_div_norm
/--
info: 'StationaryEnds.admIntegrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.admIntegrand_eq
/--
info: 'StationaryEnds.abs_admRem_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_admRem_le
/--
info: 'StationaryEnds.continuous_admRem_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_admRem_sph
/--
info: 'StationaryEnds.adm_flux_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.adm_flux_limit
/--
info: 'StationaryEnds.adm_flux_schwarzschild' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.adm_flux_schwarzschild
/--
info: 'StationaryEnds.quarterTurn_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.quarterTurn_orthogonal
/--
info: 'StationaryEnds.quarterTurn_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.quarterTurn_det
/--
info: 'StationaryEnds.quarterTurn_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.quarterTurn_ne_one
/--
info: 'StationaryEnds.chart_step_one_rotation_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chart_step_one_rotation_witness
/-! ### `StationaryEnds/Bianchi.lean` -/

/--
info: 'StationaryEnds.riemAt_eq_curvMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.riemAt_eq_curvMat
/--
info: 'StationaryEnds.driemAt_eq_dcurvMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.driemAt_eq_dcurvMat
/--
info: 'StationaryEnds.gauge_bianchi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gauge_bianchi
/--
info: 'StationaryEnds.riemAt_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.riemAt_antisymm
/--
info: 'StationaryEnds.driemAt_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.driemAt_antisymm
/--
info: 'StationaryEnds.second_bianchi_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.second_bianchi_point
/--
info: 'StationaryEnds.first_bianchi_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.first_bianchi_point
/--
info: 'StationaryEnds.pair_antisymm_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pair_antisymm_point
/--
info: 'StationaryEnds.sum_covRiemAt_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_covRiemAt_last
/--
info: 'StationaryEnds.covRiemAt_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covRiemAt_antisymm
/--
info: 'StationaryEnds.contracted_second_bianchi_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contracted_second_bianchi_point
/--
info: 'StationaryEnds.sum3_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum3_rotate
/--
info: 'StationaryEnds.sum_raise_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_raise_trace
/--
info: 'StationaryEnds.sum_H_covRiemAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_H_covRiemAt
/--
info: 'StationaryEnds.sum_div_mixedRicAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_div_mixedRicAt
/--
info: 'StationaryEnds.sum_H_covRicAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_H_covRicAt
/--
info: 'StationaryEnds.raisedAt_eq_neg_mixedRicAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.raisedAt_eq_neg_mixedRicAt
/--
info: 'StationaryEnds.contracted_bianchi_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contracted_bianchi_point
/--
info: 'StationaryEnds.ricAt_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricAt_symm
/--
info: 'StationaryEnds.contDiffAt_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_pd
/--
info: 'StationaryEnds.pd_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_add
/--
info: 'StationaryEnds.pd_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_comm
/--
info: 'StationaryEnds.riemann_eq_riemAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.riemann_eq_riemAt
/--
info: 'StationaryEnds.christoffel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.christoffel_eq
/--
info: 'StationaryEnds.MetricC3.eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.eventually
/--
info: 'StationaryEnds.MetricC3.metricNear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.metricNear
/--
info: 'StationaryEnds.MetricC3.contDiffAt_pdg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.contDiffAt_pdg
/--
info: 'StationaryEnds.MetricC3.contDiffAt_christoffel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.contDiffAt_christoffel
/--
info: 'StationaryEnds.MetricC3.diff_christoffel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.diff_christoffel
/--
info: 'StationaryEnds.MetricC3.diff_pd_christoffel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.diff_pd_christoffel
/--
info: 'StationaryEnds.MetricC3.chrArr_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.chrArr_symm
/--
info: 'StationaryEnds.MetricC3.dchrArr_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.dchrArr_symm
/--
info: 'StationaryEnds.MetricC3.d2chrArr_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.d2chrArr_symm
/--
info: 'StationaryEnds.MetricC3.diff_riemann' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.diff_riemann
/--
info: 'StationaryEnds.MetricC3.pd_riemann' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.pd_riemann
/--
info: 'StationaryEnds.MetricC3.compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.compat
/--
info: 'StationaryEnds.MetricC3.dMat_inv_conn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.dMat_inv_conn
/--
info: 'StationaryEnds.MetricC3.pair_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.pair_antisymm
/--
info: 'StationaryEnds.ricci_eq_ricAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_eq_ricAt
/--
info: 'StationaryEnds.MetricC3.ricci_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.ricci_symm
/--
info: 'StationaryEnds.MetricC3.diff_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.diff_ricci
/--
info: 'StationaryEnds.MetricC3.pd_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.pd_ricci
/--
info: 'StationaryEnds.MetricC3.diff_scalarCurv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.diff_scalarCurv
/--
info: 'StationaryEnds.MetricC3.pd_scalarCurv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.pd_scalarCurv
/--
info: 'StationaryEnds.MetricC3.pd_raised_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.pd_raised_mixed
/--
info: 'StationaryEnds.MetricC3.covDiv_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.covDiv_ricci
/--
info: 'StationaryEnds.MetricC3.covDiv_einsteinTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.covDiv_einsteinTensor
/-! ### `StationaryEnds/BianchiAndClosure.lean` -/

/--
info: 'StationaryEnds.curvMat_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curvMat_antisymm
/--
info: 'StationaryEnds.MetricC3.jacobi_eq_KopR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.jacobi_eq_KopR
/--
info: 'StationaryEnds.MetricC3.radialGaugeNear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.radialGaugeNear
/--
info: 'StationaryEnds.MetricC3.KopR_ricci_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.KopR_ricci_radial
/--
info: 'StationaryEnds.MetricC3.sum_christoffel_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.sum_christoffel_mul_self
/--
info: 'StationaryEnds.sqR_eq_sum_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqR_eq_sum_mul
/--
info: 'StationaryEnds.sqR_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqR_eq_dot
/--
info: 'StationaryEnds.sqR_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqR_pos
/--
info: 'StationaryEnds.contDiff_sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiff_sqR
/--
info: 'StationaryEnds.pd_sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_sqR
/--
info: 'StationaryEnds.invSq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invSq_ne_zero
/--
info: 'StationaryEnds.contDiffAt_invSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_invSq
/--
info: 'StationaryEnds.confPhi_invSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confPhi_invSq
/--
info: 'StationaryEnds.confPhi_invSq_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confPhi_invSq_eventually
/--
info: 'StationaryEnds.pd_confPhi_invSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_confPhi_invSq
/--
info: 'StationaryEnds.eulerMat_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eulerMat_transpose
/--
info: 'StationaryEnds.MetricC3.inv_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.inv_mulVec_self
/--
info: 'StationaryEnds.MetricC3.hess_confPhi_invSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.hess_confPhi_invSq
/--
info: 'StationaryEnds.MetricC3.ricci_phys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.ricci_phys
/--
info: 'StationaryEnds.MetricC3.KopR_ricci_phys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.KopR_ricci_phys
/--
info: 'StationaryEnds.radialKF_eq_KopR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radialKF_eq_KopR
/--
info: 'StationaryEnds.KopR_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_sub
/--
info: 'StationaryEnds.KopR_ernstStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_ernstStress
/--
info: 'StationaryEnds.metricC3_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.metricC3_gEv
/--
info: 'StationaryEnds.gEv_gauge_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gEv_gauge_eventually
/--
info: 'StationaryEnds.KopR_ricci_gEv_sub_ernstStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_ricci_gEv_sub_ernstStress
/--
info: 'StationaryEnds.pd_coord'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_coord'
/--
info: 'StationaryEnds.pd_div_sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_div_sqR
/--
info: 'StationaryEnds.pd_radialQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_radialQ
/--
info: 'StationaryEnds.radial_div_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_div_identity
/--
info: 'StationaryEnds.covDiv_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covDiv_congr
/--
info: 'StationaryEnds.MetricC3.radialQ_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.radialQ_div
/--
info: 'StationaryEnds.MetricC3.covDiv_phys_radialQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.covDiv_phys_radialQ
/--
info: 'StationaryEnds.eq_zero_of_abs_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_zero_of_abs_deriv_le
/--
info: 'StationaryEnds.clm_apply_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.clm_apply_eq_sum
/--
info: 'StationaryEnds.hasDerivAt_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_ray
/--
info: 'StationaryEnds.radial_closure_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_closure_residual
/--
info: 'StationaryEnds.analyticOnNhd_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticOnNhd_pd
/--
info: 'StationaryEnds.analyticOnNhd_christoffel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticOnNhd_christoffel
/--
info: 'StationaryEnds.analyticOnNhd_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticOnNhd_ricci
/--
info: 'StationaryEnds.analyticAt_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_coord
/--
info: 'StationaryEnds.analyticAt_sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_sqR
/--
info: 'StationaryEnds.analyticAt_invSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_invSq
/--
info: 'StationaryEnds.analyticAt_ernstStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_ernstStress
/--
info: 'StationaryEnds.covLap_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_mul
/--
info: 'StationaryEnds.pd_div'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_div'
/--
info: 'StationaryEnds.contDiffAt_rad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_rad
/--
info: 'StationaryEnds.pd_rad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_rad
/--
info: 'StationaryEnds.pd_rad_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_rad_eventually
/--
info: 'StationaryEnds.MetricC3.covLap_rad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.covLap_rad
/--
info: 'StationaryEnds.MetricC3.covLap_phys_rad_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.covLap_phys_rad_mul
/--
info: 'StationaryEnds.ernstPF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstPF_nonneg
/--
info: 'StationaryEnds.ernstD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstD_pos
/--
info: 'StationaryEnds.contDiffAt_ernstY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_ernstY
/--
info: 'StationaryEnds.pd_apply_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_apply_pi
/--
info: 'StationaryEnds.pd_ernstPF'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_ernstPF'
/--
info: 'StationaryEnds.stressT_ernstY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stressT_ernstY
/--
info: 'StationaryEnds.covDiv_sub'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covDiv_sub'
/--
info: 'StationaryEnds.ernstStress_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstStress_symm
/--
info: 'StationaryEnds.isOpen_punctCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isOpen_punctCube
/--
info: 'StationaryEnds.analyticAt_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_gEv
/--
info: 'StationaryEnds.analyticAt_gEv_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_gEv_inv
/--
info: 'StationaryEnds.analyticOnNhd_phys_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticOnNhd_phys_gEv
/--
info: 'StationaryEnds.analyticOnNhd_physInv_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticOnNhd_physInv_gEv
/--
info: 'StationaryEnds.analyticAt_evalX_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_evalX_pd
/--
info: 'StationaryEnds.analyticAt_ernstPF_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_ernstPF_pd
/--
info: 'StationaryEnds.analyticAt_ernstStress_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_ernstStress_gEv
/--
info: 'StationaryEnds.metricC3_phys_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.metricC3_phys_gEv
/--
info: 'StationaryEnds.ernstY_hyperboloid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstY_hyperboloid
/--
info: 'StationaryEnds.covLap_phys_ernst_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_phys_ernst_gEv
/--
info: 'StationaryEnds.covDiv_residualEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covDiv_residualEv
/--
info: 'StationaryEnds.RayBdd.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RayBdd.const
/--
info: 'StationaryEnds.RayBdd.id'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RayBdd.id'
/--
info: 'StationaryEnds.RayBdd.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RayBdd.add
/--
info: 'StationaryEnds.RayBdd.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RayBdd.neg
/--
info: 'StationaryEnds.RayBdd.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RayBdd.sub
/--
info: 'StationaryEnds.RayBdd.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RayBdd.mul
/--
info: 'StationaryEnds.RayBdd.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RayBdd.congr
/--
info: 'StationaryEnds.smul_mem_openCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.smul_mem_openCube
/--
info: 'StationaryEnds.smul_mem_punctCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.smul_mem_punctCube
/--
info: 'StationaryEnds.rayBdd_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rayBdd_of_continuousOn
/--
info: 'StationaryEnds.rayBdd_of_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rayBdd_of_analytic
/--
info: 'StationaryEnds.trace_eq_sqR_mul_sigmaEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.trace_eq_sqR_mul_sigmaEv
/--
info: 'StationaryEnds.wEv_apply'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wEv_apply'
/--
info: 'StationaryEnds.analyticAt_sigmaEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analyticAt_sigmaEv
/--
info: 'StationaryEnds.sigma_ray_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sigma_ray_bound
/--
info: 'StationaryEnds.uniform_rayBdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.uniform_rayBdd
/--
info: 'StationaryEnds.residual_ray_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.residual_ray_bound
/--
info: 'StationaryEnds.ricci_gEv_eq_ernstStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_gEv_eq_ernstStress
/--
info: 'StationaryEnds.prescribed_moments_ricci_ernst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribed_moments_ricci_ernst
/-! ### `StationaryEnds/Completion/GeodesicStraightening.lean` -/

/--
info: 'StationaryEnds.Completion.rpow_neg_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.rpow_neg_le_of_le
/--
info: 'StationaryEnds.Completion.rpow_neg_le_one'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.rpow_neg_le_one'
/--
info: 'StationaryEnds.Completion.half_rpow_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.half_rpow_neg
/--
info: 'StationaryEnds.Completion.two_rpow_five_halves_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.two_rpow_five_halves_le
/--
info: 'StationaryEnds.Completion.two_rpow_seven_halves_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.two_rpow_seven_halves_le
/--
info: 'StationaryEnds.Completion.mul_rpow_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.mul_rpow_neg
/--
info: 'StationaryEnds.Completion.integral_Ioi_rpow_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_Ioi_rpow_three_halves
/--
info: 'StationaryEnds.Completion.integral_Ioi_rpow_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_Ioi_rpow_five_halves
/--
info: 'StationaryEnds.Completion.integral_Ioi_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_Ioi_eq_sub
/--
info: 'StationaryEnds.Completion.continuous_tail_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_tail_integral
/--
info: 'StationaryEnds.Completion.hasDerivAt_tail_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasDerivAt_tail_integral
/--
info: 'StationaryEnds.Completion.hasDerivAt_weighted_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasDerivAt_weighted_tail
/--
info: 'StationaryEnds.Completion.radii_of_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.radii_of_threshold
/--
info: 'StationaryEnds.Completion.isClosed_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.isClosed_admissible
/--
info: 'StationaryEnds.Completion.zero_mem_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.zero_mem_admissible
/--
info: 'StationaryEnds.Completion.ball_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ball_geometry
/--
info: 'StationaryEnds.Completion.norm_ge_of_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_ge_of_mem_ball
/--
info: 'StationaryEnds.Completion.norm_Gamma_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_Gamma_le
/--
info: 'StationaryEnds.Completion.norm_Gamma_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_Gamma_sub_le
/--
info: 'StationaryEnds.Completion.norm_forcing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_forcing_le
/--
info: 'StationaryEnds.Completion.norm_forcing_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_forcing_sub_le
/--
info: 'StationaryEnds.Completion.admissible_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.admissible_apply
/--
info: 'StationaryEnds.Completion.forcingC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.forcingC_eq
/--
info: 'StationaryEnds.Completion.norm_forcingC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_forcingC_le
/--
info: 'StationaryEnds.Completion.norm_forcingC_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_forcingC_sub_le
/--
info: 'StationaryEnds.Completion.continuous_forcingC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_forcingC
/--
info: 'StationaryEnds.Completion.integrableOn_forcingC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrableOn_forcingC
/--
info: 'StationaryEnds.Completion.integrableOn_smul_forcingC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrableOn_smul_forcingC
/--
info: 'StationaryEnds.Completion.integral_weighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_weighted_eq
/--
info: 'StationaryEnds.Completion.continuous_straightenOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_straightenOp
/--
info: 'StationaryEnds.Completion.straightenOp_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.straightenOp_bounds
/--
info: 'StationaryEnds.Completion.straightenOp_sub_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.straightenOp_sub_bounds
/--
info: 'StationaryEnds.Completion.straightenOp_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.straightenOp_mem
/--
info: 'StationaryEnds.Completion.norm_straightenOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_straightenOp_le
/--
info: 'StationaryEnds.Completion.straightenBCF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.straightenBCF_apply
/--
info: 'StationaryEnds.Completion.contractingWith_straightenMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contractingWith_straightenMap
/--
info: 'StationaryEnds.Completion.exists_unique_straighten_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.exists_unique_straighten_fixed
/--
info: 'StationaryEnds.Completion.geodesic_straightening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.geodesic_straightening
/--
info: 'StationaryEnds.Completion.LeviCivita.fderiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.LeviCivita.fderiv_symm
/--
info: 'StationaryEnds.Completion.LeviCivita.speed_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.LeviCivita.speed_identity
/--
info: 'StationaryEnds.Completion.LeviCivita.gauss_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.LeviCivita.gauss_identity
/--
info: 'StationaryEnds.Completion.eq_of_hasDerivAt_zero_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.eq_of_hasDerivAt_zero_of_tendsto
/--
info: 'StationaryEnds.Completion.metric_sub_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.metric_sub_inner_le
/--
info: 'StationaryEnds.Completion.straightened_unit_speed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.straightened_unit_speed
/--
info: 'StationaryEnds.Completion.speed_variation_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.speed_variation_eq_zero
/--
info: 'StationaryEnds.Completion.gauss_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.gauss_orthogonality
/--
info: 'StationaryEnds.Completion.tendsto_gauss_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tendsto_gauss_pairing
/--
info: 'StationaryEnds.Completion.pulledBackMetric_radial_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.pulledBackMetric_radial_gauge
/--
info: 'StationaryEnds.Completion.innerR_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.innerR_apply
/--
info: 'StationaryEnds.Completion.confB_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.confB_apply
/--
info: 'StationaryEnds.Completion.norm_confB_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_confB_apply_le
/--
info: 'StationaryEnds.Completion.norm_confB_y_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_confB_y_le
/--
info: 'StationaryEnds.Completion.norm_confB_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_confB_le
/--
info: 'StationaryEnds.Completion.hasDerivAt_psiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasDerivAt_psiC
/--
info: 'StationaryEnds.Completion.confMetric_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.confMetric_apply
/--
info: 'StationaryEnds.Completion.confGamma_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.confGamma_apply
/--
info: 'StationaryEnds.Completion.hasFDerivAt_confGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_confGamma
/--
info: 'StationaryEnds.Completion.abs_psiC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_psiC_le
/--
info: 'StationaryEnds.Completion.abs_dpsiC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_dpsiC_le
/--
info: 'StationaryEnds.Completion.inv_pow_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.inv_pow_le_rpow
/--
info: 'StationaryEnds.Completion.confGamma_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.confGamma_decay
/--
info: 'StationaryEnds.Completion.hasFDerivAt_confMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_confMetric
/--
info: 'StationaryEnds.Completion.fderiv_confMetric_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.fderiv_confMetric_apply
/--
info: 'StationaryEnds.Completion.confMetric_leviCivita' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.confMetric_leviCivita
/--
info: 'StationaryEnds.Completion.confMetric_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.confMetric_decay
/--
info: 'StationaryEnds.Completion.confGamma_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.confGamma_ne_zero
/--
info: 'StationaryEnds.Completion.straightening_schwarzschild_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.straightening_schwarzschild_witness
/-! ### `StationaryEnds/Completion/HolderSpaces.lean` -/

/--
info: 'StationaryEnds.Completion.le_supN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.le_supN
/--
info: 'StationaryEnds.Completion.supN_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_le
/--
info: 'StationaryEnds.Completion.le_holN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.le_holN
/--
info: 'StationaryEnds.Completion.holN_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_le
/--
info: 'StationaryEnds.Completion.supN_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_mono
/--
info: 'StationaryEnds.Completion.holN_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_mono
/--
info: 'StationaryEnds.Completion.c0N_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_mono
/--
info: 'StationaryEnds.Completion.cjNorm_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_mono
/--
info: 'StationaryEnds.Completion.c0N_le_cjNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_le_cjNorm
/--
info: 'StationaryEnds.Completion.cjNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_le
/--
info: 'StationaryEnds.Completion.cjNorm_mono_j' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_mono_j
/--
info: 'StationaryEnds.Completion.supN_le_c0N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_le_c0N
/--
info: 'StationaryEnds.Completion.holN_le_c0N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_le_c0N
/--
info: 'StationaryEnds.Completion.c0N_le_cjNorm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_le_cjNorm_zero
/--
info: 'StationaryEnds.Completion.abs_le_of_supN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_le_of_supN
/--
info: 'StationaryEnds.Completion.abs_le_of_supN_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_le_of_supN_le
/--
info: 'StationaryEnds.Completion.holder_of_holN_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holder_of_holN_le
/--
info: 'StationaryEnds.Completion.holN_le_of_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_le_of_holder
/--
info: 'StationaryEnds.Completion.supN_le_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_le_ofReal
/--
info: 'StationaryEnds.Completion.supN_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_add_le
/--
info: 'StationaryEnds.Completion.holN_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_add_le
/--
info: 'StationaryEnds.Completion.c0N_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_add_le
/--
info: 'StationaryEnds.Completion.supN_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_const_mul
/--
info: 'StationaryEnds.Completion.holN_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_const_mul
/--
info: 'StationaryEnds.Completion.c0N_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_const_mul
/--
info: 'StationaryEnds.Completion.supN_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_neg
/--
info: 'StationaryEnds.Completion.holN_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_neg
/--
info: 'StationaryEnds.Completion.c0N_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_sub_le
/--
info: 'StationaryEnds.Completion.c0N_list_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_list_sum_le
/--
info: 'StationaryEnds.Completion.supN_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_mul_le
/--
info: 'StationaryEnds.Completion.holN_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_mul_le
/--
info: 'StationaryEnds.Completion.c0N_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_mul_le
/--
info: 'StationaryEnds.Completion.dd_congr_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_congr_nhds
/--
info: 'StationaryEnds.Completion.dd_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_eqOn
/--
info: 'StationaryEnds.Completion.ddl_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_eqOn
/--
info: 'StationaryEnds.Completion.contDiffOn_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiffOn_dd
/--
info: 'StationaryEnds.Completion.contDiffOn_ddl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiffOn_ddl
/--
info: 'StationaryEnds.Completion.differentiableAt_of_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.differentiableAt_of_contDiffOn
/--
info: 'StationaryEnds.Completion.contDiffAt_of_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiffAt_of_contDiffOn
/--
info: 'StationaryEnds.Completion.differentiableAt_ddl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.differentiableAt_ddl
/--
info: 'StationaryEnds.Completion.ddl_add_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_add_on
/--
info: 'StationaryEnds.Completion.ddl_const_mul_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_const_mul_on
/--
info: 'StationaryEnds.Completion.ddl_sub_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_sub_on
/--
info: 'StationaryEnds.Completion.differentiableAt_list_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.differentiableAt_list_sum
/--
info: 'StationaryEnds.Completion.dd_list_sum_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_list_sum_at
/--
info: 'StationaryEnds.Completion.ddl_mul_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_mul_on
/--
info: 'StationaryEnds.Completion.length_splits' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.length_splits
/--
info: 'StationaryEnds.Completion.dd_comm_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_comm_on
/--
info: 'StationaryEnds.Completion.lapl_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lapl_eq_three
/--
info: 'StationaryEnds.Completion.dd_lapl_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_lapl_on
/--
info: 'StationaryEnds.Completion.ddl_lapl_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_lapl_on
/--
info: 'StationaryEnds.Completion.cproj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cproj_apply
/--
info: 'StationaryEnds.Completion.clm_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.clm_expand
/--
info: 'StationaryEnds.Completion.hasFDerivAt_dd_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_dd_expand
/--
info: 'StationaryEnds.Completion.cproj_ev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cproj_ev
/--
info: 'StationaryEnds.Completion.smooth_of_ddFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.smooth_of_ddFamily
/--
info: 'StationaryEnds.Completion.c0N_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_congr
/--
info: 'StationaryEnds.Completion.cjNorm_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_congr
/--
info: 'StationaryEnds.Completion.cjNorm_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_mul_le
/--
info: 'StationaryEnds.Completion.supN_le_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_le_of_transfer
/--
info: 'StationaryEnds.Completion.holN_le_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_le_of_transfer
/--
info: 'StationaryEnds.Completion.smul_mem_ball_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.smul_mem_ball_zero
/--
info: 'StationaryEnds.Completion.smul_mem_closedBall_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.smul_mem_closedBall_zero
/--
info: 'StationaryEnds.Completion.norm_cproj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_cproj_le
/--
info: 'StationaryEnds.Completion.hasFDerivAt_radAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_radAvg
/--
info: 'StationaryEnds.Completion.radAvg_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.radAvg_smooth
/--
info: 'StationaryEnds.Completion.supN_radAvg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.supN_radAvg_le
/--
info: 'StationaryEnds.Completion.holN_radAvg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holN_radAvg_le
/--
info: 'StationaryEnds.Completion.cjNorm_radAvg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_radAvg_le
/--
info: 'StationaryEnds.Completion.tendstoLocallyUniformlyOn_sum_cproj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tendstoLocallyUniformlyOn_sum_cproj
/--
info: 'StationaryEnds.Completion.smooth_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.smooth_limit
/-! ### `StationaryEnds/Completion/NestedBallContraction.lean` -/

/--
info: 'StationaryEnds.Completion.cjNorm_le_Mn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_le_Mn
/--
info: 'StationaryEnds.Completion.Mn_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Mn_le
/--
info: 'StationaryEnds.Completion.Mn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Mn_mono
/--
info: 'StationaryEnds.Completion.Mn_mono_j' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Mn_mono_j
/--
info: 'StationaryEnds.Completion.Mn_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Mn_zero_eq
/--
info: 'StationaryEnds.Completion.le_xNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.le_xNorm
/--
info: 'StationaryEnds.Completion.xNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_le
/--
info: 'StationaryEnds.Completion.wgt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.wgt_zero
/--
info: 'StationaryEnds.Completion.wgt_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.wgt_pos
/--
info: 'StationaryEnds.Completion.wgt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.wgt_nonneg
/--
info: 'StationaryEnds.Completion.cjNorm_closedBall_le_xNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_closedBall_le_xNorm
/--
info: 'StationaryEnds.Completion.cjNorm_closedBall_le_xNorm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_closedBall_le_xNorm'
/--
info: 'StationaryEnds.Completion.c0N_ball_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_ball_le
/--
info: 'StationaryEnds.Completion.cjNorm_ball_le_xNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_ball_le_xNorm
/--
info: 'StationaryEnds.Completion.ddl_dd_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_dd_eqOn
/--
info: 'StationaryEnds.Completion.ddl_concat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_concat_eq
/--
info: 'StationaryEnds.Completion.cjNorm_ddl_dd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_ddl_dd_le
/--
info: 'StationaryEnds.Completion.xNorm_dd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_dd_le
/--
info: 'StationaryEnds.Completion.xNorm_radAvg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_radAvg_le
/--
info: 'StationaryEnds.Completion.dd_cproj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_cproj
/--
info: 'StationaryEnds.Completion.ddl_cproj_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_cproj_of_two_le
/--
info: 'StationaryEnds.Completion.c0N_const_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_const_le
/--
info: 'StationaryEnds.Completion.cjNorm_const_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_const_le
/--
info: 'StationaryEnds.Completion.abs_ite_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_ite_le
/--
info: 'StationaryEnds.Completion.cjNorm_cproj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_cproj_le
/--
info: 'StationaryEnds.Completion.xNorm_coord_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_coord_le
/--
info: 'StationaryEnds.Completion.ddl_list_sum_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_list_sum_on
/--
info: 'StationaryEnds.Completion.cjNorm_list_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_list_sum_le
/--
info: 'StationaryEnds.Completion.ofReal_list_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ofReal_list_sum
/--
info: 'StationaryEnds.Completion.sum_inv_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.sum_inv_sq_le
/--
info: 'StationaryEnds.Completion.convolution_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.convolution_sum_le
/--
info: 'StationaryEnds.Completion.wgt_choose_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.wgt_choose_eq
/--
info: 'StationaryEnds.Completion.cjNorm_ddl_le_of_xNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_ddl_le_of_xNorm
/--
info: 'StationaryEnds.Completion.xNorm_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_mul_le
/--
info: 'StationaryEnds.Completion.one_add_inv_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.one_add_inv_pow_le
/--
info: 'StationaryEnds.Completion.exp_half_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.exp_half_eq_sqrt
/--
info: 'StationaryEnds.Completion.weight_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.weight_ratio_le
/--
info: 'StationaryEnds.Completion.hstep_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hstep_pos
/--
info: 'StationaryEnds.Completion.hstep_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hstep_le_one
/--
info: 'StationaryEnds.Completion.add_hstep_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.add_hstep_mem
/--
info: 'StationaryEnds.Completion.one_sub_eq_hstep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.one_sub_eq_hstep
/--
info: 'StationaryEnds.Completion.wgt_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.wgt_step
/--
info: 'StationaryEnds.Completion.holderOn_of_local_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_of_local_sup
/--
info: 'StationaryEnds.Completion.Mn_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Mn_congr
/--
info: 'StationaryEnds.Completion.c0N_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_data
/--
info: 'StationaryEnds.Completion.mem_closedBall_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.mem_closedBall_of_ball
/--
info: 'StationaryEnds.Completion.Mn_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Mn_two_le
/--
info: 'StationaryEnds.Completion.xNorm_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_congr
/--
info: 'StationaryEnds.Completion.xNorm_apriori' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_apriori
/--
info: 'StationaryEnds.Completion.c0N_le_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_le_of_tendsto
/--
info: 'StationaryEnds.Completion.cjNorm_le_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_le_of_tendsto
/--
info: 'StationaryEnds.Completion.abs_ddl_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_ddl_sub_le
/--
info: 'StationaryEnds.Completion.xNorm_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_complete
/--
info: 'StationaryEnds.Completion.c0N_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.c0N_zero
/--
info: 'StationaryEnds.Completion.cjNorm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_zero
/--
info: 'StationaryEnds.Completion.xNorm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_zero
/--
info: 'StationaryEnds.Completion.cjNorm_add_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_add_le'
/--
info: 'StationaryEnds.Completion.cjNorm_sub_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_sub_le'
/--
info: 'StationaryEnds.Completion.cjNorm_sub_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cjNorm_sub_comm
/--
info: 'StationaryEnds.Completion.xNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_add_le
/--
info: 'StationaryEnds.Completion.xNorm_sub_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_sub_comm
/--
info: 'StationaryEnds.Completion.xNorm_sub_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_sub_triangle
/--
info: 'StationaryEnds.Completion.xNorm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_sub_le
/--
info: 'StationaryEnds.Completion.eqOn_of_xNorm_sub_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.eqOn_of_xNorm_sub_eq_zero
/--
info: 'StationaryEnds.Completion.eqOn_of_cjNorm_sub_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.eqOn_of_cjNorm_sub_eq_zero
/--
info: 'StationaryEnds.Completion.eq_zero_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.eq_zero_of_le_half
/--
info: 'StationaryEnds.Completion.div_wgt_half_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.div_wgt_half_le
/--
info: 'StationaryEnds.Completion.analyticOnNhd_of_xNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.analyticOnNhd_of_xNorm
/--
info: 'StationaryEnds.Completion.xNorm_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_fixed_point
/--
info: 'StationaryEnds.Completion.eqOn_of_C2_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.eqOn_of_C2_contraction
/--
info: 'StationaryEnds.Completion.nested_ball_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.nested_ball_fixed_point
/--
info: 'StationaryEnds.Completion.nested_ball_contraction_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.nested_ball_contraction_analytic
/--
info: 'StationaryEnds.Completion.xNorm_mono_j' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.xNorm_mono_j
/--
info: 'StationaryEnds.Completion.radAvg_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.radAvg_sub
/--
info: 'StationaryEnds.Completion.cubeRad_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cubeRad_bounds
/--
info: 'StationaryEnds.Completion.cubeRad_fixed_point_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cubeRad_fixed_point_analytic
/-! ### `StationaryEnds/Completion/PoissonSchauder.lean` -/

/--
info: 'StationaryEnds.Completion.qs_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.qs_pos
/--
info: 'StationaryEnds.Completion.sq_le_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.sq_le_qs
/--
info: 'StationaryEnds.Completion.norm_sq_le_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_sq_le_qs
/--
info: 'StationaryEnds.Completion.qs_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.qs_neg
/--
info: 'StationaryEnds.Completion.hasFDerivAt_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_qs
/--
info: 'StationaryEnds.Completion.hasDerivAt_qs_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasDerivAt_qs_eps
/--
info: 'StationaryEnds.Completion.hasFDerivAt_qs_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_qs_rpow
/--
info: 'StationaryEnds.Completion.hasDerivAt_qs_rpow_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasDerivAt_qs_rpow_eps
/--
info: 'StationaryEnds.Completion.contDiff_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_qs
/--
info: 'StationaryEnds.Completion.contDiff_qs_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_qs_rpow
/--
info: 'StationaryEnds.Completion.hasFDerivAt_gam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_gam
/--
info: 'StationaryEnds.Completion.hasFDerivAt_inner_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_inner_left
/--
info: 'StationaryEnds.Completion.hasFDerivAt_g1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_g1
/--
info: 'StationaryEnds.Completion.hasFDerivAt_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_k2
/--
info: 'StationaryEnds.Completion.hasDerivAt_k2_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasDerivAt_k2_eps
/--
info: 'StationaryEnds.Completion.hasFDerivAt_phi1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_phi1
/--
info: 'StationaryEnds.Completion.fderiv_phi1_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.fderiv_phi1_apply
/--
info: 'StationaryEnds.Completion.k3_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.k3_neg
/--
info: 'StationaryEnds.Completion.contDiff_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_dir
/--
info: 'StationaryEnds.Completion.contDiff_d2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_d2
/--
info: 'StationaryEnds.Completion.differentiable_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.differentiable_smooth
/--
info: 'StationaryEnds.Completion.dir_dir_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dir_dir_eq
/--
info: 'StationaryEnds.Completion.dir_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dir_comm
/--
info: 'StationaryEnds.Completion.d2_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.d2_comm
/--
info: 'StationaryEnds.Completion.dir_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dir_finset_sum
/--
info: 'StationaryEnds.Completion.lap_eq_sum_d2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lap_eq_sum_d2
/--
info: 'StationaryEnds.Completion.contDiff_lap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_lap
/--
info: 'StationaryEnds.Completion.lap_d2_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lap_d2_comm
/--
info: 'StationaryEnds.Completion.dir_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dir_neg
/--
info: 'StationaryEnds.Completion.dir_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dir_reflect
/--
info: 'StationaryEnds.Completion.d2_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.d2_reflect
/--
info: 'StationaryEnds.Completion.lap_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lap_reflect
/--
info: 'StationaryEnds.Completion.dir_gam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dir_gam
/--
info: 'StationaryEnds.Completion.d2_gam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.d2_gam
/--
info: 'StationaryEnds.Completion.contDiff_gam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_gam
/--
info: 'StationaryEnds.Completion.sum_inner_bON_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.sum_inner_bON_sq
/--
info: 'StationaryEnds.Completion.finrank_R3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.finrank_R3
/--
info: 'StationaryEnds.Completion.laplacian_gam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.laplacian_gam
/--
info: 'StationaryEnds.Completion.min_mul_le_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.min_mul_le_qs
/--
info: 'StationaryEnds.Completion.continuous_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_qs
/--
info: 'StationaryEnds.Completion.continuous_qs_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_qs_rpow
/--
info: 'StationaryEnds.Completion.integrable_qs_rpow_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_qs_rpow_neg
/--
info: 'StationaryEnds.Completion.norm_rpow_le_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_rpow_le_qs
/--
info: 'StationaryEnds.Completion.norm_le_qs_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_le_qs_rpow
/--
info: 'StationaryEnds.Completion.integrable_qs_rpow_neg_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_qs_rpow_neg_mul
/--
info: 'StationaryEnds.Completion.qs_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.qs_smul
/--
info: 'StationaryEnds.Completion.integral_qs_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_qs_scale
/--
info: 'StationaryEnds.Completion.integrable_qs52' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_qs52
/--
info: 'StationaryEnds.Completion.I0_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.I0_pos
/--
info: 'StationaryEnds.Completion.inner_sq_le_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.inner_sq_le_qs
/--
info: 'StationaryEnds.Completion.abs_inner_le_qs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_inner_le_qs
/--
info: 'StationaryEnds.Completion.rpow_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.rpow_mul_self
/--
info: 'StationaryEnds.Completion.rpow_mul_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.rpow_mul_rpow
/--
info: 'StationaryEnds.Completion.abs_c3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_c3_le
/--
info: 'StationaryEnds.Completion.abs_kε_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_kε_le
/--
info: 'StationaryEnds.Completion.abs_k2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_k2_le
/--
info: 'StationaryEnds.Completion.norm_k3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_k3_le
/--
info: 'StationaryEnds.Completion.abs_phi1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_phi1_le
/--
info: 'StationaryEnds.Completion.continuous_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_k2
/--
info: 'StationaryEnds.Completion.continuous_c3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_c3
/--
info: 'StationaryEnds.Completion.continuous_kε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_kε
/--
info: 'StationaryEnds.Completion.continuous_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_k3
/--
info: 'StationaryEnds.Completion.integrable_kε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_kε
/--
info: 'StationaryEnds.Completion.integrable_phi1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_phi1
/--
info: 'StationaryEnds.Completion.integral_kε' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_kε
/--
info: 'StationaryEnds.Completion.integral_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_k3
/--
info: 'StationaryEnds.Completion.integrable_k3_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_k3_apply
/--
info: 'StationaryEnds.Completion.hasCompactSupport_d2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasCompactSupport_d2
/--
info: 'StationaryEnds.Completion.hasCompactSupport_lap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasCompactSupport_lap
/--
info: 'StationaryEnds.Completion.rep_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.rep_identity
/--
info: 'StationaryEnds.Completion.qs1_smul_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.qs1_smul_rpow
/--
info: 'StationaryEnds.Completion.tendsto_phi0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tendsto_phi0
/--
info: 'StationaryEnds.Completion.tendsto_peak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tendsto_peak
/--
info: 'StationaryEnds.Completion.tendsto_Arep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tendsto_Arep
/--
info: 'StationaryEnds.Completion.J1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.J1_nonneg
/--
info: 'StationaryEnds.Completion.J2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.J2_nonneg
/--
info: 'StationaryEnds.Completion.qs_rpow_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.qs_rpow_le_of_le
/--
info: 'StationaryEnds.Completion.integrable_kernel_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_kernel_mul
/--
info: 'StationaryEnds.Completion.hasDerivAt_Arep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasDerivAt_Arep
/--
info: 'StationaryEnds.Completion.abs_deriv_Arep_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_deriv_Arep_le
/--
info: 'StationaryEnds.Completion.dist_zero_ev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dist_zero_ev
/--
info: 'StationaryEnds.Completion.holderOn_univ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_univ_nonneg
/--
info: 'StationaryEnds.Completion.integrable_k3_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_k3_smul
/--
info: 'StationaryEnds.Completion.hasFDerivAt_Arep_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_Arep_x
/--
info: 'StationaryEnds.Completion.norm_fderiv_Arep_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_fderiv_Arep_le
/--
info: 'StationaryEnds.Completion.abs_sub_le_of_deriv_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_sub_le_of_deriv_rpow
/--
info: 'StationaryEnds.Completion.abs_d2_add_Arep_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_d2_add_Arep_le
/--
info: 'StationaryEnds.Completion.Cg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Cg_nonneg
/--
info: 'StationaryEnds.Completion.global_schauder_d2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.global_schauder_d2
/--
info: 'StationaryEnds.Completion.V1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.V1_nonneg
/--
info: 'StationaryEnds.Completion.Cs_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Cs_nonneg
/--
info: 'StationaryEnds.Completion.integral_abs_le_of_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_abs_le_of_supp
/--
info: 'StationaryEnds.Completion.global_sup_d2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.global_sup_d2
/--
info: 'StationaryEnds.Completion.HolderOn.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.HolderOn.weaken
/--
info: 'StationaryEnds.Completion.HolderOn.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.HolderOn.add
/--
info: 'StationaryEnds.Completion.HolderOn.const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.HolderOn.const_mul
/--
info: 'StationaryEnds.Completion.HolderOn.sub_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.HolderOn.sub_const
/--
info: 'StationaryEnds.Completion.HolderOn.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.HolderOn.mul
/--
info: 'StationaryEnds.Completion.dist_eq_rpow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dist_eq_rpow_mul
/--
info: 'StationaryEnds.Completion.holderOn_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_of_lipschitz
/--
info: 'StationaryEnds.Completion.holderOn_univ_of_bound_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_univ_of_bound_lip
/--
info: 'StationaryEnds.Completion.holderOn_univ_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_univ_of_local
/--
info: 'StationaryEnds.Completion.lip_of_dd_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lip_of_dd_bound
/--
info: 'StationaryEnds.Completion.contDiff_bumpB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_bumpB
/--
info: 'StationaryEnds.Completion.contDiff_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_cut
/--
info: 'StationaryEnds.Completion.cut_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cut_nonneg
/--
info: 'StationaryEnds.Completion.cut_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cut_le_one
/--
info: 'StationaryEnds.Completion.norm_smul_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_smul_sub
/--
info: 'StationaryEnds.Completion.cut_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cut_eq_one
/--
info: 'StationaryEnds.Completion.cut_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cut_eq_zero
/--
info: 'StationaryEnds.Completion.support_cut_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.support_cut_subset
/--
info: 'StationaryEnds.Completion.tsupport_cut_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tsupport_cut_subset
/--
info: 'StationaryEnds.Completion.tsupport_cut_subset_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tsupport_cut_subset_ball
/--
info: 'StationaryEnds.Completion.hasCompactSupport_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasCompactSupport_cut
/--
info: 'StationaryEnds.Completion.cut_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.cut_eventually_one
/--
info: 'StationaryEnds.Completion.dd_rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_rescale
/--
info: 'StationaryEnds.Completion.ddl_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_cut
/--
info: 'StationaryEnds.Completion.norm_ev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_ev
/--
info: 'StationaryEnds.Completion.exists_bumpB_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.exists_bumpB_bound
/--
info: 'StationaryEnds.Completion.Ib_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Ib_pos
/--
info: 'StationaryEnds.Completion.integral_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_cut
/--
info: 'StationaryEnds.Completion.laplacian_eq_lapl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.laplacian_eq_lapl
/--
info: 'StationaryEnds.Completion.dd_dd_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_dd_polar
/--
info: 'StationaryEnds.Completion.norm_ev_add_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_ev_add_sq_le
/--
info: 'StationaryEnds.Completion.norm_ev_sub_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_ev_sub_sq_le
/--
info: 'StationaryEnds.Completion.contDiff_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_affine
/--
info: 'StationaryEnds.Completion.contDiffOn_gsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiffOn_gsub
/--
info: 'StationaryEnds.Completion.hasFDerivAt_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_affine
/--
info: 'StationaryEnds.Completion.dd_gsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_gsub
/--
info: 'StationaryEnds.Completion.ddl_two_gsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_two_gsub
/--
info: 'StationaryEnds.Completion.lapl_gsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lapl_gsub
/--
info: 'StationaryEnds.Completion.gsub_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.gsub_center
/--
info: 'StationaryEnds.Completion.abs_dd_gsub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_dd_gsub_le
/--
info: 'StationaryEnds.Completion.holderOn_dd_gsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_dd_gsub
/--
info: 'StationaryEnds.Completion.lip_gsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lip_gsub
/--
info: 'StationaryEnds.Completion.abs_gsub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_gsub_le
/--
info: 'StationaryEnds.Completion.rpow_one_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.rpow_one_sub_eq
/--
info: 'StationaryEnds.Completion.rpow_mul_rpow_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.rpow_mul_rpow_neg
/--
info: 'StationaryEnds.Completion.holderOn_gsub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_gsub
/--
info: 'StationaryEnds.Completion.abs_ddl_cut_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_ddl_cut_le
/--
info: 'StationaryEnds.Completion.abs_lapl_cut_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_lapl_cut_le
/--
info: 'StationaryEnds.Completion.holderOn_ddl_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_ddl_cut
/--
info: 'StationaryEnds.Completion.holderOn_lapl_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.holderOn_lapl_cut
/--
info: 'StationaryEnds.Completion.continuousOn_lapl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuousOn_lapl
/--
info: 'StationaryEnds.Completion.abs_lapl_center_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_lapl_center_le
/--
info: 'StationaryEnds.Completion.HolderOn.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.HolderOn.congr
/--
info: 'StationaryEnds.Completion.ddl_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_zero'
/--
info: 'StationaryEnds.Completion.lapl_mul_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lapl_mul_on
/--
info: 'StationaryEnds.Completion.contDiff_cut_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.contDiff_cut_mul
/--
info: 'StationaryEnds.Completion.hasCompactSupport_cut_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasCompactSupport_cut_mul
/--
info: 'StationaryEnds.Completion.ddl_cut_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ddl_cut_mul_eq_zero
/--
info: 'StationaryEnds.Completion.lapl_cut_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lapl_cut_mul_eq_zero
/--
info: 'StationaryEnds.Completion.lapl_cutoff_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lapl_cutoff_bounds
/--
info: 'StationaryEnds.Completion.interior_schauder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.interior_schauder
/--
info: 'StationaryEnds.Completion.dd_of_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_of_hasFDerivAt
/--
info: 'StationaryEnds.Completion.inner_ev_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.inner_ev_right
/--
info: 'StationaryEnds.Completion.dd_const_mul_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_const_mul_at
/--
info: 'StationaryEnds.Completion.hasFDerivAt_sqdist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_sqdist
/--
info: 'StationaryEnds.Completion.hasFDerivAt_sqdist_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_sqdist_rpow
/--
info: 'StationaryEnds.Completion.dd_sqdist_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_sqdist_rpow
/--
info: 'StationaryEnds.Completion.dd_coord_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_coord_sub
/--
info: 'StationaryEnds.Completion.dd_one_sub_normsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.dd_one_sub_normsq
/--
info: 'StationaryEnds.Completion.lapl_one_sub_normsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lapl_one_sub_normsq
/--
info: 'StationaryEnds.Completion.norm_sq_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_sq_sub_eq
/--
info: 'StationaryEnds.Completion.norm_sq_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_sq_eq_sum
/--
info: 'StationaryEnds.Completion.lapl_sqdist_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lapl_sqdist_rpow
/--
info: 'StationaryEnds.Completion.lapl_poissonKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lapl_poissonKernel
/-! ### `StationaryEnds/Completion/RemovableSingularity.lean` -/

/--
info: 'StationaryEnds.Completion.mem_punct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.mem_punct
/--
info: 'StationaryEnds.Completion.isOpen_punct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.isOpen_punct
/--
info: 'StationaryEnds.Completion.intervalIntegrable_of_continuousOn_Ioc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.intervalIntegrable_of_continuousOn_Ioc
/--
info: 'StationaryEnds.Completion.smul_mem_punct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.smul_mem_punct
/--
info: 'StationaryEnds.Completion.hasDerivAt_inv_smul_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasDerivAt_inv_smul_ray
/--
info: 'StationaryEnds.Completion.intervalIntegrable_ray_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.intervalIntegrable_ray_inv_sq
/--
info: 'StationaryEnds.Completion.integral_ray_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_ray_inv_sq
/--
info: 'StationaryEnds.Completion.radial_ode_integral_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.radial_ode_integral_rep
/--
info: 'StationaryEnds.Completion.radial_ode_quad_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.radial_ode_quad_gain
/--
info: 'StationaryEnds.Completion.intervalIntegrable_ray_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.intervalIntegrable_ray_inv
/--
info: 'StationaryEnds.Completion.norm_integral_ray_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_integral_ray_inv_le
/--
info: 'StationaryEnds.Completion.euler_integral_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.euler_integral_rep
/--
info: 'StationaryEnds.Completion.euler_quad_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.euler_quad_gain
/--
info: 'StationaryEnds.Completion.tendsto_of_quad_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tendsto_of_quad_bound
/--
info: 'StationaryEnds.Completion.hasFDerivAt_ray_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_ray_integral
/--
info: 'StationaryEnds.Completion.norm_ray_deriv_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_ray_deriv_integral_le
/--
info: 'StationaryEnds.Completion.radial_ode_deriv_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.radial_ode_deriv_gain
/--
info: 'StationaryEnds.Completion.euler_deriv_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.euler_deriv_gain
/--
info: 'StationaryEnds.Completion.radial_ode_leading_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.radial_ode_leading_gain
/--
info: 'StationaryEnds.Completion.euler_leading_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.euler_leading_gain
/--
info: 'StationaryEnds.Completion.factored_metric_unique_on_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.factored_metric_unique_on_ball
/--
info: 'StationaryEnds.Completion.exists_not_mem_span_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.exists_not_mem_span_singleton
/--
info: 'StationaryEnds.Completion.zero_not_mem_segment_of_not_mem_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.zero_not_mem_segment_of_not_mem_span
/--
info: 'StationaryEnds.Completion.lipschitzOnWith_punct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lipschitzOnWith_punct
/--
info: 'StationaryEnds.Completion.zero_mem_closure_punct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.zero_mem_closure_punct
/--
info: 'StationaryEnds.Completion.lipschitz_extension_punctured_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.lipschitz_extension_punctured_ball
/--
info: 'StationaryEnds.Completion.iteratedFDeriv_two_eq_fderiv_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.iteratedFDeriv_two_eq_fderiv_fderiv
/--
info: 'StationaryEnds.Completion.continuous_smul_of_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_smul_of_tsupport
/--
info: 'StationaryEnds.Completion.integrable_smul_of_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_smul_of_tsupport
/--
info: 'StationaryEnds.Completion.integral_second_deriv_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_second_deriv_smul_eq
/--
info: 'StationaryEnds.Completion.laplacian_eq_sum_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.laplacian_eq_sum_fderiv
/--
info: 'StationaryEnds.Completion.integral_laplacian_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integral_laplacian_smul_eq
/--
info: 'StationaryEnds.Completion.norm_laplacian_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_laplacian_le
/--
info: 'StationaryEnds.Completion.laplacian_eq_zero_of_notMem_tsupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.laplacian_eq_zero_of_notMem_tsupport
/--
info: 'StationaryEnds.Completion.continuous_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.continuous_laplacian
/--
info: 'StationaryEnds.Completion.norm_iteratedFDeriv_rescale_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_iteratedFDeriv_rescale_le
/--
info: 'StationaryEnds.Completion.ae_ne_zero_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.ae_ne_zero_volume
/--
info: 'StationaryEnds.Completion.integrable_of_bound_off_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.integrable_of_bound_off_zero
/--
info: 'StationaryEnds.Completion.norm_integral_le_of_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_integral_le_of_closedBall
/--
info: 'StationaryEnds.Completion.distributional_laplacian_across_puncture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.distributional_laplacian_across_puncture
/--
info: 'StationaryEnds.Completion.tens_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.tens_apply
/--
info: 'StationaryEnds.Completion.norm_tens_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_tens_le
/--
info: 'StationaryEnds.Completion.norm_qOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_qOp_le
/--
info: 'StationaryEnds.Completion.qOp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.qOp_smul
/--
info: 'StationaryEnds.Completion.abs_trOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.abs_trOp_le
/--
info: 'StationaryEnds.Completion.trOp_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.trOp_sub
/--
info: 'StationaryEnds.Completion.trOp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.trOp_smul
/--
info: 'StationaryEnds.Completion.trOp_qOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.trOp_qOp
/--
info: 'StationaryEnds.Completion.norm_kOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.norm_kOp_le
/--
info: 'StationaryEnds.Completion.kt_leading_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.kt_leading_term
/--
info: 'StationaryEnds.Completion.leading_expansion_at_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.leading_expansion_at_origin
/--
info: 'StationaryEnds.Completion.hasFDerivAt_schwU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.hasFDerivAt_schwU
/--
info: 'StationaryEnds.Completion.schwU_laplacian_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.schwU_laplacian_zero
/-! ### `StationaryEnds/ConformalCurvature.lean` -/

/--
info: 'StationaryEnds.sum_mul_inv_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_mul_inv_eq_ite
/--
info: 'StationaryEnds.dMat_confMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_confMetric
/--
info: 'StationaryEnds.christoffel_conf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.christoffel_conf
/--
info: 'StationaryEnds.sum_confB_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_confB_mul
/--
info: 'StationaryEnds.sum_sum_symm_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_sum_symm_swap
/--
info: 'StationaryEnds.sum_sum_mul_inv_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_sum_mul_inv_trace
/--
info: 'StationaryEnds.sum_H_confB_lap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_H_confB_lap
/--
info: 'StationaryEnds.sum_H_confB_div1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_H_confB_div1
/--
info: 'StationaryEnds.sum_H_confB_div2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_H_confB_div2
/--
info: 'StationaryEnds.covLap_conf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_conf
/--
info: 'StationaryEnds.covDiv_conf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covDiv_conf
/--
info: 'StationaryEnds.mulVec_raise_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mulVec_raise_lower
/--
info: 'StationaryEnds.ricAt_conf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricAt_conf
/--
info: 'StationaryEnds.contDiffAt_confPhi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_confPhi
/--
info: 'StationaryEnds.pd_confPhi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_confPhi
/--
info: 'StationaryEnds.pd_confPhi_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_confPhi_symm
/--
info: 'StationaryEnds.MetricC3.conf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.conf
/--
info: 'StationaryEnds.MetricC3.pd_confB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.pd_confB
/--
info: 'StationaryEnds.MetricC3.diff_confB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.diff_confB
/--
info: 'StationaryEnds.MetricC3.ricci_conf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.ricci_conf
/--
info: 'StationaryEnds.weyl3_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.weyl3_mixed
/-! ### `StationaryEnds/CoordinateHansen.lean` -/

/--
info: 'StationaryEnds.CoordinateHansen.iteratedDeriv_pow_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.iteratedDeriv_pow_mul_zero
/--
info: 'StationaryEnds.CoordinateHansen.tendsto_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.tendsto_ray
/--
info: 'StationaryEnds.CoordinateHansen.analyticAt_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.analyticAt_ray
/--
info: 'StationaryEnds.CoordinateHansen.iteratedDeriv_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.iteratedDeriv_ray
/--
info: 'StationaryEnds.CoordinateHansen.tensorML_taylorTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.tensorML_taylorTensor
/--
info: 'StationaryEnds.CoordinateHansen.tensorML_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.tensorML_smul
/--
info: 'StationaryEnds.CoordinateHansen.tensorML_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.tensorML_zero
/--
info: 'StationaryEnds.CoordinateHansen.tensorML_symz_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.tensorML_symz_diag
/--
info: 'StationaryEnds.CoordinateHansen.tensorML_tprod_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.tensorML_tprod_diag
/--
info: 'StationaryEnds.CoordinateHansen.tensorML_delta2_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.tensorML_delta2_diag
/--
info: 'StationaryEnds.CoordinateHansen.isSymm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.isSymm_smul
/--
info: 'StationaryEnds.CoordinateHansen.isSymm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.isSymm_zero
/--
info: 'StationaryEnds.CoordinateHansen.eq_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.eq_of_diag
/--
info: 'StationaryEnds.CoordinateHansen.tensorML_taylorTensor_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.tensorML_taylorTensor_ray
/--
info: 'StationaryEnds.CoordinateHansen.taylorTensor_eulerF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.taylorTensor_eulerF
/--
info: 'StationaryEnds.CoordinateHansen.stfProj_taylorTensor_sqR_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.stfProj_taylorTensor_sqR_mul
/--
info: 'StationaryEnds.CoordinateHansen.ghCoef_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghCoef_eq
/--
info: 'StationaryEnds.CoordinateHansen.ghCoef_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghCoef_one
/--
info: 'StationaryEnds.CoordinateHansen.ghCoef_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghCoef_two
/--
info: 'StationaryEnds.CoordinateHansen.ghCoef_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghCoef_three
/--
info: 'StationaryEnds.CoordinateHansen.ghTensor_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghTensor_zero
/--
info: 'StationaryEnds.CoordinateHansen.ghTensor_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghTensor_one
/--
info: 'StationaryEnds.CoordinateHansen.ghTensor_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghTensor_two
/--
info: 'StationaryEnds.CoordinateHansen.ghTensor_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghTensor_three
/--
info: 'StationaryEnds.CoordinateHansen.sum_fun_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.sum_fun_succ
/--
info: 'StationaryEnds.CoordinateHansen.prod_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.prod_cons
/--
info: 'StationaryEnds.CoordinateHansen.cfun_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.cfun_const
/--
info: 'StationaryEnds.CoordinateHansen.monoML_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.monoML_diag
/--
info: 'StationaryEnds.CoordinateHansen.eulerF_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.eulerF_mono
/--
info: 'StationaryEnds.CoordinateHansen.analyticAt_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.analyticAt_mono
/--
info: 'StationaryEnds.CoordinateHansen.slot_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.slot_sum_eq_zero
/--
info: 'StationaryEnds.CoordinateHansen.cfun_covDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.cfun_covDeriv
/--
info: 'StationaryEnds.CoordinateHansen.cfun_ricciMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.cfun_ricciMul
/--
info: 'StationaryEnds.CoordinateHansen.cfun_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.cfun_sub_mul
/--
info: 'StationaryEnds.CoordinateHansen.cfun_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.cfun_smul
/--
info: 'StationaryEnds.CoordinateHansen.analyticAt_cfun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.analyticAt_cfun
/--
info: 'StationaryEnds.CoordinateHansen.taylorTensor_cfun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.taylorTensor_cfun
/--
info: 'StationaryEnds.CoordinateHansen.taylorTensor_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.taylorTensor_sub_smul
/--
info: 'StationaryEnds.CoordinateHansen.descFactorial_succ_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.descFactorial_succ_real
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.zero_mem
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.ball_mem_nhds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.ball_mem_nhds
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.radialGaugeNear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.radialGaugeNear
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.ray_christoffel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.ray_christoffel
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.metric_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.metric_radial
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.tfRicci_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.tfRicci_radial
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.analytic_christoffel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.analytic_christoffel
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.analytic_scalarCurv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.analytic_scalarCurv
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.analytic_tfRicci' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.analytic_tfRicci
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.analytic_covDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.analytic_covDeriv
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.analytic_ricciMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.analytic_ricciMul
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.analytic_ghTensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.analytic_ghTensor
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.analytic_covDerivIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.analytic_covDerivIter
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.cfun_covDeriv_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.cfun_covDeriv_eventually
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.cfun_ghTensor_succ_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.cfun_ghTensor_succ_succ
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.analyticAt_cfun_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.analyticAt_cfun_zero
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.stfProj_taylorTensor_cfun_ghTensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.stfProj_taylorTensor_cfun_ghTensor
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.ghMoment_eq_stf_taylor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.ghMoment_eq_stf_taylor
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.stf_ricci_jet_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.stf_ricci_jet_zero
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.g_zero_of_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.g_zero_of_gauge
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.dg_zero_of_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.dg_zero_of_gauge
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.christoffel_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.christoffel_zero
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.covDeriv_apply_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.covDeriv_apply_zero
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.stf_covDeriv_eq_stf_partial_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.stf_covDeriv_eq_stf_partial_at_zero
/--
info: 'StationaryEnds.CoordinateHansen.RadialRicciData.ghMoment_low_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.RadialRicciData.ghMoment_low_rank
/--
info: 'StationaryEnds.CoordinateHansen.christoffel_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.christoffel_const
/--
info: 'StationaryEnds.CoordinateHansen.radialRicciData_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.radialRicciData_flat
/--
info: 'StationaryEnds.CoordinateHansen.ricci_radial_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ricci_radial_gEv
/--
info: 'StationaryEnds.CoordinateHansen.analyticAt_sigmaEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.analyticAt_sigmaEv
/--
info: 'StationaryEnds.CoordinateHansen.radialRicciData_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.radialRicciData_gEv
/--
info: 'StationaryEnds.CoordinateHansen.ghTensor_eq_stf_taylor_of_radial_einstein_ernst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghTensor_eq_stf_taylor_of_radial_einstein_ernst
/--
info: 'StationaryEnds.CoordinateHansen.ghTensor_gEv_eq_prescribed_moments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.ghTensor_gEv_eq_prescribed_moments
/-! ### `StationaryEnds/CurvedConservation.lean` -/

/--
info: 'StationaryEnds.symm_apply_of_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.symm_apply_of_transpose
/--
info: 'StationaryEnds.chrAt_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chrAt_symm
/--
info: 'StationaryEnds.sum_inv_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_inv_contract
/--
info: 'StationaryEnds.chrAt_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chrAt_lower
/--
info: 'StationaryEnds.chrAt_metric_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chrAt_metric_compat
/--
info: 'StationaryEnds.sum_sum_mul_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_sum_mul_eq_trace
/--
info: 'StationaryEnds.chrAt_inv_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chrAt_inv_compat
/--
info: 'StationaryEnds.stressAt_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stressAt_transpose
/--
info: 'StationaryEnds.sum_mul_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_mul_two_mul
/--
info: 'StationaryEnds.B_covHessAt_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.B_covHessAt_left
/--
info: 'StationaryEnds.B_covHessAt_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.B_covHessAt_right
/--
info: 'StationaryEnds.covariant_stress_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covariant_stress_at
/--
info: 'StationaryEnds.dTraceAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dTraceAt_eq
/--
info: 'StationaryEnds.einsteinDivAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.einsteinDivAt_eq
/--
info: 'StationaryEnds.pd_of_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_of_hasFDerivAt
/--
info: 'StationaryEnds.pd_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_mul
/--
info: 'StationaryEnds.pd_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_sum
/--
info: 'StationaryEnds.pd_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_sub
/--
info: 'StationaryEnds.pd_eventually_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_eventually_const
/--
info: 'StationaryEnds.pd_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_congr
/--
info: 'StationaryEnds.differentiableAt_stressT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_stressT
/--
info: 'StationaryEnds.pd_stressT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_stressT
/--
info: 'StationaryEnds.MetricNear.symm_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricNear.symm_at
/--
info: 'StationaryEnds.MetricNear.inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricNear.inv_mul
/--
info: 'StationaryEnds.MetricNear.inv_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricNear.inv_symm
/--
info: 'StationaryEnds.MetricNear.dMat_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricNear.dMat_symm
/--
info: 'StationaryEnds.MetricNear.dMat_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricNear.dMat_inv
/--
info: 'StationaryEnds.differentiableAt_curvedTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_curvedTrace
/--
info: 'StationaryEnds.pd_curvedTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_curvedTrace
/--
info: 'StationaryEnds.pd_einsteinStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_einsteinStress
/--
info: 'StationaryEnds.curved_divergence_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_divergence_identity
/--
info: 'StationaryEnds.covLap_clm_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_clm_comp
/--
info: 'StationaryEnds.curved_hyperboloid_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_hyperboloid_trace
/--
info: 'StationaryEnds.curved_chi_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_chi_equation
/--
info: 'StationaryEnds.curved_conservation_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_conservation_law
/--
info: 'StationaryEnds.pd_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_coord
/--
info: 'StationaryEnds.differentiableAt_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_coord
/--
info: 'StationaryEnds.eulerMat_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eulerMat_apply
/--
info: 'StationaryEnds.gauge_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gauge_pd
/--
info: 'StationaryEnds.eulerMat_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eulerMat_mulVec_self
/--
info: 'StationaryEnds.rayConn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rayConn_eq
/--
info: 'StationaryEnds.pd_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_const_mul
/--
info: 'StationaryEnds.RadialGaugeNear.metricNear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RadialGaugeNear.metricNear
/--
info: 'StationaryEnds.RadialGaugeNear.diff_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RadialGaugeNear.diff_eventually
/--
info: 'StationaryEnds.RadialGaugeNear.diff_dMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RadialGaugeNear.diff_dMat
/--
info: 'StationaryEnds.RadialGaugeNear.diff_christoffel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RadialGaugeNear.diff_christoffel
/--
info: 'StationaryEnds.RadialGaugeNear.diff_eulerMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RadialGaugeNear.diff_eulerMat
/--
info: 'StationaryEnds.RadialGaugeNear.rayConn_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RadialGaugeNear.rayConn_eventually
/--
info: 'StationaryEnds.RadialGaugeNear.rayConn_mulVec_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RadialGaugeNear.rayConn_mulVec_eventually
/--
info: 'StationaryEnds.sum_ite_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_ite_eq_mul
/--
info: 'StationaryEnds.jacobiEnd_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jacobiEnd_apply_eq
/--
info: 'StationaryEnds.radial_jacobi_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_jacobi_identity
/-! ### `StationaryEnds/CurvedSpacetimeLift.lean` -/

/--
info: 'StationaryEnds.ernstChi_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstChi_sq
/--
info: 'StationaryEnds.ernstChi_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstChi_pos
/--
info: 'StationaryEnds.ernstChi_add_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstChi_add_pos
/--
info: 'StationaryEnds.ernstV_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstV_pos
/--
info: 'StationaryEnds.ernst_hyperboloid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernst_hyperboloid
/--
info: 'StationaryEnds.ernst_ZM_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernst_ZM_recover
/--
info: 'StationaryEnds.ernst_ZJ_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernst_ZJ_recover
/--
info: 'StationaryEnds.ernstV_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstV_inv
/--
info: 'StationaryEnds.ernst_metric_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernst_metric_pullback
/--
info: 'StationaryEnds.stationaryMetric4D_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_zero_zero
/--
info: 'StationaryEnds.stationaryMetric4D_zero_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_zero_succ
/--
info: 'StationaryEnds.stationaryMetric4D_succ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_succ_zero
/--
info: 'StationaryEnds.stationaryMetric4D_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_succ_succ
/--
info: 'StationaryEnds.stationaryMetric4D_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_eq
/--
info: 'StationaryEnds.shiftMat_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.shiftMat_mul
/--
info: 'StationaryEnds.shiftMat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.shiftMat_zero
/--
info: 'StationaryEnds.blockMat_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.blockMat_mul_inv
/--
info: 'StationaryEnds.stationaryMetric4DInv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4DInv_eq
/--
info: 'StationaryEnds.stationaryMetric4D_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_mul_inv
/--
info: 'StationaryEnds.det_shiftMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.det_shiftMat
/--
info: 'StationaryEnds.det_blockMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.det_blockMat
/--
info: 'StationaryEnds.det_stationaryMetric4D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.det_stationaryMetric4D
/--
info: 'StationaryEnds.stationaryMetric4D_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_quad
/--
info: 'StationaryEnds.stationaryMetric4D_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_transpose
/--
info: 'StationaryEnds.stationaryMetric4D_lorentzian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4D_lorentzian
/--
info: 'StationaryEnds.schwG_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwG_apply
/--
info: 'StationaryEnds.schwG_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwG_mulVec_self
/--
info: 'StationaryEnds.schwG_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwG_transpose
/--
info: 'StationaryEnds.schwG_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwG_quad
/--
info: 'StationaryEnds.schwG_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwG_mul_inv
/--
info: 'StationaryEnds.schwU_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwU_zero
/--
info: 'StationaryEnds.contDiff_schwG_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiff_schwG_apply
/--
info: 'StationaryEnds.schwG_radialGaugeNear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwG_radialGaugeNear
/--
info: 'StationaryEnds.schwG_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwG_ne_one
/--
info: 'StationaryEnds.degSet_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.degSet_zero
/--
info: 'StationaryEnds.monoJet_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.monoJet_zero_zero
/--
info: 'StationaryEnds.jetAtZero_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jetAtZero_rank_zero
/--
info: 'StationaryEnds.stf_zero_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stf_zero_eq_top
/--
info: 'StationaryEnds.stfProj_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_rank_zero
/--
info: 'StationaryEnds.evalX_zero_of_rank_zero_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_zero_of_rank_zero_jet
/--
info: 'StationaryEnds.radS_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radS_smul
/--
info: 'StationaryEnds.radS_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radS_kelvin
/--
info: 'StationaryEnds.eucR_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_nonneg
/--
info: 'StationaryEnds.eucR_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_sq
/--
info: 'StationaryEnds.eucR_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_kelvin
/--
info: 'StationaryEnds.abs_le_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_le_eucR
/--
info: 'StationaryEnds.norm_le_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_le_eucR
/--
info: 'StationaryEnds.radS_ne_zero_of_eucR_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radS_ne_zero_of_eucR_pos
/--
info: 'StationaryEnds.norm_kelvin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_kelvin_le
/--
info: 'StationaryEnds.kelvin_mem_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvin_mem_box
/--
info: 'StationaryEnds.tendsto_inv_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_inv_eucR
/--
info: 'StationaryEnds.tendsto_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_kelvin
/--
info: 'StationaryEnds.eventually_eucR_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eventually_eucR_gt
/--
info: 'StationaryEnds.tendsto_kelvinPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_kelvinPot
/--
info: 'StationaryEnds.tendsto_eucR_mul_kelvinPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_eucR_mul_kelvinPot
/--
info: 'StationaryEnds.reflMat_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reflMat_transpose
/--
info: 'StationaryEnds.reflMat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reflMat_mulVec
/--
info: 'StationaryEnds.reflMat_dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reflMat_dot_self
/--
info: 'StationaryEnds.dot_reflMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dot_reflMat
/--
info: 'StationaryEnds.reflMat_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reflMat_mulVec_self
/--
info: 'StationaryEnds.reflMat_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reflMat_ne_zero
/--
info: 'StationaryEnds.kelvinMetric_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinMetric_quad
/--
info: 'StationaryEnds.kelvinMetric_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinMetric_transpose
/--
info: 'StationaryEnds.kelvinMetric_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinMetric_mulVec_self
/--
info: 'StationaryEnds.quad_ge_of_near_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.quad_ge_of_near_one
/--
info: 'StationaryEnds.kelvinMetric_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinMetric_posDef
/--
info: 'StationaryEnds.continuous_ernstV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_ernstV
/--
info: 'StationaryEnds.ernstV_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstV_zero
/--
info: 'StationaryEnds.tendsto_liftMetric_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_liftMetric_zero_zero
/--
info: 'StationaryEnds.tendsto_eucR_mul_ernstOmega' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_eucR_mul_ernstOmega
/--
info: 'StationaryEnds.liftMetric_lorentzian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.liftMetric_lorentzian
/--
info: 'StationaryEnds.eucR_pos_of_abs_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_pos_of_abs_lt
/--
info: 'StationaryEnds.sq_lt_eucR_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sq_lt_eucR_sq
/--
info: 'StationaryEnds.schw_kelvinPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schw_kelvinPot
/--
info: 'StationaryEnds.kelvinPot_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinPot_zero
/--
info: 'StationaryEnds.schw_ernstChi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schw_ernstChi
/--
info: 'StationaryEnds.schw_ernstV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schw_ernstV
/--
info: 'StationaryEnds.schwarzschild_lift_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwarzschild_lift_quad
/--
info: 'StationaryEnds.schwarzschild_lapse_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwarzschild_lapse_witness
/--
info: 'StationaryEnds.curved_metric_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_metric_witness
/--
info: 'StationaryEnds.pd_const_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_const_fun
/--
info: 'StationaryEnds.covLap_const_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_const_fun
/--
info: 'StationaryEnds.curved_conservation_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_conservation_witness
/--
info: 'StationaryEnds.schwarzschild_radial_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.schwarzschild_radial_jacobi
/--
info: 'StationaryEnds.norm_toLp_eq_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_toLp_eq_eucR
/--
info: 'StationaryEnds.evalX_gm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_gm_zero
/--
info: 'StationaryEnds.continuousAt_evalX_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuousAt_evalX_zero
/--
info: 'StationaryEnds.compactMetric_near_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.compactMetric_near_one
/--
info: 'StationaryEnds.compactMetric_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.compactMetric_transpose
/--
info: 'StationaryEnds.decayingClosedForm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.decayingClosedForm_zero
/--
info: 'StationaryEnds.exterior_spacetime_assembly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exterior_spacetime_assembly
/--
info: 'StationaryEnds.exterior_spacetime_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exterior_spacetime_witness
/-! ### `StationaryEnds/DiffeoCurvature.lean` -/

/--
info: 'StationaryEnds.jacMat_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jacMat_apply_eq
/--
info: 'StationaryEnds.fderiv_single_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.fderiv_single_eq_sum
/--
info: 'StationaryEnds.pd_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_comp
/--
info: 'StationaryEnds.differentiableAt_comp_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_comp_entry
/--
info: 'StationaryEnds.dMat_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_comp
/--
info: 'StationaryEnds.differentiableAt_mul_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_mul_entry
/--
info: 'StationaryEnds.dMat_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_mul
/--
info: 'StationaryEnds.dMat_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_add
/--
info: 'StationaryEnds.dMat_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_transpose
/--
info: 'StationaryEnds.dMat_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_congr
/--
info: 'StationaryEnds.dMat_eventually_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_eventually_const
/--
info: 'StationaryEnds.contDiffAt_jacMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_jacMat
/--
info: 'StationaryEnds.hessMat_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hessMat_symm
/--
info: 'StationaryEnds.sum3_rotate'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum3_rotate'
/--
info: 'StationaryEnds.pullDAt_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pullDAt_comb
/--
info: 'StationaryEnds.chrAt_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chrAt_pull
/--
info: 'StationaryEnds.dMat_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_smul
/--
info: 'StationaryEnds.dMat_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_sum
/--
info: 'StationaryEnds.dMat_pullMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_pullMetric
/--
info: 'StationaryEnds.christoffel_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.christoffel_pull
/--
info: 'StationaryEnds.connMat_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.connMat_pull
/--
info: 'StationaryEnds.gauge_curv_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gauge_curv_point
/--
info: 'StationaryEnds.pullHat_curv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pullHat_curv
/--
info: 'StationaryEnds.differentiableAt_pullK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_pullK
/--
info: 'StationaryEnds.pullK_mul_jacMat_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pullK_mul_jacMat_eventually
/--
info: 'StationaryEnds.dMat_pullK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_pullK
/--
info: 'StationaryEnds.dconnMat_eq_dMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dconnMat_eq_dMat
/--
info: 'StationaryEnds.dMat_pullConnHat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_pullConnHat
/--
info: 'StationaryEnds.MetricC3.eventually_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.eventually_comp
/--
info: 'StationaryEnds.dconnMat_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dconnMat_pull
/--
info: 'StationaryEnds.dMat_hessMat_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_hessMat_symm
/--
info: 'StationaryEnds.curvMat_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curvMat_pull
/--
info: 'StationaryEnds.ricci_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_pull
/--
info: 'StationaryEnds.contDiffAt_pd'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_pd'
/--
info: 'StationaryEnds.pd_smul_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_smul_fun
/--
info: 'StationaryEnds.pd_sum_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_sum_fun
/--
info: 'StationaryEnds.jacMat_mul_inv_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jacMat_mul_inv_transpose
/--
info: 'StationaryEnds.covLap_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_pull
/--
info: 'StationaryEnds.stressT_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stressT_pull
/--
info: 'StationaryEnds.trace_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.trace_pull
/--
info: 'StationaryEnds.christoffel_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.christoffel_congr
/--
info: 'StationaryEnds.riemann_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.riemann_congr
/--
info: 'StationaryEnds.ricci_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_congr
/--
info: 'StationaryEnds.covLap_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_congr
/--
info: 'StationaryEnds.curvedTrace_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curvedTrace_pull
/--
info: 'StationaryEnds.radS_eq_sqR_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radS_eq_sqR_fun
/--
info: 'StationaryEnds.kelvin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvin_apply
/--
info: 'StationaryEnds.contDiffAt_radS_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_radS_inv
/--
info: 'StationaryEnds.eventually_radS_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eventually_radS_ne_zero
/--
info: 'StationaryEnds.contDiffAt_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_kelvin
/--
info: 'StationaryEnds.pd_inv_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_inv_fun
/--
info: 'StationaryEnds.jacMat_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jacMat_kelvin
/--
info: 'StationaryEnds.reflMat_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reflMat_mul_self
/--
info: 'StationaryEnds.invSq_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invSq_kelvin
/--
info: 'StationaryEnds.pullMetric_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pullMetric_kelvin
/--
info: 'StationaryEnds.kelvinInv_mul_kelvinMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinInv_mul_kelvinMetric
/--
info: 'StationaryEnds.differentiableAt_reflMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_reflMat
/--
info: 'StationaryEnds.differentiableAt_kelvinInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_kelvinInv
/--
info: 'StationaryEnds.ricci_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_kelvin
/--
info: 'StationaryEnds.covLap_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_kelvin
/--
info: 'StationaryEnds.kelvinInv_mul_pullMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinInv_mul_pullMetric
/--
info: 'StationaryEnds.kelvin_mem_punctCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvin_mem_punctCube
/--
info: 'StationaryEnds.inv_gEv_mul_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inv_gEv_mul_eventually
/--
info: 'StationaryEnds.ricci_kelvin_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_kelvin_gEv
/--
info: 'StationaryEnds.covLap_ernstY_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_ernstY_gEv
/--
info: 'StationaryEnds.covLap_kelvin_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_kelvin_gEv
/--
info: 'StationaryEnds.invQuad_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_smul_left
/--
info: 'StationaryEnds.invQuad_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_smul_right
/--
info: 'StationaryEnds.invQuad_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_add_left
/--
info: 'StationaryEnds.invQuad_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_add_right
/--
info: 'StationaryEnds.invQuad_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_comm
/--
info: 'StationaryEnds.covLap_congr_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_congr_fun
/--
info: 'StationaryEnds.grad_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.grad_congr
/--
info: 'StationaryEnds.covLap_comp_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_comp_real
/--
info: 'StationaryEnds.pd_comp_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_comp_component
/--
info: 'StationaryEnds.stressT_ernst_Vω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stressT_ernst_Vω
/--
info: 'StationaryEnds.covLap_ernst_Vω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_ernst_Vω
/--
info: 'StationaryEnds.ernstY_two_eq_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstY_two_eq_chi
/--
info: 'StationaryEnds.kelvinInv_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinInv_transpose
/--
info: 'StationaryEnds.exterior_einstein_ernst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exterior_einstein_ernst
/-! ### `StationaryEnds/EikonalCurvedFix.lean` -/

/--
info: 'StationaryEnds.norm_deltaX_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_deltaX_le
/--
info: 'StationaryEnds.CurvedEikonalData.norm_hI_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.norm_hI_le
/--
info: 'StationaryEnds.CurvedEikonalData.norm_hTerm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.norm_hTerm_sub_le
/--
info: 'StationaryEnds.CurvedEikonalData.norm_bTerm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.norm_bTerm_sub_le
/--
info: 'StationaryEnds.CurvedEikonalData.norm_rhs_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.norm_rhs_sub_le
/--
info: 'StationaryEnds.CurvedEikonalData.norm_rhs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.norm_rhs_le
/--
info: 'StationaryEnds.CurvedEikonalData.lowDeg_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.lowDeg_rhs
/--
info: 'StationaryEnds.CurvedEikonalData.mapsTo_eikMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.mapsTo_eikMap
/--
info: 'StationaryEnds.CurvedEikonalData.norm_eikMap_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.norm_eikMap_sub_le
/--
info: 'StationaryEnds.CurvedEikonalData.eikMap_contracting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.eikMap_contracting
/--
info: 'StationaryEnds.curved_eikonal_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_eikonal_contraction
/--
info: 'StationaryEnds.CurvedEikonalData.eulerX_sub_eq_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.eulerX_sub_eq_rhs
/--
info: 'StationaryEnds.CurvedEikonalData.eikonal_functional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CurvedEikonalData.eikonal_functional
/--
info: 'StationaryEnds.curved_eikonal_pde' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_eikonal_pde
/--
info: 'StationaryEnds.coeff_one_xspace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_one_xspace
/--
info: 'StationaryEnds.sIdx_ne_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sIdx_ne_zero
/--
info: 'StationaryEnds.norm_sElem_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sElem_zero_le
/--
info: 'StationaryEnds.evalX_sElem_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_sElem_zero
/--
info: 'StationaryEnds.curvedHI_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curvedHI_ne_one
/--
info: 'StationaryEnds.evalX_curvedHI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_curvedHI
/--
info: 'StationaryEnds.curved_eikonal_schwarzschild_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curved_eikonal_schwarzschild_witness
/-! ### `StationaryEnds/EllipticRegularity/Analyticity.lean` -/

/--
info: 'StationaryEnds.Elliptic.sum_cons_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_cons_fin
/--
info: 'StationaryEnds.Elliptic.ofFn_cons' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ofFn_cons
/--
info: 'StationaryEnds.Elliptic.N2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.N2_nonneg
/--
info: 'StationaryEnds.Elliptic.integrableOn_ddl_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integrableOn_ddl_sq
/--
info: 'StationaryEnds.Elliptic.setIntegral_ball_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.setIntegral_ball_mono
/--
info: 'StationaryEnds.Elliptic.N2_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.N2_mono
/--
info: 'StationaryEnds.Elliptic.integral_gradSq_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_gradSq_ball
/--
info: 'StationaryEnds.Elliptic.integral_hessSq_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_hessSq_ball
/--
info: 'StationaryEnds.Elliptic.N2_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.N2_succ
/--
info: 'StationaryEnds.Elliptic.N2_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.N2_succ_succ
/--
info: 'StationaryEnds.Elliptic.closeToId_constA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.closeToId_constA
/--
info: 'StationaryEnds.Elliptic.N2_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.N2_recursion
/--
info: 'StationaryEnds.Elliptic.sqrt_add3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sqrt_add3_le
/--
info: 'StationaryEnds.Elliptic.sqrt_inv_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sqrt_inv_sq_mul
/--
info: 'StationaryEnds.Elliptic.sqrt_inv_four_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sqrt_inv_four_mul
/--
info: 'StationaryEnds.Elliptic.succ_mul_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.succ_mul_succ_le
/--
info: 'StationaryEnds.Elliptic.factorial_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.factorial_add_two_le
/--
info: 'StationaryEnds.Elliptic.abs_le_of_sq_le_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_le_of_sq_le_mul_sq
/--
info: 'StationaryEnds.Elliptic.N2_le_of_iteratedFDeriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.N2_le_of_iteratedFDeriv_bound
/--
info: 'StationaryEnds.Elliptic.sqrt_forcing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sqrt_forcing_le
/--
info: 'StationaryEnds.Elliptic.sqrt_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sqrt_recursion
/--
info: 'StationaryEnds.Elliptic.bound_at_three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.bound_at_three_quarters
/--
info: 'StationaryEnds.Elliptic.le_top_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.le_top_term
/--
info: 'StationaryEnds.Elliptic.analyticOnNhd_of_constCoeff_elliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticOnNhd_of_constCoeff_elliptic
/--
info: 'StationaryEnds.Elliptic.exists_smooth_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.exists_smooth_extension
/--
info: 'StationaryEnds.Elliptic.analyticOnNhd_of_constCoeff_elliptic_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticOnNhd_of_constCoeff_elliptic_local
/--
info: 'StationaryEnds.Elliptic.analyticOnNhd_of_lapl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticOnNhd_of_lapl_eq_zero
/-! ### `StationaryEnds/EllipticRegularity/Bootstrap.lean` -/

/--
info: 'StationaryEnds.Elliptic.opA_kdA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.opA_kdA
/--
info: 'StationaryEnds.Elliptic.lapl_sq_le_hessSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.lapl_sq_le_hessSq
/--
info: 'StationaryEnds.Elliptic.local_sobolev_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.local_sobolev_sq_le
/--
info: 'StationaryEnds.Elliptic.ddl_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_nil
/--
info: 'StationaryEnds.Elliptic.ddl_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_cons
/--
info: 'StationaryEnds.Elliptic.contDiff_ddl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiff_ddl
/--
info: 'StationaryEnds.Elliptic.iteratedFDeriv_ev_eq_ddl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.iteratedFDeriv_ev_eq_ddl
/--
info: 'StationaryEnds.Elliptic.ev_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ev_expand
/--
info: 'StationaryEnds.Elliptic.norm_iteratedFDeriv_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.norm_iteratedFDeriv_le_sum
/--
info: 'StationaryEnds.Elliptic.norm_iteratedFDeriv_le_of_ddl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.norm_iteratedFDeriv_le_of_ddl
/--
info: 'StationaryEnds.Elliptic.abs_ddl_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_ddl_le_norm
/--
info: 'StationaryEnds.Elliptic.dd_sum_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_sum_const_mul
/--
info: 'StationaryEnds.Elliptic.opA_const_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.opA_const_dd
/--
info: 'StationaryEnds.Elliptic.contDiff_opA_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiff_opA_const
/--
info: 'StationaryEnds.Elliptic.opA_const_ddl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.opA_const_ddl
/-! ### `StationaryEnds/EllipticRegularity/Caccioppoli.lean` -/

/--
info: 'StationaryEnds.Elliptic.hessSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hessSq_nonneg
/--
info: 'StationaryEnds.Elliptic.gradSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.gradSq_nonneg
/--
info: 'StationaryEnds.Elliptic.norm_ev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.norm_ev
/--
info: 'StationaryEnds.Elliptic.fderiv_apply_const_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.fderiv_apply_const_eq
/--
info: 'StationaryEnds.Elliptic.dd_dd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_dd_eq
/--
info: 'StationaryEnds.Elliptic.dd_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_comm
/--
info: 'StationaryEnds.Elliptic.sD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sD_apply
/--
info: 'StationaryEnds.Elliptic.dd_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_schwartz
/--
info: 'StationaryEnds.Elliptic.sD_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sD_comm
/--
info: 'StationaryEnds.Elliptic.integrable_mul_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integrable_mul_schwartz
/--
info: 'StationaryEnds.Elliptic.integral_mul_sD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_mul_sD
/--
info: 'StationaryEnds.Elliptic.integral_sq_dd_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_sq_dd_dd
/--
info: 'StationaryEnds.Elliptic.integral_hessSq_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_hessSq_schwartz
/--
info: 'StationaryEnds.Elliptic.IsTest.toSchwartz_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.toSchwartz_coe
/--
info: 'StationaryEnds.Elliptic.IsTest.dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.dd
/--
info: 'StationaryEnds.Elliptic.IsTest.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.continuous
/--
info: 'StationaryEnds.Elliptic.integral_hessSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_hessSq_eq
/--
info: 'StationaryEnds.Elliptic.IsTest.integrable_of_continuous_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.integrable_of_continuous_mul
/--
info: 'StationaryEnds.Elliptic.IsTest.integrable_hessSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.integrable_hessSq
/--
info: 'StationaryEnds.Elliptic.IsTest.integrable_lapl_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.integrable_lapl_sq
/--
info: 'StationaryEnds.Elliptic.sq_sum_sum_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sq_sum_sum_mul_le
/--
info: 'StationaryEnds.Elliptic.sq_add_le_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sq_add_le_div
/--
info: 'StationaryEnds.Elliptic.lapl_eq_opA_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.lapl_eq_opA_add
/--
info: 'StationaryEnds.Elliptic.lapl_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.lapl_sq_le
/--
info: 'StationaryEnds.Elliptic.dd_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_eq_zero_of_notMem_tsupport
/--
info: 'StationaryEnds.Elliptic.tsupport_dd_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.tsupport_dd_subset
/--
info: 'StationaryEnds.Elliptic.dd_dd_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_dd_eq_zero_of_notMem_tsupport
/--
info: 'StationaryEnds.Elliptic.opA_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.opA_continuous
/--
info: 'StationaryEnds.Elliptic.opA_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.opA_eq_zero_of_notMem
/--
info: 'StationaryEnds.Elliptic.integrable_opA_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integrable_opA_sq
/--
info: 'StationaryEnds.Elliptic.integral_hessSq_le_opA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_hessSq_le_opA
/--
info: 'StationaryEnds.Elliptic.dd_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_mul
/--
info: 'StationaryEnds.Elliptic.dd_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_comp
/--
info: 'StationaryEnds.Elliptic.contDiff_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiff_dd
/--
info: 'StationaryEnds.Elliptic.dd_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_coord
/--
info: 'StationaryEnds.Elliptic.psiC_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.psiC_contDiff
/--
info: 'StationaryEnds.Elliptic.psiC_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.psiC_eq_one
/--
info: 'StationaryEnds.Elliptic.psiC_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.psiC_eq_zero
/--
info: 'StationaryEnds.Elliptic.psiC_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.psiC_mem
/--
info: 'StationaryEnds.Elliptic.psiC_eventually_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.psiC_eventually_const
/--
info: 'StationaryEnds.Elliptic.deriv_psiC_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.deriv_psiC_eq_zero
/--
info: 'StationaryEnds.Elliptic.deriv2_psiC_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.deriv2_psiC_eq_zero
/--
info: 'StationaryEnds.Elliptic.exists_psiC_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.exists_psiC_bound
/--
info: 'StationaryEnds.Elliptic.hasFDerivAt_cutS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hasFDerivAt_cutS
/--
info: 'StationaryEnds.Elliptic.differentiable_cutS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.differentiable_cutS
/--
info: 'StationaryEnds.Elliptic.dd_cutS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_cutS
/--
info: 'StationaryEnds.Elliptic.abs_coord_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_coord_le
/--
info: 'StationaryEnds.Elliptic.contDiff_cutoffρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiff_cutoffρ
/--
info: 'StationaryEnds.Elliptic.contDiff_deriv_psiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiff_deriv_psiC
/--
info: 'StationaryEnds.Elliptic.dd_cutoffρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_cutoffρ
/--
info: 'StationaryEnds.Elliptic.dd_dd_cutoffρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_dd_cutoffρ
/--
info: 'StationaryEnds.Elliptic.cutS_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.cutS_gt_one
/--
info: 'StationaryEnds.Elliptic.notMem_Icc_cutS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.notMem_Icc_cutS
/--
info: 'StationaryEnds.Elliptic.abs_kd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_kd_le
/--
info: 'StationaryEnds.Elliptic.abs_cutCoord_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_cutCoord_le
/--
info: 'StationaryEnds.Elliptic.two_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.two_inv_le
/--
info: 'StationaryEnds.Elliptic.dd_cutoffρ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_cutoffρ_le
/--
info: 'StationaryEnds.Elliptic.dd_dd_cutoffρ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_dd_cutoffρ_le
/--
info: 'StationaryEnds.Elliptic.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.exists_cutoff
/--
info: 'StationaryEnds.Elliptic.dd_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_add
/--
info: 'StationaryEnds.Elliptic.continuous_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.continuous_dd
/--
info: 'StationaryEnds.Elliptic.continuous_dd_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.continuous_dd_dd
/--
info: 'StationaryEnds.Elliptic.continuous_hessSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.continuous_hessSq
/--
info: 'StationaryEnds.Elliptic.continuous_gradSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.continuous_gradSq
/--
info: 'StationaryEnds.Elliptic.continuous_opA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.continuous_opA
/--
info: 'StationaryEnds.Elliptic.integrableOn_ball_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integrableOn_ball_of_continuous
/--
info: 'StationaryEnds.Elliptic.dd_dd_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_dd_mul
/--
info: 'StationaryEnds.Elliptic.opA_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.opA_mul_eq
/--
info: 'StationaryEnds.Elliptic.abs_coeff_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_coeff_le_two
/--
info: 'StationaryEnds.Elliptic.sum_abs_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_abs_sq_le
/--
info: 'StationaryEnds.Elliptic.sq_opA_mul_cutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sq_opA_mul_cutoff_le
/--
info: 'StationaryEnds.Elliptic.eqOn_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.eqOn_dd
/--
info: 'StationaryEnds.Elliptic.interior_hessian_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.interior_hessian_estimate
/-! ### `StationaryEnds/EllipticRegularity/CauchyEstimates.lean` -/

/--
info: 'StationaryEnds.Elliptic.taylorSeriesAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.taylorSeriesAt_apply
/--
info: 'StationaryEnds.Elliptic.norm_taylorSeriesAt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.norm_taylorSeriesAt_le
/--
info: 'StationaryEnds.Elliptic.norm_iteratedFDeriv_apply_const_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.norm_iteratedFDeriv_apply_const_le
/--
info: 'StationaryEnds.Elliptic.norm_sub_taylor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.norm_sub_taylor_le
/--
info: 'StationaryEnds.Elliptic.contDiffAt_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiffAt_of_smooth
/--
info: 'StationaryEnds.Elliptic.hasFPowerSeriesOnBall_of_iteratedFDeriv_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hasFPowerSeriesOnBall_of_iteratedFDeriv_bound
/--
info: 'StationaryEnds.Elliptic.analyticOnNhd_of_iteratedFDeriv_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticOnNhd_of_iteratedFDeriv_bound
/--
info: 'AnalyticAt.exists_iteratedFDeriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.AnalyticAt.exists_iteratedFDeriv_bound
/-! ### `StationaryEnds/EllipticRegularity/Controlled.lean` -/

/--
info: 'StationaryEnds.Elliptic.ddl_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_zero
/--
info: 'StationaryEnds.Elliptic.Ctrl.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Ctrl.mono
/--
info: 'StationaryEnds.Elliptic.Ctrl.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Ctrl.add
/--
info: 'StationaryEnds.Elliptic.Ctrl.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Ctrl.const
/--
info: 'StationaryEnds.Elliptic.convOK_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.convOK_shift
/--
info: 'StationaryEnds.Elliptic.Ctrl.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Ctrl.mul
/--
info: 'StationaryEnds.Elliptic.contDiff_eval_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiff_eval_comp
/--
info: 'StationaryEnds.Elliptic.ctrl_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ctrl_eval
/-! ### `StationaryEnds/EllipticRegularity/EinsteinErnstAnalyticity.lean` -/

/--
info: 'StationaryEnds.Elliptic.dd_neg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_neg'
/--
info: 'StationaryEnds.Elliptic.sum_kd_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_kd_mul
/--
info: 'StationaryEnds.Elliptic.dd_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_inv_eq
/--
info: 'StationaryEnds.Elliptic.opA_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.opA_inv_eq
/--
info: 'StationaryEnds.Elliptic.eval_polT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.eval_polT
/--
info: 'StationaryEnds.Elliptic.eval_polLam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.eval_polLam
/--
info: 'StationaryEnds.Elliptic.eval_polG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.eval_polG
/--
info: 'StationaryEnds.Elliptic.eval_polI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.eval_polI
/--
info: 'StationaryEnds.Elliptic.eval_eeY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.eval_eeY
/--
info: 'StationaryEnds.Elliptic.qcoef_eeCoef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.qcoef_eeCoef
/--
info: 'StationaryEnds.Elliptic.muller_zum_hagen_einstein_ernst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.muller_zum_hagen_einstein_ernst
/--
info: 'StationaryEnds.Elliptic.factorialClass_of_smooth_einstein_ernst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.factorialClass_of_smooth_einstein_ernst
/--
info: 'StationaryEnds.Elliptic.einstein_ernst_minkowski_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.einstein_ernst_minkowski_witness
/--
info: 'StationaryEnds.Elliptic.schwRad_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.schwRad_pos
/--
info: 'StationaryEnds.Elliptic.schw_denom_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.schw_denom_pos
/--
info: 'StationaryEnds.Elliptic.hasFDerivAt_schwDenom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hasFDerivAt_schwDenom
/--
info: 'StationaryEnds.Elliptic.dd_linear_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_linear_coord
/--
info: 'StationaryEnds.Elliptic.contDiffOn_schwPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiffOn_schwPot
/--
info: 'StationaryEnds.Elliptic.dd_schwPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_schwPot
/--
info: 'StationaryEnds.Elliptic.lapl_schwPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.lapl_schwPot
/--
info: 'StationaryEnds.Elliptic.schwarzschild_potential_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.schwarzschild_potential_witness
/-! ### `StationaryEnds/EllipticRegularity/FriedmanRecursion.lean` -/

/--
info: 'StationaryEnds.Elliptic.one_add_inv_pow_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.one_add_inv_pow_le_three
/--
info: 'StationaryEnds.Elliptic.transfer_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.transfer_one
/--
info: 'StationaryEnds.Elliptic.transfer_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.transfer_zero
/--
info: 'StationaryEnds.Elliptic.transfer_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.transfer_forcing
/--
info: 'StationaryEnds.Elliptic.two_K_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.two_K_le
/--
info: 'StationaryEnds.Elliptic.friedman_combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.friedman_combine
/--
info: 'StationaryEnds.Elliptic.friedman_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.friedman_bound
/-! ### `StationaryEnds/EllipticRegularity/Leibniz.lean` -/

/--
info: 'StationaryEnds.Elliptic.length_add_of_mem_splits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.length_add_of_mem_splits
/--
info: 'StationaryEnds.Elliptic.sum_range_choose_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_range_choose_succ
/--
info: 'StationaryEnds.Elliptic.sum_splits_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_splits_eq
/--
info: 'StationaryEnds.Elliptic.sum_splits_nil_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_splits_nil_add
/--
info: 'StationaryEnds.Elliptic.differentiable_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.differentiable_of_smooth
/--
info: 'StationaryEnds.Elliptic.ddl_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_append
/--
info: 'StationaryEnds.Elliptic.ddl_dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_dd
/--
info: 'StationaryEnds.Elliptic.ddl_dd_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_dd_comm
/--
info: 'StationaryEnds.Elliptic.dd_fun_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_fun_add
/--
info: 'StationaryEnds.Elliptic.ddl_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_add
/--
info: 'StationaryEnds.Elliptic.dd_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_const_mul
/--
info: 'StationaryEnds.Elliptic.ddl_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_const_mul
/--
info: 'StationaryEnds.Elliptic.dd_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_const
/--
info: 'StationaryEnds.Elliptic.ddl_const_of_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_const_of_ne_nil
/--
info: 'StationaryEnds.Elliptic.dd_list_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_list_sum
/--
info: 'StationaryEnds.Elliptic.ddl_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_mul
/--
info: 'StationaryEnds.Elliptic.ddl_mul_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_mul_eq_add
/--
info: 'StationaryEnds.Elliptic.nb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_nonneg
/--
info: 'StationaryEnds.Elliptic.integral_sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_sq_nonneg
/--
info: 'StationaryEnds.Elliptic.sq_nb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sq_nb
/--
info: 'StationaryEnds.Elliptic.memLp_two_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.memLp_two_ball
/--
info: 'StationaryEnds.Elliptic.integral_mul_le_nb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_mul_le_nb
/--
info: 'StationaryEnds.Elliptic.nb_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_add_le
/--
info: 'StationaryEnds.Elliptic.continuous_list_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.continuous_list_sum
/--
info: 'StationaryEnds.Elliptic.nb_list_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_list_sum_le
/--
info: 'StationaryEnds.Elliptic.nb_le_of_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_le_of_sq_le
/--
info: 'StationaryEnds.Elliptic.nb_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_const_mul
/--
info: 'StationaryEnds.Elliptic.nb_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_mul_le
/--
info: 'StationaryEnds.Elliptic.nb_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_mono
/--
info: 'StationaryEnds.Elliptic.nb_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_const
/--
info: 'StationaryEnds.Elliptic.nb_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_zero
/--
info: 'StationaryEnds.Elliptic.nb_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_le_of_abs_le
/--
info: 'StationaryEnds.Elliptic.LB.mono_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.LB.mono_bound
/--
info: 'StationaryEnds.Elliptic.SB.mono_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.SB.mono_bound
/--
info: 'StationaryEnds.Elliptic.LB.dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.LB.dd
/--
info: 'StationaryEnds.Elliptic.SB.dd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.SB.dd
/--
info: 'StationaryEnds.Elliptic.SB_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.SB_nonneg
/--
info: 'StationaryEnds.Elliptic.nb_split_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_split_le
/--
info: 'StationaryEnds.Elliptic.nb_ddl_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_ddl_mul_le
/--
info: 'StationaryEnds.Elliptic.nb_ddl_comm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_ddl_comm_le
/--
info: 'StationaryEnds.Elliptic.abs_list_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_list_sum_le
/--
info: 'StationaryEnds.Elliptic.abs_ddl_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_ddl_mul_le
/-! ### `StationaryEnds/EllipticRegularity/Majorants.lean` -/

/--
info: 'StationaryEnds.Elliptic.factorial_add_le_mul_pow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.factorial_add_le_mul_pow
/--
info: 'StationaryEnds.Elliptic.factorial_add_mul_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.factorial_add_mul_le
/--
info: 'StationaryEnds.Elliptic.choose_factorial_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_factorial_pair
/--
info: 'StationaryEnds.Elliptic.choose_factorial_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_factorial_single
/--
info: 'StationaryEnds.Elliptic.Wt_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Wt_pos
/--
info: 'StationaryEnds.Elliptic.Wt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Wt_nonneg
/--
info: 'StationaryEnds.Elliptic.Wt_le_mul_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Wt_le_mul_succ
/--
info: 'StationaryEnds.Elliptic.Wt_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Wt_succ_le
/--
info: 'StationaryEnds.Elliptic.Wt_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Wt_ge
/--
info: 'StationaryEnds.Elliptic.Wt_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Wt_le_one
/--
info: 'StationaryEnds.Elliptic.choose_Wt_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_Wt_pair
/--
info: 'StationaryEnds.Elliptic.choose_Wt_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_Wt_single
/--
info: 'StationaryEnds.Elliptic.Wt_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Wt_mul_le
/--
info: 'StationaryEnds.Elliptic.Big.one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Big.one_le
/--
info: 'StationaryEnds.Elliptic.Big.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Big.pos
/--
info: 'StationaryEnds.Elliptic.Big.two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Big.two_le
/--
info: 'StationaryEnds.Elliptic.Big.ge_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Big.ge_128
/--
info: 'StationaryEnds.Elliptic.Big.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Big.mono
/--
info: 'StationaryEnds.Elliptic.hiq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hiq_nonneg
/--
info: 'StationaryEnds.Elliptic.hsq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hsq_nonneg
/--
info: 'StationaryEnds.Elliptic.one_le_Aq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.one_le_Aq
/--
info: 'StationaryEnds.Elliptic.one_le_Sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.one_le_Sq
/--
info: 'StationaryEnds.Elliptic.hsq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hsq_of_lt
/--
info: 'StationaryEnds.Elliptic.Sq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Sq_of_lt
/--
info: 'StationaryEnds.Elliptic.hsq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hsq_of_le
/--
info: 'StationaryEnds.Elliptic.hiq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hiq_le_one
/--
info: 'StationaryEnds.Elliptic.Aq_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Aq_le_two
/--
info: 'StationaryEnds.Elliptic.hiq_add_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hiq_add_three
/--
info: 'StationaryEnds.Elliptic.one_le_hiq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.one_le_hiq
/--
info: 'StationaryEnds.Elliptic.Aq_le_hiq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Aq_le_hiq
/--
info: 'StationaryEnds.Elliptic.one_le_hsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.one_le_hsq
/--
info: 'StationaryEnds.Elliptic.Sq_le_hsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Sq_le_hsq
/--
info: 'StationaryEnds.Elliptic.pow_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.pow_shift
/--
info: 'StationaryEnds.Elliptic.Aq_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Aq_le_succ
/--
info: 'StationaryEnds.Elliptic.Sq_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Sq_le_succ
/--
info: 'StationaryEnds.Elliptic.aux_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.aux_poly
/--
info: 'StationaryEnds.Elliptic.choose_le_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_le_sixteen
/--
info: 'StationaryEnds.Elliptic.choose_le_256' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_le_256
/--
info: 'StationaryEnds.Elliptic.two_e_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.two_e_le
/--
info: 'StationaryEnds.Elliptic.choose_pow_Wt_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_pow_Wt_single
/--
info: 'StationaryEnds.Elliptic.choose_hsq_hiq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_hsq_hiq
/--
info: 'StationaryEnds.Elliptic.choose_hsq_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_hsq_single
/--
info: 'StationaryEnds.Elliptic.choose_hsq_hsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.choose_hsq_hsq
/--
info: 'StationaryEnds.Elliptic.pt_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.pt_A
/--
info: 'StationaryEnds.Elliptic.pt_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.pt_S
/--
info: 'StationaryEnds.Elliptic.hiq_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hiq_le_succ
/--
info: 'StationaryEnds.Elliptic.hiq_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hiq_succ_le
/--
info: 'StationaryEnds.Elliptic.hsq_le_succ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hsq_le_succ'
/--
info: 'StationaryEnds.Elliptic.one_add_inv_le_three_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.one_add_inv_le_three_pow
/--
info: 'StationaryEnds.Elliptic.hiq_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hiq_mul_le
/--
info: 'StationaryEnds.Elliptic.Aq_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Aq_mul_le
/--
info: 'StationaryEnds.Elliptic.pt_comm1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.pt_comm1
/--
info: 'StationaryEnds.Elliptic.pt_comm2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.pt_comm2
/--
info: 'StationaryEnds.Elliptic.sum_inv_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_inv_sq_le
/--
info: 'StationaryEnds.Elliptic.sum_inv_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_inv_pow_le
/--
info: 'StationaryEnds.Elliptic.sum_range_min_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_range_min_le
/--
info: 'StationaryEnds.Elliptic.sum_g_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_g_le
/--
info: 'StationaryEnds.Elliptic.conv_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.conv_A
/--
info: 'StationaryEnds.Elliptic.conv_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.conv_S
/--
info: 'StationaryEnds.Elliptic.conv_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.conv_comm
/--
info: 'StationaryEnds.Elliptic.sobolev_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sobolev_transfer
/--
info: 'StationaryEnds.Elliptic.absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.absorb
/-! ### `StationaryEnds/EllipticRegularity/QuasilinearAnalyticity.lean` -/

/--
info: 'StationaryEnds.Elliptic.ddl_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl_finset_sum
/--
info: 'StationaryEnds.Elliptic.continuous_commL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.continuous_commL
/--
info: 'StationaryEnds.Elliptic.opA_ddl_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.opA_ddl_eq
/--
info: 'StationaryEnds.Elliptic.eqOn_ddl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.eqOn_ddl
/--
info: 'StationaryEnds.Elliptic.nb_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_congr
/--
info: 'StationaryEnds.Elliptic.nb_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_neg
/--
info: 'StationaryEnds.Elliptic.nb_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_sub_le
/--
info: 'StationaryEnds.Elliptic.nb_finset_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.nb_finset_sum_le
/--
info: 'StationaryEnds.Elliptic.volume_ball_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.volume_ball_le
/--
info: 'StationaryEnds.Elliptic.abs_ddl_le_norm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_ddl_le_norm'
/--
info: 'StationaryEnds.Elliptic.exists_low_order_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.exists_low_order_bound
/--
info: 'StationaryEnds.Elliptic.hess_nb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hess_nb_le
/--
info: 'StationaryEnds.Elliptic.radius_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.radius_ratio
/--
info: 'StationaryEnds.Elliptic.sup_of_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sup_of_L2
/--
info: 'StationaryEnds.Elliptic.Sq_le_factorial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.Sq_le_factorial
/--
info: 'StationaryEnds.Elliptic.contDiff_qatom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiff_qatom
/--
info: 'StationaryEnds.Elliptic.le_double_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.le_double_sum
/--
info: 'StationaryEnds.Elliptic.analyticOnNhd_quasilinear_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticOnNhd_quasilinear_ball
/--
info: 'StationaryEnds.Elliptic.exists_smooth_extension_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.exists_smooth_extension_family
/--
info: 'StationaryEnds.Elliptic.analyticOnNhd_of_quasilinear_elliptic_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticOnNhd_of_quasilinear_elliptic_family
/--
info: 'StationaryEnds.Elliptic.contDiff_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.contDiff_coord
/--
info: 'StationaryEnds.Elliptic.dd_dd_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_dd_coord
/--
info: 'StationaryEnds.Elliptic.analyticOnNhd_of_quasilinear_elliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticOnNhd_of_quasilinear_elliptic
/--
info: 'StationaryEnds.Elliptic.analyticAt_of_quasilinear_elliptic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticAt_of_quasilinear_elliptic
/-! ### `StationaryEnds/EllipticRegularity/ScaledSobolev.lean` -/

/--
info: 'StationaryEnds.Elliptic.dd_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_comp_smul
/--
info: 'StationaryEnds.Elliptic.gradSq_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.gradSq_comp_smul
/--
info: 'StationaryEnds.Elliptic.hessSq_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.hessSq_comp_smul
/--
info: 'StationaryEnds.Elliptic.smul_ball_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.smul_ball_inv
/--
info: 'StationaryEnds.Elliptic.setIntegral_ball_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.setIntegral_ball_comp_smul
/--
info: 'StationaryEnds.Elliptic.scaled_sobolev_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.scaled_sobolev_sq_le
/--
info: 'StationaryEnds.Elliptic.integral_gradSq_ddl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_gradSq_ddl_le
/--
info: 'StationaryEnds.Elliptic.integral_hessSq_ddl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_hessSq_ddl_le
/--
info: 'StationaryEnds.Elliptic.SB_of_LB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.SB_of_LB
/-! ### `StationaryEnds/EllipticRegularity/Sobolev.lean` -/

/--
info: 'StationaryEnds.Elliptic.IsTest.ofReal_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.ofReal_compact
/--
info: 'StationaryEnds.Elliptic.IsTest.ofReal_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.ofReal_smooth
/--
info: 'StationaryEnds.Elliptic.IsTest.cplx_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.cplx_apply
/--
info: 'StationaryEnds.Elliptic.fderiv_ofReal_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.fderiv_ofReal_apply
/--
info: 'StationaryEnds.Elliptic.sDc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sDc_apply
/--
info: 'StationaryEnds.Elliptic.sDc_sDc_cplx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sDc_sDc_cplx
/--
info: 'StationaryEnds.Elliptic.IsTest.helm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.IsTest.helm_apply
/--
info: 'StationaryEnds.Elliptic.wF_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.wF_pos
/--
info: 'StationaryEnds.Elliptic.continuous_wF_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.continuous_wF_inv
/--
info: 'StationaryEnds.Elliptic.fourier_sDc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.fourier_sDc_apply
/--
info: 'StationaryEnds.Elliptic.sum_sq_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sum_sq_coord
/--
info: 'StationaryEnds.Elliptic.fourier_helm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.fourier_helm_apply
/--
info: 'StationaryEnds.Elliptic.norm_fourier_cplx_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.norm_fourier_cplx_eq
/--
info: 'StationaryEnds.Elliptic.integrable_wF_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integrable_wF_inv_sq
/--
info: 'StationaryEnds.Elliptic.sobolevConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sobolevConst_nonneg
/--
info: 'StationaryEnds.Elliptic.abs_le_integral_norm_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_le_integral_norm_fourier
/--
info: 'StationaryEnds.Elliptic.integral_norm_sq_helm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.integral_norm_sq_helm
/--
info: 'StationaryEnds.Elliptic.sobolev_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.sobolev_sq_le
/-! ### `StationaryEnds/EllipticRegularity/StationaryConverse.lean` -/

/--
info: 'StationaryEnds.Elliptic.abs_taylorTensor_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.abs_taylorTensor_apply_le
/--
info: 'StationaryEnds.Elliptic.norm_taylorTensor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.norm_taylorTensor_le
/--
info: 'StationaryEnds.Elliptic.factorialClass_of_analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.factorialClass_of_analyticAt
/--
info: 'StationaryEnds.Elliptic.factorialClass_iff_analytic_radial_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.factorialClass_iff_analytic_radial_solution
/--
info: 'StationaryEnds.Elliptic.eqv_ev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.eqv_ev
/--
info: 'StationaryEnds.Elliptic.dd_comp_eqv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.dd_comp_eqv
/--
info: 'StationaryEnds.Elliptic.lapl_comp_eqv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.lapl_comp_eqv
/--
info: 'StationaryEnds.Elliptic.analyticOnNhd_of_flatLap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analyticOnNhd_of_flatLap_eq_zero
/--
info: 'StationaryEnds.Elliptic.factorialClass_of_smooth_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.factorialClass_of_smooth_harmonic
/--
info: 'StationaryEnds.Elliptic.smooth_harmonic_converse_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.smooth_harmonic_converse_witness
/--
info: 'StationaryEnds.Elliptic.analytic_radial_solution_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.analytic_radial_solution_witness
/-! ### `StationaryEnds/EvaluatedEinsteinErnst.lean` -/

/--
info: 'StationaryEnds.isOpen_openCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isOpen_openCube
/--
info: 'StationaryEnds.openCube_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.openCube_mem_nhds
/--
info: 'StationaryEnds.zero_mem_openCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.zero_mem_openCube
/--
info: 'StationaryEnds.inBox_of_mem_openCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inBox_of_mem_openCube
/--
info: 'StationaryEnds.pd_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_evalX
/--
info: 'StationaryEnds.pd_eq_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_eq_evalX
/--
info: 'StationaryEnds.pdiff_eq_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pdiff_eq_pd
/--
info: 'StationaryEnds.evalAlg_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalAlg_apply
/--
info: 'StationaryEnds.evalX_matOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_matOne
/--
info: 'StationaryEnds.map_evalAlg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.map_evalAlg_eq
/--
info: 'StationaryEnds.giEv_mul_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.giEv_mul_gEv
/--
info: 'StationaryEnds.gEv_mul_giEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gEv_mul_giEv
/--
info: 'StationaryEnds.inv_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inv_gEv
/--
info: 'StationaryEnds.isUnit_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isUnit_gEv
/--
info: 'StationaryEnds.gEv_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gEv_transpose
/--
info: 'StationaryEnds.gEv_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gEv_mulVec_self
/--
info: 'StationaryEnds.gEv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gEv_apply
/--
info: 'StationaryEnds.gEv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gEv_zero
/--
info: 'StationaryEnds.hasFDerivAt_radS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_radS_zero
/--
info: 'StationaryEnds.hasFDerivAt_mul_coord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_mul_coord_zero
/--
info: 'StationaryEnds.dMat_gEv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_gEv_zero
/--
info: 'StationaryEnds.pd_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_gEv
/--
info: 'StationaryEnds.evalX_eulerX_gm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_eulerX_gm
/--
info: 'StationaryEnds.eulerMat_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eulerMat_gEv
/--
info: 'StationaryEnds.radS_eq_sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radS_eq_sqR
/--
info: 'StationaryEnds.evM_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_apply
/--
info: 'StationaryEnds.evM_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_add
/--
info: 'StationaryEnds.evM_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_sub
/--
info: 'StationaryEnds.evM_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_neg
/--
info: 'StationaryEnds.evM_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_mul
/--
info: 'StationaryEnds.evM_smulR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_smulR
/--
info: 'StationaryEnds.evM_smulX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_smulX
/--
info: 'StationaryEnds.evM_vecMulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_vecMulVec
/--
info: 'StationaryEnds.evalX_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_trace
/--
info: 'StationaryEnds.evalX_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_mulVec
/--
info: 'StationaryEnds.evalX_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_dotProduct
/--
info: 'StationaryEnds.evalX_xv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_xv
/--
info: 'StationaryEnds.evM_XX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_XX
/--
info: 'StationaryEnds.evalX_sE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_sE
/--
info: 'StationaryEnds.evM_gm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_gm
/--
info: 'StationaryEnds.evM_gi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_gi
/--
info: 'StationaryEnds.evM_Wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_Wf
/--
info: 'StationaryEnds.evalX_pM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_pM
/--
info: 'StationaryEnds.pd_ernstPF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_ernstPF
/--
info: 'StationaryEnds.evalX_pI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_pI
/--
info: 'StationaryEnds.evalX_Ep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_Ep
/--
info: 'StationaryEnds.norm_u_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_u_lt_one
/--
info: 'StationaryEnds.evalX_dinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_dinv
/--
info: 'StationaryEnds.evalX_PiU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_PiU
/--
info: 'StationaryEnds.evM_Hm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_Hm
/--
info: 'StationaryEnds.evM_Kop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_Kop
/--
info: 'StationaryEnds.evM_Qf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evM_Qf
/--
info: 'StationaryEnds.eulerMat_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eulerMat_eventually
/--
info: 'StationaryEnds.radial_metric_equation_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_metric_equation_eval
/--
info: 'StationaryEnds.pd_const_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_const_add
/--
info: 'StationaryEnds.gG_aFix_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gG_aFix_symm
/--
info: 'StationaryEnds.dMat_gEv_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_gEv_eval
/--
info: 'StationaryEnds.christoffel_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.christoffel_gEv
/--
info: 'StationaryEnds.covLap_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_gEv
/--
info: 'StationaryEnds.inv_gEv_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inv_gEv_mulVec_self
/--
info: 'StationaryEnds.trace_inv_mul_wEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.trace_inv_mul_wEv
/--
info: 'StationaryEnds.sqR_mul_coefF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqR_mul_coefF
/--
info: 'StationaryEnds.ernst_equation_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernst_equation_eval
/-! ### `StationaryEnds/ExteriorRigidity.lean` -/

/--
info: 'StationaryEnds.norm_sq_eq_inner_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sq_eq_inner_sq_add
/--
info: 'StationaryEnds.norm_sub_inner_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sub_inner_smul_le
/--
info: 'StationaryEnds.escape_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.escape_estimate
/--
info: 'StationaryEnds.escaping_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.escaping_flow
/--
info: 'StationaryEnds.escaping_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.escaping_invariant
/--
info: 'StationaryEnds.hasDerivAt_inv_pow_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_inv_pow_succ
/--
info: 'StationaryEnds.norm_le_of_deriv_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_le_of_deriv_decay
/--
info: 'StationaryEnds.radial_gronwall_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_gronwall_uniqueness
/--
info: 'StationaryEnds.sup_contraction_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sup_contraction_eventually_zero
/--
info: 'StationaryEnds.IsLorentzSkew.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsLorentzSkew.entry
/--
info: 'StationaryEnds.mulVec_spatial_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mulVec_spatial_apply
/--
info: 'StationaryEnds.lorentz_skew_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lorentz_skew_eq_zero
/--
info: 'StationaryEnds.lorentz_skew_boost_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lorentz_skew_boost_free
/--
info: 'StationaryEnds.linear_part_vanishes_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.linear_part_vanishes_of_bounded
/--
info: 'StationaryEnds.spatial_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spatial_add
/--
info: 'StationaryEnds.spatial_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spatial_smul
/--
info: 'StationaryEnds.lorentz_generator_eq_zero_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lorentz_generator_eq_zero_of_bounded
/--
info: 'StationaryEnds.timelike_rotation_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.timelike_rotation_eq_zero
/-! ### `StationaryEnds/FactoredContraction.lean` -/

/--
info: 'StationaryEnds.evalRingHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalRingHom_apply
/--
info: 'StationaryEnds.evalX_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_pow
/--
info: 'StationaryEnds.evalX_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_sub
/--
info: 'StationaryEnds.evalX_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_neg
/--
info: 'StationaryEnds.evalX_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_sum
/--
info: 'StationaryEnds.evalX_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_incl
/--
info: 'StationaryEnds.inBox_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inBox_zero
/--
info: 'StationaryEnds.evalX_zero_elem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_zero_elem
/--
info: 'StationaryEnds.mono_zero_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mono_zero_point
/--
info: 'StationaryEnds.evalX_zero_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_zero_point
/--
info: 'StationaryEnds.one_add_mul_invOnePlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.one_add_mul_invOnePlus
/--
info: 'StationaryEnds.invOnePlus_mul_one_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invOnePlus_mul_one_add
/--
info: 'StationaryEnds.invOnePlus_eq_ringInverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invOnePlus_eq_ringInverse
/--
info: 'StationaryEnds.isUnit_one_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isUnit_one_add
/--
info: 'StationaryEnds.norm_invOnePlus_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_invOnePlus_le
/--
info: 'StationaryEnds.norm_invOnePlus_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_invOnePlus_sub_one_le
/--
info: 'StationaryEnds.norm_invOnePlus_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_invOnePlus_sub_le
/--
info: 'StationaryEnds.evalX_invOnePlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_invOnePlus
/--
info: 'StationaryEnds.expCoeff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.expCoeff_nonneg
/--
info: 'StationaryEnds.expX_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.expX_eq_tsum
/--
info: 'StationaryEnds.summable_expSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_expSeries
/--
info: 'StationaryEnds.summable_norm_expSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_norm_expSeries
/--
info: 'StationaryEnds.real_exp_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.real_exp_eq_tsum
/--
info: 'StationaryEnds.summable_real_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_real_exp
/--
info: 'StationaryEnds.evalX_expX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_expX
/--
info: 'StationaryEnds.exp_tail_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exp_tail_eq
/--
info: 'StationaryEnds.norm_exp_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_exp_tail_le
/--
info: 'StationaryEnds.exp_sub_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exp_sub_one_eq
/--
info: 'StationaryEnds.exp_sub_one_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exp_sub_one_sub_eq
/--
info: 'StationaryEnds.norm_exp_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_exp_sub_one_le
/--
info: 'StationaryEnds.norm_exp_sub_one_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_exp_sub_one_sub_le
/--
info: 'StationaryEnds.norm_expX_sub_one_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_expX_sub_one_sub_le
/--
info: 'StationaryEnds.real_exp_sub_one_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.real_exp_sub_one_le_two_mul
/--
info: 'StationaryEnds.hasFDerivAt_exp_sub_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_exp_sub_id
/--
info: 'StationaryEnds.norm_exp_smul_one_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_exp_smul_one_sub_one_le
/--
info: 'StationaryEnds.norm_exp_sub_id_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_exp_sub_id_sub_le
/--
info: 'StationaryEnds.norm_expX_sub_id_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_expX_sub_id_sub_le
/--
info: 'StationaryEnds.summable_expTail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_expTail
/--
info: 'StationaryEnds.expX_sub_one_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.expX_sub_one_sub_eq
/--
info: 'StationaryEnds.expX_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.expX_zero
/--
info: 'StationaryEnds.det_one_add_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.det_one_add_sub_one
/--
info: 'StationaryEnds.norm_mul₃_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_mul₃_le'
/--
info: 'StationaryEnds.norm_det_one_add_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_det_one_add_sub_one_le
/--
info: 'StationaryEnds.isUnit_det_one_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isUnit_det_one_add
/--
info: 'StationaryEnds.inv_one_add_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inv_one_add_symm
/--
info: 'StationaryEnds.inv_mulVec_of_mulVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inv_mulVec_of_mulVec_eq
/--
info: 'StationaryEnds.map_inv_one_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.map_inv_one_add
/--
info: 'StationaryEnds.norm_inv_one_add_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_inv_one_add_sub_one_le
/--
info: 'StationaryEnds.exists_small_symm_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_small_symm_perturbation
/--
info: 'StationaryEnds.isClosed_lowDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isClosed_lowDeg
/--
info: 'StationaryEnds.lowDeg_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lowDeg_zero
/--
info: 'StationaryEnds.LowDeg.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.LowDeg.add
/--
info: 'StationaryEnds.LowDeg.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.LowDeg.sub
/--
info: 'StationaryEnds.LowDeg.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.LowDeg.smul
/--
info: 'StationaryEnds.LowDeg.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.LowDeg.neg
/--
info: 'StationaryEnds.LowDeg.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.LowDeg.mono
/--
info: 'StationaryEnds.lowDeg_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lowDeg_sum
/--
info: 'StationaryEnds.LowDeg.incl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.LowDeg.incl
/--
info: 'StationaryEnds.qDeg_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.qDeg_eq_zero_iff
/--
info: 'StationaryEnds.lowDeg_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lowDeg_one_iff
/--
info: 'StationaryEnds.hasSum_coeff_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasSum_coeff_mul
/--
info: 'StationaryEnds.LowDeg.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.LowDeg.mul
/--
info: 'StationaryEnds.LowDeg.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.LowDeg.pow
/--
info: 'StationaryEnds.lowDeg_expX_sub_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lowDeg_expX_sub_one_sub
