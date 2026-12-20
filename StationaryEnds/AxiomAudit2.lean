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
# Complete axiom audit (StationaryEnds, shard 2)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `StationaryEnds/FactoredContraction.lean` -/

/--
info: 'StationaryEnds.idxWeight_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.idxWeight_succ
/--
info: 'StationaryEnds.norm_euler_col_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_euler_col_le
/--
info: 'StationaryEnds.coeff_eulerX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_eulerX
/--
info: 'StationaryEnds.norm_eulerX_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_eulerX_apply_le
/--
info: 'StationaryEnds.sum_x_evalF_dcol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_x_evalF_dcol
/--
info: 'StationaryEnds.evalX_eulerX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_eulerX
/--
info: 'StationaryEnds.idxWeight_one_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.idxWeight_one_ue
/--
info: 'StationaryEnds.norm_linX_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_linX_le
/--
info: 'StationaryEnds.ue_ne_ue' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ue_ne_ue
/--
info: 'StationaryEnds.coeff_linX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_linX
/--
info: 'StationaryEnds.coeff_linX_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_linX_of_ne
/--
info: 'StationaryEnds.coeff_linX_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_linX_ue
/--
info: 'StationaryEnds.norm_dX_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_dX_le
/--
info: 'StationaryEnds.isClosed_eikBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isClosed_eikBall
/--
info: 'StationaryEnds.zero_mem_eikBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.zero_mem_eikBall
/--
info: 'StationaryEnds.norm_mul_sub_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_mul_sub_mul_le
/--
info: 'StationaryEnds.EikonalData.rhs_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.rhs_sub
/--
info: 'StationaryEnds.EikonalData.norm_bTerm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.norm_bTerm_sub_le
/--
info: 'StationaryEnds.EikonalData.norm_hTerm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.norm_hTerm_sub_le
/--
info: 'StationaryEnds.EikonalData.norm_rhs_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.norm_rhs_sub_le
/--
info: 'StationaryEnds.EikonalData.rhs_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.rhs_zero
/--
info: 'StationaryEnds.EikonalData.norm_rhs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.norm_rhs_le
/--
info: 'StationaryEnds.EikonalData.lowDeg_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.lowDeg_rhs
/--
info: 'StationaryEnds.EikonalData.coeff_eikMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.coeff_eikMap_zero
/--
info: 'StationaryEnds.EikonalData.mapsTo_eikMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.mapsTo_eikMap
/--
info: 'StationaryEnds.EikonalData.norm_eikMap_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.norm_eikMap_sub_le
/--
info: 'StationaryEnds.EikonalData.eikMap_contracting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.eikMap_contracting
/--
info: 'StationaryEnds.EikonalData.eikMap_fixed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.eikMap_fixed_unique
/--
info: 'StationaryEnds.EikonalData.existsUnique_eikonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.existsUnique_eikonal
/--
info: 'StationaryEnds.inBox_of_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inBox_of_open
/--
info: 'StationaryEnds.pdiff_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pdiff_evalX
/--
info: 'StationaryEnds.dcol_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dcol_apply_zero
/--
info: 'StationaryEnds.coeff_pderivX_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_pderivX_zero
/--
info: 'StationaryEnds.EikonalData.coeff_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.coeff_fixed
/--
info: 'StationaryEnds.EikonalData.eulerX_sub_eq_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.eulerX_sub_eq_rhs
/--
info: 'StationaryEnds.EikonalData.evalX_fixed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.evalX_fixed_zero
/--
info: 'StationaryEnds.EikonalData.coeff_fixed_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.coeff_fixed_ue
/--
info: 'StationaryEnds.EikonalData.hasDerivAt_fixed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.hasDerivAt_fixed_zero
/--
info: 'StationaryEnds.EikonalData.fderiv_fixed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.fderiv_fixed_zero
/--
info: 'StationaryEnds.EikonalData.eikonal_functional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.eikonal_functional
/--
info: 'StationaryEnds.EikonalData.eikonal_pde' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.EikonalData.eikonal_pde
/--
info: 'StationaryEnds.confA_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confA_zero
/--
info: 'StationaryEnds.confA_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confA_succ
/--
info: 'StationaryEnds.confP_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confP_succ
/--
info: 'StationaryEnds.confD_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confD_mul
/--
info: 'StationaryEnds.confD_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confD_add
/--
info: 'StationaryEnds.confD_natCast_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confD_natCast_mul
/--
info: 'StationaryEnds.confD_algebraMap_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.confD_algebraMap_mul
/--
info: 'StationaryEnds.derivation_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.derivation_two
/--
info: 'StationaryEnds.rank_confP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rank_confP
/--
info: 'StationaryEnds.conformal_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.conformal_variation
/--
info: 'StationaryEnds.const_of_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.const_of_hasDerivAt_zero
/--
info: 'StationaryEnds.IsMomentFlow.const_of_v_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsMomentFlow.const_of_v_zero
/--
info: 'StationaryEnds.IsMomentFlow.least_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsMomentFlow.least_rank
/--
info: 'StationaryEnds.conformal_moment_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.conformal_moment_flow
/--
info: 'StationaryEnds.exists_momentFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_momentFlow
/--
info: 'StationaryEnds.coeff_coeffwiseDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_coeffwiseDeriv
/--
info: 'StationaryEnds.modelD0_X0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.modelD0_X0
/--
info: 'StationaryEnds.modelD0_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.modelD0_X1
/--
info: 'StationaryEnds.modelN0_X0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.modelN0_X0
/--
info: 'StationaryEnds.modelN0_X1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.modelN0_X1
/--
info: 'StationaryEnds.modelN0_D0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.modelN0_D0
/--
info: 'StationaryEnds.modelT_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.modelT_apply
/--
info: 'StationaryEnds.coeff_modelT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_modelT
/--
info: 'StationaryEnds.derivation_natCast_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.derivation_natCast_mul
/--
info: 'StationaryEnds.conformal_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.conformal_model
/--
info: 'StationaryEnds.conformal_bridge_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.conformal_bridge_witness
/--
info: 'StationaryEnds.lapInv2_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapInv2_apply
/--
info: 'StationaryEnds.norm_lapInv2_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_lapInv2_apply_le
/--
info: 'StationaryEnds.mapsTo_outerMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mapsTo_outerMap
/--
info: 'StationaryEnds.norm_outerMap_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_outerMap_sub_le
/--
info: 'StationaryEnds.outerMap_contracting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.outerMap_contracting
/--
info: 'StationaryEnds.existsUnique_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.existsUnique_outer
/--
info: 'StationaryEnds.outer_fixed_jets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.outer_fixed_jets
/--
info: 'StationaryEnds.outer_fixed_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.outer_fixed_laplacian
/--
info: 'StationaryEnds.norm_harmonicPotential_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_harmonicPotential_le
/--
info: 'StationaryEnds.prescribed_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribed_moments
/--
info: 'StationaryEnds.norm_sElem_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sElem_one
/--
info: 'StationaryEnds.flatEikonal_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flatEikonal_admissible
/--
info: 'StationaryEnds.mono_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mono_ue
/--
info: 'StationaryEnds.pdiff_sElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pdiff_sElem
/--
info: 'StationaryEnds.evalX_sElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_sElem
/--
info: 'StationaryEnds.flatEikonal_geometric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flatEikonal_geometric
/--
info: 'StationaryEnds.exists_eikonal_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_eikonal_witness
/--
info: 'StationaryEnds.norm_cube_sub_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_cube_sub_cube_le
/--
info: 'StationaryEnds.cubicF_outerBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.cubicF_outerBounds
/--
info: 'StationaryEnds.cubicF_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.cubicF_ne_zero
/--
info: 'StationaryEnds.exists_prescribed_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_prescribed_witness
/-! ### `StationaryEnds/FourDRicci.lean` -/

/--
info: 'StationaryEnds.dchrArr_eq_dchrJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dchrArr_eq_dchrJet
/--
info: 'StationaryEnds.ricci_eq_ricJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_eq_ricJet
/--
info: 'StationaryEnds.eta4_mul_blk4_mul_eta4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eta4_mul_blk4_mul_eta4
/--
info: 'StationaryEnds.levi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.levi_eq
/--
info: 'StationaryEnds.eta4_conj_dG4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eta4_conj_dG4
/--
info: 'StationaryEnds.kk_ricJet_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kk_ricJet_normal
/--
info: 'StationaryEnds.pd_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_neg
/--
info: 'StationaryEnds.differentiableAt_pd_of_c2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_pd_of_c2
/--
info: 'StationaryEnds.eventually_differentiableAt_of_c2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eventually_differentiableAt_of_c2
/--
info: 'StationaryEnds.pd2_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd2_mul
/--
info: 'StationaryEnds.pd2_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd2_sub
/--
info: 'StationaryEnds.pd2_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd2_neg
/--
info: 'StationaryEnds.pd_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_sq
/--
info: 'StationaryEnds.pd2_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd2_inv
/--
info: 'StationaryEnds.spatL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spatL_apply
/--
info: 'StationaryEnds.spatL_single_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spatL_single_zero
/--
info: 'StationaryEnds.spatL_single_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spatL_single_succ
/--
info: 'StationaryEnds.hasFDerivAt_spat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_spat
/--
info: 'StationaryEnds.pd_spat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_spat_zero
/--
info: 'StationaryEnds.pd_spat_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_spat_succ
/--
info: 'StationaryEnds.eventually_spat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eventually_spat
/--
info: 'StationaryEnds.contDiffAt_spat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_spat
/--
info: 'StationaryEnds.stationaryMetric4DInv_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4DInv_zero_zero
/--
info: 'StationaryEnds.stationaryMetric4DInv_zero_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4DInv_zero_succ
/--
info: 'StationaryEnds.stationaryMetric4DInv_succ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4DInv_succ_zero
/--
info: 'StationaryEnds.stationaryMetric4DInv_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4DInv_succ_succ
/--
info: 'StationaryEnds.contDiffAt_stationaryMetric4D_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_stationaryMetric4D_entry
/--
info: 'StationaryEnds.contDiffAt_stationaryMetric4DInv_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_stationaryMetric4DInv_entry
/--
info: 'StationaryEnds.metricC3_stat4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.metricC3_stat4
/--
info: 'StationaryEnds.blk4_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.blk4_zero_zero
/--
info: 'StationaryEnds.blk4_zero_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.blk4_zero_succ
/--
info: 'StationaryEnds.blk4_succ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.blk4_succ_zero
/--
info: 'StationaryEnds.blk4_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.blk4_succ_succ
/--
info: 'StationaryEnds.dG4_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dG4_zero
/--
info: 'StationaryEnds.dG4_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dG4_succ
/--
info: 'StationaryEnds.d2G4_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.d2G4_zero_left
/--
info: 'StationaryEnds.d2G4_succ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.d2G4_succ_zero
/--
info: 'StationaryEnds.d2G4_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.d2G4_succ_succ
/--
info: 'StationaryEnds.pd_entry_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_entry_normal
/--
info: 'StationaryEnds.pd2_entry_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd2_entry_normal
/--
info: 'StationaryEnds.dMat_stat4_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dMat_stat4_normal
/--
info: 'StationaryEnds.d2Mat_stat4_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.d2Mat_stat4_normal
/--
info: 'StationaryEnds.stationaryMetric4DInv_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stationaryMetric4DInv_normal
/--
info: 'StationaryEnds.invQuad_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_one
/--
info: 'StationaryEnds.ricci4D_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci4D_normal
/--
info: 'StationaryEnds.frame_of_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.frame_of_orth
/--
info: 'StationaryEnds.frameMat_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.frameMat_spec
/--
info: 'StationaryEnds.levi_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.levi_cofactor
/--
info: 'StationaryEnds.affA_succ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.affA_succ_zero
/--
info: 'StationaryEnds.affA_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.affA_succ_succ
/--
info: 'StationaryEnds.det_affA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.det_affA
/--
info: 'StationaryEnds.affA_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.affA_conj
/--
info: 'StationaryEnds.invQuad_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_eq_dotProduct
/--
info: 'StationaryEnds.invQuad_smul_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_smul_mat
/--
info: 'StationaryEnds.invQuad_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invQuad_conj
/--
info: 'StationaryEnds.eq_zero_of_transpose_mul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_zero_of_transpose_mul_mul
/--
info: 'StationaryEnds.pd_smul_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_smul_const
/--
info: 'StationaryEnds.christoffel_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.christoffel_smul
/--
info: 'StationaryEnds.chrArr_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.chrArr_smul
/--
info: 'StationaryEnds.dchrArr_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dchrArr_smul
/--
info: 'StationaryEnds.ricci_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_smul
/--
info: 'StationaryEnds.covLap_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_smul
/--
info: 'StationaryEnds.covLap_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.covLap_const_mul
/--
info: 'StationaryEnds.MetricC3.smul_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.smul_metric
/--
info: 'StationaryEnds.affMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.affMap_apply
/--
info: 'StationaryEnds.affMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.affMap_zero
/--
info: 'StationaryEnds.contDiff_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiff_affMap
/--
info: 'StationaryEnds.jacMat_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jacMat_affMap
/--
info: 'StationaryEnds.pullMetric_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pullMetric_affMap
/--
info: 'StationaryEnds.pd_comp_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_comp_affMap
/--
info: 'StationaryEnds.tendsto_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_affMap
/--
info: 'StationaryEnds.MetricC3.pull_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.MetricC3.pull_affMap
/--
info: 'StationaryEnds.twistComp_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistComp_aff
/--
info: 'StationaryEnds.spat_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spat_affMap
/--
info: 'StationaryEnds.spat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spat_zero
/--
info: 'StationaryEnds.ricci4D_stationaryMetric_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci4D_stationaryMetric_eq_zero
/--
info: 'StationaryEnds.twistCurl_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistCurl_normal
/--
info: 'StationaryEnds.cyclic_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.cyclic_transform
/--
info: 'StationaryEnds.differentiableAt_twistComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_twistComp
/--
info: 'StationaryEnds.twistForm_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistForm_closed
/--
info: 'StationaryEnds.contDiffAt_ernstY_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_ernstY_of
/--
info: 'StationaryEnds.contDiffAt_ernstVf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_ernstVf
/--
info: 'StationaryEnds.contDiffAt_reflMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_reflMat
/--
info: 'StationaryEnds.eventually_four_lt_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eventually_four_lt_eucR
/--
info: 'StationaryEnds.metricC3_kelvin_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.metricC3_kelvin_gEv
/--
info: 'StationaryEnds.exterior_ricci4D_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exterior_ricci4D_eq_zero
/--
info: 'StationaryEnds.exterior_twistForm_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exterior_twistForm_closed
/-! ### `StationaryEnds/FunctionSurface.lean` -/

/--
info: 'StationaryEnds.taylorTensor_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.taylorTensor_evalX
/--
info: 'StationaryEnds.taylorTensor_zero_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.taylorTensor_zero_fun
/--
info: 'StationaryEnds.ne_zero_of_taylorTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ne_zero_of_taylorTensor
/--
info: 'StationaryEnds.flatLap_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flatLap_evalX
/--
info: 'StationaryEnds.harmonic_potential_function' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.harmonic_potential_function
/--
info: 'StationaryEnds.evalX_eq_evalC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_eq_evalC
/--
info: 'StationaryEnds.coeff_ofCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_ofCoeff
/--
info: 'StationaryEnds.lapInvC_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapInvC_of
/--
info: 'StationaryEnds.summable_add_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_add_weight
/--
info: 'StationaryEnds.summable_smul_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_smul_weight
/--
info: 'StationaryEnds.ofCoeff_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ofCoeff_add
/--
info: 'StationaryEnds.ofCoeff_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ofCoeff_smul
/--
info: 'StationaryEnds.norm_lapInv_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_lapInv_single
/--
info: 'StationaryEnds.laplace_right_inverse_function' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.laplace_right_inverse_function
/--
info: 'StationaryEnds.pdiff_eq_pd_of_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pdiff_eq_pd_of_differentiableAt
/--
info: 'StationaryEnds.coeff_one_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_one_X
/--
info: 'StationaryEnds.eikonal_gauge_function' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eikonal_gauge_function
/--
info: 'StationaryEnds.vecToTensor1_tensor1ToVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.vecToTensor1_tensor1ToVec
/--
info: 'StationaryEnds.inner_centeringMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inner_centeringMap
/--
info: 'StationaryEnds.unique_origin_centering_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.unique_origin_centering_tensor
/--
info: 'StationaryEnds.prescribed_moments_function_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribed_moments_function_level
/--
info: 'StationaryEnds.complex_I_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.complex_I_pow
/--
info: 'StationaryEnds.kerrMJ_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerrMJ_re
/--
info: 'StationaryEnds.kerrMJ_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerrMJ_im
/--
info: 'StationaryEnds.kerrMF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerrMF_eq
/--
info: 'StationaryEnds.kerrJF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerrJF_eq
/--
info: 'StationaryEnds.kerr_function_level_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_function_level_witness
/--
info: 'StationaryEnds.dipoleF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dipoleF_eq
/--
info: 'StationaryEnds.dipole_function_level_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dipole_function_level_witness
/-! ### `StationaryEnds/HarmonicRicciExact.lean` -/

/--
info: 'StationaryEnds.HarmonicRicci.map_chrG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.map_chrG
/--
info: 'StationaryEnds.HarmonicRicci.map_dInvG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.map_dInvG
/--
info: 'StationaryEnds.HarmonicRicci.map_dchrG_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.map_dchrG_zero
/--
info: 'StationaryEnds.HarmonicRicci.map_ricG_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.map_ricG_zero
/--
info: 'StationaryEnds.HarmonicRicci.map_dHarmG_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.map_dHarmG_zero
/--
info: 'StationaryEnds.HarmonicRicci.map_QG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.map_QG
/--
info: 'StationaryEnds.HarmonicRicci.dchrG_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.dchrG_split
/--
info: 'StationaryEnds.HarmonicRicci.ricG_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ricG_split
/--
info: 'StationaryEnds.HarmonicRicci.dHarmG_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.dHarmG_split
/--
info: 'StationaryEnds.HarmonicRicci.deturck_second_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.deturck_second_order
/--
info: 'StationaryEnds.HarmonicRicci.deturck_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.deturck_jet
/--
info: 'StationaryEnds.HarmonicRicci.MetricC2.metricNear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.MetricC2.metricNear
/--
info: 'StationaryEnds.HarmonicRicci.MetricC2.diff_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.MetricC2.diff_pd
/--
info: 'StationaryEnds.HarmonicRicci.MetricC2.inv_symm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.MetricC2.inv_symm'
/--
info: 'StationaryEnds.HarmonicRicci.MetricC2.d2_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.MetricC2.d2_comm
/--
info: 'StationaryEnds.HarmonicRicci.MetricC2.d2_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.MetricC2.d2_symm
/--
info: 'StationaryEnds.HarmonicRicci.christoffel_eq_chrG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.christoffel_eq_chrG
/--
info: 'StationaryEnds.HarmonicRicci.neg_mul_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.neg_mul_mul_apply
/--
info: 'StationaryEnds.HarmonicRicci.pd_christoffel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_christoffel_eq
/--
info: 'StationaryEnds.HarmonicRicci.ricci_eq_ricG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ricci_eq_ricG
/--
info: 'StationaryEnds.HarmonicRicci.harmLow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.harmLow_eq
/--
info: 'StationaryEnds.HarmonicRicci.pd_harmLow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_harmLow_eq
/--
info: 'StationaryEnds.HarmonicRicci.ricci_deturck_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ricci_deturck_eq
/--
info: 'StationaryEnds.HarmonicRicci.ricci_harmonic_coords_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ricci_harmonic_coords_eq'
/--
info: 'StationaryEnds.HarmonicRicci.eval_QExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.eval_QExact
/--
info: 'StationaryEnds.HarmonicRicci.ricciLower_QExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ricciLower_QExact
/--
info: 'StationaryEnds.HarmonicRicci.QG_zero_dG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.QG_zero_dG
/--
info: 'StationaryEnds.HarmonicRicci.pd_apply_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_apply_comp
/--
info: 'StationaryEnds.HarmonicRicci.covLap_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.covLap_coord
/--
info: 'StationaryEnds.HarmonicRicci.covLap_harmonic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.covLap_harmonic_eq
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.mem_nhds
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.contDiffAt_g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.contDiffAt_g
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.contDiffAt_gi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.contDiffAt_gi
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.contDiffAt_Y' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.contDiffAt_Y
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.metricC3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.metricC3
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.metricC2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.metricC2
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.harmonic_ricci' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.harmonic_ricci
/--
info: 'StationaryEnds.HarmonicRicci.ricci_harmonic_coords_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ricci_harmonic_coords_eq
/--
info: 'StationaryEnds.HarmonicRicci.dd_matR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.dd_matR
/--
info: 'StationaryEnds.HarmonicRicci.dd_dd_matR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.dd_dd_matR
/--
info: 'StationaryEnds.HarmonicRicci.dd_vecR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.dd_vecR
/--
info: 'StationaryEnds.HarmonicRicci.dd_dd_vecR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.dd_dd_vecR
/--
info: 'StationaryEnds.HarmonicRicci.hansenT_vecR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hansenT_vecR
/--
info: 'StationaryEnds.HarmonicRicci.eqv_symm_apply_eqv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.eqv_symm_apply_eqv
/--
info: 'StationaryEnds.HarmonicRicci.einsteinErnstHarmonic_of_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.einsteinErnstHarmonic_of_literal
/--
info: 'StationaryEnds.HarmonicRicci.covLap_of_pd_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.covLap_of_pd_const
/--
info: 'StationaryEnds.HarmonicRicci.matrix_inv_mul_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.matrix_inv_mul_cancel
/--
info: 'StationaryEnds.HarmonicRicci.affInv_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.affInv_affMap
/--
info: 'StationaryEnds.HarmonicRicci.affMap_affInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.affMap_affInv
/--
info: 'StationaryEnds.HarmonicRicci.pd_affInv_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_affInv_coord
/--
info: 'StationaryEnds.HarmonicRicci.analyticAt_affInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.analyticAt_affInv
/--
info: 'StationaryEnds.HarmonicRicci.harmUp_pull_affMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.harmUp_pull_affMap
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.smooth_pull_g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.smooth_pull_g
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.smooth_pull_gi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.smooth_pull_gi
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.pull_affMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.pull_affMap
/--
info: 'StationaryEnds.HarmonicRicci.exists_normalizing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.exists_normalizing
/--
info: 'StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.analyticAt_of_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.LiteralEinsteinErnst.analyticAt_of_normal
/--
info: 'StationaryEnds.HarmonicRicci.analyticAt_conj_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.analyticAt_conj_entry
/--
info: 'StationaryEnds.HarmonicRicci.muller_zum_hagen_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.muller_zum_hagen_exact
/--
info: 'StationaryEnds.HarmonicRicci.factorialClass_of_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.factorialClass_of_literal
/--
info: 'StationaryEnds.HarmonicRicci.christoffel_const_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.christoffel_const_fun
/--
info: 'StationaryEnds.HarmonicRicci.pd_pd_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_pd_const
/--
info: 'StationaryEnds.HarmonicRicci.literal_minkowski_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.literal_minkowski_witness
/--
info: 'StationaryEnds.HarmonicRicci.exact_einstein_ernst_minkowski_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.exact_einstein_ernst_minkowski_witness
/--
info: 'StationaryEnds.HarmonicRicci.sqR_nonneg''' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.sqR_nonneg''
/--
info: 'StationaryEnds.HarmonicRicci.rad_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.rad_sq
/--
info: 'StationaryEnds.HarmonicRicci.rad_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.rad_pos
/--
info: 'StationaryEnds.HarmonicRicci.hasFDerivAt_sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasFDerivAt_sqR
/--
info: 'StationaryEnds.HarmonicRicci.pd_rad_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_rad_fun
/--
info: 'StationaryEnds.HarmonicRicci.differentiableAt_rad_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.differentiableAt_rad_fun
/--
info: 'StationaryEnds.HarmonicRicci.contDiffAt_rad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffAt_rad
/--
info: 'StationaryEnds.HarmonicRicci.pd_coord_dl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_coord_dl
/--
info: 'StationaryEnds.HarmonicRicci.pd_coord_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_coord_mul
/--
info: 'StationaryEnds.HarmonicRicci.pd_coord_mul3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_coord_mul3
/--
info: 'StationaryEnds.HarmonicRicci.sq_sub_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.sq_sub_pos
/--
info: 'StationaryEnds.HarmonicRicci.hasDerivAt_sA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasDerivAt_sA
/--
info: 'StationaryEnds.HarmonicRicci.hasDerivAt_sB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasDerivAt_sB
/--
info: 'StationaryEnds.HarmonicRicci.hasDerivAt_sA1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasDerivAt_sA1
/--
info: 'StationaryEnds.HarmonicRicci.hasDerivAt_sB1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasDerivAt_sB1
/--
info: 'StationaryEnds.HarmonicRicci.hasDerivAt_sP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasDerivAt_sP
/--
info: 'StationaryEnds.HarmonicRicci.hasDerivAt_sP1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasDerivAt_sP1
/--
info: 'StationaryEnds.HarmonicRicci.hasDerivAt_sX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasDerivAt_sX
/--
info: 'StationaryEnds.HarmonicRicci.hasDerivAt_sX1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hasDerivAt_sX1
/--
info: 'StationaryEnds.HarmonicRicci.continuous_rad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.continuous_rad
/--
info: 'StationaryEnds.HarmonicRicci.isOpen_schwU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.isOpen_schwU
/--
info: 'StationaryEnds.HarmonicRicci.sqR_pos_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.sqR_pos_of_mem
/--
info: 'StationaryEnds.HarmonicRicci.pd_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_radial
/--
info: 'StationaryEnds.HarmonicRicci.differentiableAt_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.differentiableAt_radial
/--
info: 'StationaryEnds.HarmonicRicci.pd_radial_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_radial_mul
/--
info: 'StationaryEnds.HarmonicRicci.pd2_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd2_radial
/--
info: 'StationaryEnds.HarmonicRicci.schwG_entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwG_entry_eq
/--
info: 'StationaryEnds.HarmonicRicci.pd_schwG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd_schwG
/--
info: 'StationaryEnds.HarmonicRicci.pd2_schwG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.pd2_schwG
/--
info: 'StationaryEnds.HarmonicRicci.radial_mul_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.radial_mul_radial
/--
info: 'StationaryEnds.HarmonicRicci.schwG_mul_schwGi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwG_mul_schwGi
/--
info: 'StationaryEnds.HarmonicRicci.schwG_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwG_symm
/--
info: 'StationaryEnds.HarmonicRicci.contDiffAt_radial_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffAt_radial_fun
/--
info: 'StationaryEnds.HarmonicRicci.contDiffAt_sA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffAt_sA
/--
info: 'StationaryEnds.HarmonicRicci.contDiffAt_sB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffAt_sB
/--
info: 'StationaryEnds.HarmonicRicci.contDiffAt_sC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffAt_sC
/--
info: 'StationaryEnds.HarmonicRicci.contDiffAt_sD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffAt_sD
/--
info: 'StationaryEnds.HarmonicRicci.contDiffAt_sP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffAt_sP
/--
info: 'StationaryEnds.HarmonicRicci.contDiffAt_sX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffAt_sX
/--
info: 'StationaryEnds.HarmonicRicci.contDiffOn_radial_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffOn_radial_entry
/--
info: 'StationaryEnds.HarmonicRicci.contDiffOn_schwG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffOn_schwG
/--
info: 'StationaryEnds.HarmonicRicci.contDiffOn_schwGi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffOn_schwGi
/--
info: 'StationaryEnds.HarmonicRicci.contDiffOn_schwY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.contDiffOn_schwY
/--
info: 'StationaryEnds.HarmonicRicci.sqR_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.sqR_mulVec
/--
info: 'StationaryEnds.HarmonicRicci.rad_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.rad_mulVec
/--
info: 'StationaryEnds.HarmonicRicci.radialMat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.radialMat_eq
/--
info: 'StationaryEnds.HarmonicRicci.conj_radialMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.conj_radialMat
/--
info: 'StationaryEnds.HarmonicRicci.schwG_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwG_conj
/--
info: 'StationaryEnds.HarmonicRicci.inv_eq_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.inv_eq_transpose
/--
info: 'StationaryEnds.HarmonicRicci.schwGi_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwGi_conj
/--
info: 'StationaryEnds.HarmonicRicci.schwY_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwY_mulVec
/--
info: 'StationaryEnds.HarmonicRicci.det_isUnit_of_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.det_isUnit_of_orth
/--
info: 'StationaryEnds.HarmonicRicci.exists_orth_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.exists_orth_axis
/--
info: 'StationaryEnds.HarmonicRicci.rad_axisPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.rad_axisPt
/--
info: 'StationaryEnds.HarmonicRicci.axisPt_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.axisPt_mem
/--
info: 'StationaryEnds.HarmonicRicci.metricC2_schw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.metricC2_schw
/--
info: 'StationaryEnds.HarmonicRicci.jH_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.jH_axis
/--
info: 'StationaryEnds.HarmonicRicci.jD_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.jD_axis
/--
info: 'StationaryEnds.HarmonicRicci.jD2_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.jD2_axis
/--
info: 'StationaryEnds.HarmonicRicci.harmUp_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.harmUp_axis
/--
info: 'StationaryEnds.HarmonicRicci.schwY_comp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwY_comp0
/--
info: 'StationaryEnds.HarmonicRicci.schwY_comp1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwY_comp1
/--
info: 'StationaryEnds.HarmonicRicci.schwY_comp2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwY_comp2
/--
info: 'StationaryEnds.HarmonicRicci.hP'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hP'
/--
info: 'StationaryEnds.HarmonicRicci.hP1'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hP1'
/--
info: 'StationaryEnds.HarmonicRicci.hX'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hX'
/--
info: 'StationaryEnds.HarmonicRicci.hX1'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.hX1'
/--
info: 'StationaryEnds.HarmonicRicci.differentiableAt_schwY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.differentiableAt_schwY
/--
info: 'StationaryEnds.HarmonicRicci.stressT_schwY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.stressT_schwY
/--
info: 'StationaryEnds.HarmonicRicci.ricG_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ricG_axis
/--
info: 'StationaryEnds.HarmonicRicci.ricci_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ricci_axis
/--
info: 'StationaryEnds.HarmonicRicci.schwGi_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwGi_axis
/--
info: 'StationaryEnds.HarmonicRicci.covLap_radial_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.covLap_radial_axis
/--
info: 'StationaryEnds.HarmonicRicci.curvedTrace_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.curvedTrace_axis
/--
info: 'StationaryEnds.HarmonicRicci.ernst_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.ernst_axis
/--
info: 'StationaryEnds.HarmonicRicci.metricC3_schw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.metricC3_schw
/--
info: 'StationaryEnds.HarmonicRicci.matrix_conj_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.matrix_conj_cancel
/--
info: 'StationaryEnds.HarmonicRicci.schwarzschild_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwarzschild_literal
/--
info: 'StationaryEnds.HarmonicRicci.schwG_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.schwG_posDef
/--
info: 'StationaryEnds.HarmonicRicci.exact_einstein_ernst_schwarzschild_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.HarmonicRicci.exact_einstein_ernst_schwarzschild_witness
/-! ### `StationaryEnds/HarmonicSeries.lean` -/

/--
info: 'StationaryEnds.delta2_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.delta2_apply
/--
info: 'StationaryEnds.append_pair_eq_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.append_pair_eq_update
/--
info: 'StationaryEnds.contrR_delta2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contrR_delta2
/--
info: 'StationaryEnds.stfProj_tprod_delta2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_tprod_delta2
/--
info: 'StationaryEnds.reindex_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reindex_zero
/--
info: 'StationaryEnds.stfProj_delta2_tprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_delta2_tprod
/--
info: 'StationaryEnds.sum_trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_trace_eq_zero
/--
info: 'StationaryEnds.der_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.der_prod
/--
info: 'StationaryEnds.der_wordMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.der_wordMono
/--
info: 'StationaryEnds.lapA_wordMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapA_wordMono
/--
info: 'StationaryEnds.lapA_sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapA_sum_smul
/--
info: 'StationaryEnds.lapA_stfWordPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapA_stfWordPoly
/--
info: 'StationaryEnds.single_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.single_pow
/--
info: 'StationaryEnds.prod_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prod_single
/--
info: 'StationaryEnds.polyX_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.polyX_monomial
/--
info: 'StationaryEnds.pderivX_polyX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pderivX_polyX
/--
info: 'StationaryEnds.lapX_polyX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapX_polyX
/--
info: 'StationaryEnds.pderiv_X_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pderiv_X_eq
/--
info: 'StationaryEnds.lapA_wordPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapA_wordPoly
/--
info: 'StationaryEnds.lapX_stfPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapX_stfPoly
/--
info: 'StationaryEnds.polyX_wordMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.polyX_wordMono
/--
info: 'StationaryEnds.stfPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfPoly_eq
/--
info: 'StationaryEnds.basisT_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.basisT_apply
/--
info: 'StationaryEnds.deltaPow_zero_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.deltaPow_zero_apply
/--
info: 'StationaryEnds.mem_degSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mem_degSet
/--
info: 'StationaryEnds.jetAtZero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jetAtZero_eq
/--
info: 'StationaryEnds.jetAtZero_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jetAtZero_single
/--
info: 'StationaryEnds.stfProj_rawJet_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_rawJet_succ
/--
info: 'StationaryEnds.stfProj_monoJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_monoJet
/--
info: 'StationaryEnds.stfProj_jetAtZero_of_isSDivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_jetAtZero_of_isSDivisible
/--
info: 'StationaryEnds.sum_ue_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_ue_apply
/--
info: 'StationaryEnds.xdeg_sum_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.xdeg_sum_ue
/--
info: 'StationaryEnds.qDeg_wordIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.qDeg_wordIdx
/--
info: 'StationaryEnds.exists_perm_of_wcount_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_perm_of_wcount_eq
/--
info: 'StationaryEnds.symz_reindex_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.symz_reindex_perm
/--
info: 'StationaryEnds.reindex_finCongr_symz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reindex_finCongr_symz
/--
info: 'StationaryEnds.reindex_basisT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reindex_basisT
/--
info: 'StationaryEnds.symz_basisT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.symz_basisT_eq
/--
info: 'StationaryEnds.symz_sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.symz_sum_smul
/--
info: 'StationaryEnds.sum_smul_basisT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_smul_basisT
/--
info: 'StationaryEnds.wcount_xword_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wcount_xword_cast
/--
info: 'StationaryEnds.castWord_aux' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castWord_aux
/--
info: 'StationaryEnds.reindex_rawJet_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reindex_rawJet_zero
/--
info: 'StationaryEnds.wcount_castWord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wcount_castWord
/--
info: 'StationaryEnds.monoJet_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.monoJet_of_eq
/--
info: 'StationaryEnds.monoJet_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.monoJet_word
/--
info: 'StationaryEnds.jetAtZero_stfPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jetAtZero_stfPoly
/--
info: 'StationaryEnds.jetAtZero_stfPoly_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jetAtZero_stfPoly_ne
/--
info: 'StationaryEnds.idxWeight_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.idxWeight_word
/--
info: 'StationaryEnds.norm_stfPoly_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_stfPoly_le
/--
info: 'StationaryEnds.coeff_stfPoly_of_snd_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_stfPoly_of_snd_ne
/--
info: 'StationaryEnds.summable_sq_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_sq_geom
/--
info: 'StationaryEnds.factorialClass_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialClass_norm_le
/--
info: 'StationaryEnds.harmonicPotential_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.harmonicPotential_spec
/--
info: 'StationaryEnds.laplacian_evalX_eq_zero_of_lapX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.laplacian_evalX_eq_zero_of_lapX
/--
info: 'StationaryEnds.isHomogeneous_rsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isHomogeneous_rsq
/--
info: 'StationaryEnds.isHomogeneous_rsq_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isHomogeneous_rsq_pow
/--
info: 'StationaryEnds.rsq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rsq_ne_zero
/--
info: 'StationaryEnds.euler_of_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.euler_of_isHomogeneous
/--
info: 'StationaryEnds.eq_zero_of_isHomogeneous_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_zero_of_isHomogeneous_lt
/--
info: 'StationaryEnds.eq_zero_of_harmonic_rsq_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_zero_of_harmonic_rsq_pow_mul
/--
info: 'StationaryEnds.X0_dvd_of_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.X0_dvd_of_mul_eq
/--
info: 'StationaryEnds.eq_zero_of_harmonic_X0_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_zero_of_harmonic_X0_mul
/--
info: 'StationaryEnds.sum_fun_fin_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_fun_fin_one
/--
info: 'StationaryEnds.sum_fun_fin_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_fun_fin_two
/--
info: 'StationaryEnds.wordPoly_tprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_tprod
/--
info: 'StationaryEnds.wordPoly_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_reindex
/--
info: 'StationaryEnds.wordPoly_symz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_symz
/--
info: 'StationaryEnds.wordPoly_delta2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_delta2
/--
info: 'StationaryEnds.wordPoly_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_vec
/--
info: 'StationaryEnds.isHomogeneous_wordPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isHomogeneous_wordPoly
/--
info: 'StationaryEnds.prod_X_eq_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prod_X_eq_monomial
/--
info: 'StationaryEnds.degFinsupp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.degFinsupp_apply
/--
info: 'StationaryEnds.eq_zero_of_wordPoly_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_zero_of_wordPoly_eq_zero
/--
info: 'StationaryEnds.exists_perm_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_perm_two
/--
info: 'StationaryEnds.isTraceFree_of_contrR_delta2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isTraceFree_of_contrR_delta2
/--
info: 'StationaryEnds.exists_eq_deltaLift_of_stfProj_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_eq_deltaLift_of_stfProj_eq_zero
/--
info: 'StationaryEnds.wordPoly_vec_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_vec_e0
/--
info: 'StationaryEnds.mem_stf_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mem_stf_one
/--
info: 'StationaryEnds.isSymm_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isSymm_reindex
/--
info: 'StationaryEnds.mem_stf_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mem_stf_reindex
/--
info: 'StationaryEnds.eq_zero_of_stfMul_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_zero_of_stfMul_e0
/--
info: 'StationaryEnds.exists_orthogonal_to_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_orthogonal_to_e0
/--
info: 'StationaryEnds.rot_vecToTensor1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_vecToTensor1
/--
info: 'StationaryEnds.tprod_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_smul_left
/--
info: 'StationaryEnds.stfMul_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_smul_left
/--
info: 'StationaryEnds.rot_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_zero
/--
info: 'StationaryEnds.stfMul_vec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_vec_ne_zero
/--
info: 'StationaryEnds.centeringMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.centeringMap_injective
/--
info: 'StationaryEnds.unique_origin_centering_general_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.unique_origin_centering_general_rank
/--
info: 'StationaryEnds.unitTensor0_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.unitTensor0_ne_zero
/--
info: 'StationaryEnds.monopoleSeq_mem_stf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.monopoleSeq_mem_stf
/--
info: 'StationaryEnds.factorialClass_monopoleSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialClass_monopoleSeq
/--
info: 'StationaryEnds.exists_stf_factorialClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_stf_factorialClass
/--
info: 'StationaryEnds.exists_isSymm_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_isSymm_ne_zero
/--
info: 'StationaryEnds.exists_harmonicPotential_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_harmonicPotential_ne_zero
/--
info: 'StationaryEnds.exists_stf_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_stf_ne_zero
/--
info: 'StationaryEnds.exists_centering_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_centering_data
/-! ### `StationaryEnds/InnerContraction.lean` -/

/--
info: 'StationaryEnds.one_add_mul_ninv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.one_add_mul_ninv
/--
info: 'StationaryEnds.ninv_mul_one_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ninv_mul_one_add
/--
info: 'StationaryEnds.norm_ninv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_ninv_le
/--
info: 'StationaryEnds.ninv_sub_ninv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ninv_sub_ninv
/--
info: 'StationaryEnds.norm_ninv_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_ninv_le_two
/--
info: 'StationaryEnds.norm_ninv_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_ninv_sub_le
/--
info: 'StationaryEnds.ninv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ninv_zero
/--
info: 'StationaryEnds.map_ninv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.map_ninv
/--
info: 'StationaryEnds.mat_entry_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mat_entry_le
/--
info: 'StationaryEnds.mat_row_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mat_row_le
/--
info: 'StationaryEnds.mat_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mat_norm_le
/--
info: 'StationaryEnds.mat_norm_le_three_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mat_norm_le_three_mul
/--
info: 'StationaryEnds.norm_mat_map_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_mat_map_le
/--
info: 'StationaryEnds.norm_vec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_vec_le
/--
info: 'StationaryEnds.norm_vecMulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_vecMulVec_le
/--
info: 'StationaryEnds.norm_dotProduct_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_dotProduct_le
/--
info: 'StationaryEnds.norm_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_trace_le
/--
info: 'StationaryEnds.norm_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_mulVec_le
/--
info: 'StationaryEnds.norm_smul_mat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_smul_mat_le
/--
info: 'StationaryEnds.norm_mul_le_one_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_mul_le_one_mul
/--
info: 'StationaryEnds.pow_le_pow_of_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pow_le_pow_of_le'
/--
info: 'StationaryEnds.Est.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.weaken
/--
info: 'StationaryEnds.Est.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.lower
/--
info: 'StationaryEnds.Est.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.const
/--
info: 'StationaryEnds.Est.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.add
/--
info: 'StationaryEnds.Est.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.neg
/--
info: 'StationaryEnds.Est.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.sub
/--
info: 'StationaryEnds.Est.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.sum
/--
info: 'StationaryEnds.Est.lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.lin
/--
info: 'StationaryEnds.Est.clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.clm
/--
info: 'StationaryEnds.Est.smul_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.smul_const
/--
info: 'StationaryEnds.Est.bilin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.bilin
/--
info: 'StationaryEnds.Est.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.mul
/--
info: 'StationaryEnds.Est.nInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.nInv
/--
info: 'StationaryEnds.Est.nInv_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.nInv_sub_one
/--
info: 'StationaryEnds.Est.one_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.one_add
/--
info: 'StationaryEnds.Est.U1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.U1
/--
info: 'StationaryEnds.Est.U2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.U2
/--
info: 'StationaryEnds.Est.Afst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.Afst
/--
info: 'StationaryEnds.Est.Zsnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.Zsnd
/--
info: 'StationaryEnds.Est.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.comp
/--
info: 'StationaryEnds.Est.smulM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.smulM
/--
info: 'StationaryEnds.Est.mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.mulVec
/--
info: 'StationaryEnds.Est.vecMulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.vecMulVec
/--
info: 'StationaryEnds.Est.dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.dot
/--
info: 'StationaryEnds.Est.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.trace
/--
info: 'StationaryEnds.Est.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.entry
/--
info: 'StationaryEnds.Est.matMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.matMap
/--
info: 'StationaryEnds.Est.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Est.prod
/--
info: 'StationaryEnds.norm_xcoord_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_xcoord_one
/--
info: 'StationaryEnds.norm_xv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_xv_le
/--
info: 'StationaryEnds.norm_XX_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_XX_le
/--
info: 'StationaryEnds.norm_E1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_E1_le
/--
info: 'StationaryEnds.norm_E2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_E2_le
/--
info: 'StationaryEnds.norm_dvec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_dvec_le
/--
info: 'StationaryEnds.dvec_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dvec_sub
/--
info: 'StationaryEnds.est_sE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_sE
/--
info: 'StationaryEnds.est_half_sE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_half_sE
/--
info: 'StationaryEnds.est_xv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_xv
/--
info: 'StationaryEnds.est_XX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_XX
/--
info: 'StationaryEnds.est_pM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_pM
/--
info: 'StationaryEnds.est_pI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_pI
/--
info: 'StationaryEnds.est_Ep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_Ep
/--
info: 'StationaryEnds.est_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_u
/--
info: 'StationaryEnds.est_dinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_dinv
/--
info: 'StationaryEnds.est_PiU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_PiU
/--
info: 'StationaryEnds.est_dvec₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_dvec₁
/--
info: 'StationaryEnds.est_dvec₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_dvec₂
/--
info: 'StationaryEnds.est_vv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_vv
/--
info: 'StationaryEnds.est_Hm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_Hm
/--
info: 'StationaryEnds.est_A2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_A2
/--
info: 'StationaryEnds.est_gG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_gG
/--
info: 'StationaryEnds.est_gm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_gm
/--
info: 'StationaryEnds.est_gi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_gi
/--
info: 'StationaryEnds.est_gi_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_gi_sub_one
/--
info: 'StationaryEnds.est_Kop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_Kop
/--
info: 'StationaryEnds.est_rhsA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_rhsA
/--
info: 'StationaryEnds.est_rhsZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_rhsZ
/--
info: 'StationaryEnds.est_Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_Phi
/--
info: 'StationaryEnds.XX_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XX_symm
/--
info: 'StationaryEnds.gG_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gG_symm
/--
info: 'StationaryEnds.gm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gm_symm
/--
info: 'StationaryEnds.ninv_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ninv_symm
/--
info: 'StationaryEnds.gi_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gi_symm
/--
info: 'StationaryEnds.Hm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Hm_symm
/--
info: 'StationaryEnds.Kop_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Kop_symm
/--
info: 'StationaryEnds.rhsA_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rhsA_symm
/--
info: 'StationaryEnds.Phi_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Phi_symm
/--
info: 'StationaryEnds.norm_transpose_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_transpose_le
/--
info: 'StationaryEnds.continuous_transpose_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_transpose_mat
/--
info: 'StationaryEnds.isClosed_innerSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isClosed_innerSet
/--
info: 'StationaryEnds.zero_mem_innerSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.zero_mem_innerSet
/--
info: 'StationaryEnds.InnerParams.est' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.InnerParams.est
/--
info: 'StationaryEnds.InnerParams.norm_gG_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.InnerParams.norm_gG_lt
/--
info: 'StationaryEnds.Phi_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Phi_mapsTo
/--
info: 'StationaryEnds.Phi_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Phi_lip
/--
info: 'StationaryEnds.Phi_contracting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Phi_contracting
/--
info: 'StationaryEnds.exists_innerFix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_innerFix
/--
info: 'StationaryEnds.innerFix_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.innerFix_unique
/--
info: 'StationaryEnds.innerFix_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.innerFix_lip
/--
info: 'StationaryEnds.delta0_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.delta0_pos
/--
info: 'StationaryEnds.innerParams_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.innerParams_of_le
/--
info: 'StationaryEnds.innerSet_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.innerSet_mono
/--
info: 'StationaryEnds.aFix_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.aFix_spec
/--
info: 'StationaryEnds.aFix_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.aFix_lip
/--
info: 'StationaryEnds.Ka0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Ka0_nonneg
/--
info: 'StationaryEnds.norm_aFix_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_aFix_le
/--
info: 'StationaryEnds.inc0_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inc0_one
/--
info: 'StationaryEnds.inc0_mat_one_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inc0_mat_one_apply
/--
info: 'StationaryEnds.lapX_sub_lapG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapX_sub_lapG
/--
info: 'StationaryEnds.calF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.calF_eq
/--
info: 'StationaryEnds.est_giEntry0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_giEntry0
/--
info: 'StationaryEnds.est_oneSubGi0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_oneSubGi0
/--
info: 'StationaryEnds.est_dG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_dG
/--
info: 'StationaryEnds.est_Gam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_Gam
/--
info: 'StationaryEnds.est_lapDefect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_lapDefect
/--
info: 'StationaryEnds.est_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_tau
/--
info: 'StationaryEnds.est_sig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_sig
/--
info: 'StationaryEnds.est_coefF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_coefF
/--
info: 'StationaryEnds.est_FFcomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_FFcomp
/--
info: 'StationaryEnds.est_FF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_FF
/--
info: 'StationaryEnds.calF_est' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.calF_est
/--
info: 'StationaryEnds.calF_outerBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.calF_outerBounds
/--
info: 'StationaryEnds.prescribed_moments_einsteinErnst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribed_moments_einsteinErnst
/--
info: 'StationaryEnds.radCoeffL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radCoeffL_apply
/--
info: 'StationaryEnds.radCoeffL_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radCoeffL_single
/--
info: 'StationaryEnds.radCoeffL_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radCoeffL_mul
/--
info: 'StationaryEnds.radCoeffL_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radCoeffL_one
/--
info: 'StationaryEnds.coeff_radJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_radJet
/--
info: 'StationaryEnds.coeff_radJet_eulerX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_radJet_eulerX
/--
info: 'StationaryEnds.coeff_radJet_eulerPlusInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_radJet_eulerPlusInv
/--
info: 'StationaryEnds.radJet_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radJet_incl
/--
info: 'StationaryEnds.radJet_xcoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radJet_xcoord
/--
info: 'StationaryEnds.radJet_sElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radJet_sElem
/--
info: 'StationaryEnds.hasSum_radJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasSum_radJet
/--
info: 'StationaryEnds.evalX_eq_zero_of_radJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_eq_zero_of_radJet
/--
info: 'StationaryEnds.Kop_eq_KopR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Kop_eq_KopR
/--
info: 'StationaryEnds.gm_eq_gmR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gm_eq_gmR
/--
info: 'StationaryEnds.rhsA_eq_rhsAR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rhsA_eq_rhsAR
/--
info: 'StationaryEnds.rhsZ_eq_rhsZR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rhsZ_eq_rhsZR
/--
info: 'StationaryEnds.map_KopR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.map_KopR
/--
info: 'StationaryEnds.map_gmR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.map_gmR
/--
info: 'StationaryEnds.map_rhsAR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.map_rhsAR
/--
info: 'StationaryEnds.map_rhsZR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.map_rhsZR
/--
info: 'StationaryEnds.KopR_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_mulVec
/--
info: 'StationaryEnds.gmR_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmR_mulVec
/--
info: 'StationaryEnds.radial_defect_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_defect_identity
/--
info: 'StationaryEnds.factoredW_quad_eqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factoredW_quad_eqR
/--
info: 'StationaryEnds.radial_metric_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_metric_identity
/--
info: 'StationaryEnds.coeff_mulVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_mulVec_eq_zero
/--
info: 'StationaryEnds.defect_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.defect_eq_zero
/--
info: 'StationaryEnds.evalX_xcoord_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalX_xcoord_one
/--
info: 'StationaryEnds.radJet_xv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radJet_xv
/--
info: 'StationaryEnds.radJet_xv_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radJet_xv_dot
/--
info: 'StationaryEnds.coeff_radJet_E1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_radJet_E1
/--
info: 'StationaryEnds.coeff_radJet_E2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_radJet_E2
/--
info: 'StationaryEnds.coeff_mulVec_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_mulVec_const
/--
info: 'StationaryEnds.radJet_constraint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radJet_constraint
/--
info: 'StationaryEnds.gi_mul_gm_aFix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gi_mul_gm_aFix
/--
info: 'StationaryEnds.aFix_constraint_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.aFix_constraint_eval
/--
info: 'StationaryEnds.gFix_radial_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gFix_radial_eval
/--
info: 'StationaryEnds.coeff_C_X2_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_C_X2_mul
/--
info: 'StationaryEnds.radJet_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radJet_metric
/--
info: 'StationaryEnds.radial_metric_eq_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_metric_eq_eval
/--
info: 'StationaryEnds.innerParams_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.innerParams_witness
/--
info: 'StationaryEnds.est_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est_witness
/--
info: 'StationaryEnds.est1_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.est1_witness
/--
info: 'StationaryEnds.innerFix_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.innerFix_witness
/--
info: 'StationaryEnds.constraint_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.constraint_witness
/-! ### `StationaryEnds/Inversion.lean` -/

/--
info: 'StationaryEnds.m4_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.m4_inversion
/--
info: 'StationaryEnds.m4_dw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.m4_dw
/--
info: 'StationaryEnds.kerrU_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerrU_pos
/--
info: 'StationaryEnds.kerrU_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerrU_hasDerivAt
/--
info: 'StationaryEnds.sqrtU_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrtU_hasDerivAt
/--
info: 'StationaryEnds.kerrF_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerrF_hasDerivAt
/--
info: 'StationaryEnds.kerrFw_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerrFw_hasDerivAt
/--
info: 'StationaryEnds.kerr_ray_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_ray_ricci
/-! ### `StationaryEnds/Normalization.lean` -/

/--
info: 'StationaryEnds.hansenSeq_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hansenSeq_succ
/--
info: 'StationaryEnds.hansenSeq_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hansenSeq_linear
/--
info: 'StationaryEnds.hansenSeq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hansenSeq_zero
/--
info: 'StationaryEnds.hansenSeq_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hansenSeq_neg
/--
info: 'StationaryEnds.factorialBound_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialBound_scale
/--
info: 'StationaryEnds.factorialBound_scale_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialBound_scale_iff
/--
info: 'StationaryEnds.factorialClass_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialClass_isometry
/--
info: 'StationaryEnds.factorial_rescale_leaves_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorial_rescale_leaves_class
/--
info: 'StationaryEnds.rot_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_apply
/--
info: 'StationaryEnds.rot_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_kernel
/--
info: 'StationaryEnds.rot_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_inner
/--
info: 'StationaryEnds.norm_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_rot
/--
info: 'StationaryEnds.factorialClass_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialClass_rot
/--
info: 'StationaryEnds.rot_tprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_tprod
/--
info: 'StationaryEnds.rot_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_adjoint
/--
info: 'StationaryEnds.rot_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_isSymm
/--
info: 'StationaryEnds.rot_isTraceFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_isTraceFree
/--
info: 'StationaryEnds.rot_mem_stf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_mem_stf
/--
info: 'StationaryEnds.rot_stfProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_stfProj
/--
info: 'StationaryEnds.rot_stfMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rot_stfMul
/--
info: 'StationaryEnds.abs_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_le_norm
/--
info: 'StationaryEnds.norm_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_le_of_abs_le
/--
info: 'StationaryEnds.hs_max_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hs_max_equiv
/-! ### `StationaryEnds/NullDataBijection.lean` -/

/--
info: 'StationaryEnds.mul_natCast_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mul_natCast_succ
/--
info: 'StationaryEnds.formal_ivp_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.formal_ivp_unique
/--
info: 'StationaryEnds.derivative_integPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.derivative_integPS
/--
info: 'StationaryEnds.coeff_zero_integPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_zero_integPS
/--
info: 'StationaryEnds.eq_integPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_integPS
/--
info: 'StationaryEnds.ivpSol_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ivpSol_spec
/--
info: 'StationaryEnds.mul_invPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mul_invPS
/--
info: 'StationaryEnds.cinv_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.cinv_spec
/--
info: 'StationaryEnds.eq_cinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_cinv
/--
info: 'StationaryEnds.subst_X_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.subst_X_self
/--
info: 'StationaryEnds.coeff_zero_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_zero_subst
/--
info: 'StationaryEnds.coeff_one_subst_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_one_subst_eq_zero
/--
info: 'StationaryEnds.subst_one'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.subst_one'
/--
info: 'StationaryEnds.formal_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.formal_forward
/--
info: 'StationaryEnds.formal_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.formal_backward
/--
info: 'StationaryEnds.isUnit_coeff_one_integPS_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isUnit_coeff_one_integPS_sq
/--
info: 'StationaryEnds.constantCoeff_integPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.constantCoeff_integPS
/--
info: 'StationaryEnds.coeff_zero_invPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_zero_invPS
/--
info: 'StationaryEnds.nullBwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.nullBwd_spec
/--
info: 'StationaryEnds.nullBwd_nullFwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.nullBwd_nullFwd
/--
info: 'StationaryEnds.nullFwd_nullBwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.nullFwd_nullBwd
/--
info: 'StationaryEnds.SeriesL1.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.ext
/--
info: 'StationaryEnds.SeriesL1.sc_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_add
/--
info: 'StationaryEnds.SeriesL1.sc_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_sub
/--
info: 'StationaryEnds.SeriesL1.sc_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_neg
/--
info: 'StationaryEnds.SeriesL1.sc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_zero
/--
info: 'StationaryEnds.SeriesL1.sc_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_smul
/--
info: 'StationaryEnds.SeriesL1.summable_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.summable_norm
/--
info: 'StationaryEnds.SeriesL1.norm_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_eq_tsum
/--
info: 'StationaryEnds.SeriesL1.norm_sc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_sc_le
/--
info: 'StationaryEnds.SeriesL1.sc_mk'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_mk'
/--
info: 'StationaryEnds.SeriesL1.norm_mk'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_mk'
/--
info: 'StationaryEnds.SeriesL1.summable_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.summable_cauchy
/--
info: 'StationaryEnds.SeriesL1.sc_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_mul
/--
info: 'StationaryEnds.SeriesL1.summable_oneSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.summable_oneSeq
/--
info: 'StationaryEnds.SeriesL1.sc_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_one
/--
info: 'StationaryEnds.SeriesL1.toPS_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.toPS_injective
/--
info: 'StationaryEnds.SeriesL1.toPS_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.toPS_mul
/--
info: 'StationaryEnds.SeriesL1.toPS_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.toPS_one
/--
info: 'StationaryEnds.SeriesL1.toPS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.toPS_add
/--
info: 'StationaryEnds.SeriesL1.toPS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.toPS_zero
/--
info: 'StationaryEnds.SeriesL1.toPS_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.toPS_smul
/--
info: 'StationaryEnds.SeriesL1.norm_mul_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_mul_le'
/--
info: 'StationaryEnds.SeriesL1.norm_one'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_one'
/--
info: 'StationaryEnds.SeriesL1.sc_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_algebraMap
/--
info: 'StationaryEnds.SeriesL1.sc_eq_smul_cf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_eq_smul_cf
/--
info: 'StationaryEnds.SeriesL1.cf_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_add
/--
info: 'StationaryEnds.SeriesL1.cf_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_sub
/--
info: 'StationaryEnds.SeriesL1.cf_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_neg
/--
info: 'StationaryEnds.SeriesL1.cf_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_zero
/--
info: 'StationaryEnds.SeriesL1.cf_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_smul
/--
info: 'StationaryEnds.SeriesL1.cf_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_one
/--
info: 'StationaryEnds.SeriesL1.cf_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_mul
/--
info: 'StationaryEnds.SeriesL1.coeff_coeffPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeff_coeffPS
/--
info: 'StationaryEnds.SeriesL1.coeffPS_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_smul
/--
info: 'StationaryEnds.SeriesL1.coeffPS_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_injective
/--
info: 'StationaryEnds.SeriesL1.norm_cf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_cf_le
/--
info: 'StationaryEnds.SeriesL1.norm_jet_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_jet_le
/--
info: 'StationaryEnds.SeriesL1.norm_jetSeq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_jetSeq_le
/--
info: 'StationaryEnds.SeriesL1.summable_jetSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.summable_jetSeq
/--
info: 'StationaryEnds.SeriesL1.cf_ofJets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_ofJets
/--
info: 'StationaryEnds.SeriesL1.jet_ofJets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.jet_ofJets
/--
info: 'StationaryEnds.SeriesL1.norm_ofJets_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_ofJets_le
/--
info: 'StationaryEnds.SeriesL1.factClass_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.factClass_iff
/--
info: 'StationaryEnds.SeriesL1.norm_integSeq_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_integSeq_succ_le
/--
info: 'StationaryEnds.SeriesL1.summable_integSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.summable_integSeq
/--
info: 'StationaryEnds.SeriesL1.norm_integ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_integ_le
/--
info: 'StationaryEnds.SeriesL1.sc_integS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.sc_integS
/--
info: 'StationaryEnds.SeriesL1.norm_integS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_integS_le
/--
info: 'StationaryEnds.SeriesL1.cf_integS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_integS_zero
/--
info: 'StationaryEnds.SeriesL1.cf_integS_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_integS_succ
/--
info: 'StationaryEnds.SeriesL1.derivative_coeffPS_integS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.derivative_coeffPS_integS
/--
info: 'StationaryEnds.SeriesL1.constantCoeff_coeffPS_integS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.constantCoeff_coeffPS_integS
/--
info: 'StationaryEnds.SeriesL1.norm_derivSeq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_derivSeq_le
/--
info: 'StationaryEnds.SeriesL1.summable_derivSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.summable_derivSeq
/--
info: 'StationaryEnds.SeriesL1.norm_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_deriv_le
/--
info: 'StationaryEnds.SeriesL1.norm_derivS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_derivS_le
/--
info: 'StationaryEnds.SeriesL1.cf_derivS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_derivS
/--
info: 'StationaryEnds.SeriesL1.coeffPS_derivS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_derivS
/--
info: 'StationaryEnds.SeriesL1.coeffPS_derivS_integS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_derivS_integS
/--
info: 'StationaryEnds.SeriesL1.norm_integS_integS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_integS_integS_le
/--
info: 'StationaryEnds.SeriesL1.norm_volt_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_volt_sub_le
/--
info: 'StationaryEnds.SeriesL1.volt_contracting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.volt_contracting
/--
info: 'StationaryEnds.SeriesL1.voltFix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.voltFix_eq
/--
info: 'StationaryEnds.SeriesL1.voltFix_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.voltFix_unique
/--
info: 'StationaryEnds.SeriesL1.voltFix_ode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.voltFix_ode
/--
info: 'StationaryEnds.SeriesL1.voltFix_eq_of_formal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.voltFix_eq_of_formal
/--
info: 'StationaryEnds.SeriesL1.norm_voltFix_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_voltFix_le
/--
info: 'StationaryEnds.SeriesL1.norm_voltFix_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_voltFix_sub_one_le
/--
info: 'StationaryEnds.SeriesL1.norm_voltFix_sub_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_voltFix_sub_one_lt
/--
info: 'StationaryEnds.SeriesL1.voltFix_mul_voltInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.voltFix_mul_voltInv
/--
info: 'StationaryEnds.SeriesL1.norm_voltInv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_voltInv_le
/--
info: 'StationaryEnds.SeriesL1.voltW_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.voltW_spec
/--
info: 'StationaryEnds.SeriesL1.norm_voltW_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_voltW_le
/--
info: 'StationaryEnds.SeriesL1.norm_restrSeq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_restrSeq_le
/--
info: 'StationaryEnds.SeriesL1.norm_restrS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_restrS_le
/--
info: 'StationaryEnds.SeriesL1.cf_restrS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_restrS
/--
info: 'StationaryEnds.SeriesL1.coeffPS_restrS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_restrS
/--
info: 'StationaryEnds.SeriesL1.toPS_constS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.toPS_constS
/--
info: 'StationaryEnds.SeriesL1.coeffPS_constS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_constS
/--
info: 'StationaryEnds.SeriesL1.constS_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.constS_mul
/--
info: 'StationaryEnds.SeriesL1.constS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.constS_add
/--
info: 'StationaryEnds.SeriesL1.constS_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.constS_one
/--
info: 'StationaryEnds.SeriesL1.constS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.constS_zero
/--
info: 'StationaryEnds.SeriesL1.norm_constS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_constS
/--
info: 'StationaryEnds.SeriesL1.cf_constS_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_constS_mul
/--
info: 'StationaryEnds.SeriesL1.cfL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cfL_apply
/--
info: 'StationaryEnds.SeriesL1.cf_idS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_idS
/--
info: 'StationaryEnds.SeriesL1.coeffPS_idS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_idS
/--
info: 'StationaryEnds.SeriesL1.norm_cf_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_cf_mul_pow
/--
info: 'StationaryEnds.SeriesL1.compS_idS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.compS_idS
/--
info: 'StationaryEnds.SeriesL1.cf_pow_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_pow_zero
/--
info: 'StationaryEnds.SeriesL1.cf_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_pow_eq_zero
/--
info: 'StationaryEnds.SeriesL1.norm_idS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_idS
/--
info: 'StationaryEnds.SeriesL1.norm_compTerm_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_compTerm_le'
/--
info: 'StationaryEnds.SeriesL1.norm_compTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_compTerm_le
/--
info: 'StationaryEnds.SeriesL1.summable_compTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.summable_compTerm
/--
info: 'StationaryEnds.SeriesL1.norm_compS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_compS_le
/--
info: 'StationaryEnds.SeriesL1.compS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.compS_add
/--
info: 'StationaryEnds.SeriesL1.compS_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.compS_mul
/--
info: 'StationaryEnds.SeriesL1.cf_compS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_compS
/--
info: 'StationaryEnds.SeriesL1.coeffPS_compS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_compS
/--
info: 'StationaryEnds.SeriesL1.norm_pow_succ_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_pow_succ_sub_le
/--
info: 'StationaryEnds.SeriesL1.isClosed_invSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.isClosed_invSet
/--
info: 'StationaryEnds.SeriesL1.cf_sub_idS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_sub_idS_zero
/--
info: 'StationaryEnds.SeriesL1.cf_sub_idS_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_sub_idS_one
/--
info: 'StationaryEnds.SeriesL1.norm_compS_sub_idS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_compS_sub_idS_le
/--
info: 'StationaryEnds.SeriesL1.invT_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.invT_mapsTo
/--
info: 'StationaryEnds.SeriesL1.invT_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.invT_lip
/--
info: 'StationaryEnds.SeriesL1.invT_contracting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.invT_contracting
/--
info: 'StationaryEnds.SeriesL1.exists_compInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.exists_compInv
/--
info: 'StationaryEnds.SeriesL1.coeffPS_compInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_compInv
/--
info: 'StationaryEnds.SeriesL1.cf_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_mul_zero
/--
info: 'StationaryEnds.SeriesL1.norm_sq_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.norm_sq_sub_one_le
/--
info: 'StationaryEnds.SeriesL1.coeffPS_ninv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_ninv
/--
info: 'StationaryEnds.SeriesL1.nullFwd_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.nullFwd_converges
/--
info: 'StationaryEnds.SeriesL1.nullBwd_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.nullBwd_converges
/--
info: 'StationaryEnds.SeriesL1.factClass_psJet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.factClass_psJet_iff
/--
info: 'StationaryEnds.SeriesL1.coeffPS_ofJets_psJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_ofJets_psJet
/--
info: 'StationaryEnds.SeriesL1.exists_series_near_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.exists_series_near_one
/--
info: 'StationaryEnds.SeriesL1.exists_series_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.exists_series_small
/--
info: 'StationaryEnds.SeriesL1.prop_null_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.prop_null_bijection
/--
info: 'StationaryEnds.SeriesL1.nullF_factClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.nullF_factClass
/--
info: 'StationaryEnds.SeriesL1.seriesL1_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.seriesL1_witness
/--
info: 'StationaryEnds.SeriesL1.invData_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.invData_witness
/--
info: 'StationaryEnds.SeriesL1.volterra_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.volterra_witness
/--
info: 'StationaryEnds.SeriesL1.factClass_psJet_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.factClass_psJet_C
/--
info: 'StationaryEnds.SeriesL1.prop_null_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.prop_null_witness
/-! ### `StationaryEnds/NullDataConvergence.lean` -/

/--
info: 'StationaryEnds.norm_tsum_add_norm_tsum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_tsum_add_norm_tsum_le
/--
info: 'StationaryEnds.norm_smul_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_smul_mul_pow_le
/--
info: 'StationaryEnds.x0_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.x0_bounds
/--
info: 'StationaryEnds.Lw_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Lw_le
/--
info: 'StationaryEnds.norm_egf_term_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_egf_term_le
/--
info: 'StationaryEnds.summable_egf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_egf
/--
info: 'StationaryEnds.norm_egf_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_egf_add_le
/--
info: 'StationaryEnds.norm_M_sub_one_add_norm_J_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_M_sub_one_add_norm_J_le
/--
info: 'StationaryEnds.norm_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_two_mul_le
/--
info: 'StationaryEnds.norm_egf_zero_M_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_egf_zero_M_le
/--
info: 'StationaryEnds.norm_egf_one_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_egf_one_add_le
/--
info: 'StationaryEnds.norm_egf_two_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_egf_two_add_le
/--
info: 'StationaryEnds.norm_nullF_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_nullF_sub_one_le
/--
info: 'StationaryEnds.norm_nullF_sq_sub_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_nullF_sq_sub_one_lt
/--
info: 'StationaryEnds.norm_nullF1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_nullF1_le
/--
info: 'StationaryEnds.norm_nullF2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_nullF2_le
/--
info: 'StationaryEnds.nullF_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.nullF_inverse
/--
info: 'StationaryEnds.null_majorants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.null_majorants
/--
info: 'StationaryEnds.lipschitz_id_sub_of_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lipschitz_id_sub_of_hasFDerivAt
/--
info: 'StationaryEnds.compositional_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.compositional_inverse
/--
info: 'StationaryEnds.null_compositional_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.null_compositional_inverse
/--
info: 'StationaryEnds.exists_compositional_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_compositional_witness
/--
info: 'StationaryEnds.null_low_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.null_low_order
/--
info: 'StationaryEnds.exists_nullMomentData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_nullMomentData
/--
info: 'StationaryEnds.null_compositional_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.null_compositional_witness
/--
info: 'StationaryEnds.one_add_X_sq_mul_pythU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.one_add_X_sq_mul_pythU
/--
info: 'StationaryEnds.constantCoeff_pythU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.constantCoeff_pythU
/--
info: 'StationaryEnds.derivative_pythU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.derivative_pythU
/--
info: 'StationaryEnds.null_low_order_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.null_low_order_witness
/--
info: 'StationaryEnds.axialSTF_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.axialSTF_mem
/--
info: 'StationaryEnds.norm_basisT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_basisT_eq
/--
info: 'StationaryEnds.norm_axialSTF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_axialSTF_le
/--
info: 'StationaryEnds.axialSTF_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.axialSTF_zero
/--
info: 'StationaryEnds.axialSTF_one_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.axialSTF_one_ne_zero
/--
info: 'StationaryEnds.abs_kerrRe_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_kerrRe_le
/--
info: 'StationaryEnds.abs_kerrIm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_kerrIm_le
/--
info: 'StationaryEnds.abs_kerrRe_add_abs_kerrIm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_kerrRe_add_abs_kerrIm_le
/--
info: 'StationaryEnds.doubleFactorial_odd_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.doubleFactorial_odd_succ
/--
info: 'StationaryEnds.doubleFactorial_odd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.doubleFactorial_odd_le
/--
info: 'StationaryEnds.kerr_mem_stf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_mem_stf
/--
info: 'StationaryEnds.norm_kerr_coeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_kerr_coeff_le
/--
info: 'StationaryEnds.factorialClass_kerr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialClass_kerr
/--
info: 'StationaryEnds.kerr_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_centered
/--
info: 'StationaryEnds.kerr_nullMomentData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_nullMomentData
/--
info: 'StationaryEnds.stfMul_axialSTF_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_axialSTF_one
/--
info: 'StationaryEnds.stfMul_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_smul_right
/--
info: 'StationaryEnds.kerr_Psi2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_Psi2
/-! ### `StationaryEnds/NutObstruction.lean` -/

/--
info: 'StationaryEnds.sv_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sv_apply_zero
/--
info: 'StationaryEnds.sv_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sv_apply_one
/--
info: 'StationaryEnds.sv_apply_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sv_apply_two
/--
info: 'StationaryEnds.sv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sv_eq
/--
info: 'StationaryEnds.sv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sv_zero
/--
info: 'StationaryEnds.hasDerivAt_sv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_sv
/--
info: 'StationaryEnds.continuous_sv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_sv
/--
info: 'StationaryEnds.norm_sv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sv
/--
info: 'StationaryEnds.hasDerivAt_sph_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_sph_theta
/--
info: 'StationaryEnds.hasDerivAt_sph_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_sph_phi
/--
info: 'StationaryEnds.hasDerivAt_sphT_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_sphT_phi
/--
info: 'StationaryEnds.hasDerivAt_sphP_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_sphP_theta
/--
info: 'StationaryEnds.continuous_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_sph
/--
info: 'StationaryEnds.continuous_sphT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_sphT
/--
info: 'StationaryEnds.continuous_sphP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_sphP
/--
info: 'StationaryEnds.continuous_sphTP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_sphTP
/--
info: 'StationaryEnds.norm_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sph
/--
info: 'StationaryEnds.norm_sphT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sphT
/--
info: 'StationaryEnds.norm_sphP_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sphP_le
/--
info: 'StationaryEnds.sphP_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sphP_zero
/--
info: 'StationaryEnds.sphP_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sphP_pi
/--
info: 'StationaryEnds.sph_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sph_two_pi
/--
info: 'StationaryEnds.sphT_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sphT_two_pi
/--
info: 'StationaryEnds.triple_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.triple_sph
/--
info: 'StationaryEnds.tripleL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tripleL_apply
/--
info: 'StationaryEnds.monopoleForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.monopoleForm_apply
/--
info: 'StationaryEnds.monopole_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.monopole_flux
/--
info: 'StationaryEnds.sph_mem_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sph_mem_exterior
/--
info: 'StationaryEnds.flux_integrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flux_integrand_eq
/--
info: 'StationaryEnds.fluxG_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.fluxG_eq
/--
info: 'StationaryEnds.hasFDerivAt_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_sph
/--
info: 'StationaryEnds.continuous_alpha_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_alpha_sph
/--
info: 'StationaryEnds.continuous_fderiv_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_fderiv_sph
/--
info: 'StationaryEnds.continuous_fluxD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_fluxD
/--
info: 'StationaryEnds.continuous_fluxH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_fluxH
/--
info: 'StationaryEnds.continuous_fluxG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_fluxG
/--
info: 'StationaryEnds.hasDerivAt_fluxD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_fluxD
/--
info: 'StationaryEnds.hasDerivAt_fluxH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_fluxH
/--
info: 'StationaryEnds.integral_fluxH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.integral_fluxH
/--
info: 'StationaryEnds.integral_fluxD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.integral_fluxD
/--
info: 'StationaryEnds.flux_eq_zero_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flux_eq_zero_of_exact
/--
info: 'StationaryEnds.nut_flux_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.nut_flux_obstruction
/--
info: 'StationaryEnds.nut_obstruction_monopole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.nut_obstruction_monopole
/-! ### `StationaryEnds/OrbitConservation.lean` -/

/--
info: 'StationaryEnds.hasFDerivAt_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_pd
/--
info: 'StationaryEnds.pd_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_pd
/--
info: 'StationaryEnds.fderiv_bil_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.fderiv_bil_apply
/--
info: 'StationaryEnds.differentiableAt_fderiv_of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiableAt_fderiv_of_contDiffAt
/--
info: 'StationaryEnds.flat_divergence_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flat_divergence_identity
/--
info: 'StationaryEnds.hyperboloid_tangent_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hyperboloid_tangent_trace
/--
info: 'StationaryEnds.hyperboloid_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hyperboloid_identity
/--
info: 'StationaryEnds.flat_conservation_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flat_conservation_law
/--
info: 'StationaryEnds.flatLap_clm_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flatLap_clm_comp
/--
info: 'StationaryEnds.component_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.component_equation
/--
info: 'StationaryEnds.minkowski21L_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.minkowski21L_apply
/--
info: 'StationaryEnds.minkowski21L_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.minkowski21L_symm
/--
info: 'StationaryEnds.minkowski21_flat_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.minkowski21_flat_point
/-! ### `StationaryEnds/OrbitEquations.lean` -/

/--
info: 'StationaryEnds.trace_mul_vecMulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.trace_mul_vecMulVec
/--
info: 'StationaryEnds.KopR_mulVec_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_mulVec_radial
/--
info: 'StationaryEnds.trace_KopR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.trace_KopR
/--
info: 'StationaryEnds.dotProduct_mulVec_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dotProduct_mulVec_add
/--
info: 'StationaryEnds.KopR_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_add
/--
info: 'StationaryEnds.KopR_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_smul
/--
info: 'StationaryEnds.KopR_xx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_xx
/--
info: 'StationaryEnds.KopR_xv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_xv
/--
info: 'StationaryEnds.KopR_radialT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_radialT
/--
info: 'StationaryEnds.trace_radialT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.trace_radialT
/--
info: 'StationaryEnds.KopR_conformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_conformal
/--
info: 'StationaryEnds.KopR_eq_zero_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_eq_zero_decomp
/--
info: 'StationaryEnds.KopR_eq_zero_angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_eq_zero_angular
/--
info: 'StationaryEnds.KopR_angular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_angular
/--
info: 'StationaryEnds.KopR_radialT_mod_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_radialT_mod_s
/--
info: 'StationaryEnds.radial_product_mod_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_product_mod_s
/--
info: 'StationaryEnds.trace_radial_mod_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.trace_radial_mod_s
/--
info: 'StationaryEnds.radial_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_closure
/--
info: 'StationaryEnds.rays_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rays_closure
/--
info: 'StationaryEnds.minkowski_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.minkowski_tangent
/--
info: 'StationaryEnds.ernst_stress_along_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernst_stress_along_curve
/--
info: 'StationaryEnds.curvSpan_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.curvSpan_stable
/--
info: 'StationaryEnds.hansenSeq_sub_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hansenSeq_sub_mem
/--
info: 'StationaryEnds.hansen_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hansen_collapse
/--
info: 'StationaryEnds.stfProj_jetAtZero_add_sDivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_jetAtZero_add_sDivisible
/--
info: 'StationaryEnds.eRad_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eRad_dot
/--
info: 'StationaryEnds.radial_gauge_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radial_gauge_witness
/--
info: 'StationaryEnds.KopR_eq_zero_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.KopR_eq_zero_witness
/--
info: 'StationaryEnds.rays_closure_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rays_closure_witness
/--
info: 'StationaryEnds.minkowski_tangent_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.minkowski_tangent_witness
/--
info: 'StationaryEnds.hansen_collapse_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hansen_collapse_witness
/--
info: 'StationaryEnds.sDivisible_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sDivisible_witness
/-! ### `StationaryEnds/PhysicalCompleteness.lean` -/

/--
info: 'StationaryEnds.rampF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_nonneg
/--
info: 'StationaryEnds.rampF_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_eq_sqrt
/--
info: 'StationaryEnds.rampF_half_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_half_left
/--
info: 'StationaryEnds.rampF_at_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_at_left
/--
info: 'StationaryEnds.rampF_at_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_at_right
/--
info: 'StationaryEnds.rampF_two_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_two_mul_right
/--
info: 'StationaryEnds.left_ramp_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.left_ramp_energy
/--
info: 'StationaryEnds.right_ramp_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.right_ramp_energy
/--
info: 'StationaryEnds.middle_energy_antideriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.middle_energy_antideriv
/--
info: 'StationaryEnds.total_ramp_dirichlet_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.total_ramp_dirichlet_budget
/--
info: 'StationaryEnds.sqrt_budget_le_half_add_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrt_budget_le_half_add_three
/--
info: 'StationaryEnds.lapse_log_oscillation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lapse_log_oscillation_bound
/--
info: 'StationaryEnds.q_density_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.q_density_upper_bound
/--
info: 'StationaryEnds.general_p_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.general_p_density_bound
/--
info: 'StationaryEnds.q_antideriv_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.q_antideriv_hasDerivAt
/--
info: 'StationaryEnds.q_length_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.q_length_uniform_bound
/--
info: 'StationaryEnds.gamma_completeness_of_q_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gamma_completeness_of_q_completeness
/--
info: 'StationaryEnds.exponent_two_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exponent_two_unbounded
/--
info: 'StationaryEnds.rampF_eq_zero_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_eq_zero_of_le_half
/--
info: 'StationaryEnds.rampF_eq_zero_of_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_eq_zero_of_two_mul_le
/--
info: 'StationaryEnds.rampF_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_continuous
/--
info: 'StationaryEnds.rampF_dirichlet_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rampF_dirichlet_integral
/--
info: 'StationaryEnds.q_length_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.q_length_integral_le
/--
info: 'StationaryEnds.q_length_integral_uniform_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.q_length_integral_uniform_le
/--
info: 'StationaryEnds.subcritical_weight_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.subcritical_weight_integral_le
/--
info: 'StationaryEnds.borderline_majorant_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.borderline_majorant_integral
/--
info: 'StationaryEnds.borderline_majorant_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.borderline_majorant_unbounded
/-! ### `StationaryEnds/QuotientBanach.lean` -/

/--
info: 'StationaryEnds.snd_le_qDeg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.snd_le_qDeg
/--
info: 'StationaryEnds.two_snd_le_qDeg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.two_snd_le_qDeg
/--
info: 'StationaryEnds.idxWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.idxWeight_pos
/--
info: 'StationaryEnds.qDeg_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.qDeg_add
/--
info: 'StationaryEnds.qDeg_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.qDeg_zero
/--
info: 'StationaryEnds.idxWeight_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.idxWeight_zero
/--
info: 'StationaryEnds.idxWeight_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.idxWeight_add_le
/--
info: 'StationaryEnds.idxWeight_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.idxWeight_mono
/--
info: 'StationaryEnds.XSpace.toLp_ofLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.toLp_ofLp
/--
info: 'StationaryEnds.XSpace.toLp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.toLp_add
/--
info: 'StationaryEnds.XSpace.toLp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.toLp_smul
/--
info: 'StationaryEnds.XSpace.norm_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_toLp
/--
info: 'StationaryEnds.XSpace.toLp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.toLp_apply
/--
info: 'StationaryEnds.XSpace.coeff_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_add
/--
info: 'StationaryEnds.XSpace.coeff_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_smul
/--
info: 'StationaryEnds.XSpace.coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_zero
/--
info: 'StationaryEnds.XSpace.coeff_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_neg
/--
info: 'StationaryEnds.XSpace.coeff_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_sub
/--
info: 'StationaryEnds.XSpace.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.ext
/--
info: 'StationaryEnds.XSpace.norm_eq_tsum_lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_eq_tsum_lp
/--
info: 'StationaryEnds.XSpace.summable_abs_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.summable_abs_toLp
/--
info: 'StationaryEnds.XSpace.abs_toLp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.abs_toLp_eq
/--
info: 'StationaryEnds.XSpace.summable_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.summable_coeff
/--
info: 'StationaryEnds.XSpace.norm_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_eq_tsum
/--
info: 'StationaryEnds.XSpace.abs_coeff_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.abs_coeff_mul_le
/--
info: 'StationaryEnds.XSpace.coeffL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeffL_apply
/--
info: 'StationaryEnds.XSpace.coeff_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_single
/--
info: 'StationaryEnds.XSpace.coeff_single_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_single_self
/--
info: 'StationaryEnds.XSpace.norm_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_single
/--
info: 'StationaryEnds.XSpace.single_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.single_add
/--
info: 'StationaryEnds.XSpace.single_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.single_smul
/--
info: 'StationaryEnds.XSpace.single_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.single_eq_smul
/--
info: 'StationaryEnds.XSpace.single_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.single_zero
/--
info: 'StationaryEnds.XSpace.hasSum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.hasSum_single
/--
info: 'StationaryEnds.XSpace.clm_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.clm_ext
/--
info: 'StationaryEnds.XSpace.summable_coeff_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.summable_coeff_smul
/--
info: 'StationaryEnds.XSpace.norm_tsum_coeff_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_tsum_coeff_smul_le
/--
info: 'StationaryEnds.XSpace.colOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.colOp_apply
/--
info: 'StationaryEnds.XSpace.colOp_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.colOp_single
/--
info: 'StationaryEnds.XSpace.norm_colOp_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_colOp_apply_le
/--
info: 'StationaryEnds.XSpace.hasSum_colOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.hasSum_colOp
/--
info: 'StationaryEnds.XSpace.coeff_colOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_colOp
/--
info: 'StationaryEnds.XSpace.norm_single_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_single_add_le
/--
info: 'StationaryEnds.XSpace.shiftOp_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.shiftOp_single
/--
info: 'StationaryEnds.XSpace.norm_shiftOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_shiftOp_le
/--
info: 'StationaryEnds.XSpace.mulL_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mulL_single
/--
info: 'StationaryEnds.XSpace.mulL_single_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mulL_single_single
/--
info: 'StationaryEnds.XSpace.norm_mulL_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_mulL_apply_le
/--
info: 'StationaryEnds.XSpace.mulL_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mulL_comm
/--
info: 'StationaryEnds.XSpace.mulL_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mulL_assoc
/--
info: 'StationaryEnds.XSpace.mulL_one_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mulL_one_left
/--
info: 'StationaryEnds.XSpace.mul_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mul_def
/--
info: 'StationaryEnds.XSpace.one_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.one_def
/--
info: 'StationaryEnds.XSpace.single_mul_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.single_mul_single
/--
info: 'StationaryEnds.XSpace.norm_mul_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_mul_le'
/--
info: 'StationaryEnds.XSpace.norm_one'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_one'
/--
info: 'StationaryEnds.XSpace.norm_single_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_single_le_of_le
/--
info: 'StationaryEnds.XSpace.coeff_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_incl
/--
info: 'StationaryEnds.XSpace.norm_incl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_incl_le
/--
info: 'StationaryEnds.XSpace.mulS_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mulS_eq_mul
/--
info: 'StationaryEnds.XSpace.coeff_shiftOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_shiftOp
/--
info: 'StationaryEnds.XSpace.coeff_mulS_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_mulS_succ
/--
info: 'StationaryEnds.XSpace.coeff_mulS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_mulS_zero
/--
info: 'StationaryEnds.XSpace.norm_mulS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_mulS_le
/--
info: 'StationaryEnds.XSpace.isClosed_sDiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.isClosed_sDiv
/--
info: 'StationaryEnds.XSpace.isSDivisible_mulS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.isSDivisible_mulS
/--
info: 'StationaryEnds.XSpace.isSDivisible_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.isSDivisible_mul_left
/--
info: 'StationaryEnds.XSpace.isSDivisible_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.isSDivisible_mul_right
/--
info: 'StationaryEnds.XSpace.toX_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.toX_single
/--
info: 'StationaryEnds.XSpace.coeff_toX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_toX
/--
info: 'StationaryEnds.XSpace.fpoly_lhom_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.fpoly_lhom_ext
/--
info: 'StationaryEnds.XSpace.colOp_toX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.colOp_toX
/--
info: 'StationaryEnds.XSpace.qDeg_mk' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.qDeg_mk
/--
info: 'StationaryEnds.XSpace.le_xdeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.le_xdeg
/--
info: 'StationaryEnds.XSpace.sub_ue_apply_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.sub_ue_apply_self
/--
info: 'StationaryEnds.XSpace.add_ue_apply_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.add_ue_apply_self
/--
info: 'StationaryEnds.XSpace.sub_ue_add_ue' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.sub_ue_add_ue
/--
info: 'StationaryEnds.XSpace.add_ue_sub_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.add_ue_sub_ue
/--
info: 'StationaryEnds.XSpace.xdeg_sub_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.xdeg_sub_ue
/--
info: 'StationaryEnds.XSpace.xdeg_add_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.xdeg_add_ue
/--
info: 'StationaryEnds.XSpace.sum_apply_eq_xdeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.sum_apply_eq_xdeg
/--
info: 'StationaryEnds.XSpace.norm_dcol_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_dcol_le
/--
info: 'StationaryEnds.XSpace.norm_pderivX_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_pderivX_apply_le
/--
info: 'StationaryEnds.XSpace.norm_pderivX_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_pderivX_le
/--
info: 'StationaryEnds.XSpace.pderivX_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.pderivX_single
/--
info: 'StationaryEnds.XSpace.dF_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.dF_single
/--
info: 'StationaryEnds.XSpace.pderivX_toX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.pderivX_toX
/--
info: 'StationaryEnds.XSpace.lapX_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapX_apply
/--
info: 'StationaryEnds.XSpace.lapF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapF_apply
/--
info: 'StationaryEnds.XSpace.lapX_toX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapX_toX
/--
info: 'StationaryEnds.XSpace.norm_lapX_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_lapX_le
/--
info: 'StationaryEnds.XSpace.norm_eulerPlus_col_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_eulerPlus_col_le
/--
info: 'StationaryEnds.XSpace.coeff_eulerPlusInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_eulerPlusInv
/--
info: 'StationaryEnds.XSpace.eulerPlusInv_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.eulerPlusInv_solves
/--
info: 'StationaryEnds.XSpace.norm_eulerPlusInv_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_eulerPlusInv_apply_le
/--
info: 'StationaryEnds.XSpace.norm_eulerPlusInv_apply_le_of_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_eulerPlusInv_apply_le_of_deg
/--
info: 'StationaryEnds.XSpace.isSDivisible_eulerPlusInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.isSDivisible_eulerPlusInv
/--
info: 'StationaryEnds.XSpace.norm_eulerMinus_col_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_eulerMinus_col_le
/--
info: 'StationaryEnds.XSpace.coeff_eulerMinusOneInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_eulerMinusOneInv
/--
info: 'StationaryEnds.XSpace.norm_eulerMinusOneInv_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_eulerMinusOneInv_apply_le
/--
info: 'StationaryEnds.XSpace.eulerMinusOneInv_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.eulerMinusOneInv_solves
/--
info: 'StationaryEnds.XSpace.isSDivisible_eulerMinusOneInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.isSDivisible_eulerMinusOneInv
/--
info: 'StationaryEnds.XSpace.liftRatio_le_three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.liftRatio_le_three_quarters
/--
info: 'StationaryEnds.XSpace.monomial_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.monomial_cost
/--
info: 'StationaryEnds.XSpace.xdeg_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.xdeg_sub_two
/--
info: 'StationaryEnds.XSpace.monomial_cost_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.monomial_cost_two
/--
info: 'StationaryEnds.XSpace.radial_lift_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.radial_lift_cost
/--
info: 'StationaryEnds.XSpace.lapRedF_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapRedF_single
/--
info: 'StationaryEnds.XSpace.coeff_d_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_d_eq_zero
/--
info: 'StationaryEnds.XSpace.coeff_d_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_d_nonneg
/--
info: 'StationaryEnds.XSpace.norm_lapRedCol_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_lapRedCol_le
/--
info: 'StationaryEnds.XSpace.lapRed_toX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapRed_toX
/--
info: 'StationaryEnds.XSpace.liftDen_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.liftDen_pos
/--
info: 'StationaryEnds.XSpace.lapRedCol_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapRedCol_succ
/--
info: 'StationaryEnds.XSpace.lapRedF_liftAux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapRedF_liftAux
/--
info: 'StationaryEnds.XSpace.lapRedF_liftPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapRedF_liftPoly
/--
info: 'StationaryEnds.XSpace.liftAux_apply_of_snd_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.liftAux_apply_of_snd_eq_zero
/--
info: 'StationaryEnds.XSpace.lift_first_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lift_first_term
/--
info: 'StationaryEnds.XSpace.defect_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.defect_cost
/--
info: 'StationaryEnds.XSpace.norm_toX_liftAux_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_toX_liftAux_le
/--
info: 'StationaryEnds.XSpace.norm_toX_liftPoly_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_toX_liftPoly_le
/--
info: 'StationaryEnds.XSpace.lapInv_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapInv_single
/--
info: 'StationaryEnds.XSpace.norm_lapInv_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_lapInv_apply_le
/--
info: 'StationaryEnds.XSpace.liftPoly_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.liftPoly_zero
/--
info: 'StationaryEnds.XSpace.norm_lapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_lapInv
/--
info: 'StationaryEnds.XSpace.isSDivisible_lapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.isSDivisible_lapInv
/--
info: 'StationaryEnds.XSpace.lapRed_lapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapRed_lapInv
/--
info: 'StationaryEnds.XSpace.radS_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.radS_eq_sum
/--
info: 'StationaryEnds.XSpace.radS_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.radS_nonneg
/--
info: 'StationaryEnds.XSpace.radS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.radS_le
/--
info: 'StationaryEnds.XSpace.abs_prod_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.abs_prod_pow_le
/--
info: 'StationaryEnds.XSpace.abs_mono_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.abs_mono_le
/--
info: 'StationaryEnds.XSpace.inv_two_pow_le_idxWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.inv_two_pow_le_idxWeight
/--
info: 'StationaryEnds.XSpace.abs_mono_le_idxWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.abs_mono_le_idxWeight
/--
info: 'StationaryEnds.XSpace.summable_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.summable_evalX
/--
info: 'StationaryEnds.XSpace.abs_evalX_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.abs_evalX_le
/--
info: 'StationaryEnds.XSpace.evalL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalL_apply
/--
info: 'StationaryEnds.XSpace.evalX_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_add
/--
info: 'StationaryEnds.XSpace.evalX_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_smul
/--
info: 'StationaryEnds.XSpace.evalX_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_single
/--
info: 'StationaryEnds.XSpace.mono_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mono_zero
/--
info: 'StationaryEnds.XSpace.mono_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mono_add
/--
info: 'StationaryEnds.XSpace.evalX_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_one
/--
info: 'StationaryEnds.XSpace.evalX_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_mul
/--
info: 'StationaryEnds.XSpace.evalF_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalF_single
/--
info: 'StationaryEnds.XSpace.evalX_toX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_toX
/--
info: 'StationaryEnds.XSpace.mono_add_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mono_add_ue
/--
info: 'StationaryEnds.XSpace.mono_sub_ue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mono_sub_ue
/--
info: 'StationaryEnds.XSpace.sum_mono_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.sum_mono_add_two
/--
info: 'StationaryEnds.XSpace.evalF_dcol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalF_dcol
/--
info: 'StationaryEnds.XSpace.evalF_dF_dF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalF_dF_dF
/--
info: 'StationaryEnds.XSpace.evalF_lapF_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalF_lapF_single
/--
info: 'StationaryEnds.XSpace.evalX_lapX_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_lapX_eq
/--
info: 'StationaryEnds.XSpace.evalX_lapX_lapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_lapX_lapInv
/--
info: 'StationaryEnds.XSpace.mono_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mono_update
/--
info: 'StationaryEnds.XSpace.hasDerivAt_mono_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.hasDerivAt_mono_update
/--
info: 'StationaryEnds.XSpace.hasDerivAt_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.hasDerivAt_evalX
/--
info: 'StationaryEnds.XSpace.deriv_evalX_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.deriv_evalX_eq
/--
info: 'StationaryEnds.XSpace.deriv_deriv_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.deriv_deriv_evalX
/--
info: 'StationaryEnds.XSpace.laplacian_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.laplacian_evalX
/--
info: 'StationaryEnds.XSpace.laplacian_evalX_lapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.laplacian_evalX_lapInv
/--
info: 'StationaryEnds.XSpace.coeff_lapX_lapInv_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.coeff_lapX_lapInv_s
/--
info: 'StationaryEnds.XSpace.lapX_lapInv_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.lapX_lapInv_ne
/--
info: 'StationaryEnds.XSpace.mono_eq_zmono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mono_eq_zmono
/--
info: 'StationaryEnds.XSpace.prod_wordOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.prod_wordOf
/--
info: 'StationaryEnds.XSpace.wordML_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.wordML_apply
/--
info: 'StationaryEnds.XSpace.norm_proj_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_proj_le_one
/--
info: 'StationaryEnds.XSpace.norm_wordML_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_wordML_le
/--
info: 'StationaryEnds.XSpace.mem_gradeSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mem_gradeSet
/--
info: 'StationaryEnds.XSpace.powSeries_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.powSeries_apply
/--
info: 'StationaryEnds.XSpace.abs_zmono_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.abs_zmono_le
/--
info: 'StationaryEnds.XSpace.quarter_pow_le_idxWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.quarter_pow_le_idxWeight
/--
info: 'StationaryEnds.XSpace.summable_evalG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.summable_evalG
/--
info: 'StationaryEnds.XSpace.le_radius_powSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.le_radius_powSeries
/--
info: 'StationaryEnds.XSpace.hasSum_powSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.hasSum_powSeries
/--
info: 'StationaryEnds.XSpace.mem_eball_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.mem_eball_quarter
/--
info: 'StationaryEnds.XSpace.hasFPowerSeriesOnBall_evalG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.hasFPowerSeriesOnBall_evalG
/--
info: 'StationaryEnds.XSpace.analyticAt_lift4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.analyticAt_lift4
/--
info: 'StationaryEnds.XSpace.evalX_eq_evalG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.evalX_eq_evalG
/--
info: 'StationaryEnds.XSpace.norm_lift4_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.norm_lift4_lt
/--
info: 'StationaryEnds.XSpace.analyticAt_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.analyticAt_evalX
/--
info: 'StationaryEnds.XSpace.analyticOnNhd_evalX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.analyticOnNhd_evalX
/--
info: 'StationaryEnds.XSpace.single_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.single_ne_zero
/--
info: 'StationaryEnds.XSpace.exists_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.exists_ne_zero
/--
info: 'StationaryEnds.XSpace.sElem_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.sElem_ne_zero
/--
info: 'StationaryEnds.XSpace.isSDivisible_sElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.isSDivisible_sElem
/--
info: 'StationaryEnds.XSpace.exists_isSDivisible_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.exists_isSDivisible_ne_zero
/--
info: 'StationaryEnds.XSpace.exists_vanishing_low_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.exists_vanishing_low_degree
/--
info: 'StationaryEnds.XSpace.exists_open_cube_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.XSpace.exists_open_cube_ne_zero
/-! ### `StationaryEnds/QuotientBinomial.lean` -/

/--
info: 'StationaryEnds.qWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.qWeight_pos
/--
info: 'StationaryEnds.choose_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.choose_mul_le
/--
info: 'StationaryEnds.qWeight_submul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.qWeight_submul
/--
info: 'StationaryEnds.qWeight_sum_submul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.qWeight_sum_submul
/--
info: 'StationaryEnds.deriv_monomial_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.deriv_monomial_cost
/--
info: 'StationaryEnds.succ_mul_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.succ_mul_choose
/--
info: 'StationaryEnds.deriv_radial_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.deriv_radial_cost
/--
info: 'StationaryEnds.euler_minus_one_inv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.euler_minus_one_inv_bound
/--
info: 'StationaryEnds.der_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.der_mul
/--
info: 'StationaryEnds.lap_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lap_mul
/--
info: 'StationaryEnds.euler_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.euler_mul
/--
info: 'StationaryEnds.D_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.D_s
/--
info: 'StationaryEnds.lap_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lap_s
/--
info: 'StationaryEnds.euler_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.euler_s
/--
info: 'StationaryEnds.grad_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.grad_s
/--
info: 'StationaryEnds.euler_spow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.euler_spow
/--
info: 'StationaryEnds.D_spow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.D_spow
/--
info: 'StationaryEnds.lap_spow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lap_spow
/--
info: 'StationaryEnds.lap_radial_power_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lap_radial_power_mul
/--
info: 'StationaryEnds.liftRatio_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.liftRatio_n2
/--
info: 'StationaryEnds.liftRatio_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.liftRatio_n3
/--
info: 'StationaryEnds.choose_two_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.choose_two_step
/--
info: 'StationaryEnds.liftRatio_ge4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.liftRatio_ge4
/--
info: 'StationaryEnds.lap_monomial_coeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.lap_monomial_coeff_le
/--
info: 'StationaryEnds.defect_ratio_lt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.defect_ratio_lt_quarter
/--
info: 'StationaryEnds.neumann_laplace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.neumann_laplace_bound
/-! ### `StationaryEnds/RadialGauge.lean` -/

/--
info: 'StationaryEnds.ernst_hyperboloid_metric_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernst_hyperboloid_metric_pullback
/--
info: 'StationaryEnds.ernst_third_component_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernst_third_component_vanishes
/--
info: 'StationaryEnds.factoredW_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factoredW_mulVec_self
/--
info: 'StationaryEnds.factoredW_quad_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factoredW_quad_eq
/--
info: 'StationaryEnds.factored_constraint_preserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factored_constraint_preserved
/--
info: 'StationaryEnds.hansenSeq_zero_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hansenSeq_zero_ricci
/--
info: 'StationaryEnds.unique_origin_centering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.unique_origin_centering
/-! ### `StationaryEnds/Recurrence.lean` -/

/--
info: 'StationaryEnds.halfProd_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.halfProd_pos
/--
info: 'StationaryEnds.halfProd_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.halfProd_succ
/--
info: 'StationaryEnds.c_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.c_eq
/--
info: 'StationaryEnds.c_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.c_self
/--
info: 'StationaryEnds.c_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.c_eq_zero_of_lt
/--
info: 'StationaryEnds.choose_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.choose_rel
/--
info: 'StationaryEnds.c_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.c_curvature
/--
info: 'StationaryEnds.c_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.c_diag
/--
info: 'StationaryEnds.c_diag_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.c_diag_zero
/--
info: 'StationaryEnds.m3_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.m3_identity
/--
info: 'StationaryEnds.m3_at_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.m3_at_origin
/--
info: 'StationaryEnds.m3_formal_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.m3_formal_powers
/-! ### `StationaryEnds/RiemannianAppendix/AnnularCoverageAndChart.lean` -/

/--
info: 'StationaryEnds.RiemannianAppendix.trace_sq_le_three_frobenius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.trace_sq_le_three_frobenius
/--
info: 'StationaryEnds.RiemannianAppendix.bochner_energy_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.bochner_energy_lower
/--
info: 'StationaryEnds.RiemannianAppendix.laplacian_sq_le_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.laplacian_sq_le_six
/--
info: 'StationaryEnds.RiemannianAppendix.bochner_max_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.bochner_max_bound
/--
info: 'StationaryEnds.RiemannianAppendix.energy_decay_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.energy_decay_bound
/--
info: 'StationaryEnds.RiemannianAppendix.kato_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.kato_energy
/--
info: 'StationaryEnds.RiemannianAppendix.cutoff_cross_term_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.cutoff_cross_term_le
/--
info: 'StationaryEnds.RiemannianAppendix.cubic_bounds_of_positive_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.cubic_bounds_of_positive_ratio
/--
info: 'StationaryEnds.RiemannianAppendix.euclidean_cubic_volume_growth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.euclidean_cubic_volume_growth
/--
info: 'StationaryEnds.RiemannianAppendix.schwarzschild_cubic_volume_growth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.schwarzschild_cubic_volume_growth
/--
info: 'StationaryEnds.RiemannianAppendix.exists_dyadic_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.exists_dyadic_band
/--
info: 'StationaryEnds.RiemannianAppendix.overlap_band_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.overlap_band_iff
/--
info: 'StationaryEnds.RiemannianAppendix.outer_sphere_in_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.outer_sphere_in_next
/--
info: 'StationaryEnds.RiemannianAppendix.inner_sphere_in_prev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.inner_sphere_in_prev
/--
info: 'StationaryEnds.RiemannianAppendix.band_index_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.band_index_range
/--
info: 'StationaryEnds.RiemannianAppendix.heavy_ball_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.heavy_ball_exists
/--
info: 'StationaryEnds.RiemannianAppendix.bochner_radial_rhs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.bochner_radial_rhs
/--
info: 'StationaryEnds.RiemannianAppendix.hessian_cone_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.hessian_cone_rigidity
/--
info: 'StationaryEnds.RiemannianAppendix.cone_defect_integral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.cone_defect_integral_eq_zero
/--
info: 'StationaryEnds.RiemannianAppendix.genus_zero_of_positive_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.genus_zero_of_positive_curvature
/--
info: 'StationaryEnds.RiemannianAppendix.translation_small_of_antipodal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.translation_small_of_antipodal
/--
info: 'StationaryEnds.RiemannianAppendix.gluingCutoff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.gluingCutoff_eq_zero
/--
info: 'StationaryEnds.RiemannianAppendix.gluingCutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.gluingCutoff_eq_one
/--
info: 'StationaryEnds.RiemannianAppendix.gluingCutoff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.gluingCutoff_nonneg
/--
info: 'StationaryEnds.RiemannianAppendix.gluingCutoff_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.gluingCutoff_le_one
/--
info: 'StationaryEnds.RiemannianAppendix.contDiff_gluingCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.contDiff_gluingCutoff
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.S_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.S_pos
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.S_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.S_succ
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.S_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.S_eq
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandFormula_eq_of_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandFormula_eq_of_low
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandFormula_eq_of_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandFormula_eq_of_high
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandFormula_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandFormula_seam
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandFormula_norm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandFormula_norm_sub_le
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.exists_scale_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.exists_scale_above
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.lt_bandIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.lt_bandIndex
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.le_of_bandIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.le_of_bandIndex
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandIndex_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.bandIndex_gt
/--
info: 'StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.glued_norm_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.DyadicAnnularAtlas.glued_norm_ratio
/--
info: 'StationaryEnds.RiemannianAppendix.contDiffOn_bandFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.contDiffOn_bandFormula
/--
info: 'StationaryEnds.RiemannianAppendix.pow_smul_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.pow_smul_inv_smul
/--
info: 'StationaryEnds.RiemannianAppendix.norm_pow_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.norm_pow_inv_smul
/--
info: 'StationaryEnds.RiemannianAppendix.euclideanAtlas_glued' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.euclideanAtlas_glued
/--
info: 'StationaryEnds.RiemannianAppendix.schwarzschildAtlas_glued_norm_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.schwarzschildAtlas_glued_norm_ratio
/--
info: 'StationaryEnds.RiemannianAppendix.injective_of_isCoveringMap_simplyConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.injective_of_isCoveringMap_simplyConnected
/--
info: 'StationaryEnds.RiemannianAppendix.radialLap_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.radialLap_rpow
/--
info: 'StationaryEnds.RiemannianAppendix.radialLap_rpow_neg_lt_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.radialLap_rpow_neg_lt_zero
/--
info: 'StationaryEnds.RiemannianAppendix.radialLap_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.radialLap_barrier
/--
info: 'StationaryEnds.RiemannianAppendix.lapse_confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.lapse_confinement
/--
info: 'StationaryEnds.RiemannianAppendix.tail_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.tail_integral_le
/--
info: 'StationaryEnds.RiemannianAppendix.ExteriorChartDecay.transition_rigid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.ExteriorChartDecay.transition_rigid
/--
info: 'StationaryEnds.RiemannianAppendix.euclidean_rotation_transition_rigid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.euclidean_rotation_transition_rigid
/-! ### `StationaryEnds/RiemannianAppendix/GeodesicsAndComparison.lean` -/

/--
info: 'StationaryEnds.RiemannianAppendix.trace_sq_le_two_trace_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.trace_sq_le_two_trace_sq
/--
info: 'StationaryEnds.RiemannianAppendix.mean_curvature_riccati' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.mean_curvature_riccati
/--
info: 'StationaryEnds.RiemannianAppendix.hasDerivAt_sqrt_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.hasDerivAt_sqrt_density
/--
info: 'StationaryEnds.RiemannianAppendix.hasDerivAt_sqrt_density_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.hasDerivAt_sqrt_density_deriv
/--
info: 'StationaryEnds.RiemannianAppendix.concaveOn_sqrt_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.concaveOn_sqrt_density
/--
info: 'StationaryEnds.RiemannianAppendix.nonneg_of_affine_nonneg_Ioo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.nonneg_of_affine_nonneg_Ioo
/--
info: 'StationaryEnds.RiemannianAppendix.convex_of_down' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.convex_of_down
/--
info: 'StationaryEnds.RiemannianAppendix.antitoneOn_div_sub_of_concaveOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.antitoneOn_div_sub_of_concaveOn
/--
info: 'StationaryEnds.RiemannianAppendix.antitoneOn_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.antitoneOn_indicator
/--
info: 'StationaryEnds.RiemannianAppendix.deriv_mul_le_of_concaveOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.deriv_mul_le_of_concaveOn
/--
info: 'StationaryEnds.RiemannianAppendix.laplacian_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.laplacian_comparison
/--
info: 'StationaryEnds.RiemannianAppendix.volume_ratio_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.volume_ratio_eq_integral
/--
info: 'StationaryEnds.RiemannianAppendix.intervalIntegrable_rescaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.intervalIntegrable_rescaled
/--
info: 'StationaryEnds.RiemannianAppendix.volume_ratio_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.volume_ratio_antitone
/--
info: 'StationaryEnds.RiemannianAppendix.doubling_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.doubling_le_eight
/--
info: 'StationaryEnds.RiemannianAppendix.exists_tendsto_of_antitoneOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.exists_tendsto_of_antitoneOn
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.J_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.J_nonneg
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.J_eq_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.J_eq_indicator
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.hasDerivAt_meanCurv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.hasDerivAt_meanCurv
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.meanCurv_riccati' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.meanCurv_riccati
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.hasDerivAt_J'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.hasDerivAt_J'
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.concaveOn_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.concaveOn_sqrt
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.mean_curvature_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.mean_curvature_le
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.density_ratio_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.density_ratio_antitone
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.area_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.area_nonneg
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.area_ratio_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.area_ratio_antitone
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.volRatio_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.volRatio_eq
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.volRatio_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.volRatio_antitone
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.volRatio_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.volRatio_nonneg
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.exists_volRatio_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.exists_volRatio_limit
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.tendsto_volume_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.tendsto_volume_ratio
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.vol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.vol_le
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.vol_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.vol_ge
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.vol_relative_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.vol_relative_le
/--
info: 'StationaryEnds.RiemannianAppendix.PolarComparisonData.area_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.PolarComparisonData.area_le
/--
info: 'StationaryEnds.RiemannianAppendix.euclideanPolar_volume_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.euclideanPolar_volume_ratio
/--
info: 'StationaryEnds.RiemannianAppendix.schwarzschildPolar_curved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.schwarzschildPolar_curved
/--
info: 'StationaryEnds.RiemannianAppendix.schwarzschildVol_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.schwarzschildVol_eq
/--
info: 'StationaryEnds.RiemannianAppendix.schwarzschildPolar_volume_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.schwarzschildPolar_volume_ratio
/--
info: 'StationaryEnds.RiemannianAppendix.card_mul_le_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.card_mul_le_measure
/--
info: 'StationaryEnds.RiemannianAppendix.covering_count_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.covering_count_le
/--
info: 'StationaryEnds.RiemannianAppendix.isCompact_closedAnnulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.isCompact_closedAnnulus
/--
info: 'StationaryEnds.RiemannianAppendix.isCompact_distSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.isCompact_distSphere
/--
info: 'StationaryEnds.RiemannianAppendix.lipschitz_dist_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.lipschitz_dist_base
/--
info: 'StationaryEnds.RiemannianAppendix.tendsto_dist_iff_cocompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.tendsto_dist_iff_cocompact
/--
info: 'StationaryEnds.RiemannianAppendix.jacobi_energy_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.jacobi_energy_deriv_le
/--
info: 'StationaryEnds.RiemannianAppendix.jacobi_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.jacobi_energy_le
/--
info: 'StationaryEnds.RiemannianAppendix.jacobi_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.jacobi_norm_le
/-! ### `StationaryEnds/RiemannianAppendix/ShortLoopAndTransport.lean` -/

/--
info: 'StationaryEnds.RiemannianAppendix.transport_deviation_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.transport_deviation_le
/--
info: 'StationaryEnds.RiemannianAppendix.norm_radialGauge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.norm_radialGauge_le
/--
info: 'StationaryEnds.RiemannianAppendix.radialGauge_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.radialGauge_const
/--
info: 'StationaryEnds.RiemannianAppendix.curl_radialGauge_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.curl_radialGauge_const
/--
info: 'StationaryEnds.RiemannianAppendix.holonomy_small_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.holonomy_small_loop
/--
info: 'StationaryEnds.RiemannianAppendix.holonomy_decay_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.holonomy_decay_bound
/--
info: 'StationaryEnds.RiemannianAppendix.rotZ_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.rotZ_mul
/--
info: 'StationaryEnds.RiemannianAppendix.rotZ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.rotZ_zero
/--
info: 'StationaryEnds.RiemannianAppendix.rotZ_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.rotZ_pow
/--
info: 'StationaryEnds.RiemannianAppendix.rotZ_add_int_mul_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.rotZ_add_int_mul_two_pi
/--
info: 'StationaryEnds.RiemannianAppendix.rotZ_transpose_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.rotZ_transpose_mul
/--
info: 'StationaryEnds.RiemannianAppendix.sqNorm3_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.sqNorm3_nonneg
/--
info: 'StationaryEnds.RiemannianAppendix.sqNorm3_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.sqNorm3_eq_dotProduct
/--
info: 'StationaryEnds.RiemannianAppendix.sqNorm3_mulVec_of_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.sqNorm3_mulVec_of_orthogonal
/--
info: 'StationaryEnds.RiemannianAppendix.sqNorm3_rotZ_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.sqNorm3_rotZ_sub_one_le
/--
info: 'StationaryEnds.RiemannianAppendix.conj_rotZ_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.conj_rotZ_pow
/--
info: 'StationaryEnds.RiemannianAppendix.sqNorm3_conj_rotZ_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.sqNorm3_conj_rotZ_sub_one_le
/--
info: 'StationaryEnds.RiemannianAppendix.exists_rotation_power_near_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.exists_rotation_power_near_one
/--
info: 'StationaryEnds.RiemannianAppendix.holonomy_pigeonhole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.holonomy_pigeonhole
/--
info: 'StationaryEnds.RiemannianAppendix.rejoined_loop_length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.rejoined_loop_length_le
/--
info: 'StationaryEnds.RiemannianAppendix.rejoined_loop_short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.rejoined_loop_short
/--
info: 'StationaryEnds.RiemannianAppendix.cup2_isotropic_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.cup2_isotropic_pair
/--
info: 'StationaryEnds.RiemannianAppendix.isotropic_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.isotropic_card_le_two
/--
info: 'StationaryEnds.RiemannianAppendix.isotropic_finrank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.isotropic_finrank_le_one
/--
info: 'StationaryEnds.RiemannianAppendix.finrank_biSup_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.finrank_biSup_le
/--
info: 'StationaryEnds.RiemannianAppendix.finrank_eq_one_of_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.finrank_eq_one_of_span
/--
info: 'StationaryEnds.RiemannianAppendix.cocycle_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.cocycle_transition
/--
info: 'StationaryEnds.RiemannianAppendix.euler_char_modEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.euler_char_modEq
/--
info: 'StationaryEnds.RiemannianAppendix.euler_char_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.euler_char_odd
/--
info: 'StationaryEnds.RiemannianAppendix.euler_eq_zero_of_small_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.euler_eq_zero_of_small_curvature
/--
info: 'StationaryEnds.RiemannianAppendix.two_pi_le_of_odd_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.two_pi_le_of_odd_euler
/--
info: 'StationaryEnds.RiemannianAppendix.no_small_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.no_small_disk
/--
info: 'StationaryEnds.RiemannianAppendix.dual_curve_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.dual_curve_bound
/--
info: 'StationaryEnds.RiemannianAppendix.short_loop_length_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.short_loop_length_ge
/--
info: 'StationaryEnds.RiemannianAppendix.refined_kato_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.refined_kato_frame
/--
info: 'StationaryEnds.RiemannianAppendix.bdryForm_hCls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.bdryForm_hCls
/--
info: 'StationaryEnds.RiemannianAppendix.eq_sum_hCls_qCls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.eq_sum_hCls_qCls
/--
info: 'StationaryEnds.RiemannianAppendix.lagrangian_boundary_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.lagrangian_boundary_relation
/--
info: 'StationaryEnds.RiemannianAppendix.trunk_inclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.trunk_inclusion_injective
/--
info: 'StationaryEnds.RiemannianAppendix.not_injective_two_to_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.not_injective_two_to_one
/--
info: 'StationaryEnds.RiemannianAppendix.injectivity_radius_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.injectivity_radius_lower_bound
/--
info: 'StationaryEnds.RiemannianAppendix.chart_block_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.RiemannianAppendix.chart_block_reading
/-! ### `StationaryEnds/STF.lean` -/

/--
info: 'StationaryEnds.tensor_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tensor_inner_eq
/--
info: 'StationaryEnds.tensor_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tensor_norm_sq
/--
info: 'StationaryEnds.tprod_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_apply
/--
info: 'StationaryEnds.append_comp_castAdd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.append_comp_castAdd
/--
info: 'StationaryEnds.append_comp_natAdd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.append_comp_natAdd
/--
info: 'StationaryEnds.sum_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_split
/--
info: 'StationaryEnds.norm_tprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_tprod
/--
info: 'StationaryEnds.reindex_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reindex_apply
/--
info: 'StationaryEnds.sum_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_reindex
/--
info: 'StationaryEnds.inner_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inner_reindex
/--
info: 'StationaryEnds.norm_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_reindex
/--
info: 'StationaryEnds.mem_stf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mem_stf
/--
info: 'StationaryEnds.stfProj_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_mem
/--
info: 'StationaryEnds.stfProj_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_of_mem
/--
info: 'StationaryEnds.stfProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_idem
/--
info: 'StationaryEnds.inner_stfProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inner_stfProj
/--
info: 'StationaryEnds.norm_stfProj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_stfProj_le
/--
info: 'StationaryEnds.stfProj_eq_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_eq_of_inner
/--
info: 'StationaryEnds.reindex_perm_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reindex_perm_of_mem
/--
info: 'StationaryEnds.stfProj_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_reindex
/--
info: 'StationaryEnds.symz_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.symz_apply
/--
info: 'StationaryEnds.card_perm_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.card_perm_fin
/--
info: 'StationaryEnds.symz_symz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.symz_symz
/--
info: 'StationaryEnds.inner_symz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inner_symz
/--
info: 'StationaryEnds.symz_of_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.symz_of_isSymm
/--
info: 'StationaryEnds.isSymm_symz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isSymm_symz
/--
info: 'StationaryEnds.stfProj_symz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_symz
/--
info: 'StationaryEnds.contrR_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contrR_apply
/--
info: 'StationaryEnds.inner_tprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inner_tprod
/--
info: 'StationaryEnds.append_comp_perm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.append_comp_perm
/--
info: 'StationaryEnds.append_update' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.append_update
/--
info: 'StationaryEnds.contrR_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contrR_mem
/--
info: 'StationaryEnds.norm_stfMul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_stfMul_le
/--
info: 'StationaryEnds.stfMul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_mem
/--
info: 'StationaryEnds.stfMul_stfProj_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_stfProj_left
/--
info: 'StationaryEnds.tprod_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_comm
/--
info: 'StationaryEnds.stfMul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_comm
/--
info: 'StationaryEnds.stfMul_stfProj_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_stfProj_right
/--
info: 'StationaryEnds.tprod_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_assoc
/--
info: 'StationaryEnds.stfMul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_assoc
/--
info: 'StationaryEnds.norm_gmul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_gmul_le
/--
info: 'StationaryEnds.l1_convolution_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1_convolution_le
/--
info: 'StationaryEnds.l1_norm_gmul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1_norm_gmul_le
/--
info: 'StationaryEnds.pmul_pr_left' does not depend on any axioms
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pmul_pr_left
/--
info: 'StationaryEnds.pmul_pr_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pmul_pr_right
/--
info: 'StationaryEnds.projected_leibniz' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.projected_leibniz
/--
info: 'StationaryEnds.projected_leibniz_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.projected_leibniz_iterate
/-! ### `StationaryEnds/STFAlgebra.lean` -/

/--
info: 'StationaryEnds.castT_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_apply
/--
info: 'StationaryEnds.castT_rfl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_rfl
/--
info: 'StationaryEnds.castT_castT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_castT
/--
info: 'StationaryEnds.castT_eq_castT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_eq_castT
/--
info: 'StationaryEnds.castT_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_add
/--
info: 'StationaryEnds.castT_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_smul
/--
info: 'StationaryEnds.castT_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_zero
/--
info: 'StationaryEnds.castT_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_sum
/--
info: 'StationaryEnds.norm_castT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_castT
/--
info: 'StationaryEnds.castT_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_mem
/--
info: 'StationaryEnds.castT_stfProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.castT_stfProj
/--
info: 'StationaryEnds.reindex_eq_castT_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reindex_eq_castT_of_mem
/--
info: 'StationaryEnds.tprod_addL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_addL
/--
info: 'StationaryEnds.tprod_addR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_addR
/--
info: 'StationaryEnds.tprod_smulL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_smulL
/--
info: 'StationaryEnds.tprod_smulR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_smulR
/--
info: 'StationaryEnds.stfMul_addL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_addL
/--
info: 'StationaryEnds.stfMul_addR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_addR
/--
info: 'StationaryEnds.stfMul_smulL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_smulL
/--
info: 'StationaryEnds.stfMul_smulR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_smulR
/--
info: 'StationaryEnds.stfMul_zeroL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_zeroL
/--
info: 'StationaryEnds.stfMul_zeroR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_zeroR
