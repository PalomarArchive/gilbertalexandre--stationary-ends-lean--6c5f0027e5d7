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
# Complete axiom audit (StationaryEnds, shard 3/3)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `StationaryEnds/STFAlgebra.lean` -/

/--
info: 'StationaryEnds.stfMul_sumL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_sumL
/--
info: 'StationaryEnds.stfMul_sumR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_sumR
/--
info: 'StationaryEnds.stfMul_castL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_castL
/--
info: 'StationaryEnds.stfMul_castR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_castR
/--
info: 'StationaryEnds.stfMul_comm_castT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_comm_castT
/--
info: 'StationaryEnds.stfMul_assoc_castT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_assoc_castT
/--
info: 'StationaryEnds.unitT_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.unitT_mem
/--
info: 'StationaryEnds.norm_unitT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_unitT
/--
info: 'StationaryEnds.tprod_unitT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tprod_unitT
/--
info: 'StationaryEnds.stfMul_unitT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfMul_unitT
/--
info: 'StationaryEnds.gstf_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_of_eq
/--
info: 'StationaryEnds.gstf_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_mem
/--
info: 'StationaryEnds.gstf_addL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_addL
/--
info: 'StationaryEnds.gstf_addR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_addR
/--
info: 'StationaryEnds.gstf_smulL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_smulL
/--
info: 'StationaryEnds.gstf_smulR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_smulR
/--
info: 'StationaryEnds.gstf_zeroL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_zeroL
/--
info: 'StationaryEnds.gstf_zeroR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_zeroR
/--
info: 'StationaryEnds.gstf_negL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_negL
/--
info: 'StationaryEnds.gstf_negR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_negR
/--
info: 'StationaryEnds.gstf_sumL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_sumL
/--
info: 'StationaryEnds.gstf_sumR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_sumR
/--
info: 'StationaryEnds.gstf_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gstf_comm
/--
info: 'StationaryEnds.norm_gm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_gm_le
/--
info: 'StationaryEnds.gmul_eq_sum_gstf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_eq_sum_gstf
/--
info: 'StationaryEnds.sum_antidiagonal_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sum_antidiagonal_assoc
/--
info: 'StationaryEnds.gmul_addL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_addL
/--
info: 'StationaryEnds.gmul_addR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_addR
/--
info: 'StationaryEnds.gmul_smulL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_smulL
/--
info: 'StationaryEnds.gmul_smulR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_smulR
/--
info: 'StationaryEnds.gmul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_comm
/--
info: 'StationaryEnds.gmul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_assoc
/--
info: 'StationaryEnds.gOne_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gOne_mem
/--
info: 'StationaryEnds.gOne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gOne_zero
/--
info: 'StationaryEnds.gOne_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gOne_succ
/--
info: 'StationaryEnds.gmul_gOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_gOne
/--
info: 'StationaryEnds.norm_gOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_gOne
/--
info: 'StationaryEnds.gmul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_mem
/--
info: 'StationaryEnds.gmul_zeroL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_zeroL
/--
info: 'StationaryEnds.gmul_zeroR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gmul_zeroR
/--
info: 'StationaryEnds.STFAlg.cmp_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_mem
/--
info: 'StationaryEnds.STFAlg.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.ext
/--
info: 'StationaryEnds.STFAlg.cmp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_add
/--
info: 'StationaryEnds.STFAlg.cmp_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_sub
/--
info: 'StationaryEnds.STFAlg.cmp_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_neg
/--
info: 'StationaryEnds.STFAlg.cmp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_zero
/--
info: 'StationaryEnds.STFAlg.cmp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_smul
/--
info: 'StationaryEnds.STFAlg.cmp_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_add'
/--
info: 'StationaryEnds.STFAlg.cmp_smul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_smul'
/--
info: 'StationaryEnds.STFAlg.cmp_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_zero'
/--
info: 'StationaryEnds.STFAlg.norm_cmp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.norm_cmp
/--
info: 'StationaryEnds.STFAlg.summable_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.summable_norm
/--
info: 'StationaryEnds.STFAlg.norm_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.norm_eq_tsum
/--
info: 'StationaryEnds.STFAlg.norm_cmp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.norm_cmp_le
/--
info: 'StationaryEnds.STFAlg.cmp_mk'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_mk'
/--
info: 'StationaryEnds.STFAlg.summable_gmul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.summable_gmul
/--
info: 'StationaryEnds.STFAlg.cmp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_mul
/--
info: 'StationaryEnds.STFAlg.cmp_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_mul_eq
/--
info: 'StationaryEnds.STFAlg.cmp_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_one
/--
info: 'StationaryEnds.STFAlg.cmp_one'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_one'
/--
info: 'StationaryEnds.STFAlg.mul_comm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.mul_comm'
/--
info: 'StationaryEnds.STFAlg.mul_assoc'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.mul_assoc'
/--
info: 'StationaryEnds.STFAlg.one_mul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.one_mul'
/--
info: 'StationaryEnds.STFAlg.mul_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.mul_add'
/--
info: 'StationaryEnds.STFAlg.add_mul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.add_mul'
/--
info: 'StationaryEnds.STFAlg.zero_mul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.zero_mul'
/--
info: 'StationaryEnds.STFAlg.mul_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.mul_zero'
/--
info: 'StationaryEnds.STFAlg.norm_mul_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.norm_mul_le'
/--
info: 'StationaryEnds.STFAlg.norm_one'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.norm_one'
/--
info: 'StationaryEnds.STFAlg.banach_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.banach_algebra
/--
info: 'StationaryEnds.STFAlg.summable_grade' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.summable_grade
/--
info: 'StationaryEnds.STFAlg.cmp_gradeFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_gradeFun
/--
info: 'StationaryEnds.STFAlg.gradeFun_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.gradeFun_mul
/--
info: 'StationaryEnds.STFAlg.gradeFun_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.gradeFun_one
/--
info: 'StationaryEnds.STFAlg.cmp_grade' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_grade
/--
info: 'StationaryEnds.STFAlg.isRank_iff_grade' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.isRank_iff_grade
/--
info: 'StationaryEnds.STFAlg.cmp_single_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.cmp_single_self
/--
info: 'StationaryEnds.STFAlg.isRank_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.isRank_single
/--
info: 'StationaryEnds.STFAlg.norm_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.norm_single
/--
info: 'StationaryEnds.STFAlg.single_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.single_zero
/--
info: 'StationaryEnds.STFAlg.single_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.single_smul
/--
info: 'StationaryEnds.STFAlg.single_unitT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.single_unitT
/--
info: 'StationaryEnds.STFAlg.single_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.STFAlg.single_ne_zero
/-! ### `StationaryEnds/STFNullComplete.lean` -/

/--
info: 'StationaryEnds.halfBinom_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.halfBinom_zero
/--
info: 'StationaryEnds.halfBinom_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.halfBinom_one
/--
info: 'StationaryEnds.halfBinom_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.halfBinom_succ
/--
info: 'StationaryEnds.abs_halfBinom_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_halfBinom_succ_le
/--
info: 'StationaryEnds.abs_halfBinom_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_halfBinom_le_half
/--
info: 'StationaryEnds.abs_halfBinom_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_halfBinom_le_one
/--
info: 'StationaryEnds.halfBinom_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.halfBinom_conv
/--
info: 'StationaryEnds.norm_halfBinom_smul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_halfBinom_smul_pow_le
/--
info: 'StationaryEnds.summable_sqrtTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.summable_sqrtTerm
/--
info: 'StationaryEnds.sqrtOnePlus_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrtOnePlus_mul_self
/--
info: 'StationaryEnds.norm_sqrtOnePlus_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_sqrtOnePlus_sub_one_le
/--
info: 'StationaryEnds.sqrtOnePlus_mul_invSqrtOnePlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrtOnePlus_mul_invSqrtOnePlus
/--
info: 'StationaryEnds.invSqrtOnePlus_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.invSqrtOnePlus_sq_mul
/--
info: 'StationaryEnds.hasSubst_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasSubst_sub_one
/--
info: 'StationaryEnds.constantCoeff_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.constantCoeff_sub_one
/--
info: 'StationaryEnds.sqrtPS_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrtPS_mul_self
/--
info: 'StationaryEnds.coeff_zero_sqrtPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_zero_sqrtPS
/--
info: 'StationaryEnds.isUnit_two_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isUnit_two_add
/--
info: 'StationaryEnds.eq_sqrtPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eq_sqrtPS
/--
info: 'StationaryEnds.coeff_zero_mul_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_zero_mul_of
/--
info: 'StationaryEnds.sqrtPS_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrtPS_mul
/--
info: 'StationaryEnds.sqrtPS_mul_self'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrtPS_mul_self'
/--
info: 'StationaryEnds.subst_sqrtPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.subst_sqrtPS
/--
info: 'StationaryEnds.mul_invPS'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mul_invPS'
/--
info: 'StationaryEnds.subst_invPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.subst_invPS
/--
info: 'StationaryEnds.nullFwd_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.nullFwd_data
/--
info: 'StationaryEnds.nullBwd_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.nullBwd_data
/--
info: 'StationaryEnds.momentF_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.momentF_centered
/--
info: 'StationaryEnds.subst_subst_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.subst_subst_eq_self
/--
info: 'StationaryEnds.coeff_zero_one_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_zero_one_sub_sq
/--
info: 'StationaryEnds.pairBwd_pairFwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pairBwd_pairFwd
/--
info: 'StationaryEnds.pairFwd_pairBwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pairFwd_pairBwd
/--
info: 'StationaryEnds.pairBwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pairBwd_spec
/--
info: 'StationaryEnds.pairFwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pairFwd_spec
/--
info: 'StationaryEnds.coeff_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_twist
/--
info: 'StationaryEnds.twist_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_smul
/--
info: 'StationaryEnds.constantCoeff_smul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.constantCoeff_smul'
/--
info: 'StationaryEnds.derivative_smul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.derivative_smul'
/--
info: 'StationaryEnds.coeff_zero_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_zero_twist
/--
info: 'StationaryEnds.constantCoeff_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.constantCoeff_twist
/--
info: 'StationaryEnds.twist_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_X
/--
info: 'StationaryEnds.twist_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_derivative
/--
info: 'StationaryEnds.twist_integPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_integPS
/--
info: 'StationaryEnds.twist_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_subst
/--
info: 'StationaryEnds.twist_invPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_invPS
/--
info: 'StationaryEnds.twist_sqrtPS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_sqrtPS
/--
info: 'StationaryEnds.twist_cinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_cinv
/--
info: 'StationaryEnds.twist_ivpSol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_ivpSol
/--
info: 'StationaryEnds.twist_pairFwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_pairFwd
/--
info: 'StationaryEnds.twist_pairBwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twist_pairBwd
/--
info: 'StationaryEnds.SeriesL1.cf_sqrtOnePlus_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.cf_sqrtOnePlus_zero
/--
info: 'StationaryEnds.SeriesL1.coeffPS_sqrtOnePlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_sqrtOnePlus
/--
info: 'StationaryEnds.SeriesL1.coeffPS_invSqrtOnePlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.coeffPS_invSqrtOnePlus
/--
info: 'StationaryEnds.SeriesL1.phiFwd_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.phiFwd_converges
/--
info: 'StationaryEnds.SeriesL1.pairBwd_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.pairBwd_converges
/--
info: 'StationaryEnds.SeriesL1.restrS_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.restrS_sub_one
/--
info: 'StationaryEnds.SeriesL1.exists_series_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.exists_series_near_zero
/--
info: 'StationaryEnds.SeriesL1.pairFwd_factClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.pairFwd_factClass
/--
info: 'StationaryEnds.SeriesL1.pairBwd_factClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.pairBwd_factClass
/--
info: 'StationaryEnds.SeriesL1.prop_null_pair_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.prop_null_pair_bijection
/--
info: 'StationaryEnds.SeriesL1.factClass_psJet_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.factClass_psJet_smul
/--
info: 'StationaryEnds.SeriesL1.prop_null_pair_bijection_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.SeriesL1.prop_null_pair_bijection_mass
/--
info: 'StationaryEnds.seriesL1_stfAlg_banach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.seriesL1_stfAlg_banach
/--
info: 'StationaryEnds.hasShift_iff_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasShift_iff_twist
/--
info: 'StationaryEnds.pair_rank_preservation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pair_rank_preservation
/--
info: 'StationaryEnds.pair_rank_preservation_bwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pair_rank_preservation_bwd
/--
info: 'StationaryEnds.prop_null_stf_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prop_null_stf_complete
/--
info: 'StationaryEnds.psJet_momentSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.psJet_momentSeries
/--
info: 'StationaryEnds.coeff_momentSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coeff_momentSeries
/--
info: 'StationaryEnds.hasShift_momentSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasShift_momentSeries
/--
info: 'StationaryEnds.factClass_momentSeries_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factClass_momentSeries_iff
/--
info: 'StationaryEnds.momentSeries_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.momentSeries_coeff_zero
/--
info: 'StationaryEnds.momentSeries_coeff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.momentSeries_coeff_eq_zero
/--
info: 'StationaryEnds.prop_null_kerr_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prop_null_kerr_witness
/-! ### `StationaryEnds/ShiftPrimitive.lean` -/

/--
info: 'StationaryEnds.isOpen_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isOpen_exterior
/--
info: 'StationaryEnds.smul_mem_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.smul_mem_exterior
/--
info: 'StationaryEnds.evalBil_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.evalBil_apply
/--
info: 'StationaryEnds.DecayingClosedForm.pos_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.DecayingClosedForm.pos_norm
/--
info: 'StationaryEnds.DecayingClosedForm.hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.DecayingClosedForm.hasFDerivAt
/--
info: 'StationaryEnds.DecayingClosedForm.continuousOn_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.DecayingClosedForm.continuousOn_fderiv
/--
info: 'StationaryEnds.DecayingClosedForm.self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.DecayingClosedForm.self_eq_zero
/--
info: 'StationaryEnds.DecayingClosedForm.anti'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.DecayingClosedForm.anti'
/--
info: 'StationaryEnds.primIntD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.primIntD_apply
/--
info: 'StationaryEnds.hasFDerivAt_primInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_primInt
/--
info: 'StationaryEnds.rpow_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rpow_neg_two
/--
info: 'StationaryEnds.integrableOn_rpow_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.integrableOn_rpow_neg_two
/--
info: 'StationaryEnds.integral_rpow_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.integral_rpow_neg_two
/--
info: 'StationaryEnds.norm_primInt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_primInt_le
/--
info: 'StationaryEnds.norm_primIntD_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_primIntD_le
/--
info: 'StationaryEnds.continuousOn_primInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuousOn_primInt
/--
info: 'StationaryEnds.continuousOn_primIntD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuousOn_primIntD
/--
info: 'StationaryEnds.integrable_primInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.integrable_primInt
/--
info: 'StationaryEnds.integrable_primIntD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.integrable_primIntD
/--
info: 'StationaryEnds.hasFDerivAt_radialPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_radialPrimitive
/--
info: 'StationaryEnds.radialPrimitive_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radialPrimitive_self
/--
info: 'StationaryEnds.norm_radialPrimitive_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_radialPrimitive_le
/--
info: 'StationaryEnds.radialPrimitive_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radialPrimitive_d
/--
info: 'StationaryEnds.exists_shift_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_shift_primitive
/-! ### `StationaryEnds/TaylorJets.lean` -/

/--
info: 'StationaryEnds.tensorML_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tensorML_apply
/--
info: 'StationaryEnds.l1T_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_nonneg
/--
info: 'StationaryEnds.norm_tensorML_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_tensorML_le
/--
info: 'StationaryEnds.l1T_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_add_le
/--
info: 'StationaryEnds.l1T_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_smul
/--
info: 'StationaryEnds.l1T_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_sum_le
/--
info: 'StationaryEnds.l1T_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_reindex
/--
info: 'StationaryEnds.l1T_symz_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_symz_le
/--
info: 'StationaryEnds.l1T_tprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_tprod
/--
info: 'StationaryEnds.l1T_basisT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_basisT
/--
info: 'StationaryEnds.l1T_delta2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_delta2
/--
info: 'StationaryEnds.l1T_deltaPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_deltaPow
/--
info: 'StationaryEnds.l1T_rawJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_rawJet
/--
info: 'StationaryEnds.l1T_monoJet_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.l1T_monoJet_le
/--
info: 'StationaryEnds.tensorML_diag_eq_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tensorML_diag_eq_eval
/--
info: 'StationaryEnds.wordPoly_basisT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_basisT
/--
info: 'StationaryEnds.wordPoly_deltaPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_deltaPow
/--
info: 'StationaryEnds.eval_rsq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eval_rsq
/--
info: 'StationaryEnds.eval_prod_xword' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eval_prod_xword
/--
info: 'StationaryEnds.eval_wordPoly_rawJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eval_wordPoly_rawJet
/--
info: 'StationaryEnds.eval_wordPoly_monoJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eval_wordPoly_monoJet
/--
info: 'StationaryEnds.wordPoly_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_sum
/--
info: 'StationaryEnds.wordPoly_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.wordPoly_smul
/--
info: 'StationaryEnds.jetSeries_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.jetSeries_diag
/--
info: 'StationaryEnds.norm_jetSeries_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_jetSeries_le
/--
info: 'StationaryEnds.three_pow_mul_le_idxWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.three_pow_mul_le_idxWeight
/--
info: 'StationaryEnds.norm_jetSeries_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_jetSeries_mul_le
/--
info: 'StationaryEnds.coe_eighth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.coe_eighth
/--
info: 'StationaryEnds.inBox_of_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inBox_of_norm_lt
/--
info: 'StationaryEnds.hasFPowerSeriesOnBall_jetSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFPowerSeriesOnBall_jetSeries
/--
info: 'StationaryEnds.isSymm_jetAtZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isSymm_jetAtZero
/--
info: 'StationaryEnds.iteratedFDeriv_evalX_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.iteratedFDeriv_evalX_basis
/--
info: 'StationaryEnds.iteratedFDeriv_evalX_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.iteratedFDeriv_evalX_witness
/-! ### `StationaryEnds/Theorem1Classification.lean` -/

/--
info: 'StationaryEnds.Theorem1.analyticAt_det3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.analyticAt_det3
/--
info: 'StationaryEnds.Theorem1.analyticAt_adjugate3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.analyticAt_adjugate3
/--
info: 'StationaryEnds.Theorem1.analyticAt_inv_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.analyticAt_inv_entry
/--
info: 'StationaryEnds.Theorem1.homCLE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.homCLE_apply
/--
info: 'StationaryEnds.Theorem1.pd_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.pd_hom
/--
info: 'StationaryEnds.Theorem1.pd_const_mul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.pd_const_mul'
/--
info: 'StationaryEnds.Theorem1.dMat_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.dMat_hom
/--
info: 'StationaryEnds.Theorem1.chrAt_smul_dg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.chrAt_smul_dg
/--
info: 'StationaryEnds.Theorem1.christoffel_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.christoffel_hom
/--
info: 'StationaryEnds.Theorem1.riemann_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.riemann_hom
/--
info: 'StationaryEnds.Theorem1.ricci_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.ricci_hom
/--
info: 'StationaryEnds.Theorem1.eulerMat_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.eulerMat_hom
/--
info: 'StationaryEnds.Theorem1.eulerMat_eulerMat_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.eulerMat_eulerMat_hom
/--
info: 'StationaryEnds.Theorem1.covLap_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.covLap_hom
/--
info: 'StationaryEnds.Theorem1.sqR_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.sqR_hom
/--
info: 'StationaryEnds.Theorem1.sqR_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.sqR_ne_zero
/--
info: 'StationaryEnds.Theorem1.ernstPF_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.ernstPF_hom
/--
info: 'StationaryEnds.Theorem1.ernstPF_hom_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.ernstPF_hom_fun
/--
info: 'StationaryEnds.Theorem1.pd_homPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.pd_homPot
/--
info: 'StationaryEnds.Theorem1.pd_ernstPF_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.pd_ernstPF_hom
/--
info: 'StationaryEnds.Theorem1.ernstPiF_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.ernstPiF_hom
/--
info: 'StationaryEnds.Theorem1.ernstHF_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.ernstHF_hom
/--
info: 'StationaryEnds.Theorem1.radialKF_smul_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.radialKF_smul_D
/--
info: 'StationaryEnds.Theorem1.radialKF_smul_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.radialKF_smul_x
/--
info: 'StationaryEnds.Theorem1.metricRHS_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.metricRHS_hom
/--
info: 'StationaryEnds.Theorem1.smul_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.smul_mem_ball
/--
info: 'StationaryEnds.Theorem1.analyticAt_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.analyticAt_comp_smul
/--
info: 'StationaryEnds.Theorem1.isRadialEESolution_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.isRadialEESolution_hom
/--
info: 'StationaryEnds.Theorem1.isRadialEESolution_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.isRadialEESolution_mono
/--
info: 'StationaryEnds.Theorem1.taylorTensor_homPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.taylorTensor_homPot
/--
info: 'StationaryEnds.Theorem1.inv_smul_mem_openCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.inv_smul_mem_openCube
/--
info: 'StationaryEnds.Theorem1.radialRicciData_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.radialRicciData_undil
/--
info: 'StationaryEnds.Theorem1.analyticOnNhd_homPot_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.analyticOnNhd_homPot_undil
/--
info: 'StationaryEnds.Theorem1.ghMoment_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.ghMoment_undil
/--
info: 'StationaryEnds.Theorem1.contDiffAt_evalX_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.contDiffAt_evalX_zero'
/--
info: 'StationaryEnds.Theorem1.stfProj_taylorTensor_homPot_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.stfProj_taylorTensor_homPot_undil
/--
info: 'StationaryEnds.Theorem1.isRadialEESolution_gEv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.isRadialEESolution_gEv
/--
info: 'StationaryEnds.Theorem1.prescribed_compact_exact_gh_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.prescribed_compact_exact_gh_moments
/--
info: 'StationaryEnds.Theorem1.christoffel_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.christoffel_eventuallyEq
/--
info: 'StationaryEnds.Theorem1.ricci_eq_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.ricci_eq_of_eventuallyEq
/--
info: 'StationaryEnds.Theorem1.radialRicciData_of_isRadialEESolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.radialRicciData_of_isRadialEESolution
/--
info: 'StationaryEnds.Theorem1.ghMoment_eq_stf_taylor_of_isRadialEESolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.ghMoment_eq_stf_taylor_of_isRadialEESolution
/--
info: 'StationaryEnds.Theorem1.theorem1_marked_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Theorem1.theorem1_marked_classification
/-! ### `StationaryEnds/Theorem1Complete.lean` -/

/--
info: 'StationaryEnds.factorialClass_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialClass_smul
/--
info: 'StationaryEnds.dipoleSeq_mem_stf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dipoleSeq_mem_stf
/--
info: 'StationaryEnds.factorialClass_dipoleSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.factorialClass_dipoleSeq
/--
info: 'StationaryEnds.vecToTensor1_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.vecToTensor1_ne_zero
/--
info: 'StationaryEnds.inner_vecToTensor1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.inner_vecToTensor1
/--
info: 'StationaryEnds.pot_ne_zero_of_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pot_ne_zero_of_jet
/--
info: 'StationaryEnds.pot_ne_zero_of_jet'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pot_ne_zero_of_jet'
/--
info: 'StationaryEnds.null_data_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.null_data_of_moments
/--
info: 'StationaryEnds.sectionSixPackage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sectionSixPackage
/--
info: 'StationaryEnds.thm_moments_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.thm_moments_complete
/--
info: 'StationaryEnds.kerr_stationary_end_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_stationary_end_witness
/--
info: 'StationaryEnds.zero_mass_orthogonal_dipole_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.zero_mass_orthogonal_dipole_witness
/-! ### `StationaryEnds/Theorem1Full4D.lean` -/

/--
info: 'StationaryEnds.Full4D.CholPos.c00_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.CholPos.c00_pos
/--
info: 'StationaryEnds.Full4D.CholPos.c11_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.CholPos.c11_pos
/--
info: 'StationaryEnds.Full4D.CholPos.c22_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.CholPos.c22_pos
/--
info: 'StationaryEnds.Full4D.cholL_mul_cholInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.cholL_mul_cholInv
/--
info: 'StationaryEnds.Full4D.cholInv_mul_cholL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.cholInv_mul_cholL
/--
info: 'StationaryEnds.Full4D.cholL_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.cholL_mul_transpose
/--
info: 'StationaryEnds.Full4D.c00_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.c00_one
/--
info: 'StationaryEnds.Full4D.c10_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.c10_one
/--
info: 'StationaryEnds.Full4D.c20_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.c20_one
/--
info: 'StationaryEnds.Full4D.c11_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.c11_one
/--
info: 'StationaryEnds.Full4D.c21_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.c21_one
/--
info: 'StationaryEnds.Full4D.cholPos_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.cholPos_one
/--
info: 'StationaryEnds.Full4D.cholL_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.cholL_one
/--
info: 'StationaryEnds.Full4D.cholInv_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.cholInv_one
/--
info: 'StationaryEnds.Full4D.prod_one_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.prod_one_apply
/--
info: 'StationaryEnds.Full4D.rot_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.rot_one
/--
info: 'StationaryEnds.Full4D.rot_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.rot_mul
/--
info: 'StationaryEnds.Full4D.rot_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.rot_sub
/--
info: 'StationaryEnds.Full4D.mem_stf_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.mem_stf_of_le_one
/--
info: 'StationaryEnds.Full4D.symT_eq_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symT_eq_eval
/--
info: 'StationaryEnds.Full4D.symT_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symT_sub
/--
info: 'StationaryEnds.Full4D.symT_symz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symT_symz
/--
info: 'StationaryEnds.Full4D.symT_tprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symT_tprod
/--
info: 'StationaryEnds.Full4D.symT_delta2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symT_delta2
/--
info: 'StationaryEnds.Full4D.symT_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symT_rot
/--
info: 'StationaryEnds.Full4D.sum_sq_transpose_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.sum_sq_transpose_mulVec
/--
info: 'StationaryEnds.Full4D.stf_defect_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.stf_defect_mem_range
/--
info: 'StationaryEnds.Full4D.exists_quotL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.exists_quotL
/--
info: 'StationaryEnds.Full4D.deltaLift_quotL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.deltaLift_quotL
/--
info: 'StationaryEnds.Full4D.symT_sub_stfProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symT_sub_stfProj
/--
info: 'StationaryEnds.Full4D.stfGT_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.stfGT_one
/--
info: 'StationaryEnds.Full4D.stfGT_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.stfGT_isSymm
/--
info: 'StationaryEnds.Full4D.stfGT_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.stfGT_idem
/--
info: 'StationaryEnds.Full4D.stfGT_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.stfGT_of_le_one
/--
info: 'StationaryEnds.Full4D.symT_sub_stfGT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symT_sub_stfGT
/--
info: 'StationaryEnds.Full4D.rot_isGTraceFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.rot_isGTraceFree
/--
info: 'StationaryEnds.Full4D.cholL_transpose_inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.cholL_transpose_inv_mul
/--
info: 'StationaryEnds.Full4D.stfGT_mem_gSTF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.stfGT_mem_gSTF
/--
info: 'StationaryEnds.Full4D.atPt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.atPt_zero
/--
info: 'StationaryEnds.Full4D.symF_eq_symT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symF_eq_symT
/--
info: 'StationaryEnds.Full4D.symF_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symF_sub_mul
/--
info: 'StationaryEnds.Full4D.slot_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.slot_reindex
/--
info: 'StationaryEnds.Full4D.symF_covDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symF_covDeriv
/--
info: 'StationaryEnds.Full4D.symF_ricciMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symF_ricciMul
/--
info: 'StationaryEnds.Full4D.hasDerivAt_symF_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.hasDerivAt_symF_line
/--
info: 'StationaryEnds.Full4D.hasDerivAt_gqM_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.hasDerivAt_gqM_line
/--
info: 'StationaryEnds.Full4D.pd_mul_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.pd_mul_const
/--
info: 'StationaryEnds.Full4D.symF_pdF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.symF_pdF
/--
info: 'StationaryEnds.Full4D.metric_compat_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.metric_compat_sym
/--
info: 'StationaryEnds.Full4D.contDiffOn_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.contDiffOn_pd
/--
info: 'StationaryEnds.Full4D.smoothF_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.smoothF_sub_mul
/--
info: 'StationaryEnds.Full4D.tSmooth_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.tSmooth_rot
/--
info: 'StationaryEnds.Full4D.linear_apply_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.linear_apply_eq_sum
/--
info: 'StationaryEnds.Full4D.tSmooth_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.tSmooth_lin
/--
info: 'StationaryEnds.Full4D.FrameData.smooth_chr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.FrameData.smooth_chr
/--
info: 'StationaryEnds.Full4D.FrameData.smoothF_covDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.FrameData.smoothF_covDeriv
/--
info: 'StationaryEnds.Full4D.FrameData.smoothF_ricciMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.FrameData.smoothF_ricciMul
/--
info: 'StationaryEnds.Full4D.FrameData.smooth_cholL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.FrameData.smooth_cholL
/--
info: 'StationaryEnds.Full4D.FrameData.smoothF_stfGF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.FrameData.smoothF_stfGF
/--
info: 'StationaryEnds.Full4D.negl_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.negl_of_zero
/--
info: 'StationaryEnds.Full4D.negl_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.negl_congr
/--
info: 'StationaryEnds.Full4D.negl_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.negl_sub_mul
/--
info: 'StationaryEnds.Full4D.covDeriv_eq_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.covDeriv_eq_zero_of
/--
info: 'StationaryEnds.Full4D.ricciMul_eq_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.ricciMul_eq_zero_of
/--
info: 'StationaryEnds.Full4D.negl_ricciMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.negl_ricciMul
/--
info: 'StationaryEnds.Full4D.negl_covDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.negl_covDeriv
/--
info: 'StationaryEnds.Full4D.negl_stf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.negl_stf
/--
info: 'StationaryEnds.Full4D.negl_stfProj_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.negl_stfProj_zero
/--
info: 'StationaryEnds.Full4D.smoothF_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.smoothF_sub
/--
info: 'StationaryEnds.Full4D.covDeriv_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.covDeriv_sub
/--
info: 'StationaryEnds.Full4D.ricciMul_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.ricciMul_sub
/--
info: 'StationaryEnds.Full4D.main_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.main_pair
/--
info: 'StationaryEnds.Full4D.atZero_ghTensorSTF_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.atZero_ghTensorSTF_mem
/--
info: 'StationaryEnds.Full4D.atZero_ghTensorSTF_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.atZero_ghTensorSTF_eq
/--
info: 'StationaryEnds.Full4D.exists_frameData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.exists_frameData
/--
info: 'StationaryEnds.Full4D.ghTensorSTF_at_zero_eq_ghMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.ghTensorSTF_at_zero_eq_ghMoment
/--
info: 'StationaryEnds.Full4D.ghTensorSTF_at_zero_eq_stf_taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.ghTensorSTF_at_zero_eq_stf_taylor
/--
info: 'StationaryEnds.Full4D.ghTensorSTF_of_isRadialEESolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.ghTensorSTF_of_isRadialEESolution
/--
info: 'StationaryEnds.Full4D.endMoment_undilPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.endMoment_undilPot
/--
info: 'StationaryEnds.Full4D.realize_4d_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.realize_4d_exact
/--
info: 'StationaryEnds.Full4D.theorem1_4d_full_marked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.theorem1_4d_full_marked
/--
info: 'StationaryEnds.Full4D.ghCoef_succ_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.ghCoef_succ_ne_zero
/--
info: 'StationaryEnds.Full4D.inner_vecMulL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.inner_vecMulL
/--
info: 'StationaryEnds.Full4D.shiftedNext_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.shiftedNext_mem
/--
info: 'StationaryEnds.Full4D.centeringMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.centeringMap_eq
/--
info: 'StationaryEnds.Full4D.inner_centeringMap_shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.inner_centeringMap_shifted
/--
info: 'StationaryEnds.Full4D.isCentered_iff_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.isCentered_iff_inner
/--
info: 'StationaryEnds.Full4D.shiftedNext_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.shiftedNext_eq
/--
info: 'StationaryEnds.Full4D.theorem1_origin_centering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.theorem1_origin_centering
/--
info: 'StationaryEnds.Full4D.orth_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.orth_transpose
/--
info: 'StationaryEnds.Full4D.abs_sign_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.abs_sign_det
/--
info: 'StationaryEnds.Full4D.sq_sign_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.sq_sign_det
/--
info: 'StationaryEnds.Full4D.rot_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.rot_smul
/--
info: 'StationaryEnds.Full4D.castT_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.castT_rot
/--
info: 'StationaryEnds.Full4D.rot_rotE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.rot_rotE
/--
info: 'StationaryEnds.Full4D.vecMulL_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.vecMulL_rot
/--
info: 'StationaryEnds.Full4D.vecMulL_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.vecMulL_smul
/--
info: 'StationaryEnds.Full4D.shiftedNext_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.shiftedNext_act
/--
info: 'StationaryEnds.Full4D.actM_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.actM_mem
/--
info: 'StationaryEnds.Full4D.actJ_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.actJ_mem
/--
info: 'StationaryEnds.Full4D.inner_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.inner_act
/--
info: 'StationaryEnds.Full4D.rotE_rotE_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.rotE_rotE_transpose
/--
info: 'StationaryEnds.Full4D.rotE_transpose_rotE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.rotE_transpose_rotE
/--
info: 'StationaryEnds.Full4D.isCentered_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.isCentered_act
/--
info: 'StationaryEnds.Full4D.abs_orth_entry_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.abs_orth_entry_le
/--
info: 'StationaryEnds.Full4D.norm_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.norm_mulVec_le
/--
info: 'StationaryEnds.Full4D.mulVec_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.mulVec_mem_ball
/--
info: 'StationaryEnds.Full4D.sqR_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.sqR_orth
/--
info: 'StationaryEnds.Full4D.analyticAt_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.analyticAt_mulVec
/--
info: 'StationaryEnds.Full4D.metricC3_of_radialRicciData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.metricC3_of_radialRicciData
/--
info: 'StationaryEnds.Full4D.radialRicciData_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.radialRicciData_rot
/--
info: 'StationaryEnds.Full4D.taylorTensor_comp_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.taylorTensor_comp_mulVec
/--
info: 'StationaryEnds.Full4D.taylorTensor_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.taylorTensor_const_mul
/--
info: 'StationaryEnds.Full4D.ghTensorSTF_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.ghTensorSTF_rot
/--
info: 'StationaryEnds.Full4D.spat_A4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.spat_A4
/--
info: 'StationaryEnds.Full4D.A4_col_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.A4_col_zero
/--
info: 'StationaryEnds.Full4D.A4_transpose_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.A4_transpose_mul
/--
info: 'StationaryEnds.Full4D.isUnit_det_A4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.isUnit_det_A4
/--
info: 'StationaryEnds.Full4D.eucR_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.eucR_orth
/--
info: 'StationaryEnds.Full4D.quad_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.quad_congr
/--
info: 'StationaryEnds.Full4D.isLorentzian_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.isLorentzian_congr
/--
info: 'StationaryEnds.Full4D.metricC3_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.metricC3_comp_smul
/--
info: 'StationaryEnds.Full4D.metricC3_undilMetric4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.metricC3_undilMetric4
/--
info: 'StationaryEnds.Full4D.pullMetric4_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.pullMetric4_vacuum
/--
info: 'StationaryEnds.Full4D.norm_actM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.norm_actM
/--
info: 'StationaryEnds.Full4D.norm_actJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.norm_actJ
/--
info: 'StationaryEnds.Full4D.theorem1_o3_covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Full4D.theorem1_o3_covariance
/-! ### `StationaryEnds/Theorem1Unified.lean` -/

/--
info: 'StationaryEnds.tensor0_eq_smul_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tensor0_eq_smul_unit
/--
info: 'StationaryEnds.theorem1_4d_realization_and_nut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.theorem1_4d_realization_and_nut
/--
info: 'StationaryEnds.theorem1_iff_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.theorem1_iff_converse
/--
info: 'StationaryEnds.theorem1_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.theorem1_witnesses
/-! ### `StationaryEnds/TwistAndMonopole.lean` -/

/--
info: 'StationaryEnds.differentiable_detArr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.differentiable_detArr
/--
info: 'StationaryEnds.hasDerivAt_det_one_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_det_one_add_smul
/--
info: 'StationaryEnds.hasDerivAt_det_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasDerivAt_det_line
/--
info: 'StationaryEnds.pd_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_det
/--
info: 'StationaryEnds.levi_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.levi_swap
/--
info: 'StationaryEnds.twistComp_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistComp_antisymm
/--
info: 'StationaryEnds.twistComp_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistComp_normal
/--
info: 'StationaryEnds.pd_twistComp_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_twistComp_normal
/-! ### `StationaryEnds/UndilatedAndADM.lean` -/

/--
info: 'StationaryEnds.affMap_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.affMap_zero_eq
/--
info: 'StationaryEnds.ricci_linear_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_linear_pull
/--
info: 'StationaryEnds.ricci_dilate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_dilate
/--
info: 'StationaryEnds.metricC3_vacuumMetric4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.metricC3_vacuumMetric4
/--
info: 'StationaryEnds.timeRev_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.timeRev_transpose
/--
info: 'StationaryEnds.timeRev_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.timeRev_mul_self
/--
info: 'StationaryEnds.isUnit_det_timeRev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isUnit_det_timeRev
/--
info: 'StationaryEnds.timeRev_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.timeRev_inv
/--
info: 'StationaryEnds.spat_timeRev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spat_timeRev
/--
info: 'StationaryEnds.timeRev_conj_stationaryMetric4D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.timeRev_conj_stationaryMetric4D
/--
info: 'StationaryEnds.vacuumMetric4_neg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.vacuumMetric4_neg_eq
/--
info: 'StationaryEnds.ricci_vacuumMetric4_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ricci_vacuumMetric4_neg
/--
info: 'StationaryEnds.paperTwistMat_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.paperTwistMat_eq_neg
/--
info: 'StationaryEnds.matBil_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.matBil_neg
/--
info: 'StationaryEnds.twistFormPaper_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistFormPaper_eq_neg
/--
info: 'StationaryEnds.twistFormPaper_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistFormPaper_single
/--
info: 'StationaryEnds.dilCLE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.dilCLE_apply
/--
info: 'StationaryEnds.pd_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_comp_smul
/--
info: 'StationaryEnds.spat_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.spat_smul
/--
info: 'StationaryEnds.eucR_spat_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_spat_smul
/--
info: 'StationaryEnds.kelvinErnstY_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinErnstY_undil
/--
info: 'StationaryEnds.undilV_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.undilV_eq
/--
info: 'StationaryEnds.undilOmega_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.undilOmega_eq
/--
info: 'StationaryEnds.undilGamma_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.undilGamma_eq
/--
info: 'StationaryEnds.undilGammaInv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.undilGammaInv_eq
/--
info: 'StationaryEnds.shiftComp_undilShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.shiftComp_undilShift
/--
info: 'StationaryEnds.undilMetric4_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.undilMetric4_eq
/--
info: 'StationaryEnds.undilTwistPaper_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.undilTwistPaper_eq
/--
info: 'StationaryEnds.taylorTensor_undilPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.taylorTensor_undilPot
/--
info: 'StationaryEnds.contDiffAt_evalX_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_evalX_zero
/--
info: 'StationaryEnds.stfProj_taylorTensor_undilPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.stfProj_taylorTensor_undilPot
/--
info: 'StationaryEnds.monopole_flux_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.monopole_flux_tendsto
/--
info: 'StationaryEnds.fderiv_neg_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.fderiv_neg_fun
/--
info: 'StationaryEnds.fderiv_undilShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.fderiv_undilShift
/--
info: 'StationaryEnds.tendsto_smul_comap_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_smul_comap_eucR
/--
info: 'StationaryEnds.tendsto_smul_comap_spat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_smul_comap_spat
/--
info: 'StationaryEnds.continuousAt_undilPot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuousAt_undilPot
/--
info: 'StationaryEnds.prescribed_moments_4d_vacuum_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribed_moments_4d_vacuum_exact
/--
info: 'StationaryEnds.prescribed_moments_nut_obstruction_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribed_moments_nut_obstruction_exact
/--
info: 'StationaryEnds.taylorTensor_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.taylorTensor_rank_zero
/--
info: 'StationaryEnds.undilPot_zero_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.undilPot_zero_of_exact
/--
info: 'StationaryEnds.ne_zero_of_exact_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ne_zero_of_exact_jet
/--
info: 'StationaryEnds.kerr_exact_4d_vacuum_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_exact_4d_vacuum_witness
/--
info: 'StationaryEnds.zero_mass_dipole_exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.zero_mass_dipole_exact_witness
/--
info: 'StationaryEnds.decay_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.decay_of_scaled
/--
info: 'StationaryEnds.scaled_rep_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.scaled_rep_smul
/--
info: 'StationaryEnds.sqR_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqR_nonneg'
/--
info: 'StationaryEnds.vSc_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.vSc_inv_eq
/--
info: 'StationaryEnds.eucR_lt_quarter_of_scDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_lt_quarter_of_scDom
/--
info: 'StationaryEnds.gamSc_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gamSc_sub_one
/--
info: 'StationaryEnds.contDiffAt_scaled_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_scaled_pieces
/--
info: 'StationaryEnds.contDiffOn_hSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffOn_hSc
/--
info: 'StationaryEnds.contDiffOn_qSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffOn_qSc
/--
info: 'StationaryEnds.contDiffOn_gamRemSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffOn_gamRemSc
/--
info: 'StationaryEnds.contDiffOn_vRemSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffOn_vRemSc
/--
info: 'StationaryEnds.two_m_div_eucR_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.two_m_div_eucR_inv_smul
/--
info: 'StationaryEnds.rep_vinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rep_vinv
/--
info: 'StationaryEnds.rep_v' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rep_v
/--
info: 'StationaryEnds.rep_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rep_gamma
/--
info: 'StationaryEnds.rep_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.rep_rest
/--
info: 'StationaryEnds.undil_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.undil_decay
/--
info: 'StationaryEnds.norm_ofLp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_ofLp_le
/--
info: 'StationaryEnds.norm_ofLpL_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_ofLpL_le
/--
info: 'StationaryEnds.e3_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.e3_transfer
/--
info: 'StationaryEnds.two_mass_div_eucR_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.two_mass_div_eucR_smul
/--
info: 'StationaryEnds.abs_stationaryMetric4D_sub_eta4_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_stationaryMetric4D_sub_eta4_le
/--
info: 'StationaryEnds.constructed_end_adm_mass_eq_M0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.constructed_end_adm_mass_eq_M0
/-! ### `StationaryEnds/UnrestrictedUniqueness.lean` -/

/--
info: 'StationaryEnds.Unrestricted.pow_isBigO_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pow_isBigO_pow
/--
info: 'StationaryEnds.Unrestricted.IsO.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.IsO.mono
/--
info: 'StationaryEnds.Unrestricted.IsO.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.IsO.add
/--
info: 'StationaryEnds.Unrestricted.IsO.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.IsO.sub
/--
info: 'StationaryEnds.Unrestricted.IsO.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.IsO.neg
/--
info: 'StationaryEnds.Unrestricted.IsO.const_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.IsO.const_smul
/--
info: 'StationaryEnds.Unrestricted.IsO.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.IsO.congr
/--
info: 'StationaryEnds.Unrestricted.isO_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_zero
/--
info: 'StationaryEnds.Unrestricted.IsO.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.IsO.sum
/--
info: 'StationaryEnds.Unrestricted.isO_zero_of_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_zero_of_continuousAt
/--
info: 'StationaryEnds.Unrestricted.IsO.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.IsO.mul
/--
info: 'StationaryEnds.Unrestricted.isO_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_coord
/--
info: 'StationaryEnds.Unrestricted.isO_sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_sqR
/--
info: 'StationaryEnds.Unrestricted.norm_sq_le_sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.norm_sq_le_sqR
/--
info: 'StationaryEnds.Unrestricted.isO_of_sqR_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_of_sqR_mul
/--
info: 'StationaryEnds.Unrestricted.diag_eq_zero_of_isO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.diag_eq_zero_of_isO
/--
info: 'StationaryEnds.Unrestricted.isO_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_of_diag
/--
info: 'StationaryEnds.Unrestricted.iteratedFDeriv_eq_zero_iff_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.iteratedFDeriv_eq_zero_iff_diag
/--
info: 'StationaryEnds.Unrestricted.isO_iff_jets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_iff_jets
/--
info: 'StationaryEnds.Unrestricted.isO_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_fderiv
/--
info: 'StationaryEnds.Unrestricted.analyticAt_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.analyticAt_pd
/--
info: 'StationaryEnds.Unrestricted.analyticOnNhd_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.analyticOnNhd_pd
/--
info: 'StationaryEnds.Unrestricted.isO_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_pd
/--
info: 'StationaryEnds.Unrestricted.eulerF_eq_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.eulerF_eq_fderiv
/--
info: 'StationaryEnds.Unrestricted.analyticAt_eulerF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.analyticAt_eulerF
/--
info: 'StationaryEnds.Unrestricted.isO_eulerF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_eulerF
/--
info: 'StationaryEnds.Unrestricted.eulerF_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.eulerF_congr
/--
info: 'StationaryEnds.Unrestricted.eulerF_add_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.eulerF_add_eventually
/--
info: 'StationaryEnds.Unrestricted.eulerF_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.eulerF_diag
/--
info: 'StationaryEnds.Unrestricted.analyticAt_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.analyticAt_diag
/--
info: 'StationaryEnds.Unrestricted.isO_succ_of_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_succ_of_euler
/--
info: 'StationaryEnds.Unrestricted.cmm_eq_zero_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.cmm_eq_zero_of_basis
/--
info: 'StationaryEnds.Unrestricted.isSymm_taylorTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isSymm_taylorTensor
/--
info: 'StationaryEnds.Unrestricted.iteratedFDeriv_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.iteratedFDeriv_pd
/--
info: 'StationaryEnds.Unrestricted.append_cc_eq_snoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.append_cc_eq_snoc
/--
info: 'StationaryEnds.Unrestricted.analyticOnNhd_flatLap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.analyticOnNhd_flatLap
/--
info: 'StationaryEnds.Unrestricted.isTraceFree_taylorTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isTraceFree_taylorTensor
/--
info: 'StationaryEnds.Unrestricted.isO_succ_of_stf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_succ_of_stf
/--
info: 'StationaryEnds.Unrestricted.PairO.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.mono
/--
info: 'StationaryEnds.Unrestricted.PairO.congr_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.congr_fun
/--
info: 'StationaryEnds.Unrestricted.PairO.same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.same
/--
info: 'StationaryEnds.Unrestricted.PairO.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.const
/--
info: 'StationaryEnds.Unrestricted.PairO.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.add
/--
info: 'StationaryEnds.Unrestricted.PairO.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.sub
/--
info: 'StationaryEnds.Unrestricted.PairO.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.neg
/--
info: 'StationaryEnds.Unrestricted.PairO.const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.const_mul
/--
info: 'StationaryEnds.Unrestricted.PairO.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.mul
/--
info: 'StationaryEnds.Unrestricted.PairO.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.sum
/--
info: 'StationaryEnds.Unrestricted.PairO.coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.coord
/--
info: 'StationaryEnds.Unrestricted.PairO.sqR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.sqR
/--
info: 'StationaryEnds.Unrestricted.PairO.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.inv
/--
info: 'StationaryEnds.Unrestricted.PairO.div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.div
/--
info: 'StationaryEnds.Unrestricted.MPairO.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.mono
/--
info: 'StationaryEnds.Unrestricted.VPairO.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.VPairO.mono
/--
info: 'StationaryEnds.Unrestricted.MPairO.congr_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.congr_fun
/--
info: 'StationaryEnds.Unrestricted.MPairO.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.add
/--
info: 'StationaryEnds.Unrestricted.MPairO.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.sub
/--
info: 'StationaryEnds.Unrestricted.MPairO.const_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.const_smul
/--
info: 'StationaryEnds.Unrestricted.MPairO.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.smul
/--
info: 'StationaryEnds.Unrestricted.MPairO.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.mul
/--
info: 'StationaryEnds.Unrestricted.MPairO.vecMulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.vecMulVec
/--
info: 'StationaryEnds.Unrestricted.MPairO.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.trace
/--
info: 'StationaryEnds.Unrestricted.VPairO.mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.VPairO.mulVec
/--
info: 'StationaryEnds.Unrestricted.PairO.dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.PairO.dot
/--
info: 'StationaryEnds.Unrestricted.VPairO.coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.VPairO.coord
/--
info: 'StationaryEnds.Unrestricted.MPairO.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.MPairO.const
/--
info: 'StationaryEnds.Unrestricted.isO_one_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_one_of_eq_zero
/--
info: 'StationaryEnds.Unrestricted.fderiv_eq_zero_of_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.fderiv_eq_zero_of_pd
/--
info: 'StationaryEnds.Unrestricted.pair_of_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_of_analytic
/--
info: 'StationaryEnds.Unrestricted.pd_sub_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pd_sub_eventually
/--
info: 'StationaryEnds.Unrestricted.isO_pd_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_pd_sub
/--
info: 'StationaryEnds.Unrestricted.pair_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_pd
/--
info: 'StationaryEnds.Unrestricted.eulerF_sub_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.eulerF_sub_eventually
/--
info: 'StationaryEnds.Unrestricted.flatLap_sub_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.flatLap_sub_eventually
/--
info: 'StationaryEnds.IsRadialEESolution.zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.zero_mem
/--
info: 'StationaryEnds.IsRadialEESolution.analyticAt_uM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.analyticAt_uM
/--
info: 'StationaryEnds.IsRadialEESolution.analyticAt_uJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.analyticAt_uJ
/--
info: 'StationaryEnds.IsRadialEESolution.analyticAt_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.analyticAt_g
/--
info: 'StationaryEnds.IsRadialEESolution.isO_pd_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.isO_pd_g
/--
info: 'StationaryEnds.IsRadialEESolution.isO_g_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.isO_g_sub_one
/--
info: 'StationaryEnds.IsRadialEESolution.continuousAt_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.continuousAt_g
/--
info: 'StationaryEnds.IsRadialEESolution.continuousAt_ginv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.continuousAt_ginv
/--
info: 'StationaryEnds.IsRadialEESolution.continuousAt_ginv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.continuousAt_ginv_apply
/--
info: 'StationaryEnds.IsRadialEESolution.eventually_inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.eventually_inv_mul
/--
info: 'StationaryEnds.IsRadialEESolution.isO_ginv_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsRadialEESolution.isO_ginv_sub_one
/--
info: 'StationaryEnds.Unrestricted.isO_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_const_mul
/--
info: 'StationaryEnds.Unrestricted.pair_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_g
/--
info: 'StationaryEnds.Unrestricted.isO_ginv_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isO_ginv_sub
/--
info: 'StationaryEnds.Unrestricted.pair_ginv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_ginv
/--
info: 'StationaryEnds.Unrestricted.pair_ginv_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_ginv_sub_one
/--
info: 'StationaryEnds.Unrestricted.pair_dMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_dMat
/--
info: 'StationaryEnds.Unrestricted.pair_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_W
/--
info: 'StationaryEnds.Unrestricted.analyticAt_ernstPF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.analyticAt_ernstPF
/--
info: 'StationaryEnds.Unrestricted.pair_ernstPF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_ernstPF
/--
info: 'StationaryEnds.Unrestricted.continuousAt_den' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.continuousAt_den
/--
info: 'StationaryEnds.Unrestricted.den_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.den_zero
/--
info: 'StationaryEnds.Unrestricted.pair_den' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_den
/--
info: 'StationaryEnds.Unrestricted.pair_piF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_piF
/--
info: 'StationaryEnds.Unrestricted.pair_HF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_HF
/--
info: 'StationaryEnds.Unrestricted.pair_sg_xx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_sg_xx
/--
info: 'StationaryEnds.Unrestricted.pair_radialKF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_radialKF
/--
info: 'StationaryEnds.Unrestricted.pair_metricRHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_metricRHS
/--
info: 'StationaryEnds.Unrestricted.eulerMat_eulerMat_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.eulerMat_eulerMat_apply
/--
info: 'StationaryEnds.Unrestricted.metric_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.metric_step
/--
info: 'StationaryEnds.Unrestricted.covLap_eq_flatLap_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.covLap_eq_flatLap_add
/--
info: 'StationaryEnds.Unrestricted.pair_chr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_chr
/--
info: 'StationaryEnds.Unrestricted.pair_lapRem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_lapRem
/--
info: 'StationaryEnds.Unrestricted.pair_ernstCoef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.pair_ernstCoef
/--
info: 'StationaryEnds.Unrestricted.ernst_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.ernst_step
/--
info: 'StationaryEnds.Unrestricted.eventuallyEq_zero_of_isO_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.eventuallyEq_zero_of_isO_all
/--
info: 'StationaryEnds.Unrestricted.taylorTensor_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.taylorTensor_sub
/--
info: 'StationaryEnds.Unrestricted.isTraceFree_of_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.isTraceFree_of_lt_two
/--
info: 'StationaryEnds.Unrestricted.potential_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.potential_step
/--
info: 'StationaryEnds.Unrestricted.differences_isO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.differences_isO
/--
info: 'StationaryEnds.Unrestricted.eqOn_ball_of_isO_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Unrestricted.eqOn_ball_of_isO_all
/--
info: 'StationaryEnds.analytic_radial_solution_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.analytic_radial_solution_unique
/--
info: 'StationaryEnds.openCube_eq_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.openCube_eq_ball
/--
info: 'StationaryEnds.IsPrescribedEndF.isRadialEESolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.IsPrescribedEndF.isRadialEESolution
/--
info: 'StationaryEnds.prescribedEndF_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribedEndF_unique
/--
info: 'StationaryEnds.uu_pd_const_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.uu_pd_const_fun
/--
info: 'StationaryEnds.eulerMat_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eulerMat_const
/--
info: 'StationaryEnds.flat_isRadialEESolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.flat_isRadialEESolution
/--
info: 'StationaryEnds.taylorTensor_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.taylorTensor_congr
/--
info: 'StationaryEnds.zero_moments_iff_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.zero_moments_iff_flat
/--
info: 'StationaryEnds.exists_nonflat_radialEESolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_nonflat_radialEESolution
/--
info: 'StationaryEnds.DecayingClosedOneForm.pos_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.DecayingClosedOneForm.pos_norm
/--
info: 'StationaryEnds.DecayingClosedOneForm.hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.DecayingClosedOneForm.hasFDerivAt
/--
info: 'StationaryEnds.DecayingClosedOneForm.continuousOn_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.DecayingClosedOneForm.continuousOn_fderiv
/--
info: 'StationaryEnds.potIntD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.potIntD_apply
/--
info: 'StationaryEnds.hasFDerivAt_potInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_potInt
/--
info: 'StationaryEnds.norm_potInt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_potInt_le
/--
info: 'StationaryEnds.norm_potIntD_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_potIntD_le
/--
info: 'StationaryEnds.continuousOn_potInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuousOn_potInt
/--
info: 'StationaryEnds.continuousOn_potIntD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuousOn_potIntD
/--
info: 'StationaryEnds.integrable_potInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.integrable_potInt
/--
info: 'StationaryEnds.integrable_potIntD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.integrable_potIntD
/--
info: 'StationaryEnds.hasFDerivAt_radialPotential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_radialPotential
/--
info: 'StationaryEnds.fderiv_radialPotential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.fderiv_radialPotential
/--
info: 'StationaryEnds.abs_radialPotential_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_radialPotential_le
/--
info: 'StationaryEnds.shift_unique_up_to_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.shift_unique_up_to_exact
/-! ### `StationaryEnds/VacuumEnd/CompactPrimitive.lean` -/

/--
info: 'StationaryEnds.ScaledClosedForm.inv_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.inv_smul_mem
/--
info: 'StationaryEnds.ScaledClosedForm.hasFDerivAt_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.hasFDerivAt_F
/--
info: 'StationaryEnds.ScaledClosedForm.anti'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.anti'
/--
info: 'StationaryEnds.ScaledClosedForm.self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.self_eq_zero
/--
info: 'StationaryEnds.ScaledClosedForm.contDiffOn_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.contDiffOn_integrand
/--
info: 'StationaryEnds.ScaledClosedForm.continuousOn_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.continuousOn_slice
/--
info: 'StationaryEnds.ScaledClosedForm.continuousOn_partialD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.continuousOn_partialD
/--
info: 'StationaryEnds.ScaledClosedForm.integrableOn_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.integrableOn_Ioc
/--
info: 'StationaryEnds.ScaledClosedForm.contDiffOn_compactPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.contDiffOn_compactPrimitive
/--
info: 'StationaryEnds.ScaledClosedForm.hasFDerivAt_compactPrimitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.hasFDerivAt_compactPrimitive
/--
info: 'StationaryEnds.ScaledClosedForm.partialD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.partialD_apply
/--
info: 'StationaryEnds.ScaledClosedForm.compactPrimitive_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.compactPrimitive_d
/--
info: 'StationaryEnds.ScaledClosedForm.compactPrimitive_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.compactPrimitive_self
/--
info: 'StationaryEnds.ScaledClosedForm.norm_compactPrimitive_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ScaledClosedForm.norm_compactPrimitive_le
/--
info: 'StationaryEnds.exists_C3_shift_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_C3_shift_primitive
/-! ### `StationaryEnds/VacuumEnd/PhysicalTwist.lean` -/

/--
info: 'StationaryEnds.eij_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eij_apply
/--
info: 'StationaryEnds.matBil_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.matBil_apply
/--
info: 'StationaryEnds.matBil_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.matBil_smul
/--
info: 'StationaryEnds.matBil_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.matBil_sub
/--
info: 'StationaryEnds.contDiffAt_matBil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_matBil
/--
info: 'StationaryEnds.ofLpL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ofLpL_apply
/--
info: 'StationaryEnds.fderiv_apply_eq_sum_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.fderiv_apply_eq_sum_pd
/--
info: 'StationaryEnds.hasFDerivAt_matBil_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.hasFDerivAt_matBil_comp
/--
info: 'StationaryEnds.fderiv_matBil_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.fderiv_matBil_comp_apply
/--
info: 'StationaryEnds.matBil_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.matBil_cyclic
/--
info: 'StationaryEnds.matBil_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.matBil_anti
/--
info: 'StationaryEnds.posDef_of_near_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.posDef_of_near_one
/--
info: 'StationaryEnds.exists_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_radius
/--
info: 'StationaryEnds.mem_openCube_of_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.mem_openCube_of_eucR
/--
info: 'StationaryEnds.compactData_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.compactData_U
/--
info: 'StationaryEnds.kelvinMetric_posDef_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinMetric_posDef_of
/--
info: 'StationaryEnds.norm_eq_eucR_ofLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_eq_eucR_ofLp
/--
info: 'StationaryEnds.twistMat_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistMat_anti
/--
info: 'StationaryEnds.twistFormE3_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistFormE3_anti
/--
info: 'StationaryEnds.eventually_scDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eventually_scDom
/--
info: 'StationaryEnds.contDiffAt_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_slice
/--
info: 'StationaryEnds.contDiffAt_w2Sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_w2Sc
/--
info: 'StationaryEnds.contDiffAt_w1Sc_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_w1Sc_U
/--
info: 'StationaryEnds.contDiffAt_twMatSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_twMatSc
/--
info: 'StationaryEnds.twistMat_scale_w1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistMat_scale_w1
/--
info: 'StationaryEnds.twistMat_scale_w2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistMat_scale_w2
/--
info: 'StationaryEnds.twistMat_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistMat_eventually
/--
info: 'StationaryEnds.contDiffAt_twistMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_twistMat
/--
info: 'StationaryEnds.contDiffAt_twistFormE3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_twistFormE3
/-! ### `StationaryEnds/VacuumEnd/ScaledTwist.lean` -/

/--
info: 'StationaryEnds.sqR_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqR_smul
/--
info: 'StationaryEnds.sqrt_sqR_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrt_sqR_smul
/--
info: 'StationaryEnds.eucR_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_smul
/--
info: 'StationaryEnds.kelvin_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvin_smul
/--
info: 'StationaryEnds.reflMat_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.reflMat_smul
/--
info: 'StationaryEnds.eucR_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_pos_iff
/--
info: 'StationaryEnds.kelvin_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvin_ne_zero
/--
info: 'StationaryEnds.sqrt_sqR_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.sqrt_sqR_kelvin
/--
info: 'StationaryEnds.continuous_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuous_eucR
/--
info: 'StationaryEnds.abs_le_eucR'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_le_eucR'
/--
info: 'StationaryEnds.kelvin_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvin_inv_smul
/--
info: 'StationaryEnds.kelvinErnstY_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinErnstY_scale
/--
info: 'StationaryEnds.ernstVf_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstVf_scale
/--
info: 'StationaryEnds.ernstOmegaf_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.ernstOmegaf_scale
/--
info: 'StationaryEnds.kelvinMetric_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinMetric_scale
/--
info: 'StationaryEnds.kelvinInv_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinInv_scale
/--
info: 'StationaryEnds.pd_dilate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_dilate
/--
info: 'StationaryEnds.twistComp_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistComp_scale
/--
info: 'StationaryEnds.isOpen_scDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isOpen_scDom
/--
info: 'StationaryEnds.scDom_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.scDom_ne_zero
/--
info: 'StationaryEnds.scDom_eucR_kq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.scDom_eucR_kq
/--
info: 'StationaryEnds.radS_ne_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.radS_ne_zero_of_ne
/--
info: 'StationaryEnds.contDiffAt_ernstV_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_ernstV_comp
/--
info: 'StationaryEnds.contDiffAt_det3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_det3
/--
info: 'StationaryEnds.contDiffAt_kq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_kq
/--
info: 'StationaryEnds.contDiffAt_rkel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_rkel
/--
info: 'StationaryEnds.contDiffAt_zSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_zSc
/--
info: 'StationaryEnds.contDiffAt_vSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_vSc
/--
info: 'StationaryEnds.contDiffAt_w1Sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_w1Sc
/--
info: 'StationaryEnds.contDiffAt_gamSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_gamSc
/--
info: 'StationaryEnds.det_gamSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.det_gamSc
/--
info: 'StationaryEnds.top_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.top_add_one_le
/--
info: 'StationaryEnds.contDiffAt_pd_param' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_pd_param
/--
info: 'StationaryEnds.contDiffAt_twSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_twSc
/--
info: 'StationaryEnds.eucR_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_smul_le
/--
info: 'StationaryEnds.contDiffAt_fderiv_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_fderiv_of
/--
info: 'StationaryEnds.divQuot_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.divQuot_spec
/--
info: 'StationaryEnds.contDiffAt_divQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_divQuot
/-! ### `StationaryEnds/VacuumEnd/TwistAsymptotics.lean` -/

/--
info: 'StationaryEnds.isCompact_unitSph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isCompact_unitSph
/--
info: 'StationaryEnds.isCompact_paramSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.isCompact_paramSet
/--
info: 'StationaryEnds.paramSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.paramSet_subset
/--
info: 'StationaryEnds.polar_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.polar_mem
/--
info: 'StationaryEnds.continuousOn_twMatSc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.continuousOn_twMatSc
/--
info: 'StationaryEnds.twistForm_decay_of_J0_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistForm_decay_of_J0_zero
/--
info: 'StationaryEnds.scaledClosedForm_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.scaledClosedForm_twist
/--
info: 'StationaryEnds.kq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kq_zero
/--
info: 'StationaryEnds.vSc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.vSc_zero
/--
info: 'StationaryEnds.gamSc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.gamSc_zero
/--
info: 'StationaryEnds.w1Sc_zero_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.w1Sc_zero_fun
/--
info: 'StationaryEnds.eucR_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.eucR_eq_sqrt
/--
info: 'StationaryEnds.pd_inv_eucR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_inv_eucR
/--
info: 'StationaryEnds.matBil_twMatSc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.matBil_twMatSc_zero
/--
info: 'StationaryEnds.triple_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.triple_smul
/--
info: 'StationaryEnds.twistForm_monopole' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistForm_monopole
/-! ### `StationaryEnds/VacuumEndComplete.lean` -/

/--
info: 'StationaryEnds.exists_gEv_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_gEv_posDef
/--
info: 'StationaryEnds.exterior_gamma_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exterior_gamma_posDef
/--
info: 'StationaryEnds.twistFormE3_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistFormE3_closed
/--
info: 'StationaryEnds.twistForm_decay_J0_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistForm_decay_J0_zero
/--
info: 'StationaryEnds.exists_C3_shift_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.exists_C3_shift_twist
/--
info: 'StationaryEnds.twistForm_monopole_of_J0_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.twistForm_monopole_of_J0_ne_zero
/--
info: 'StationaryEnds.toLpL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.toLpL_apply
/--
info: 'StationaryEnds.toLp_mem_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.toLp_mem_exterior
/--
info: 'StationaryEnds.contDiffAt_shiftComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.contDiffAt_shiftComp
/--
info: 'StationaryEnds.pd_shiftComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pd_shiftComp
/--
info: 'StationaryEnds.matBil_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.matBil_single
/--
info: 'StationaryEnds.shiftComp_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.shiftComp_twist
/--
info: 'StationaryEnds.norm_shiftComp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.norm_shiftComp_le
/--
info: 'StationaryEnds.abs_one_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_one_apply_le
/--
info: 'StationaryEnds.abs_reflMat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_reflMat_le
/--
info: 'StationaryEnds.kelvinMetric_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kelvinMetric_sub_one
/--
info: 'StationaryEnds.abs_conj_reflMat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.abs_conj_reflMat_le
/--
info: 'StationaryEnds.tendsto_kelvinMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_kelvinMetric
/--
info: 'StationaryEnds.tendsto_gEv_kelvin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_gEv_kelvin
/--
info: 'StationaryEnds.tendsto_shiftComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_shiftComp
/--
info: 'StationaryEnds.tendsto_ernstVf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_ernstVf
/--
info: 'StationaryEnds.tendsto_vacuumMetric4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.tendsto_vacuumMetric4
/--
info: 'StationaryEnds.prescribed_moments_4d_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribed_moments_4d_vacuum
/--
info: 'StationaryEnds.prescribed_moments_nut_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.prescribed_moments_nut_obstruction
/--
info: 'StationaryEnds.pot_fst_ne_zero_of_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pot_fst_ne_zero_of_jet
/--
info: 'StationaryEnds.pot_snd_ne_zero_of_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.pot_snd_ne_zero_of_jet
/--
info: 'StationaryEnds.kerr_4d_vacuum_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.kerr_4d_vacuum_witness
/--
info: 'StationaryEnds.zero_mass_dipole_4d_vacuum_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.zero_mass_dipole_4d_vacuum_witness
