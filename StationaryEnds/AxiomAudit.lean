module

public import StationaryEnds

/-!
# Axiom audit for `StationaryEnds`

Every named `theorem` declaration (114 in total) across the seven library modules is checked at
build time with `#guard_msgs in #print axioms` to depend only on Lean's standard axioms `propext`,
`Classical.choice` and `Quot.sound` (or a subset).
-/

/-- info: 'StationaryEnds.norm_tprod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.norm_tprod

/-- info: 'StationaryEnds.norm_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.norm_reindex

/-- info: 'StationaryEnds.stfProj_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.stfProj_idem

/-- info: 'StationaryEnds.inner_stfProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.inner_stfProj

/-- info: 'StationaryEnds.norm_stfProj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.norm_stfProj_le

/-- info: 'StationaryEnds.stfProj_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.stfProj_reindex

/-- info: 'StationaryEnds.symz_symz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.symz_symz

/-- info: 'StationaryEnds.inner_symz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.inner_symz

/-- info: 'StationaryEnds.symz_of_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.symz_of_isSymm

/-- info: 'StationaryEnds.isSymm_symz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.isSymm_symz

/-- info: 'StationaryEnds.stfProj_symz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.stfProj_symz

/-- info: 'StationaryEnds.contrR_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.contrR_mem

/-- info: 'StationaryEnds.norm_stfMul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.norm_stfMul_le

/-- info: 'StationaryEnds.stfMul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.stfMul_mem

/-- info: 'StationaryEnds.stfMul_stfProj_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.stfMul_stfProj_left

/-- info: 'StationaryEnds.stfMul_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.stfMul_comm

/-- info: 'StationaryEnds.stfMul_stfProj_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.stfMul_stfProj_right

/-- info: 'StationaryEnds.stfMul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.stfMul_assoc

/-- info: 'StationaryEnds.norm_gmul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.norm_gmul_le

/-- info: 'StationaryEnds.l1_convolution_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.l1_convolution_le

/-- info: 'StationaryEnds.l1_norm_gmul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.l1_norm_gmul_le

/-- info: 'StationaryEnds.projected_leibniz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.projected_leibniz

/-- info: 'StationaryEnds.projected_leibniz_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.projected_leibniz_iterate

/-- info: 'StationaryEnds.c_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.c_eq

/-- info: 'StationaryEnds.c_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.c_self

/-- info: 'StationaryEnds.c_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.c_eq_zero_of_lt

/-- info: 'StationaryEnds.c_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.c_curvature

/-- info: 'StationaryEnds.c_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.c_diag

/-- info: 'StationaryEnds.c_diag_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.c_diag_zero

/-- info: 'StationaryEnds.m3_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.m3_identity

/-- info: 'StationaryEnds.m3_at_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.m3_at_origin

/-- info: 'StationaryEnds.m3_formal_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.m3_formal_powers

/-- info: 'StationaryEnds.m4_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.m4_inversion

/-- info: 'StationaryEnds.m4_dw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.m4_dw

/-- info: 'StationaryEnds.kerrF_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.kerrF_hasDerivAt

/-- info: 'StationaryEnds.kerrFw_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.kerrFw_hasDerivAt

/-- info: 'StationaryEnds.kerr_ray_ricci' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.kerr_ray_ricci

/-- info: 'StationaryEnds.hansenSeq_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.hansenSeq_succ

/-- info: 'StationaryEnds.hansenSeq_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.hansenSeq_linear

/-- info: 'StationaryEnds.hansenSeq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.hansenSeq_zero

/-- info: 'StationaryEnds.hansenSeq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.hansenSeq_neg

/-- info: 'StationaryEnds.factorialBound_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.factorialBound_scale

/-- info: 'StationaryEnds.factorialBound_scale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.factorialBound_scale_iff

/-- info: 'StationaryEnds.factorialClass_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.factorialClass_isometry

/-- info: 'StationaryEnds.factorial_rescale_leaves_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.factorial_rescale_leaves_class

/-- info: 'StationaryEnds.rot_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rot_inner

/-- info: 'StationaryEnds.norm_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.norm_rot

/-- info: 'StationaryEnds.factorialClass_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.factorialClass_rot

/-- info: 'StationaryEnds.rot_tprod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rot_tprod

/-- info: 'StationaryEnds.rot_mem_stf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rot_mem_stf

/-- info: 'StationaryEnds.rot_stfProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rot_stfProj

/-- info: 'StationaryEnds.rot_stfMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rot_stfMul

/-- info: 'StationaryEnds.abs_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.abs_le_norm

/-- info: 'StationaryEnds.norm_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.norm_le_of_abs_le

/-- info: 'StationaryEnds.hs_max_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.hs_max_equiv

/-- info: 'StationaryEnds.qWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.qWeight_pos

/-- info: 'StationaryEnds.choose_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.choose_mul_le

/-- info: 'StationaryEnds.qWeight_submul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.qWeight_submul

/-- info: 'StationaryEnds.qWeight_sum_submul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.qWeight_sum_submul

/-- info: 'StationaryEnds.deriv_monomial_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.deriv_monomial_cost

/-- info: 'StationaryEnds.deriv_radial_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.deriv_radial_cost

/-- info: 'StationaryEnds.euler_minus_one_inv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.euler_minus_one_inv_bound

/-- info: 'StationaryEnds.der_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.der_mul

/-- info: 'StationaryEnds.lap_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.lap_mul

/-- info: 'StationaryEnds.euler_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.euler_mul

/-- info: 'StationaryEnds.D_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.D_s

/-- info: 'StationaryEnds.lap_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.lap_s

/-- info: 'StationaryEnds.euler_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.euler_s

/-- info: 'StationaryEnds.grad_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.grad_s

/-- info: 'StationaryEnds.euler_spow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.euler_spow

/-- info: 'StationaryEnds.D_spow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.D_spow

/-- info: 'StationaryEnds.lap_spow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.lap_spow

/-- info: 'StationaryEnds.lap_radial_power_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.lap_radial_power_mul

/-- info: 'StationaryEnds.liftRatio_n2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.liftRatio_n2

/-- info: 'StationaryEnds.liftRatio_n3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.liftRatio_n3

/-- info: 'StationaryEnds.choose_two_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.choose_two_step

/-- info: 'StationaryEnds.liftRatio_ge4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.liftRatio_ge4

/-- info: 'StationaryEnds.lap_monomial_coeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.lap_monomial_coeff_le

/-- info: 'StationaryEnds.defect_ratio_lt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.defect_ratio_lt_quarter

/-- info: 'StationaryEnds.neumann_laplace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.neumann_laplace_bound

/-- info: 'StationaryEnds.rampF_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_nonneg

/-- info: 'StationaryEnds.rampF_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_eq_sqrt

/-- info: 'StationaryEnds.rampF_half_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_half_left

/-- info: 'StationaryEnds.rampF_at_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_at_left

/-- info: 'StationaryEnds.rampF_at_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_at_right

/-- info: 'StationaryEnds.rampF_two_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_two_mul_right

/-- info: 'StationaryEnds.left_ramp_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.left_ramp_energy

/-- info: 'StationaryEnds.right_ramp_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.right_ramp_energy

/-- info: 'StationaryEnds.middle_energy_antideriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.middle_energy_antideriv

/-- info: 'StationaryEnds.total_ramp_dirichlet_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.total_ramp_dirichlet_budget

/-- info: 'StationaryEnds.sqrt_budget_le_half_add_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.sqrt_budget_le_half_add_three

/-- info: 'StationaryEnds.lapse_log_oscillation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.lapse_log_oscillation_bound

/-- info: 'StationaryEnds.q_density_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.q_density_upper_bound

/-- info: 'StationaryEnds.general_p_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.general_p_density_bound

/-- info: 'StationaryEnds.q_antideriv_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.q_antideriv_hasDerivAt

/-- info: 'StationaryEnds.q_length_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.q_length_uniform_bound

/-- info: 'StationaryEnds.gamma_completeness_of_q_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.gamma_completeness_of_q_completeness

/-- info: 'StationaryEnds.exponent_two_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.exponent_two_unbounded

/-- info: 'StationaryEnds.rampF_eq_zero_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_eq_zero_of_le_half

/-- info: 'StationaryEnds.rampF_eq_zero_of_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_eq_zero_of_two_mul_le

/-- info: 'StationaryEnds.rampF_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_continuous

/-- info: 'StationaryEnds.rampF_dirichlet_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.rampF_dirichlet_integral

/-- info: 'StationaryEnds.q_length_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.q_length_integral_le

/-- info: 'StationaryEnds.q_length_integral_uniform_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.q_length_integral_uniform_le

/-- info: 'StationaryEnds.subcritical_weight_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.subcritical_weight_integral_le

/-- info: 'StationaryEnds.borderline_majorant_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.borderline_majorant_integral

/-- info: 'StationaryEnds.borderline_majorant_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.borderline_majorant_unbounded

/-- info: 'StationaryEnds.ernst_hyperboloid_metric_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.ernst_hyperboloid_metric_pullback

/-- info: 'StationaryEnds.ernst_third_component_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.ernst_third_component_vanishes

/-- info: 'StationaryEnds.factoredW_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.factoredW_mulVec_self

/-- info: 'StationaryEnds.factoredW_quad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.factoredW_quad_eq

/-- info: 'StationaryEnds.factored_constraint_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.factored_constraint_preserved

/-- info: 'StationaryEnds.hansenSeq_zero_ricci' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.hansenSeq_zero_ricci

/-- info: 'StationaryEnds.unique_origin_centering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StationaryEnds.unique_origin_centering
