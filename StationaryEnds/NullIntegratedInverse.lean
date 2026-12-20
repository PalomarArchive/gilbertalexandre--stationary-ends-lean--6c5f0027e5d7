module

public import StationaryEnds.STFNullComplete

/-!
# Reversion on the half-radius disc

Integrating before substitution cancels the derivative factor in the
power-difference estimate. Thus the whole radius is available for
the inverse series, without shrinking the argument in the Lipschitz bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] [NormOneClass B] [CompleteSpace B]
  {r ρ : ℝ}

omit [CompleteSpace B] in
lemma primitive_term_lipschitz (hr : 0 < r) (N : SeriesL1 B r)
    {w v : SeriesL1 B ρ} (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) (n : ℕ) :
    ‖compTerm (integS N) w (n+1) - compTerm (integS N) v (n+1)‖ ≤
      ‖sc N n‖ * ‖w - v‖ := by
  rw [compTerm,compTerm,← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_constS,cf_integS_succ hr.ne',norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹),← norm_cf_mul_pow hr]
  refine (mul_le_mul_of_nonneg_left (norm_pow_succ_sub_le hw hv n)
    (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹ * ‖cf N n‖)).trans_eq ?_
  field_simp

lemma primitive_lipschitz (hr : 0 < r) (N : SeriesL1 B r)
    {w v : SeriesL1 B ρ} (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖compS (integS N) w - compS (integS N) v‖ ≤ ‖N‖ * ‖w - v‖ := by
  let t := fun n => compTerm (integS N) w n - compTerm (integS N) v n
  have hs : Summable t := (summable_compTerm hr (integS N) hw).of_norm.sub
    (summable_compTerm hr (integS N) hv).of_norm
  have he : compS (integS N) w - compS (integS N) v = ∑' n, t (n+1) := by
    rw [compS,compS,← (summable_compTerm hr (integS N) hw).of_norm.tsum_sub
      (summable_compTerm hr (integS N) hv).of_norm,hs.tsum_eq_zero_add]
    simp only [t,compTerm,pow_zero,sub_self,zero_add]
  rw [he,norm_eq_tsum N]
  exact tsum_of_norm_bounded ((summable_norm N).hasSum.mul_right _)
    (primitive_term_lipschitz hr N hw hv)

/-- Picard substitution of the primitive correction in the coefficient algebra. -/
def primitiveStep (N : SeriesL1 B r) (w : SeriesL1 B (r/2)) :=
  idS - compS (integS N) w

lemma primitive_maps (hr : 0 < r) {N : SeriesL1 B r} (hN : ‖N‖ ≤ 1/2) :
    Set.MapsTo (primitiveStep N) (invSet r) (invSet r) := by
  intro w hw
  refine ⟨?_,?_⟩
  · have hi := norm_integS_le N
    rw [abs_of_pos hr] at hi
    refine (norm_sub_le _ _).trans ((add_le_add (norm_idS (by positivity : 0 ≤ r/2))
      (norm_compS_le hr _ hw.1)).trans ?_)
    nlinarith
  · rw [primitiveStep,cf_sub,cf_idS (by positivity),cf_compS hr _ hw.1]
    rw [ite_eq_right_iff.mpr (by norm_num),zero_sub,neg_eq_zero]
    refine (tsum_congr fun d => ?_).trans tsum_zero
    rcases d with _|d
    · rw [cf_integS_zero,zero_mul]
    · rw [cf_pow_zero,hw.2,zero_pow (Nat.succ_ne_zero d),mul_zero]

lemma primitive_contracts (hr : 0 < r) {N : SeriesL1 B r} (hN : ‖N‖ ≤ 1/2) :
    ContractingWith (1 / 2) ((primitive_maps hr hN).restrict (primitiveStep N) (invSet r)
      (invSet r)) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun w v => ?_⟩
  rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
  change ‖primitiveStep N w - primitiveStep N v‖ ≤ ↑((1/2 : NNReal)) * ‖w.val - v.val‖
  rw [primitiveStep,primitiveStep,sub_sub_sub_cancel_left,norm_sub_rev]
  simpa using (primitive_lipschitz hr N w.property.1 v.property.1).trans
    (mul_le_mul_of_nonneg_right hN (norm_nonneg _))

theorem primitive_inverse (hr : 0 < r) {P : SeriesL1 B r} (h0 : cf P 0 = 1)
    (hP : ‖P - 1‖ ≤ 1/2) :
    ∃ w : SeriesL1 B (r/2), ‖w‖ ≤ r ∧ cf w 0 = 0 ∧
      coeffPS w = cinv (integPS (coeffPS P)) := by
  have hz : (0 : SeriesL1 B (r/2)) ∈ invSet r := ⟨by simp [hr.le],cf_zero 0⟩
  obtain ⟨w,hw,hfix,-⟩ := ContractingWith.exists_fixedPoint' (isClosed_invSet _).isComplete
    (primitive_maps hr hP) (primitive_contracts hr hP) hz (edist_ne_top _ _)
  have he : integS P = integS (P - 1) + idS := by
    rw [map_sub,idS,sub_add_cancel]
  have hsw : compS (integS P) w = idS := by
    rw [he,compS_add hr _ _ hw.1,compS_idS hr,add_comm]
    exact (sub_eq_iff_eq_add.mp (show idS - compS (integS (P - 1)) w = w from hfix)).symm
  have hs : coeffPS (integS P) = integPS (coeffPS P) :=
    eq_integPS (derivative_coeffPS_integS hr.ne' P) (constantCoeff_coeffPS_integS _)
  refine ⟨w,hw.1,hw.2,?_⟩
  rw [← hs]
  refine eq_cinv ?_ ?_ ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_coeffPS,cf_integS_zero]
  · rw [coeff_coeffPS,cf_integS_succ hr.ne' P 0,h0]
    simp
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_coeffPS,hw.2]
  · rw [← coeffPS_compS hr _ hw.1 hw.2,hsw,coeffPS_idS (by positivity)]

end SeriesL1

end StationaryEnds
