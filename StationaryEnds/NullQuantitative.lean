module

public import StationaryEnds.NullJetMajorants

/-!
# Explicit unit-mass estimates for the null-data map

The inverse and both composed series are constructed in weighted ℓ¹.
Their norms bound the factorially normalized coefficients directly,
with radius 1/(32CL) and constants 1 and 100C²L².
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] [NormOneClass B] [CompleteSpace B]
  {r ρ : ℝ}

variable {P Q : PowerSeries B} {C L : ℝ}

omit [CompleteSpace B] [NormedAlgebra ℝ B] in
lemma inverse_bound {x : SeriesL1 B r} (hx : ‖x‖ ≤ 31/225)
    : ‖ninv x‖ ≤ 225/194 := by
  refine (norm_ninv_le (by linarith : ‖x‖ < 1)).trans ?_
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

namespace JetMajorants

variable (H : JetMajorants P Q r C L)

def currentNumerator := H.J * invSqrtOnePlus (H.F - 1)

def curvatureNumerator := (2 * H.D ^ 2 - H.F * H.D₂) * (ninv (H.F - 1)) ^ 6

lemma norm_current : ‖H.currentNumerator‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  have hb := H.normF
  have hi := inverse_bound ((norm_sqrtOnePlus_sub_one_le
    (by linarith : ‖H.F - 1‖ ≤ 1/2)).trans hb)
  exact (mul_le_mul H.normJ hi (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/15)).trans (by norm_num)

omit [CompleteSpace B] in
lemma norm_curvature : ‖H.curvatureNumerator‖ ≤ 100 * C ^ 2 * L ^ 2 := by
  have hF : ‖H.F‖ ≤ 2 := by
    calc
      _ = ‖(H.F - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖H.F - 1‖ + ‖(1 : SeriesL1 B r)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [H.normF]
  have hD : ‖2 * H.D ^ 2‖ ≤ 18 * C^2 * L^2 := by
    refine (norm_two_mul_le _).trans ?_
    exact (mul_le_mul_of_nonneg_left ((norm_pow_le _ 2).trans
      (pow_le_pow_left₀ (norm_nonneg _) H.normD _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hD₂ : ‖H.F * H.D₂‖ ≤ 16 * C^2 * L^2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hF H.normD₂ (norm_nonneg _)
      (by norm_num)).trans_eq (by ring))
  have hi := (norm_pow_le (ninv (H.F - 1)) 6).trans
    (pow_le_pow_left₀ (norm_nonneg _) (inverse_bound H.normF) 6)
  have hn : ‖2 * H.D ^ 2 - H.F * H.D₂‖ ≤ 34 * C^2 * L^2 :=
    (norm_sub_le _ _).trans ((add_le_add hD hD₂).trans_eq (by ring))
  refine (norm_mul_le _ _).trans ((mul_le_mul hn hi (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_comm _ (((225:ℝ)/194)^6),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C)) (sq_nonneg L)

lemma current_series :
    coeffPS H.currentNumerator = Q * invPS (sqrtPS (coeffPS H.F)) := by
  have h0 : cf (H.F - 1) 0 = 0 := by rw [cf_sub,H.unit,cf_one]; simp
  rw [currentNumerator,map_mul,H.current,coeffPS_invSqrtOnePlus
    (H.normF.trans (by norm_num)) h0,add_sub_cancel]

omit [NormOneClass B] in
lemma curvature_series :
    coeffPS H.curvatureNumerator = nullIntegrand (coeffPS H.F) (invPS (coeffPS H.F)) := by
  have hx : ‖H.F - 1‖ < 1 := H.normF.trans_lt (by norm_num)
  simp only [curvatureNumerator,nullIntegrand,map_mul,map_sub,map_pow,map_ofNat,
    H.derivative₂,H.derivative₁,coeffPS_ninv hx H.unit]

/-- The integrated inverse and both series are constructed in one disc. -/
theorem weighted (H : JetMajorants P Q r C L) (hr : 0 < r) :
    ∃ φ R : SeriesL1 B (r/2), coeffPS φ = (pairFwd P Q).1 ∧
      coeffPS R = (pairFwd P Q).2 ∧ ‖φ‖ ≤ 1 ∧ ‖R‖ ≤ 100 * C^2 * L^2 := by
  have h₀ : cf (H.F ^ 2) 0 = 1 := by rw [cf_pow_zero,H.unit,one_pow]
  obtain ⟨w,hw,hw₀,hc⟩ := primitive_inverse hr h₀ (H.normSq.le.trans (by norm_num))
  rw [map_pow] at hc
  refine ⟨compS H.currentNumerator w,compS H.curvatureNumerator w,?_,?_,
    (norm_compS_le hr _ hw).trans H.norm_current,
    (norm_compS_le hr _ hw).trans H.norm_curvature⟩
  · rw [coeffPS_compS hr _ hw hw₀,H.current_series,hc,H.square]
    rfl
  · rw [coeffPS_compS hr _ hw hw₀,H.curvature_series,hc,H.square]
    rfl

end JetMajorants

omit [CompleteSpace B] [NormOneClass B] in
lemma jet_bound (hr : 0 < ρ) {u : SeriesL1 B ρ} (he : coeffPS u = P)
    {D : ℝ} (hu : ‖u‖ ≤ D) (n : ℕ) :
    ‖psJet P n‖ ≤ D * (1/ρ)^n * n.factorial := by
  rw [← he,psJet,coeff_coeffPS]
  exact (norm_jet_le hr u n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity))

/-- Unit mass, with the potential and curvature constants separated. -/
theorem quantitative_null_pair (h : NullMomentData (psJet P) (psJet Q) C L) (j : ℕ) :
    ‖psJet (pairFwd P Q).1 j‖ ≤ (32 * C * L)^j * j.factorial ∧
    ‖psJet (pairFwd P Q).2 j‖ ≤ 100 * C^2 * L^2 * (32 * C * L)^j * j.factorial := by
  have hC : 0 < C := zero_lt_one.trans_le h.one_le_C
  have hL := h.L_pos
  let b := 1/(16*C*L)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨H⟩ := jet_majorants h hb le_rfl
  obtain ⟨φ,R,hφ,hR,bφ,bR⟩ := H.weighted hb
  have e : 1/(b/2) = 32*C*L := by unfold b; field_simp; ring
  have h₁ := jet_bound (half_pos hb) hφ bφ j
  have h₂ := jet_bound (half_pos hb) hR bR j
  rw [e,one_mul] at h₁
  rw [e] at h₂
  exact ⟨h₁,h₂⟩

theorem quantitative_null (h : NullMomentData (psJet P) (psJet Q) C L) (j : ℕ) :
    ‖psJet (pairFwd P Q).1 j‖ + ‖psJet (pairFwd P Q).2 j‖ ≤
      (1 + 100 * C^2 * L^2) * (32 * C * L)^j * j.factorial := by
  obtain ⟨h₁,h₂⟩ := quantitative_null_pair h j
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end SeriesL1

end StationaryEnds
