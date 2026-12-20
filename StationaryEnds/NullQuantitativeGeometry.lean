module

public import StationaryEnds.NullQuantitative
public import StationaryEnds.Completion.NullLists

/-!
# The explicit null-data estimate on canonical tensors

The weighted-series estimates apply to the actual trace-free covariant
derivatives. Dividing the moments by the absolute mass in the norm
bounds handles arbitrary nonzero mass, including negative mass.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace CanonicalJets
open SeriesL1 Marked

variable {P : Orbit} {m C L : ℝ}

lemma scaled_moment (T : (n : ℕ) → Tensor n) (hT : ∀ n, T n ∈ stf n)
    (m : ℝ) (n : ℕ) :
    ‖psJet (m⁻¹ • momentSeries T) n‖ = |m|⁻¹ * ‖T n‖ := by
  have he : psJet (m⁻¹ • momentSeries T) n = m⁻¹ • psJet (momentSeries T) n := by
    rw [psJet,coeff_smul,psJet,smul_comm]
  rw [he,psJet_momentSeries,norm_smul,Real.norm_eq_abs,abs_inv,STFAlg.norm_single (hT n)]

lemma scaled_pair (h : Centered P m) :
    psJet (m⁻¹ • momentSeries P.mass) 0 = 1 ∧
    psJet (m⁻¹ • momentSeries P.current) 0 = 0 ∧
    psJet (m⁻¹ • momentSeries P.mass) 1 = 0 := by
  simp only [psJet,coeff_smul,mass_series,current_series,h.jetM,h.jetJ,h.jet1,
    Algebra.algebraMap_eq_smul_one,smul_zero,inv_smul_smul₀ h.nonzero,
    Nat.factorial_zero,Nat.cast_one,one_smul]
  simp

/-- In the weighted algebra the lower bound on the normalized constant
comes from the zeroth mass moment. -/
lemma Centered.moment_majorant (h : Centered P m) (hL : 0 < L)
    (hb : ∀ n, ‖P.mass n‖ + ‖P.current n‖ ≤ C * L^n * n.factorial) :
    NullMomentData (psJet (m⁻¹ • momentSeries P.mass))
      (psJet (m⁻¹ • momentSeries P.current)) (C/|m|) L := by
  obtain ⟨hm,hj,-⟩ := P.bounds
  obtain ⟨hM,hJ,h₁⟩ := scaled_pair h
  have he (n : ℕ) :
      ‖psJet (m⁻¹ • momentSeries P.mass) n‖ + ‖psJet (m⁻¹ • momentSeries P.current) n‖ ≤
        C / |m| * L ^ n * n.factorial := by
    rw [scaled_moment _ hm,scaled_moment _ hj,← mul_add]
    exact (mul_le_mul_of_nonneg_left (hb n) (by positivity : 0 ≤ |m|⁻¹)).trans_eq (by ring)
  refine ⟨?_,hL,he,hM,hJ,h₁⟩
  simpa only [hM,hJ,norm_one,norm_zero,add_zero,pow_zero,Nat.factorial_zero,
    Nat.cast_one,mul_one] using he 0

lemma norm_encoded {k : ℕ} (T : ListOfRank k) (hT : ∀ n, T n ∈ stf (k+n)) (n : ℕ) :
    ‖psJet (encode T) n‖ = ‖T n‖ := by
  rw [encoded_jet]
  exact STFAlg.norm_single (hT n)

lemma norm_scaled (A : PowerSeries STFAlg) (j : ℕ) :
    ‖psJet (m • A) j‖ = |m| * ‖psJet A j‖ := by
  have he : psJet (m • A) j = m • psJet A j := by rw [psJet,coeff_smul,psJet,smul_comm]
  rw [he,norm_smul,Real.norm_eq_abs]

/-- The first component acquires one factor of the absolute mass under
rescaling. The trace-free Ricci sequence is unchanged. -/
theorem Centered.quantitative_components (h : Centered P m) (hL : 0 < L)
    (hb : ∀ n, ‖P.mass n‖ + ‖P.current n‖ ≤ C * L^n * n.factorial) (j : ℕ) :
    ‖spinList P m j‖ ≤ |m| * (32 * (C/|m|) * L)^j * j.factorial ∧
    ‖ricciList P m j‖ ≤ 100 * (C/|m|)^2 * L^2 * (32 * (C/|m|) * L)^j * j.factorial := by
  obtain ⟨hφ,hR⟩ := quantitative_null_pair (h.moment_majorant hL hb) j
  have he := (encode_lists P m).trans h.null_data
  rw [pairFwdMass,Prod.mk.injEq] at he
  rw [← norm_encoded (spinList P m) (fun _ => stfProj_mem _) j,
    ← norm_encoded (ricciList P m) (fun _ => stfProj_mem _) j,
    he.1,he.2,norm_scaled]
  exact ⟨(mul_le_mul_of_nonneg_left hφ (abs_nonneg m)).trans_eq (mul_assoc _ _ _).symm,hR⟩

theorem Centered.quantitative (h : Centered P m) (hL : 0 < L)
    (hb : ∀ n, ‖P.mass n‖ + ‖P.current n‖ ≤ C * L^n * n.factorial) (j : ℕ) :
    ‖spinList P m j‖ + ‖ricciList P m j‖ ≤
      (|m| + 100 * (C/|m|)^2 * L^2) * (32 * (C/|m|) * L)^j * j.factorial := by
  obtain ⟨h₁,h₂⟩ := h.quantitative_components hL hb j
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The displayed numerical estimate of Proposition 18 in mass units,
for the actual rank-`j` and rank-`j+2` canonical derivative tensors. -/
theorem Centered.unit_bound (h : Centered P 1) (hL : 0 < L)
    (hb : ∀ n, ‖P.mass n‖ + ‖P.current n‖ ≤ C * L^n * n.factorial) (j : ℕ) :
    ‖spinList P 1 j‖ + ‖ricciList P 1 j‖ ≤
      (1 + 100 * C^2 * L^2) * (32 * C * L)^j * j.factorial := by
  simpa only [abs_one,div_one] using h.quantitative hL hb j

end CanonicalJets

end StationaryEnds
