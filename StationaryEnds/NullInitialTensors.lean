module

public import StationaryEnds.NullEquations

/-!
# First canonical null tensors

Compute the first two spin derivatives and the first two trace-free
Ricci tensors from the formal parameter equations in mass units.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]

lemma jet_at_zero (P : PowerSeries B) (n : ℕ) :
    psJet P n = constantCoeff ((derivative (R := B))^[n] P) := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_iterate_derivative,zero_add,zero_add,
    Nat.one_ascFactorial,psJet,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]

omit [NormedAlgebra ℝ B] in
lemma derivative_in_parameter {F s : PowerSeries B}
    (hs : constantCoeff s = 0) (hd : derivative (R := B) s = F^2)
    (hF : coeff 0 F = 1) (P : PowerSeries B) :
    invPS F ^ 2 * derivative (R := B) (subst s P) =
      subst s (derivative (R := B) P) := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hs),hd,mul_left_comm,
    ← mul_pow,mul_invPS' hF,one_pow,mul_one]

theorem PairLaw.initial {M J φ R : PowerSeries B} (h : PairLaw 1 M J φ R)
    (hM₀ : coeff 0 M = 1) (hJ₀ : coeff 0 J = 0) (hM₁ : coeff 1 M = 0) :
    psJet φ 1 = psJet J 1 ∧ psJet φ 2 = psJet J 2 ∧
    psJet R 0 = -2 * (psJet M 2 + psJet J 1 ^ 2) ∧
    psJet R 1 = -2 * (psJet M 3 + 3 * psJet J 1 * psJet J 2) := by
  let _ : Algebra ℚ B := ((algebraMap ℝ B).comp (algebraMap ℚ ℝ)).toAlgebra
  let d : Derivation ℚ (PowerSeries B) (PowerSeries B) :=
    Derivation.restrictScalars ℚ (derivative (R:=B))
  have he : ⇑d = ⇑(derivative (R := B)) := rfl
  have hF₀ := (momentF_centered hM₀ hJ₀ hM₁).1
  simp only [PairLaw,inv_one,one_smul] at h
  obtain ⟨s,T,_,_,_,_,hs₀,hs,hT₀,hT,hJ,hR,-⟩ := h
  let F := M^2 + J^2
  have ht : invPS T ^ 2 * F = 1 := by
    unfold F
    rw [← hT,← mul_pow,mul_invPS' hT₀,one_pow]
  have hφ : J * invPS T = subst s φ := by
    rw [← hJ,mul_right_comm,mul_invPS hT₀,one_mul]
  have hρ : nullIntegrand F (invPS F) = subst s R := by
    unfold nullIntegrand F
    rw [← hR,mul_right_comm,← mul_pow,mul_invPS hF₀,one_pow,one_mul]
  have hD := derivative_in_parameter hs₀ hs hF₀
  have h0 := null_low_order d constantCoeff (M := M) (J := J) rfl (mul_invPS hF₀)
    ht (by rwa [← coeff_zero_eq_constantCoeff_apply])
    (by rwa [← coeff_zero_eq_constantCoeff_apply])
    (by rw [he,← coeff_zero_eq_constantCoeff_apply,coeff_derivative,hM₁,zero_mul])
    (by rw [← coeff_zero_eq_constantCoeff_apply,coeff_zero_invPS])
  unfold nullIntegrand F at hρ
  have hz (P : PowerSeries B) : constantCoeff (subst s P : PowerSeries B) =
      constantCoeff P := constantCoeff_subst_of_constantCoeff_zero hs₀ P
  simp only [he,hφ,hD,hρ,hz] at h0
  simp only [jet_at_zero]
  exact h0

end SeriesL1

namespace CanonicalJets
open SeriesL1 Marked

lemma component_rank {n : ℕ} {T : Tensor n} (hT : T ∈ stf n) :
    component n (rank n T) = T := STFAlg.cmp_single_self hT

lemma component_rank_mul {n k : ℕ} (U : Tensor n) (V : Tensor k) :
    component (n+k) (rank n U * rank k V) = stfMul U V := by
  rw [← rank_mul]
  exact rank_component _

lemma twice_real (x : STFAlg) : -2 * x = (-2 : ℝ) • x := by
  rw [Algebra.smul_def,map_neg,map_ofNat]

lemma three_real (x y : STFAlg) : 3 * x * y = (3 : ℝ) • (x*y) := by
  rw [Algebra.smul_def,map_ofNat,mul_assoc]

/-- The first terms in the physical spin and trace-free Ricci sequences. -/
theorem Centered.initial_tensors {P : Orbit} (h : Centered P 1) :
    spinList P 1 1 = P.current 1 ∧ spinList P 1 2 = P.current 2 ∧
    ricciList P 1 0 = (-2 : ℝ) • (P.mass 2 + stfMul (P.current 1) (P.current 1)) ∧
    ricciList P 1 1 = (-2 : ℝ) •
      (P.mass 3 + (3 : ℝ) • stfMul (P.current 1) (P.current 2)) := by
  have he := h.equations.initial (by rw [mass_series,h.jetM,map_one])
    (by rw [current_series,h.jetJ]) (by rw [mass_series,h.jet1])
  obtain ⟨hM,hJ,-⟩ := P.bounds
  have hL := (regular_lists h).2.1
  simp only [psJet_momentSeries,encoded_jet,
    show ∀ k T, STFAlg.single k T = rank k T from fun _ _ => rfl] at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  have e₁ := congrArg (component 1) h₁
  have e₂ := congrArg (component 2) h₂
  have e₃ := congrArg (component 2) h₃
  have e₄ := congrArg (component 3) h₄
  rw [component_rank (hL 1).1,component_rank (hJ 1)] at e₁
  rw [component_rank (hL 2).1,component_rank (hJ 2)] at e₂
  rw [component_rank (hL 0).2,twice_real,map_smul,map_add,component_rank (hM 2),sq,
    component_rank_mul (P.current 1) (P.current 1)] at e₃
  rw [component_rank (hL 1).2,twice_real,map_smul,map_add,component_rank (hM 3),
    three_real,map_smul,component_rank_mul (P.current 1) (P.current 2)] at e₄
  exact ⟨e₁,e₂,e₃,e₄⟩

/-- In particular the Kerr quadrupole arises from the actual canonical
trace-free Ricci tensor for every stationary realization of these moments. -/
theorem Centered.kerr_quadrupole {P : Orbit} (h : Centered P 1) {a : ℝ}
    (hM : P.mass = kerrM a) (hJ : P.current = kerrJ a) :
    ricciList P 1 0 = (4 * a^2) • axialSTF 2 := by
  rw [h.initial_tensors.2.2.1,hM,hJ]
  exact kerr_Psi2 _

end CanonicalJets

end StationaryEnds
