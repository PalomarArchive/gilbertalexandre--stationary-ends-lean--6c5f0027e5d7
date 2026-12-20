module

public import StationaryEnds.NullIntegratedInverse

/-!
# Moment majorants in the weighted coefficient algebra

Evaluation at the identity series places all three shifted exponential
series on the same radius. Projection onto one coefficient identifies
these evaluations with the first two formal derivatives.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] [NormOneClass B] [CompleteSpace B]
  {r ρ : ℝ}

variable {M J : ℕ → B} {C L : ℝ}

def liftJets (r : ℝ) (M : ℕ → B) : ℕ → SeriesL1 B r := fun n => constS (M n)

omit [CompleteSpace B] [NormOneClass B] [NormedAlgebra ℝ B] in
lemma lifted_data (h : NullMomentData M J C L) (r : ℝ) :
    NullMomentData (liftJets r M) (liftJets r J) C L := by
  refine ⟨h.one_le_C,h.L_pos,fun n => ?_,?_,?_,?_⟩
  · simpa only [liftJets,norm_constS] using h.bound n
  · rw [liftJets,h.M0,constS_one]
  · rw [liftJets,h.J0,constS_zero]
  · rw [liftJets,h.M1,constS_zero]

def evaluateJets (r : ℝ) (M : ℕ → B) (k : ℕ) : SeriesL1 B r :=
  egf (liftJets r M) k idS

omit [CompleteSpace B] [NormOneClass B] in
lemma projection (hr : 0 < r) (M : ℕ → B) (k d n : ℕ) :
    cfL n (((d.factorial:ℝ)⁻¹) • (liftJets r M (d+k) * idS ^ d)) =
      (d.factorial:ℝ)⁻¹ • (if n = d then M (d+k) else 0) := by
  rw [map_smul,cfL_apply,← coeff_coeffPS,map_mul,liftJets,coeffPS_constS,map_pow,
    coeffPS_idS hr.ne',coeff_C_mul_X_pow]

omit [CompleteSpace B] [NormOneClass B] in
lemma evaluate_coeff (hr : 0 < r) (k : ℕ)
    (hs : Summable fun n => ((n.factorial : ℝ)⁻¹) • (liftJets r M (n+k) * idS ^ n))
    (n : ℕ) :
    coeff n (coeffPS (evaluateJets r M k)) = (n.factorial:ℝ)⁻¹ • M (n+k) := by
  rw [coeff_coeffPS,← cfL_apply,evaluateJets,egf,(cfL n).map_tsum hs]
  simp only [projection hr M k]
  rw [tsum_eq_single n (fun d hd => by simp [Ne.symm hd])]
  simp

omit [CompleteSpace B] [NormOneClass B] in
lemma evaluates {P : PowerSeries B} (hr : 0 < r)
    (hs : ∀ k : ℕ, Summable fun n => ((n.factorial : ℝ)⁻¹) •
      (liftJets r (psJet P) (n+k) * idS ^ n)) :
    coeffPS (evaluateJets r (psJet P) 0) = P ∧
    coeffPS (evaluateJets r (psJet P) 1) = derivative (R := B) P ∧
    coeffPS (evaluateJets r (psJet P) 2) = derivative (R := B) (derivative (R := B) P) := by
  have e (k n : ℕ) := evaluate_coeff hr k (hs k) n
  have h0 : coeffPS (evaluateJets r (psJet P) 0) = P := by
    ext n
    rw [e,add_zero,psJet,smul_smul,inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero),one_smul]
  have hd (k) : coeffPS (evaluateJets r (psJet P) (k+1)) =
      derivative (R := B) (coeffPS (evaluateJets r (psJet P) k)) := by
    ext n
    rw [coeff_derivative,e,e,mul_natCast_succ,smul_smul,show n+1+k = n+(k+1) by omega]
    congr 1
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
  exact ⟨h0,by rw [hd 0,h0],by rw [hd 1,hd 0,h0]⟩

/-- The moment estimates on a common weighted disc, with exact formal
coefficient identities for the derivatives and the current potential. -/
structure JetMajorants (P Q : PowerSeries B) (r C L : ℝ) where
  J : SeriesL1 B r
  F : SeriesL1 B r
  D : SeriesL1 B r
  D₂ : SeriesL1 B r
  current : coeffPS J = Q
  square : coeffPS F = P ^ 2 + Q ^ 2
  derivative₁ : coeffPS D = derivative (R := B) (coeffPS F)
  derivative₂ : coeffPS D₂ = derivative (R := B) (coeffPS D)
  unit : cf F 0 = 1
  normJ : ‖J‖ ≤ 1/15
  normF : ‖F - 1‖ ≤ 31/225
  normSq : ‖F ^ 2 - 1‖ < 1/3
  normD : ‖D‖ ≤ 3 * C * L
  normD₂ : ‖D₂‖ ≤ 8 * C ^ 2 * L ^ 2

theorem jet_majorants {P Q : PowerSeries B}
    (h : NullMomentData (psJet P) (psJet Q) C L)
    (hr : 0 < r) (hb : r ≤ 1/(16*C*L)) :
    Nonempty (JetMajorants P Q r C L) := by
  let U := liftJets r (psJet P)
  let V := liftJets r (psJet Q)
  have hw := (norm_idS (B := B) hr.le).trans hb
  have hl : NullMomentData U V C L := lifted_data h r
  have hs := summable_egf hl hw
  obtain ⟨hP,hP₁,hP₂⟩ := evaluates (P := P) hr fun k => (hs k).1
  obtain ⟨hQ,hQ₁,hQ₂⟩ := evaluates (P := Q) hr fun k => (hs k).2
  obtain ⟨hJ,hF,hsq,hD,hD₂,-⟩ := null_majorants hl hw
  unfold evaluateJets at hP hP₁ hP₂ hQ hQ₁ hQ₂
  refine ⟨⟨egf V 0 idS,nullF U V idS,nullF1 U V idS,nullF2 U V idS,
    hQ,?_,?_,?_,?_,?_,hF,hsq,hD,hD₂⟩⟩
  · simp only [nullF,map_add,map_pow,U,V,hP,hQ]
  · simp only [nullF1,nullF,map_add,map_mul,map_pow,map_ofNat,U,V,hP,hP₁,hQ,hQ₁,
      derivative_pow]
    norm_num
    ring
  · simp only [nullF2,nullF1,map_add,map_mul,map_pow,map_ofNat,U,V,hP,hP₁,hP₂,hQ,hQ₁,hQ₂,
      Derivation.leibniz,smul_eq_mul]
    rw [show derivative (R := B) 2 = 0 by
      rw [← one_add_one_eq_two,map_add,Derivation.map_one_eq_zero,zero_add]]
    ring
  · have hM0 : coeff 0 P = 1 := by simpa [psJet] using h.M0
    have hJ0 : coeff 0 Q = 0 := by simpa [psJet] using h.J0
    have hM1 : coeff 1 P = 0 := by simpa [psJet] using h.M1
    rw [← coeff_coeffPS]
    simp only [nullF,map_add,map_pow,U,V,hP,hQ]
    exact (momentF_centered hM0 hJ0 hM1).1
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hJ

end SeriesL1

end StationaryEnds
