module

public import StationaryEnds.Completion.NullProduct

/-!
# Formal change of affine parameter

Power-series identities for the null-data change of parameter. The
rank factor compensates for the conformal change of the connection
when a new covariant derivative is taken.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open SeriesL1

def parameter (F : Series) := integPS (F ^ 2)
def tangent (F : Series) := X * F ^ 2
def logRate (F : Series) := X * derivative F * invPS F

def raise (F : Series) (k : ℕ) (T : Series) : Series :=
  X * derivative T - (k : Series) * (1 + 2*logRate F)*T

def weight (F : Series) (k : ℕ) (T : Series) : Series :=
  tangent F ^ k * subst (parameter F) T

variable {F : Series}

theorem parameter_zero (F : Series) : constantCoeff (parameter F) = 0 :=
  constantCoeff_integPS _

theorem parameter_derivative (F : Series) : derivative (parameter F) = F^2 :=
  derivative_integPS _

theorem parameter_subst (F : Series) : HasSubst (parameter F) :=
  HasSubst.of_constantCoeff_zero' (parameter_zero F)

theorem logRate_mul (h : coeff 0 F = 1) : logRate F * F = X * derivative F := by
  rw [logRate,mul_assoc,mul_invPS' h,mul_one]

theorem tangent_rate (h : coeff 0 F = 1) :
    X * derivative (tangent F) = (1 + 2*logRate F)*tangent F := by
  rw [tangent,derivative.leibniz,derivative_X,derivative_pow]
  simp only [smul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linear_combination -2 * X * F * logRate_mul h

theorem tangent_pow_rate (h : coeff 0 F = 1) (k : ℕ) :
    X * derivative (tangent F ^ k) = (k : Series) * (1 + 2*logRate F)*tangent F ^ k := by
  cases k with
  | zero => simp
  | succ n =>
    rw [derivative_pow,Nat.add_sub_cancel,pow_succ]
    linear_combination ((n+1:ℕ):Series) * tangent F^n * tangent_rate h

theorem raise_weight (h : coeff 0 F = 1) (k : ℕ) (T : Series) :
    raise F k (weight F k T) = weight F (k+1) (derivative T) := by
  rw [raise,weight,weight,derivative.leibniz,derivative_subst (parameter_subst F),
    parameter_derivative,pow_succ]
  simp only [smul_eq_mul]
  have ht := tangent_pow_rate h k
  calc
    _ = X * derivative (tangent F^k) * subst (parameter F) T +
        tangent F ^ k * tangent F * subst (parameter F) (derivative T) -
        (k : Series) * (1+2*logRate F)* (tangent F ^ k * subst (parameter F) T) := by
      unfold tangent
      ring
    _ = _ := by rw [ht]; ring

theorem weight_coeff (h : coeff 0 F = 1) (k : ℕ) (T : Series) :
    coeff k (weight F k T) = coeff 0 T := by
  have hw : PowerSeries.coeff 0 ((F^2)^k) = 1 := by
    rw [coeff_zero_eq_constantCoeff,map_pow,map_pow,← coeff_zero_eq_constantCoeff,h,one_pow,one_pow]
  rw [weight,tangent,mul_pow,mul_assoc,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_mul_of hw (coeff_zero_subst (parameter_zero F) _),one_mul]

theorem weight_iterate (h : coeff 0 F = 1) (k j : ℕ) (T : Series) :
    coeff (k+j) (weight F (k+j) ((derivative (R:=STFAlg))^[j] T)) = psJet T j := by
  rw [weight_coeff h,coeff_iterate_derivative,zero_add,zero_add,Nat.one_ascFactorial,
    psJet,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]

theorem recursive_series {k : ℕ} {P : ℕ → Series} {T : Series}
    (h : coeff 0 F = 1) (h0 : P 0 = weight F k T)
    (hs : ∀ j : ℕ, P (j+1) = raise F (k+j) (P j)) (j : ℕ) :
    P j = weight F (k+j) ((derivative (R:=STFAlg))^[j] T) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [hs,ih,raise_weight h,Function.iterate_succ_apply',← Nat.add_assoc]

theorem recursive_coeff {k : ℕ} {P : ℕ → Series} {T : Series}
    (h : coeff 0 F = 1) (h0 : P 0 = weight F k T)
    (hs : ∀ j : ℕ, P (j+1) = raise F (k+j) (P j)) (j : ℕ) :
    coeff (k+j) (P j) = psJet T j := by
  rw [recursive_series h h0 hs,weight_iterate h]

theorem weight_ricci (h : coeff 0 F = 1) :
    weight F 2 (nullFwd F) =
      logRate F - X * derivative (logRate F) + logRate F ^ 2 := by
  have hz := parameter_zero F
  obtain ⟨hw,_,hs⟩ := cinv_spec hz (isUnit_coeff_one_integPS_sq h)
  have he : subst (parameter F) (nullFwd F) = nullIntegrand F (invPS F) :=
    subst_subst_eq_self hz hw hs _
  have hd := congrArg (derivative (R:=STFAlg)) (logRate_mul h)
  rw [derivative.leibniz,derivative.leibniz,derivative_X] at hd
  simp only [smul_eq_mul] at hd
  have ht : (logRate F - X * derivative (logRate F) + logRate F ^ 2) * F^2 =
      (2*derivative F ^ 2 - F*derivative (derivative F)) * X^2 := by
    linear_combination (F + logRate F * F + 2*X*derivative F) * logRate_mul h - X*F*hd
  calc
    _ = (2*derivative F ^ 2 - F*derivative (derivative F)) * X^2 *
        (F*invPS F)^4 * (invPS F)^2 := by
      rw [weight,he,nullIntegrand,tangent]
      ring
    _ = _ := by
      rw [mul_invPS h,one_pow,mul_one,← ht,mul_assoc,← mul_pow,mul_invPS h,one_pow,mul_one]

theorem weight_scalar (h : coeff 0 F = 1) (T : Series) :
    weight F 0 (subst (cinv (parameter F)) T) = T := by
  have hz := parameter_zero F
  obtain ⟨hw,_,hs⟩ := cinv_spec hz (isUnit_coeff_one_integPS_sq h)
  rw [weight,pow_zero,one_mul,subst_subst_eq_self hz hw hs]

def normSq (m : ℝ) (M J : Series) := (m⁻¹ • M)^2 + (m⁻¹ • J)^2

theorem weight_spin {m : ℝ} (hm : m ≠ 0) {M J : Series}
    (h : PowerSeries.coeff 0 (normSq m M J) = 1) :
    weight (normSq m M J) 0 (pairFwdMass m M J).1 =
      J * invPS (sqrtPS (normSq m M J)) := by
  let F := normSq m M J
  change weight F 0 (m • subst (cinv (parameter F)) (m⁻¹ • J * invPS (sqrtPS F))) = _
  rw [weight,pow_zero,one_mul,subst_smul (parameter_subst F)]
  have hw := weight_scalar h (m⁻¹ • J * invPS (sqrtPS F))
  rw [weight,pow_zero,one_mul] at hw
  rw [hw,smul_mul_assoc,smul_smul,mul_inv_cancel₀ hm,one_smul]

theorem weight_curvature {m : ℝ} {M J : Series}
    (h : PowerSeries.coeff 0 (normSq m M J) = 1) :
    let F := normSq m M J
    weight F 2 (pairFwdMass m M J).2 =
      logRate F - X * derivative (logRate F) + logRate F ^ 2 :=
  weight_ricci h

end

end StationaryEnds.CanonicalJets
