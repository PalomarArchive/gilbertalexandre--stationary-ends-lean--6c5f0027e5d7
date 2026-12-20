module

public import StationaryEnds.NullQuantitativeGeometry

/-!
# Canonical null map in the graded algebra

The actual tensor jets satisfy the parameter equations and their inverse
initial-value system. Every denominator is a unit because the normalized
series and its square root have constant coefficient one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]

/-- The parameter, null map and reverse initial-value equations as
identities of formal series. The branch at the origin has mass `m`. -/
def PairLaw (m : ℝ) (M J φ R : PowerSeries B) : Prop :=
  let F := (m⁻¹ • M)^2 + (m⁻¹ • J)^2
  ∃ s T w A U V : PowerSeries B,
    constantCoeff s = 0 ∧ derivative (R := B) s = F^2 ∧
    coeff 0 T = 1 ∧ T^2 = F ∧
    T * subst s φ = J ∧
    F^6 * subst s R = 2 * derivative (R := B) F ^ 2 -
      F * derivative (R := B) (derivative (R := B) F) ∧
    constantCoeff w = 0 ∧ subst w s = X ∧ subst s w = X ∧
    A = subst w F ∧ coeff 0 A = 1 ∧ coeff 1 A = 0 ∧
    derivative (R := B) (derivative (R := B) A) = -(R * A) ∧
    A^2 * derivative (R := B) w = 1 ∧
    coeff 0 U = 1 ∧ U^2 = A ∧ coeff 0 V = algebraMap ℝ B m ∧
    V^2 + φ^2 = (m^2 : ℝ) • (1 : PowerSeries B) ∧
    U * V = subst w M ∧ U * φ = subst w J

lemma parameter_equations {m : ℝ} (hm : m ≠ 0) {M J : PowerSeries B}
    (hM : coeff 0 M = algebraMap ℝ B m) (hJ : coeff 0 J = 0) (h₁ : coeff 1 M = 0) :
    PairLaw m M J (pairFwdMass m M J).1 (pairFwdMass m M J).2 := by
  have hM₀ : coeff 0 (m⁻¹ • M) = 1 := by
    rw [coeff_smul,hM,Algebra.smul_def,← map_mul,inv_mul_cancel₀ hm,map_one]
  have hJ₀ : coeff 0 (m⁻¹ • J) = 0 := by rw [coeff_smul,hJ,smul_zero]
  have hM₁ : coeff 1 (m⁻¹ • M) = 0 := by rw [coeff_smul,h₁,smul_zero]
  obtain ⟨hF₀,hF₁⟩ := momentF_centered hM₀ hJ₀ hM₁
  let F := (m⁻¹ • M)^2 + (m⁻¹ • J)^2
  let s := integPS (F^2)
  let T := sqrtPS F
  let w := cinv s
  let A : PowerSeries B := subst w F
  let φ := (pairFwdMass m M J).1
  let U : PowerSeries B := subst w T
  let V : PowerSeries B := subst w M * invPS U
  have hs₀ : constantCoeff s = 0 := constantCoeff_integPS _
  have hds : derivative (R := B) s = F^2 := derivative_integPS _
  obtain ⟨hw₀,hws,hsw⟩ := cinv_spec hs₀ (isUnit_coeff_one_integPS_sq hF₀)
  have hsw' : HasSubst w := HasSubst.of_constantCoeff_zero' hw₀
  have hT₀ : coeff 0 T = 1 := coeff_zero_sqrtPS hF₀
  have hT : T^2 = F := by rw [sq]; exact sqrtPS_mul_self hF₀
  have hφ : T * subst s φ = J := by
    change T * subst s (m • (subst w ((m⁻¹ • J) * invPS T) : PowerSeries B)) = J
    rw [subst_smul (HasSubst.of_constantCoeff_zero' hs₀),subst_subst_eq_self hs₀ hw₀ hsw,
      ← smul_mul_assoc,smul_inv_smul₀ hm,mul_left_comm,mul_invPS hT₀,mul_one]
  have hR : F^6 * subst s (nullFwd F) = 2 * derivative (R := B) F ^ 2 -
      F * derivative (R := B) (derivative (R := B) F) := by
    rw [nullFwd,subst_subst_eq_self hs₀ hw₀ hsw,nullIntegrand,mul_left_comm,
      ← mul_pow,mul_invPS hF₀,one_pow,mul_one]
  have hA₀ : coeff 0 A = 1 := by unfold A F; rw [coeff_zero_subst hw₀,hF₀]
  have hA₁ : coeff 1 A = 0 := coeff_one_subst_eq_zero hw₀ hF₁
  obtain ⟨hode,hdw⟩ := formal_forward (mul_invPS hF₀) hds hw₀ hws
  have hU₀ : coeff 0 U = 1 := by unfold U; rw [coeff_zero_subst hw₀,hT₀]
  have hU : U^2 = A := by unfold U A; rw [← subst_pow hsw',hT]
  have hV₀ : coeff 0 V = algebraMap ℝ B m := by
    unfold V
    rw [coeff_zero_mul_of (coeff_zero_subst hw₀ M) (coeff_zero_invPS U),hM,mul_one]
  have hVM : U * V = subst w M := by
    unfold V
    rw [mul_left_comm,mul_invPS hU₀,mul_one]
  have hJφ : U * φ = subst w J := by
    rw [← hφ,subst_mul hsw',subst_subst_eq_self hw₀ hs₀ hws]
  refine ⟨s,T,w,A,U,V,hs₀,hds,hT₀,hT,hφ,hR,hw₀,hws,hsw,rfl,hA₀,hA₁,
    hode,hdw,hU₀,hU,hV₀,?_,hVM,hJφ⟩
  have hAM : A * (V^2 + φ^2) = (m^2 : ℝ) • A := by
    rw [← hU,mul_add,← mul_pow,← mul_pow,hVM,hJφ,hU]
    unfold A F
    rw [subst_add hsw',subst_pow hsw',subst_pow hsw',subst_smul hsw',subst_smul hsw',
      smul_pow,smul_pow,← smul_add,inv_pow,smul_inv_smul₀ (pow_ne_zero 2 hm)]
  calc
    _ = invPS A * (A * (V^2 + φ^2)) := by rw [← mul_assoc,mul_invPS' hA₀,one_mul]
    _ = _ := by rw [hAM,mul_smul_comm,mul_invPS' hA₀]

end SeriesL1

namespace CanonicalJets
open SeriesL1 Marked

/-- Coordinate projections from the complete graded algebra. -/
def component (n : ℕ) : STFAlg →L[ℝ] Tensor n :=
  ({ toFun := fun x : STFAlg => x.cmp n
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : STFAlg →ₗ[ℝ] Tensor n).mkContinuous 1
    (fun x => by rw [one_mul]; exact x.norm_cmp_le n)

/-- Every element is the sum in norm of its homogeneous components. -/
theorem component_sum (x : STFAlg) : HasSum (fun n => rank n (component n x)) x := by
  have hs : Summable (fun n => rank n (component n x)) := by
    apply Summable.of_norm
    exact x.summable_norm.congr fun n => (STFAlg.norm_single (x.cmp_mem n)).symm
  suffices he : (∑' n, rank n (component n x)) = x by
    simpa only [he] using hs.hasSum
  apply STFAlg.ext
  intro n
  refine ((component n).hasSum hs.hasSum).unique ?_
  have hh := hasSum_single (f := fun k => component n (rank k (component k x))) n
    (fun k h => STFAlg.isRank_single k _ n (Ne.symm h))
  rwa [show component n (rank n (component n x)) = x.cmp n from
    STFAlg.cmp_single_self (x.cmp_mem n)] at hh

/-- Both systems of equations hold for the canonical moments and
null-data lists, in the same algebra with the same embedding by rank. -/
theorem Centered.equations {P : Orbit} {m : ℝ} (h : Centered P m) :
    PairLaw m (momentSeries P.mass) (momentSeries P.current)
      (encode (spinList P m)) (encode (ricciList P m)) := by
  have he := (encode_lists P m).trans h.null_data
  rw [Prod.mk.injEq] at he
  rw [he.1,he.2]
  exact parameter_equations h.nonzero (by rw [mass_series,h.jetM])
    (by rw [current_series,h.jetJ]) (by rw [mass_series,h.jet1])

end CanonicalJets

end StationaryEnds
