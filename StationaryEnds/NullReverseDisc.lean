module

public import StationaryEnds.NullDiscCalculus

/-!
# The reverse holomorphic initial-value problem

Both the reverse differential system and the square-root reconstruction
hold on the same half-ball. The initial values fix the branches.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

open ComplexSTF

variable {P Q F φ R : PowerSeries STFAlg} {C L r : ℝ}

/-- Reverse equations on the half-ball. The two square-root branches
are real graded series, defined also at the boundary by absolute convergence. -/
def ReverseDisc (P Q F φ R : PowerSeries STFAlg) (r : ℝ) : Prop :=
  let A := ivpSol R
  let W := reverted F
  OnDisc A (r/2) ∧ OnDisc (diff A) (r/2) ∧ OnDisc (diff (diff A)) (r/2) ∧
  OnDisc W (r/2) ∧ OnDisc (diff W) (r/2) ∧
  value A 0 = 1 ∧ value (diff A) 0 = 0 ∧ value W 0 = 0 ∧
  (∀ x : ComplexSTF, ‖x‖ < r/2 →
    HasFDerivAt (value A) (ContinuousLinearMap.mul ℂ _ (value (diff A) x)) x ∧
    HasFDerivAt (value (diff A)) (ContinuousLinearMap.mul ℂ _ (value (diff (diff A)) x)) x ∧
    HasFDerivAt (value W) (ContinuousLinearMap.mul ℂ _ (value (diff W) x)) x) ∧
  (∀ x : ComplexSTF, ‖x‖ ≤ r/2 →
    value A x = value F (value W x) ∧
    value (diff (diff A)) x = -(value R x * value A x) ∧
    value A x ^ 2 * value (diff W) x = 1) ∧
  ∃ U V : PowerSeries STFAlg, OnDisc U (r/2) ∧ OnDisc V (r/2) ∧
    value U 0 = 1 ∧ value V 0 = 1 ∧
    ∀ x : ComplexSTF, ‖x‖ ≤ r/2 →
      value U x ^ 2 = value A x ∧ value V x ^ 2 + value φ x ^ 2 = 1 ∧
      value P (value W x) = value U x * value V x ∧
      value Q (value W x) = value U x * value φ x

lemma derivative_ivp (hR : OnDisc R r) (hA : OnDisc (ivpSol R) r) (hr : 0 < r) :
    OnDisc (diff (ivpSol R)) r ∧ OnDisc (diff (diff (ivpSol R))) r ∧
    ∀ x : ComplexSTF, ‖x‖ ≤ r →
      value (diff (diff (ivpSol R))) x = -(value R x * value (ivpSol R) x) := by
  obtain ⟨hode,_,h₁⟩ := ivpSol_spec R
  have hD : diff (ivpSol R) = integPS (-(R*ivpSol R)) :=
    eq_integPS hode (by simp [diff,coeff_derivative,h₁])
  obtain ⟨hu,hu'⟩ := hR.mul hA hr
  obtain ⟨hv,hv'⟩ := hu.neg hr
  refine ⟨by rw [hD]; exact hv.integrate hr,?_,?_⟩
  · unfold diff
    rw [hode]
    exact hv
  intro x hx
  unfold diff
  rw [hode,hv' x hx,hu' x hx]

lemma reverted_derivative (hF₀ : coeff 0 F = 1) :
    diff (reverted F) = subst (reverted F) (invPS F ^ 2) := by
  obtain ⟨hw₀,hws,_⟩ := cinv_spec (constantCoeff_integPS _) (isUnit_coeff_one_integPS_sq hF₀)
  have hw : HasSubst (reverted F) := HasSubst.of_constantCoeff_zero' hw₀
  have h := (formal_forward (mul_invPS hF₀) (derivative_integPS _) hw₀ hws).2
  have e : subst (reverted F) (invPS F ^ 2) * (subst (reverted F) F : PowerSeries STFAlg)^2 = 1 := by
    rw [← subst_pow hw,← subst_mul hw,← mul_pow,mul_invPS' hF₀,one_pow,subst_one' hw]
  exact (left_inv_eq_right_inv e h).symm

lemma reverted_ivp (hF₀ : coeff 0 F = 1) (hF₁ : coeff 1 F = 0)
    (h : ForwardDisc P Q F r C L) (hi : InverseDisc Q F φ (nullFwd F) r C L)
    (hr : 0 < r) (hw : ∃ W : SeriesL1 STFAlg (r/2),
      ‖W‖ ≤ r ∧ cf W 0 = 0 ∧ coeffPS W = reverted F) :
    OnDisc (ivpSol (nullFwd F)) (r/2) ∧ OnDisc (diff (reverted F)) (r/2) ∧
    ∀ x : ComplexSTF, ‖x‖ ≤ r/2 →
      value (ivpSol (nullFwd F)) x = value F (value (reverted F) x) ∧
      value (ivpSol (nullFwd F)) x ^ 2 * value (diff (reverted F)) x = 1 := by
  have e : ivpSol (nullFwd F) = subst (reverted F) F := (nullFwd_data hF₀ hF₁).2.2.1
  obtain ⟨hA,ha⟩ := h.function.1.pullback hr (half_pos hr) hw
  obtain ⟨hI,hI'⟩ := h.auxiliary.2.1.square hr
  obtain ⟨hD,hd⟩ := hI.pullback hr (half_pos hr) hw
  rw [e,reverted_derivative hF₀]
  refine ⟨hA,hD,fun x hx => ⟨ha x hx,?_⟩⟩
  have hy := ((hi.laws x hx).1.trans (show 3*r/4 ≤ r by linarith))
  rw [ha x hx,hd x hx,hI' _ hy,← mul_pow,(h.laws _ hy).2.2,one_pow]

lemma recover_branch {m j a s u v i : ComplexSTF} (h : a = m^2 + j^2)
    (hu : u^2 = a) (hi : u*i=1) (hj : u*s = j) (hv : v = m*i) :
    v^2 + s^2 = 1 ∧ m = u*v := by
  have hm : u*v = m := by rw [hv,mul_left_comm,hi,mul_one]
  have he : u^2 * (v^2+s^2) = u^2 := by
    rw [mul_add,← mul_pow,← mul_pow,hm,hj,hu,h]
  have hi' : i^2 * u^2 = 1 := by rw [mul_comm,← mul_pow,hi,one_pow]
  refine ⟨?_,hm.symm⟩
  calc
    _ = i^2 * (u^2 * (v^2+s^2)) := by rw [← mul_assoc,hi',one_mul]
    _ = 1 := by rw [he,hi']

lemma reconstructed (hF₀ : coeff 0 F = 1) (hP₀ : coeff 0 P = 1)
    (h : ForwardDisc P Q F r C L) (hi : InverseDisc Q F φ R r C L)
    (hr : 0 < r) (hw : ∃ W : SeriesL1 STFAlg (r/2),
      ‖W‖ ≤ r ∧ cf W 0 = 0 ∧ coeffPS W = reverted F)
    (ht : OnDisc (invPS (sqrtPS F)) r)
    (ha : ∀ x : ComplexSTF, ‖x‖ ≤ r/2 → value (ivpSol R) x = value F (value (reverted F) x)) :
    ∃ U V : PowerSeries STFAlg, OnDisc U (r/2) ∧ OnDisc V (r/2) ∧
    value U 0 = 1 ∧ value V 0 = 1 ∧
    ∀ x : ComplexSTF, ‖x‖ ≤ r/2 →
      value U x ^ 2 = value (ivpSol R) x ∧ value V x ^ 2 + value φ x ^ 2 = 1 ∧
      value P (value (reverted F) x) = value U x * value V x ∧
      value Q (value (reverted F) x) = value U x * value φ x := by
  have h₀ : constantCoeff (reverted F) = 0 :=
    (cinv_spec (constantCoeff_integPS _) (isUnit_coeff_one_integPS_sq hF₀)).1
  obtain ⟨hu,hu'⟩ := h.auxiliary.1.pullback hr (half_pos hr) hw
  obtain ⟨htP,htP'⟩ := h.moment.1.mul ht hr
  obtain ⟨hv,hv'⟩ := htP.pullback hr (half_pos hr) hw
  have he := (h.auxiliary.1.mul ht hr).2
  rw [mul_invPS (coeff_zero_sqrtPS hF₀)] at he
  refine ⟨_,_,hu,hv,?_,?_,fun x hx => ?_⟩
  · rw [value_zero,coeff_zero_subst h₀,coeff_zero_sqrtPS hF₀,map_one]
  · rw [value_zero,coeff_zero_subst h₀,coeff_zero_mul_of hP₀ (coeff_zero_invPS _),one_mul,map_one]
  obtain ⟨hy,_,_,hj⟩ := hi.laws x hx
  have hy' := hy.trans (show 3*r/4 ≤ r by linarith)
  obtain ⟨hs,hts,_⟩ := h.laws _ hy'
  have hi' := he _ hy'
  rw [show value 1 (value (reverted F) x) = 1 from by
    rw [← map_one (coeffPS (B := STFAlg) (r := r)),JetMajorants.value_at hr hy',map_one]] at hi'
  rw [hu' _ hx,hv' _ hx,htP' _ hy',ha x hx]
  have hr' := recover_branch hs hts hi'.symm hj.1 rfl
  exact ⟨hts,hr'.1,hr'.2,hj.1.symm⟩

lemma reverse_disc (hF₀ : coeff 0 F = 1) (hF₁ : coeff 1 F = 0) (hP₀ : coeff 0 P = 1)
    (h : ForwardDisc P Q F r C L) (hi : InverseDisc Q F φ (nullFwd F) r C L)
    (hr : 0 < r) (hw : ∃ W : SeriesL1 STFAlg (r/2),
      ‖W‖ ≤ r ∧ cf W 0 = 0 ∧ coeffPS W = reverted F)
    (ht : OnDisc (invPS (sqrtPS F)) r) :
    ReverseDisc P Q F φ (nullFwd F) r := by
  have hρ := half_pos hr
  obtain ⟨hA,hD,ha⟩ := reverted_ivp hF₀ hF₁ h hi hr hw
  obtain ⟨hd,hd₂,hdx⟩ := derivative_ivp hi.ricci hA hρ
  obtain ⟨_,hA₀,hA₁⟩ := ivpSol_spec (nullFwd F)
  have h₀ : constantCoeff (reverted F) = 0 :=
    (cinv_spec (constantCoeff_integPS _) (isUnit_coeff_one_integPS_sq hF₀)).1
  refine ⟨hA,hd,hd₂,hi.inverse,hD,?_,?_,?_,fun x hx =>
    ⟨hA.deriv hd hρ hx,hd.deriv hd₂ hρ hx,hi.inverse.deriv hD hρ hx⟩,
    fun x hx => ⟨(ha x hx).1,hdx x hx,(ha x hx).2⟩,
    reconstructed hF₀ hP₀ h hi hr hw ht (fun x hx => (ha x hx).1)⟩
  · rw [value_zero,hA₀,map_one]
  · simp [value_zero,diff,coeff_derivative,hA₁]
  · rw [value_zero,coeff_zero_eq_constantCoeff_apply,h₀,map_zero]

theorem reverse_forward (h : NullMomentData (psJet P) (psJet Q) C L)
    (hr : 0 < r) (hb : r ≤ 1/(16*C*L)) :
    ReverseDisc P Q (P^2+Q^2) (pairFwd P Q).1 (pairFwd P Q).2 r := by
  obtain ⟨H⟩ := jet_majorants h hr hb
  obtain ⟨hf,hi⟩ := holomorphic_pair h hr hb
  have hM₀ : coeff 0 P = 1 := by simpa [psJet] using h.M0
  have hJ₀ : coeff 0 Q = 0 := by simpa [psJet] using h.J0
  have hM₁ : coeff 1 P = 0 := by simpa [psJet] using h.M1
  obtain ⟨hF₀,hF₁⟩ := momentF_centered hM₀ hJ₀ hM₁
  apply reverse_disc hF₀ hF₁ hM₀ hf hi hr
  · obtain ⟨W,hw,hw₀,he⟩ := primitive_inverse hr
      (show cf (H.F^2) 0 = 1 by rw [cf_pow_zero,H.unit,one_pow])
      (H.normSq.le.trans (by norm_num))
    rw [map_pow,H.square] at he
    exact ⟨W,hw,hw₀,he⟩
  · have he : coeffPS (invSqrtOnePlus (H.F-1)) = invPS (sqrtPS (P^2+Q^2)) := by
      rw [coeffPS_invSqrtOnePlus (H.normF.trans (by norm_num))
        (by rw [cf_sub,H.unit,cf_one]; simp),add_sub_cancel,H.square]
    rw [← he]
    exact of_weight hr _

lemma pair_bounds (hP : FactClass (psJet P)) (hQ : FactClass (psJet Q))
    (hP₀ : coeff 0 P = 1) (hQ₀ : coeff 0 Q = 0) (hP₁ : coeff 1 P = 0) :
    ∃ C L : ℝ, NullMomentData (psJet P) (psJet Q) C L := by
  obtain ⟨a,s,hs,ha⟩ := hP
  obtain ⟨b,t,ht,hb⟩ := hQ
  have ha' : 1 ≤ a := by simpa [psJet,hP₀] using ha 0
  have hb' : 0 ≤ b := by simpa [psJet,hQ₀] using hb 0
  refine ⟨a+b,s+t+1,by linarith,by linarith,fun n => ?_,?_,?_,?_⟩
  · rw [add_mul,add_mul]
    exact add_le_add ((ha n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (show s ≤ s+t+1 by linarith) _) (by linarith))
        (by positivity))) ((hb n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (show t ≤ s+t+1 by linarith) _) hb')
        (by positivity)))
  · simp [psJet,hP₀]
  · simp [psJet,hQ₀]
  · simp [psJet,hP₁]

/-- Arbitrary factorial-class null data in mass units have a genuine
holomorphic inverse near the origin in the complex graded algebra. -/
theorem holomorphic_reverse (hφ : FactClass (psJet φ)) (hR : FactClass (psJet R))
    (hφ₀ : coeff 0 φ = 0) :
    let M := (pairBwd φ R).1
    let J := (pairBwd φ R).2
    let F := M^2 + J^2
    ∃ r C L : ℝ, 0 < r ∧ ForwardDisc M J F r C L ∧
      InverseDisc J F φ R r C L ∧ ReverseDisc M J F φ R r := by
  obtain ⟨hM,hJ⟩ := pairBwd_factClass hφ hR hφ₀
  obtain ⟨hM₀,hJ₀,hM₁⟩ := pairBwd_spec R hφ₀
  obtain ⟨C,L,h⟩ := pair_bounds hM hJ hM₀ hJ₀ hM₁
  have hr : 0 < 1/(16*C*L) := by
    have hC := h.one_le_C
    have hL := h.L_pos
    positivity
  obtain ⟨hf,hi⟩ := holomorphic_pair h hr le_rfl
  have he := reverse_forward h hr le_rfl
  rw [pairFwd_pairBwd R hφ₀] at hi he
  exact ⟨_,C,L,hr,hf,hi,he⟩

end SeriesL1

namespace CanonicalJets

open SeriesL1 Marked

/-- Realization of arbitrary regular null tensors together with the
analytic inverse recovering that very representative's moment series. -/
theorem holomorphic_realization {ψ : ListOfRank 0} {Ψ : ListOfRank 2}
    (h : RegularLists ψ Ψ) :
    ∃ A : Representative, Centered A.orbit 1 ∧ spinList A.orbit 1 = ψ ∧
      ricciList A.orbit 1 = Ψ ∧
      let M := momentSeries A.orbit.mass
      let J := momentSeries A.orbit.current
      let F := M^2 + J^2
      ∃ r C L : ℝ, 0 < r ∧ ForwardDisc M J F r C L ∧
        InverseDisc J F (encode ψ) (encode Ψ) r C L ∧
        ReverseDisc M J F (encode ψ) (encode Ψ) r := by
  obtain ⟨A,hA,hψ,hΨ⟩ := (list_image one_ne_zero _ _).mpr h
  refine ⟨A,hA,hψ,hΨ,?_⟩
  have hB := hA.bijection.2
  rw [← encode_lists,hψ,hΨ] at hB
  simp only [pairBwdMass,inv_one,one_smul,Prod.mk.injEq] at hB
  have ht := (list_class h.2.1).mp h
  have hr := holomorphic_reverse ht.spinBound ht.curvatureBound ht.zero
  dsimp only at hr
  rw [hB.1,hB.2] at hr
  exact hr

end CanonicalJets

end StationaryEnds
