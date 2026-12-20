module

public import StationaryEnds.NullCauchy

/-!
# Power-series calculus on a fixed disc

A real series with absolute convergence on the closed complex ball is
represented by a weighted series at the same radius.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

open ComplexSTF

variable {P Q F : PowerSeries STFAlg} {r ρ : ℝ}

lemma OnDisc.weight (h : OnDisc P r) (hr : 0 < r) :
    ∃ U : SeriesL1 STFAlg r, coeffPS U = P := by
  have hs : Summable fun n => ‖r^n • coeff n P‖ := by
    refine (h.coeff_sum hr).congr fun n => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr n),mul_comm]
  refine ⟨mk' (fun n => r^n • coeff n P) hs,?_⟩
  ext n
  rw [coeff_coeffPS,cf,sc_mk',inv_smul_smul₀ (pow_ne_zero _ hr.ne')]

lemma value_zero (P : PowerSeries STFAlg) : value P 0 = includeReal (coeff 0 P) := by
  rw [value,tsum_eq_single 0]
  · simp
  intro n hn
  simp [zero_pow hn]

lemma OnDisc.neg (h : OnDisc P r) (hr : 0 < r) :
    OnDisc (-P) r ∧ ∀ x : ComplexSTF, ‖x‖ ≤ r → value (-P) x = -value P x := by
  obtain ⟨U,rfl⟩ := h.weight hr
  rw [← map_neg]
  exact ⟨of_weight hr _,fun x hx => by rw [JetMajorants.value_at hr hx,
    JetMajorants.value_at hr hx,map_neg]⟩

lemma OnDisc.mul (h : OnDisc P r) (hQ : OnDisc Q r) (hr : 0 < r) :
    OnDisc (P * Q) r ∧ ∀ x : ComplexSTF, ‖x‖ ≤ r →
      value (P * Q) x = value P x * value Q x := by
  obtain ⟨U,rfl⟩ := h.weight hr
  obtain ⟨V,rfl⟩ := hQ.weight hr
  rw [← map_mul]
  exact ⟨of_weight hr _,fun x hx => by rw [value_realize,value_realize,value_realize,realize_mul hr hx]⟩

lemma OnDisc.integrate (h : OnDisc P r) (hr : 0 < r) : OnDisc (integPS P) r := by
  obtain ⟨U,rfl⟩ := h.weight hr
  have he : coeffPS (integS U) = integPS (coeffPS U) := eq_integPS
    (derivative_coeffPS_integS hr.ne' _) (by rw [coeff_coeffPS,cf_integS_zero])
  rw [← he]
  exact of_weight hr _

lemma OnDisc.compose (h : OnDisc P r) (hr : 0 < r) (hρ : 0 < ρ)
    {W : SeriesL1 STFAlg ρ} (hw : ‖W‖ ≤ r) (h₀ : cf W 0 = 0) :
    OnDisc (subst (coeffPS W) P) ρ ∧ ∀ x : ComplexSTF, ‖x‖ ≤ ρ →
      value (subst (coeffPS W) P) x = value P (value (coeffPS W) x) := by
  obtain ⟨U,rfl⟩ := h.weight hr
  rw [← coeffPS_compS hr _ hw h₀]
  refine ⟨of_weight hρ _,fun x hx => ?_⟩
  simp only [value_realize]
  exact realize_comp hr hρ _ hw hx

lemma OnDisc.pullback (h : OnDisc P r) (hr : 0 < r) (hρ : 0 < ρ)
    {w : PowerSeries STFAlg} (hw : ∃ W : SeriesL1 STFAlg ρ,
      ‖W‖ ≤ r ∧ cf W 0 = 0 ∧ coeffPS W = w) :
    OnDisc (subst w P) ρ ∧ ∀ x : ComplexSTF, ‖x‖ ≤ ρ →
      value (subst w P) x = value P (value w x) := by
  obtain ⟨W,hW,h₀,rfl⟩ := hw
  exact h.compose hr hρ hW h₀

lemma OnDisc.square (h : OnDisc P r) (hr : 0 < r) :
    OnDisc (P^2) r ∧ ∀ x : ComplexSTF, ‖x‖ ≤ r → value (P^2) x = value P x ^ 2 := by
  simp only [sq]
  exact h.mul h hr

lemma OnDisc.deriv (h : OnDisc P r) (hD : OnDisc (diff P) r) (hr : 0 < r)
    {x : ComplexSTF} (hx : ‖x‖ < r) :
    HasFDerivAt (value P) (ContinuousLinearMap.mul ℂ _ (value (diff P) x)) x := by
  obtain ⟨U,rfl⟩ := h.weight hr
  obtain ⟨D,hD'⟩ := hD.weight hr
  rw [← hD',value_realize,value_realize]
  exact realization_derivative hr hD' hx

end SeriesL1

end StationaryEnds
