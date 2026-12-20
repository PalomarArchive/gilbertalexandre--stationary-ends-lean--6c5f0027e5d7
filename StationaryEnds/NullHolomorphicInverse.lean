module

public import StationaryEnds.NullHolomorphicDerivative

/-!
# The half-radius inverse on the complex algebra

The weighted inverse evaluates on the full closed half-ball and lands
strictly inside the original ball. The primitive correction is contractive,
so the evaluated inverse is the unique preimage there.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

open ComplexSTF

variable {r : ℝ}

lemma complex_power_difference {x y : ComplexSTF} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (n : ℕ) : ‖x ^ (n+1) - y ^ (n+1)‖ ≤ ((n:ℝ)+1) * r^n * ‖x - y‖ := by
  let E : ComplexSTF →+* SeriesL1 ComplexSTF 1 :=
    { toFun := constS
      map_zero' := constS_zero
      map_one' := constS_one
      map_add' := constS_add
      map_mul' := constS_mul }
  have h (z : ComplexSTF) : ‖E z‖ = ‖z‖ := norm_constS _
  have he := norm_pow_succ_sub_le ((h x).trans_le hx) ((h y).trans_le hy) n
  rwa [← map_pow,← map_pow,← map_sub,← map_sub,h,h] at he

lemma term_lipschitz (hr : 0 < r) (N : SeriesL1 STFAlg r)
    {w v : ComplexSTF} (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) (n : ℕ) :
    ‖term (integS N) w (n+1) - term (integS N) v (n+1)‖ ≤
      ‖sc N n‖ * ‖w - v‖ := by
  rw [term,term,← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [include_norm,cf_integS_succ hr.ne',norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹),← norm_cf_mul_pow hr]
  refine (mul_le_mul_of_nonneg_left (complex_power_difference hw hv n)
    (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹ * ‖cf N n‖)).trans_eq ?_
  field_simp

lemma realize_lipschitz (hr : 0 < r) (N : SeriesL1 STFAlg r)
    {w v : ComplexSTF} (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖realize (integS N) w - realize (integS N) v‖ ≤ ‖N‖ * ‖w - v‖ := by
  let t := fun n => term (integS N) w n - term (integS N) v n
  have hs : Summable t := (term_abs hr (integS N) hw).of_norm.sub
    (term_abs hr (integS N) hv).of_norm
  have he : realize (integS N) w - realize (integS N) v = ∑' n, t (n+1) := by
    rw [realize,realize,← (term_abs hr (integS N) hw).of_norm.tsum_sub
      (term_abs hr (integS N) hv).of_norm,hs.tsum_eq_zero_add]
    simp only [t,term,pow_zero,sub_self,zero_add]
  rw [he,norm_eq_tsum N]
  exact tsum_of_norm_bounded ((summable_norm N).hasSum.mul_right _)
    (term_lipschitz hr N hw hv)

lemma correction (hr : 0 < r) (P : SeriesL1 STFAlg r)
    {x : ComplexSTF} (hx : ‖x‖ ≤ r) :
    realize (integS (P-1)) x = realize (integS P) x - x := by
  rw [map_sub]
  change realization hr hx (integS P - idS) = _
  rw [map_sub]
  exact congrArg (realize (integS P) x - ·) (realize_id hr x)

lemma primitive_injective (hr : 0 < r) {P : SeriesL1 STFAlg r} (hP : ‖P - 1‖ ≤ 1/3)
    {x y : ComplexSTF} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (he : realize (integS P) x = realize (integS P) y) : x = y := by
  have h := (realize_lipschitz hr (P-1) hx hy).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  rw [correction hr P hx,correction hr P hy,he,sub_sub_sub_cancel_left,norm_sub_rev] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))

lemma primitive_preimage_bound (hr : 0 < r) {P : SeriesL1 STFAlg r} (hP : ‖P - 1‖ ≤ 1/3)
    {x : ComplexSTF} (hx : ‖x‖ ≤ r) :
    ‖x‖ ≤ 3/2 * ‖realize (integS P) x‖ := by
  have h₀ : ‖(0 : ComplexSTF)‖ ≤ r := by simpa using hr.le
  have h := (realize_lipschitz hr (P-1) hx h₀).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  rw [correction hr P hx,realize_zero,cf_integS_zero,map_zero,sub_zero,sub_zero,norm_sub_rev] at h
  have ht := norm_add_le (x - realize (integS P) x) (realize (integS P) x)
  rw [sub_add_cancel] at ht
  linarith

lemma primitive_inverse_eval (hr : 0 < r) {P : SeriesL1 STFAlg r}
    (h₀ : cf P 0 = 1) {W : SeriesL1 STFAlg (r/2)} (hW : ‖W‖ ≤ r)
    (hw₀ : cf W 0 = 0) (he : coeffPS W = cinv (integPS (coeffPS P)))
    {x : ComplexSTF} (hx : ‖x‖ ≤ r/2) :
    realize (integS P) (realize W x) = x := by
  have hρ : 0 < r/2 := half_pos hr
  have hs : coeffPS (integS P) = integPS (coeffPS P) := by
    exact eq_integPS (derivative_coeffPS_integS hr.ne' _)
      (by rw [coeff_coeffPS,cf_integS_zero])
  have h₁ : IsUnit (coeff 1 (integPS (coeffPS P))) := by
    rw [← hs,coeff_coeffPS,show 1 = 0+1 by rfl,cf_integS_succ hr.ne',h₀]
    simp
  have hi : compS (integS P) W = idS := by
    apply coeffPS_injective hρ.ne'
    rw [coeffPS_compS hr _ hW hw₀,hs,he,coeffPS_idS hρ.ne']
    exact (cinv_spec (constantCoeff_integPS _) h₁).2.1
  rw [← realize_comp hr hρ _ hW hx,hi,realize_id hρ]

theorem inverse_closed_ball (hr : 0 < r) {P : SeriesL1 STFAlg r}
    (h₀ : cf P 0 = 1) (hP : ‖P - 1‖ ≤ 1/3) :
    ∃ W : SeriesL1 STFAlg (r/2), ‖W‖ ≤ r ∧ cf W 0 = 0 ∧
      coeffPS W = cinv (integPS (coeffPS P)) ∧
      ∀ x : ComplexSTF, ‖x‖ ≤ r/2 →
        ‖realize W x‖ ≤ 3*r/4 ∧ realize (integS P) (realize W x) = x ∧
        ∀ y, ‖y‖ ≤ r → realize (integS P) y = x → y = realize W x := by
  obtain ⟨W,hW,hw₀,he⟩ := primitive_inverse hr h₀ (hP.trans (by norm_num))
  refine ⟨W,hW,hw₀,he,fun x hx => ?_⟩
  have hi := primitive_inverse_eval hr h₀ hW hw₀ he hx
  have hw := (norm_realize (half_pos hr) W hx).trans hW
  have h := primitive_preimage_bound hr hP hw
  rw [hi] at h
  exact ⟨by linarith,hi,fun y hy e => primitive_injective hr hP hy hw (e.trans hi.symm)⟩

end SeriesL1

end StationaryEnds
