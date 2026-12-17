module

public import Mathlib

/-!
# The (M4) inversion formula

With `A = F(w)` and `w' = A⁻²`, the trace-free Ricci jet is `𝓡 = -A''/A`. Over any field with a
derivation `D` (standing for `∂ₛ`), the hypotheses `D A = F₁ D w`, `D F₁ = F₂ D w`,
`D w · A² = 1` give `-D (D A) / A = (2 F₁² - A F₂) / A⁶` (`m4_inversion`).

For Kerr along a null ray, `F(w) = (1 + 4a²w²)^(-1/2)` with `a` standing for `a N_z`. We prove the
first and second derivatives of this real function (`kerrF_hasDerivAt`, `kerrFw_hasDerivAt`) and
that the inversion formula gives the constant `4a²` for every real `w` (`kerr_ray_ricci`).
-/

@[expose] public section

namespace StationaryEnds

section Field

variable {K : Type*} [Field K]

/-- **The (M4) Ricci-data inversion formula.** -/
theorem m4_inversion (D : Derivation ℤ K K) (A F₁ F₂ w : K)
    (hA : D A = F₁ * D w) (hF : D F₁ = F₂ * D w) (hw : D w * A ^ 2 = 1) (hA0 : A ≠ 0) :
    -(D (D A)) / A = (2 * F₁ ^ 2 - A * F₂) / A ^ 6 := by
  have h1 : D (D w) * A ^ 2 + D w * (2 * A * D A) = 0 := by
    have := congrArg D hw
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero] at this
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    linear_combination this
  have hDDA : D (D A) = F₁ * D (D w) + D w * (F₂ * D w) := by
    rw [hA, Derivation.leibniz, hF, smul_eq_mul, smul_eq_mul]
  have key : -(D (D A)) * A ^ 5 = 2 * F₁ ^ 2 - A * F₂ := by
    linear_combination (-A ^ 5) * hDDA + (-F₁ * A ^ 3) * h1 + (2 * F₁ * A ^ 4 * D w) * hA +
      (2 * F₁ ^ 2 - A * F₂) * (D w * A ^ 2 + 1) * hw
  rw [div_eq_div_iff hA0 (pow_ne_zero 6 hA0)]
  linear_combination A * key

/-- The parameter change `w' = A⁻²` written as `D w = 1 / A²`. -/
theorem m4_dw (D : Derivation ℤ K K) (A w : K) (hw : D w * A ^ 2 = 1) (hA0 : A ≠ 0) :
    D w = 1 / A ^ 2 := by
  field_simp
  exact hw

end Field

/-! ### The Kerr ray -/

/-- `u(w) = 1 + 4a²w²`. -/
def kerrU (a w : ℝ) : ℝ := 1 + 4 * a ^ 2 * w ^ 2

lemma kerrU_pos (a w : ℝ) : 0 < kerrU a w := by unfold kerrU; positivity

/-- `F(w) = (1 + 4a²w²)^(-1/2)`. -/
noncomputable def kerrF (a w : ℝ) : ℝ := (Real.sqrt (kerrU a w))⁻¹

/-- `F_w`. -/
noncomputable def kerrFw (a w : ℝ) : ℝ :=
  -(4 * a ^ 2 * w) / (Real.sqrt (kerrU a w) * kerrU a w)

/-- `F_ww`. -/
noncomputable def kerrFww (a w : ℝ) : ℝ :=
  4 * a ^ 2 * (8 * a ^ 2 * w ^ 2 - 1) / (Real.sqrt (kerrU a w) * kerrU a w ^ 2)

lemma kerrU_hasDerivAt (a w : ℝ) : HasDerivAt (kerrU a) (8 * a ^ 2 * w) w := by
  have h := ((hasDerivAt_pow 2 w).const_mul (4 * a ^ 2)).const_add 1
  refine h.congr_deriv ?_
  push_cast
  ring

lemma sqrtU_hasDerivAt (a w : ℝ) :
    HasDerivAt (fun x => Real.sqrt (kerrU a x))
      (8 * a ^ 2 * w / (2 * Real.sqrt (kerrU a w))) w :=
  (kerrU_hasDerivAt a w).sqrt (kerrU_pos a w).ne'

/-- The first derivative of `F`. -/
theorem kerrF_hasDerivAt (a w : ℝ) : HasDerivAt (kerrF a) (kerrFw a w) w := by
  refine ((sqrtU_hasDerivAt a w).inv (Real.sqrt_pos.mpr (kerrU_pos a w)).ne').congr_deriv ?_
  unfold kerrFw
  set s := Real.sqrt (kerrU a w) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr (kerrU_pos a w)
  have hs2 : kerrU a w = s ^ 2 := by rw [hs_def, Real.sq_sqrt (kerrU_pos a w).le]
  rw [hs2]
  field_simp
  ring

/-- The second derivative of `F`. -/
theorem kerrFw_hasDerivAt (a w : ℝ) : HasDerivAt (kerrFw a) (kerrFww a w) w := by
  have hu := kerrU_pos a w
  have hnum : HasDerivAt (fun x => -(4 * a ^ 2 * x)) (-(4 * a ^ 2)) w :=
    (((hasDerivAt_id' w).const_mul (4 * a ^ 2)).neg).congr_deriv (by ring)
  have hden := (sqrtU_hasDerivAt a w).mul (kerrU_hasDerivAt a w)
  refine (hnum.div hden (mul_pos (Real.sqrt_pos.mpr hu) hu).ne').congr_deriv ?_
  unfold kerrFww
  simp only [Pi.mul_apply]
  set s := Real.sqrt (kerrU a w) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hu
  have hs2 : kerrU a w = s ^ 2 := by rw [hs_def, Real.sq_sqrt hu.le]
  have hrel : s ^ 2 = 1 + 4 * a ^ 2 * w ^ 2 := by rw [← hs2]; rfl
  rw [hs2]
  field_simp
  linear_combination (-2 * a ^ 2) * hrel

/-- **Kerr ray identity**: `(2 F_w² - F F_ww) / F⁶ = 4a²` for every real `w` and `a`. With `a`
standing for `a N_z`, this is the scalar identity behind the constancy of the trace-free Ricci jet
of Kerr along null rays; the complex null-ray evaluation itself is not formalized. -/
theorem kerr_ray_ricci (a w : ℝ) :
    (2 * kerrFw a w ^ 2 - kerrF a w * kerrFww a w) / kerrF a w ^ 6 = 4 * a ^ 2 := by
  unfold kerrFw kerrFww kerrF
  set s := Real.sqrt (kerrU a w) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr (kerrU_pos a w)
  have hs2 : kerrU a w = s ^ 2 := by rw [hs_def, Real.sq_sqrt (kerrU_pos a w).le]
  rw [hs2]
  field_simp
  ring

end StationaryEnds
