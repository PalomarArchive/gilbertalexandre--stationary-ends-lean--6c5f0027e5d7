module

public import StationaryEnds.RiemannianAppendix.SphereVolume

/-!
# A curved, non-axisymmetric geodesic end

Take `g = dt² + (t/2)²(dθ² + f²dφ²)`, with
`f = sin θ (1 + sin⁴ θ cos(2φ)/100)`. The radial Ricci curvature vanishes,
and the sectional curvature of the level planes lies in `[1/t², 5/t²]`.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.SphereCoframe.Example

open Real Set Filter Topology

def amp (θ φ : ℝ) : ℝ := 1 + sin θ ^ 4 * cos (2 * φ) / 100

def f (θ φ : ℝ) : ℝ := sin θ * amp θ φ

def f' (θ φ : ℝ) : ℝ := cos θ + 5 * sin θ ^ 4 * cos θ * cos (2 * φ) / 100

def curvatureFactor (θ φ : ℝ) : ℝ :=
  1 + 5 * sin θ ^ 4 * cos (2 * φ) / 100 - 20 * sin θ ^ 2 * cos θ ^ 2 * cos (2 * φ) / 100

def f'' (θ φ : ℝ) : ℝ := -sin θ * curvatureFactor θ φ

theorem hasDeriv_f (θ φ : ℝ) : HasDerivAt (fun x => f x φ) (f' θ φ) θ := by
  have h := (((hasDerivAt_sin θ).pow 4).mul_const (cos (2 * φ))).div_const 100
  convert (hasDerivAt_sin θ).mul (h.const_add 1) using 1
  · rfl
  unfold f'
  norm_num
  ring

theorem hasDeriv_f' (θ φ : ℝ) : HasDerivAt (fun x => f' x φ) (f'' θ φ) θ := by
  have h := ((((hasDerivAt_sin θ).pow 4).const_mul 5).mul (hasDerivAt_cos θ)).mul_const
    (cos (2 * φ))
  convert (hasDerivAt_cos θ).add (h.div_const 100) using 1
  · rfl
  unfold f'' curvatureFactor
  norm_num
  ring

theorem factors (θ φ : ℝ) :
    99 / 100 ≤ amp θ φ ∧ amp θ φ ≤ 101 / 100 ∧
    3 / 4 ≤ curvatureFactor θ φ ∧ curvatureFactor θ φ ≤ 5 / 4 := by
  have hs := abs_sin_le_one θ
  have hc := abs_cos_le_one θ
  have hv := abs_cos_le_one (2 * φ)
  have leMul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hc : b ≤ 1) : a * b ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha hb).trans ((one_mul _).le.trans hc)
  have hu : |sin θ ^ 4 * cos (2 * φ)| ≤ 1 := by
    rw [abs_mul, abs_pow]
    exact leMul (pow_le_one₀ (abs_nonneg _) hs) (abs_nonneg _) hv
  have hw : |sin θ ^ 2 * cos θ ^ 2 * cos (2 * φ)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    exact leMul (leMul (pow_le_one₀ (abs_nonneg _) hs)
      (by positivity) (pow_le_one₀ (abs_nonneg _) hc)) (abs_nonneg _) hv
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  obtain ⟨h3, h4⟩ := abs_le.mp hw
  unfold amp curvatureFactor
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A cone with a non-round link. -/
def cone : SphereCoframe where
  A t _ _ := t / 2
  B _ _ _ := 0
  C t θ φ := t / 2 * f θ φ
  At _ _ _ := 1 / 2
  Bt _ _ _ := 0
  Ct _ θ φ := 1 / 2 * f θ φ
  Att _ _ _ := 0
  Ctt _ _ _ := 0
  ωθ _ _ _ := 0
  ωφ _ := f'
  ωθφ _ _ _ := 0
  ωφθ _ := f''

theorem f_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) : 0 < f θ φ :=
  mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (by linarith [(factors θ φ).1])

theorem cone_sec {t θ : ℝ} (ht : 0 < t) (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    1 / t ^ 2 ≤ cone.sec t θ φ ∧ cone.sec t θ φ ≤ 5 / t ^ 2 := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  obtain ⟨hu, hv, hw, hx⟩ := factors θ φ
  have hm : 0 < amp θ φ := by linarith
  have hsec : cone.sec t θ φ = (4 * curvatureFactor θ φ / amp θ φ - 1) / t ^ 2 := by
    simp only [sec, J, b, a, c, cone, f'', f, mul_zero, sub_zero, zero_div]
    field_simp
    ring
  rw [hsec, div_le_div_iff_of_pos_right (by positivity : 0 < t ^ 2),
    div_le_div_iff_of_pos_right (by positivity : 0 < t ^ 2)]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hm]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hm]
    linarith

theorem cone_regular : cone.Regular 0 5 where
  hr := le_rfl
  hκ := by norm_num
  hA := by simp only [cone]; fun_prop
  hC := by simp only [cone, f, amp]; fun_prop
  pos t ht θ hθ φ _ := by
    have := f_pos hθ φ
    simp only [cone]
    exact ⟨by positivity, by positivity⟩
  radial t _ θ _ φ _ := by
    have ht := (hasDerivAt_id' t).div_const 2
    exact ⟨ht, hasDerivAt_const _ _, ht.mul_const _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  cartan t _ θ _ φ _ := by
    refine ⟨0, hasDerivAt_const _ _, ?_, ?_⟩
    · simp only [cone, zero_mul, add_zero]
      exact hasDerivAt_const _ _
    · simp only [cone, mul_zero, sub_zero]
      rw [mul_comm (f' θ φ)]
      exact (hasDeriv_f θ φ).const_mul _
  angular _ _ θ φ := ⟨hasDerivAt_const _ _, hasDeriv_f' θ φ⟩
  curl_cont _ _ := by
    refine ⟨continuous_const, ?_⟩
    change Continuous fun p : ℝ × ℝ => f'' p.1 p.2
    unfold f'' curvatureFactor
    fun_prop
  seam _ _ _ := rfl
  poles _ _ φ := by simp [cone, f']
  ric_bound _ _ _ _ _ _ := by simp [ric, b, cone]
  sec_bound _ ht _ hθ φ _ := (cone_sec ht hθ φ).2

theorem cone_varies (t : ℝ) (ht : 0 < t) :
    cone.C t (π / 2) 0 ≠ cone.C t (π / 2) (π / 2) := by
  simp only [cone, f, amp, sin_pi_div_two, mul_zero, cos_zero]
  rw [show (2:ℝ) * (π / 2) = π by ring, cos_pi]
  linarith

theorem cone_area (t : ℝ) : cone.area t = π * t ^ 2 := by
  have hcos : (∫ φ in (0 : ℝ)..2 * π, cos (2 * φ)) = 0 := by
    have h : ∀ x, HasDerivAt (fun φ => sin (2 * φ) / 2) (cos (2 * x)) x := by
      intro x
      convert (((hasDerivAt_id' x).const_mul 2).sin.div_const 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y)
      ((by fun_prop : Continuous fun φ : ℝ => cos (2 * φ)).intervalIntegrable _ _)]
    simp [Real.sin_two_mul]
  have hφ : ∀ θ, (∫ φ in (0 : ℝ)..2 * π, cone.J t θ φ) = (t ^ 2 * π / 2) * sin θ := by
    intro θ
    have hf : ∀ φ, cone.J t θ φ = t ^ 2 / 4 * sin θ +
        (t ^ 2 / 400 * sin θ ^ 5) * cos (2 * φ) := by
      intro φ
      unfold J
      simp only [cone, f, amp]
      ring
    simp only [hf]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun φ : ℝ => (t ^ 2 / 400 * sin θ ^ 5) * cos (2 * φ)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul (t ^ 2 / 400 * sin θ ^ 5), hcos, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [area, sky, hφ, intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring

theorem cone_volume (R : ℝ) : cone.ballVol 0 0 R = π * R ^ 3 / 3 := by
  simp only [ballVol, cone_area, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem cone_cubic :
    ∃ v, 0 < v ∧ 4 * π / (3 * (5 + 1)) ≤ v ∧
      Tendsto (fun R => cone.ballVol 0 0 R / R ^ 3) atTop (𝓝 v) :=
  (cone_regular.cubic_volume_growth 0).2

end StationaryEnds.RiemannianAppendix.SphereCoframe.Example
