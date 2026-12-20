module

public import StationaryEnds.ShiftPrimitive

/-!
# The NUT obstruction `∫_{|y|=R} F → 8π J₀` (Section 6)

`Stationary-Ends.tex` (Section 6, line 479) shows that the shift primitive cannot exist when
`J₀ ≠ 0`: `ω = 2J₀/R + O(R⁻²)` makes the closed two-form `F = -V⁻² *_γ dω` equal to `2J₀` times the
Dirac monopole form `⟨y, u × v⟩ ‖y‖⁻³` up to `O(‖y‖⁻³)`, its flux through large spheres tends to
`8π J₀ ≠ 0`, and the flux of any exact form vanishes.

This module proves that argument on `ℝ³` with the polar parametrization
`σ(θ, φ) = R (sin θ cos φ, sin θ sin φ, cos θ)` of the sphere of radius `R`.

* `flux_eq_zero_of_exact`: if `α` is `C¹` on the exterior `{‖y‖ > R₀}` with
  `Dα(y)(u, v) - Dα(y)(v, u) = F(y)(u, v)`, then `∫₀^π ∫₀^{2π} F_σ(σ_θ, σ_φ) dφ dθ = 0` for every
  `R > R₀`. The integrand is `∂_θ [α_σ(σ_φ)] - ∂_φ [α_σ(σ_θ)]`; the first integrates to zero in `θ`
  because `σ_φ` vanishes at the poles, the second in `φ` by periodicity, and Fubini's theorem on the
  rectangle exchanges the order.
* `triple_sph`: `⟨σ, σ_θ × σ_φ⟩ = R³ sin θ`, so the monopole flux is `4π c` (`monopole_flux`).
* `nut_flux_obstruction`: if `|F_y(u, v) - c ⟨y, u × v⟩ ‖y‖⁻³| ≤ K ‖y‖⁻³ ‖u‖ ‖v‖` on the exterior
  with `c ≠ 0`, no `C¹` one-form `α` on the exterior has `dα = F`. With `c = 2J₀` this is the
  `8π J₀` obstruction; `nut_obstruction_monopole` instantiates it on the exact monopole form.
-/

@[expose] public section

namespace StationaryEnds

open Real Set MeasureTheory Filter Topology

set_option maxSynthPendingDepth 6

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vector `(a, b, c)` of `ℝ³`. -/
noncomputable def sv (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] theorem sv_apply_zero (a b c : ℝ) : sv a b c 0 = a := rfl

@[simp] theorem sv_apply_one (a b c : ℝ) : sv a b c 1 = b := rfl

@[simp] theorem sv_apply_two (a b c : ℝ) : sv a b c 2 = c := rfl

theorem sv_eq (a b c : ℝ) : sv a b c = a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [sv]

theorem sv_zero : sv 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

theorem hasDerivAt_sv {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => sv (a s) (b s) (c s)) (sv a' b' c') t := by
  simp only [sv_eq]
  exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

theorem continuous_sv {X : Type*} [TopologicalSpace X] {a b c : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun x => sv (a x) (b x) (c x) := by
  simp only [sv_eq]
  exact ((ha.smul continuous_const).add (hb.smul continuous_const)).add
    (hc.smul continuous_const)

theorem norm_sv (a b c : ℝ) : ‖sv a b c‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-! ### The polar parametrization of the sphere -/

/-- `σ(θ, φ) = R (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def sph (R θ φ : ℝ) : E3 := sv (R * (sin θ * cos φ)) (R * (sin θ * sin φ)) (R * cos θ)

/-- `σ_θ`. -/
noncomputable def sphT (R θ φ : ℝ) : E3 :=
  sv (R * (cos θ * cos φ)) (R * (cos θ * sin φ)) (R * -sin θ)

/-- `σ_φ`. -/
noncomputable def sphP (R θ φ : ℝ) : E3 := sv (R * (sin θ * -sin φ)) (R * (sin θ * cos φ)) 0

/-- `σ_{θφ}`. -/
noncomputable def sphTP (R θ φ : ℝ) : E3 := sv (R * (cos θ * -sin φ)) (R * (cos θ * cos φ)) 0

variable {R : ℝ}

theorem hasDerivAt_sph_theta (θ φ : ℝ) :
    HasDerivAt (fun t => sph R t φ) (sphT R θ φ) θ :=
  hasDerivAt_sv (((hasDerivAt_sin θ).mul_const (cos φ)).const_mul R)
    (((hasDerivAt_sin θ).mul_const (sin φ)).const_mul R) ((hasDerivAt_cos θ).const_mul R)

theorem hasDerivAt_sph_phi (θ φ : ℝ) :
    HasDerivAt (fun s => sph R θ s) (sphP R θ φ) φ :=
  hasDerivAt_sv (((hasDerivAt_cos φ).const_mul (sin θ)).const_mul R)
    (((hasDerivAt_sin φ).const_mul (sin θ)).const_mul R) (hasDerivAt_const φ (R * cos θ))

theorem hasDerivAt_sphT_phi (θ φ : ℝ) :
    HasDerivAt (fun s => sphT R θ s) (sphTP R θ φ) φ :=
  hasDerivAt_sv (((hasDerivAt_cos φ).const_mul (cos θ)).const_mul R)
    (((hasDerivAt_sin φ).const_mul (cos θ)).const_mul R) (hasDerivAt_const φ (R * -sin θ))

theorem hasDerivAt_sphP_theta (θ φ : ℝ) :
    HasDerivAt (fun t => sphP R t φ) (sphTP R θ φ) θ :=
  hasDerivAt_sv (((hasDerivAt_sin θ).mul_const (-sin φ)).const_mul R)
    (((hasDerivAt_sin θ).mul_const (cos φ)).const_mul R) (hasDerivAt_const θ (0 : ℝ))

theorem continuous_sph : Continuous fun p : ℝ × ℝ => sph R p.1 p.2 :=
  continuous_sv (by fun_prop) (by fun_prop) (by fun_prop)

theorem continuous_sphT : Continuous fun p : ℝ × ℝ => sphT R p.1 p.2 :=
  continuous_sv (by fun_prop) (by fun_prop) (by fun_prop)

theorem continuous_sphP : Continuous fun p : ℝ × ℝ => sphP R p.1 p.2 :=
  continuous_sv (by fun_prop) (by fun_prop) continuous_const

theorem continuous_sphTP : Continuous fun p : ℝ × ℝ => sphTP R p.1 p.2 :=
  continuous_sv (by fun_prop) (by fun_prop) continuous_const

theorem norm_sph (hR : 0 < R) (θ φ : ℝ) : ‖sph R θ φ‖ = R := by
  rw [sph, norm_sv]
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  have : (R * (sin θ * cos φ)) ^ 2 + (R * (sin θ * sin φ)) ^ 2 + (R * cos θ) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * sin θ ^ 2 * h2 + R ^ 2 * h1
  rw [this, Real.sqrt_sq hR.le]

theorem norm_sphT (hR : 0 < R) (θ φ : ℝ) : ‖sphT R θ φ‖ = R := by
  rw [sphT, norm_sv]
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  have : (R * (cos θ * cos φ)) ^ 2 + (R * (cos θ * sin φ)) ^ 2 + (R * -sin θ) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * cos θ ^ 2 * h2 + R ^ 2 * h1
  rw [this, Real.sqrt_sq hR.le]

theorem norm_sphP_le (hR : 0 < R) (θ φ : ℝ) : ‖sphP R θ φ‖ ≤ R := by
  rw [sphP, norm_sv]
  have h2 := sin_sq_add_cos_sq φ
  have hs := sin_sq_le_one θ
  have : (R * (sin θ * -sin φ)) ^ 2 + (R * (sin θ * cos φ)) ^ 2 + (0 : ℝ) ^ 2 ≤ R ^ 2 := by
    have e : (R * (sin θ * -sin φ)) ^ 2 + (R * (sin θ * cos φ)) ^ 2 + (0 : ℝ) ^ 2 =
        R ^ 2 * sin θ ^ 2 := by linear_combination R ^ 2 * sin θ ^ 2 * h2
    rw [e]
    nlinarith [sq_nonneg R]
  calc √((R * (sin θ * -sin φ)) ^ 2 + (R * (sin θ * cos φ)) ^ 2 + (0 : ℝ) ^ 2)
      ≤ √(R ^ 2) := Real.sqrt_le_sqrt this
    _ = R := Real.sqrt_sq hR.le

theorem sphP_zero (φ : ℝ) : sphP R 0 φ = 0 := by
  simp [sphP, sv_zero]

theorem sphP_pi (φ : ℝ) : sphP R π φ = 0 := by
  simp [sphP, sv_zero]

theorem sph_two_pi (θ : ℝ) : sph R θ (2 * π) = sph R θ 0 := by
  simp [sph]

theorem sphT_two_pi (θ : ℝ) : sphT R θ (2 * π) = sphT R θ 0 := by
  simp [sphT]

/-! ### The triple product and the monopole form -/

/-- The triple product `⟨y, u × v⟩`. -/
noncomputable def triple (y u v : E3) : ℝ :=
  y 0 * (u 1 * v 2 - u 2 * v 1) + y 1 * (u 2 * v 0 - u 0 * v 2) + y 2 * (u 0 * v 1 - u 1 * v 0)

/-- `⟨σ, σ_θ × σ_φ⟩ = R³ sin θ`. -/
theorem triple_sph (θ φ : ℝ) : triple (sph R θ φ) (sphT R θ φ) (sphP R θ φ) = R ^ 3 * sin θ := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  simp only [triple, sph, sphT, sphP, sv_apply_zero, sv_apply_one, sv_apply_two]
  linear_combination R ^ 3 * sin θ * (sin θ ^ 2 + cos θ ^ 2) * h2 + R ^ 3 * sin θ * h1

/-- The triple product as a continuous bilinear form in `(u, v)`. -/
noncomputable def tripleL (y : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (triple y) (fun u u' v => by simp [triple]; ring)
      (fun c u v => by simp [triple]; ring) (fun u v v' => by simp [triple]; ring)
      (fun c u v => by simp [triple]; ring))).toContinuousLinearMap

@[simp] theorem tripleL_apply (y u v : E3) : tripleL y u v = triple y u v := rfl

/-- The Dirac monopole two-form `c ⟨y, u × v⟩ ‖y‖⁻³`. -/
noncomputable def monopoleForm (c : ℝ) (y : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (c / ‖y‖ ^ 3) • tripleL y

theorem monopoleForm_apply (c : ℝ) (y u v : E3) :
    monopoleForm c y u v = c / ‖y‖ ^ 3 * triple y u v := by
  simp [monopoleForm]

/-- **The monopole flux** `∫₀^π ∫₀^{2π} c sin θ dφ dθ = 4π c`. -/
theorem monopole_flux (c : ℝ) : ∫ θ in (0 : ℝ)..π, ∫ _φ in (0 : ℝ)..(2 * π), c * sin θ =
    4 * π * c := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
  simp
  ring

/-! ### Exact forms have zero flux -/

section Exact

variable {R₀ : ℝ} {F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {α : E3 → E3 →L[ℝ] ℝ}

theorem sph_mem_exterior (hR : 0 < R) (hRR : R₀ < R) (θ φ : ℝ) :
    sph R θ φ ∈ exterior R₀ := by
  show R₀ < ‖sph R θ φ‖
  rw [norm_sph hR]
  exact hRR

/-- The flux integrand `F_σ(σ_θ, σ_φ)` of an exact form is
`∂_θ [α_σ(σ_φ)] - ∂_φ [α_σ(σ_θ)]` and is jointly continuous. -/
theorem flux_integrand_eq (hR : 0 < R) (hRR : R₀ < R)
    (hd : ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) (θ φ : ℝ) :
    F (sph R θ φ) (sphT R θ φ) (sphP R θ φ) =
      (fderiv ℝ α (sph R θ φ) (sphT R θ φ) (sphP R θ φ) + α (sph R θ φ) (sphTP R θ φ)) -
        (fderiv ℝ α (sph R θ φ) (sphP R θ φ) (sphT R θ φ) + α (sph R θ φ) (sphTP R θ φ)) := by
  rw [← hd _ (sph_mem_exterior hR hRR θ φ)]
  ring

/-- `∂_θ [α_σ(σ_φ)]`. -/
noncomputable def fluxD (α : E3 → E3 →L[ℝ] ℝ) (R θ φ : ℝ) : ℝ :=
  fderiv ℝ α (sph R θ φ) (sphT R θ φ) (sphP R θ φ) + α (sph R θ φ) (sphTP R θ φ)

/-- `∂_φ [α_σ(σ_θ)]`. -/
noncomputable def fluxH (α : E3 → E3 →L[ℝ] ℝ) (R θ φ : ℝ) : ℝ :=
  fderiv ℝ α (sph R θ φ) (sphP R θ φ) (sphT R θ φ) + α (sph R θ φ) (sphTP R θ φ)

/-- The flux integrand `F_σ(σ_θ, σ_φ)`. -/
noncomputable def fluxG (F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (R θ φ : ℝ) : ℝ :=
  F (sph R θ φ) (sphT R θ φ) (sphP R θ φ)

theorem fluxG_eq (hR : 0 < R) (hRR : R₀ < R)
    (hd : ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) (θ φ : ℝ) :
    fluxG F R θ φ = fluxD α R θ φ - fluxH α R θ φ := by
  rw [fluxG, flux_integrand_eq hR hRR hd, fluxD, fluxH]

theorem hasFDerivAt_sph (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀))
    (θ φ : ℝ) : HasFDerivAt α (fderiv ℝ α (sph R θ φ)) (sph R θ φ) :=
  ((hα.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_exterior R₀).mem_nhds (sph_mem_exterior hR hRR θ φ))).hasFDerivAt

theorem continuous_alpha_sph (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀)) :
    Continuous fun p : ℝ × ℝ => α (sph R p.1 p.2) :=
  hα.continuousOn.comp_continuous continuous_sph fun p => sph_mem_exterior hR hRR p.1 p.2

theorem continuous_fderiv_sph (hR : 0 < R) (hRR : R₀ < R)
    (hα : ContDiffOn ℝ 1 α (exterior R₀)) :
    Continuous fun p : ℝ × ℝ => fderiv ℝ α (sph R p.1 p.2) :=
  (hα.continuousOn_fderiv_of_isOpen (isOpen_exterior R₀) le_rfl).comp_continuous continuous_sph
    fun p => sph_mem_exterior hR hRR p.1 p.2

theorem continuous_fluxD (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀)) :
    Continuous (Function.uncurry (fluxD α R)) :=
  (((continuous_fderiv_sph hR hRR hα).clm_apply continuous_sphT).clm_apply continuous_sphP).add
    ((continuous_alpha_sph hR hRR hα).clm_apply continuous_sphTP)

theorem continuous_fluxH (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀)) :
    Continuous (Function.uncurry (fluxH α R)) :=
  (((continuous_fderiv_sph hR hRR hα).clm_apply continuous_sphP).clm_apply continuous_sphT).add
    ((continuous_alpha_sph hR hRR hα).clm_apply continuous_sphTP)

theorem continuous_fluxG (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀))
    (hd : ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) :
    Continuous (Function.uncurry (fluxG F R)) :=
  ((continuous_fluxD hR hRR hα).sub (continuous_fluxH hR hRR hα)).congr fun p =>
    (fluxG_eq hR hRR hd p.1 p.2).symm

theorem hasDerivAt_fluxD (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀))
    (θ φ : ℝ) : HasDerivAt (fun t => α (sph R t φ) (sphP R t φ)) (fluxD α R θ φ) θ :=
  ((hasFDerivAt_sph hR hRR hα θ φ).comp_hasDerivAt θ (hasDerivAt_sph_theta θ φ)).clm_apply
    (hasDerivAt_sphP_theta θ φ)

theorem hasDerivAt_fluxH (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀))
    (θ φ : ℝ) : HasDerivAt (fun s => α (sph R θ s) (sphT R θ s)) (fluxH α R θ φ) φ :=
  ((hasFDerivAt_sph hR hRR hα θ φ).comp_hasDerivAt φ (hasDerivAt_sph_phi θ φ)).clm_apply
    (hasDerivAt_sphT_phi θ φ)

theorem integral_fluxH (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀))
    (θ : ℝ) : ∫ φ in (0 : ℝ)..(2 * π), fluxH α R θ φ = 0 := by
  have hc : Continuous (fluxH α R θ) := (continuous_fluxH hR hRR hα).uncurry_left θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => α (sph R θ s) (sphT R θ s))
    (f' := fluxH α R θ) (fun φ _ => hasDerivAt_fluxH hR hRR hα θ φ)
    (hc.intervalIntegrable _ _)]
  simp only [sph_two_pi, sphT_two_pi, sub_self]

theorem integral_fluxD (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀))
    (φ : ℝ) : ∫ θ in (0 : ℝ)..π, fluxD α R θ φ = 0 := by
  have hc : Continuous fun θ => fluxD α R θ φ := (continuous_fluxD hR hRR hα).uncurry_right φ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => α (sph R t φ) (sphP R t φ))
    (f' := fun θ => fluxD α R θ φ) (fun θ _ => hasDerivAt_fluxD hR hRR hα θ φ)
    (hc.intervalIntegrable _ _)]
  simp only [sphP_pi, sphP_zero, map_zero, sub_self]

/-- **Exact forms have zero flux** through every sphere in the exterior. -/
theorem flux_eq_zero_of_exact (hR : 0 < R) (hRR : R₀ < R) (hα : ContDiffOn ℝ 1 α (exterior R₀))
    (hd : ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) :
    ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), fluxG F R θ φ = 0 := by
  have hDc := continuous_fluxD hR hRR hα
  have hHc := continuous_fluxH hR hRR hα
  have hswap : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), fluxD α R θ φ =
      ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, fluxD α R θ φ :=
    intervalIntegral_intervalIntegral_swap (F := fluxD α R)
      ((hDc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hinner : ∀ θ, ∫ φ in (0 : ℝ)..(2 * π), fluxG F R θ φ =
      ∫ φ in (0 : ℝ)..(2 * π), fluxD α R θ φ := fun θ => by
    have h1 : Continuous (fluxD α R θ) := hDc.uncurry_left θ
    have h2 : Continuous (fluxH α R θ) := hHc.uncurry_left θ
    simp only [fluxG_eq hR hRR hd]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      integral_fluxH hR hRR hα, sub_zero]
  simp only [hinner]
  rw [hswap]
  simp only [integral_fluxD hR hRR hα, intervalIntegral.integral_zero]

end Exact

/-! ### The obstruction -/

/-- The remainder `F_σ(σ_θ, σ_φ) - c sin θ` of the flux integrand. -/
noncomputable def fluxRem (F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (R c θ φ : ℝ) : ℝ :=
  fluxG F R θ φ - c * sin θ

/-- **The NUT obstruction** (Section 6, `J₀ ≠ 0`): if `F` agrees with `c` times the Dirac monopole
form up to `O(‖y‖⁻³)` on the exterior and `c ≠ 0`, then no `C¹` one-form `α` on the exterior has
`dα = F`. The flux of `F` through the sphere of radius `R` is `4π c + O(R⁻¹)`, nonzero for large `R`,
while exact forms have zero flux. With `c = 2J₀` this is `∫_{|y|=R} F → 8π J₀ ≠ 0`. -/
theorem nut_flux_obstruction {F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R₀ c K : ℝ} (hc : c ≠ 0)
    (hK : 0 ≤ K)
    (hF : ∀ y : E3, R₀ < ‖y‖ → ∀ u v,
      |F y u v - c / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) :
    ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α (exterior R₀) ∧
      ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v := by
  rintro ⟨α, hα, hd⟩
  have hc0 : 0 < |c| := abs_pos.mpr hc
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = max (R₀ + 1) (π * K / |c| + 1) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hRdef]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hRR : R₀ < R := by rw [hRdef]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRK : π * K / |c| < R := by
    rw [hRdef]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hGc := continuous_fluxG hR0 hRR hα hd
  have hflux := flux_eq_zero_of_exact hR0 hRR hα hd
  have hrc : Continuous (Function.uncurry (fluxRem F R c)) :=
    hGc.sub (continuous_const.mul (continuous_sin.comp continuous_fst))
  have hr : ∀ θ φ, |fluxRem F R c θ φ| ≤ K / R := fun θ φ => by
    have h := hF (sph R θ φ) (by rw [norm_sph hR0]; exact hRR) (sphT R θ φ) (sphP R θ φ)
    rw [triple_sph, norm_sph hR0, norm_sphT hR0] at h
    have hR3 : c / R ^ 3 * (R ^ 3 * sin θ) = c * sin θ := by field_simp
    rw [hR3] at h
    calc |fluxRem F R c θ φ| ≤ K / R ^ 3 * (R * ‖sphP R θ φ‖) := h
      _ ≤ K / R ^ 3 * (R * R) := by gcongr; exact norm_sphP_le hR0 θ φ
      _ = K / R := by field_simp
  have hrθ : Continuous fun θ => ∫ φ in (0 : ℝ)..(2 * π), fluxRem F R c θ φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hrc _ _
  have hinner : ∀ θ, ∫ φ in (0 : ℝ)..(2 * π), fluxG F R θ φ =
      2 * π * c * sin θ + ∫ φ in (0 : ℝ)..(2 * π), fluxRem F R c θ φ := fun θ => by
    have hsum : fluxG F R θ = fun φ => c * sin θ + fluxRem F R c θ φ := by
      funext φ; simp only [fluxRem]; ring
    rw [hsum, intervalIntegral.integral_add intervalIntegrable_const
      ((hrc.uncurry_left θ).intervalIntegrable _ _), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hsplit : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), fluxG F R θ φ =
      4 * π * c + ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), fluxRem F R c θ φ := by
    have hA : IntervalIntegrable (fun θ => 2 * π * c * sin θ) volume 0 π :=
      (by fun_prop : Continuous fun θ => 2 * π * c * sin θ).intervalIntegrable _ _
    simp only [hinner]
    rw [intervalIntegral.integral_add hA (hrθ.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_sin]
    simp only [cos_zero, cos_pi]
    ring
  have hbound : |∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), fluxRem F R c θ φ| ≤
      K / R * (2 * π) * π := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
      (C := K / R * |2 * π - 0|) (f := fun θ => ∫ φ in (0 : ℝ)..(2 * π), fluxRem F R c θ φ)
      fun θ _ => intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => hr θ φ
    rw [Real.norm_eq_abs, sub_zero, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos pi_pos] at h
    exact h
  have h0 : 4 * π * c = -∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), fluxRem F R c θ φ := by
    linarith [hsplit.symm.trans hflux]
  have habs : 4 * π * |c| ≤ K / R * (2 * π) * π := by
    have e : |4 * π * c| = 4 * π * |c| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
    rw [← e, h0, abs_neg]
    exact hbound
  have hpi := pi_pos
  have h' : 4 * π * |c| * R ≤ K * (2 * π) * π := by
    calc 4 * π * |c| * R ≤ K / R * (2 * π) * π * R := mul_le_mul_of_nonneg_right habs hR0.le
      _ = K * (2 * π) * π := by field_simp
  have hRK' : π * K < |c| * R := by
    rwa [div_lt_iff₀ hc0, mul_comm R] at hRK
  have h3 : 2 * π * (π * K) < 2 * π * (|c| * R) := mul_lt_mul_of_pos_left hRK' (by positivity)
  have h4 : 0 < π * (|c| * R) := by positivity
  nlinarith

/-- **Non-vacuity**: the exact Dirac monopole form `c ⟨y, u × v⟩ ‖y‖⁻³` with `c ≠ 0` has no `C¹`
primitive on any exterior region. -/
theorem nut_obstruction_monopole {c R₀ : ℝ} (hc : c ≠ 0) :
    ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α (exterior R₀) ∧
      ∀ y ∈ exterior R₀, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = monopoleForm c y u v :=
  nut_flux_obstruction hc le_rfl fun y _ u v => by
    rw [monopoleForm_apply, sub_self, abs_zero, zero_div, zero_mul]

end StationaryEnds
