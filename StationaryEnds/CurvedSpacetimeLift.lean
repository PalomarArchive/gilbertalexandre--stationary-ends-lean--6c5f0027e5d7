module

public import StationaryEnds.Theorem1Complete
public import StationaryEnds.CurvedConservation
public import StationaryEnds.AsymptoticChart

/-!
# The spacetime lift: Kaluza–Klein reconstruction and the explicit exterior metric

* Kaluza–Klein algebra: from the Ernst potentials, `χ = √(¼ + Z_M² + Z_J²)`,
  `V = (2(χ + Z_M))⁻¹ > 0`, `ω = 2 V Z_J`, with `(1 - V² - ω²)/(4V) = Z_M`, `ω/(2V) = Z_J`
  (`ernst_ZM_recover`, `ernst_ZJ_recover`) and the field-level metric pullback identity
  (`ernst_metric_pullback`).
* The stationary metric `g = -V (dt + α)² + V⁻¹ γ` as an explicit `4 × 4` matrix
  (`stationaryMetric4D`), its explicit inverse (`stationaryMetric4D_mul_inv`), the factorization
  `g = Pᵀ diag(-V, V⁻¹γ) P`, `det g = -V⁻² det γ`, and Lorentzian signature `(-, +, +, +)` with
  timelike `∂ₜ` for `V > 0`, `γ` positive definite (`stationaryMetric4D_lorentzian`).
* The exact Schwarzschild radial-gauge solution `g = I - m² (s I - x xᵀ)`, `U = (m/(1 - m² s), 0)`:
  `g x = x`, `U(0) = (m, 0)`, a `RadialGaugeNear` metric for `m² s ≠ 1`, inverting to
  `Z_M = m R/(R² - m²)`, `V = (R - m)/(R + m)`, and lifting to Schwarzschild in harmonic
  coordinates (`schwarzschild_lift_quad`).
* Rank-zero jets: the monopole of a prescribed-moment potential is its value at the origin
  (`evalX_zero_of_rank_zero_jet`).
* Kelvin lift (`liftMetric`): `Z(y) = |x| u(x)`, `γ(y) = Σ g(x) Σ` at `x = y/|y|²`,
  `Σ = I - 2 y yᵀ/|y|²`; radial gauge, coercivity and positive definiteness of `γ`, and the
  limits `g₀₀ → -1`, `|y| Z → u(0)`, `|y| ω → 0` when `u_J(0) = 0`.
* `exterior_spacetime_assembly`: for STF moments of factorial class with `J₀ = 0` and a closed
  two-form `F = O(R⁻³)`, `DF = O(R⁻⁴)`, the potentials of `prescribed_moments_einsteinErnst` and the
  shift of `exists_shift_primitive` assemble to an explicit `g₄ : ℝ × ℝ³ → Mat₄(ℝ)` on
  `ℝ × {|y| > R_ext}`: Lorentzian, `det g₄ < 0`, `t`-independent with timelike Killing field `∂ₜ`,
  `g₀₀ = -V → -1`, monopole `|y| Z_M → c` with `c = ρ M₀`, and `|y| ω → 0`.
* Non-vacuity: `schwarzschild_lapse_witness` (`m = 1`, `V = 1/3`), `curved_metric_witness` and
  `curved_conservation_witness` (a curved metric `γ ≠ I`), and `exterior_spacetime_witness` (the unit
  monopole, nonzero potentials, monopole coefficient `ρ > 0`).

Not formalized here: the four-dimensional Ricci tensor of `g₄` in terms of `(V, α, γ)` (the
Kaluza–Klein reduction is formalized at the level of the algebraic reconstruction and the metric
pullback identity), the identification of `F` with the twist field strength `V⁻² ⋆_γ dω`, and the
vacuum field equations for the assembled `g₄`.
-/

@[expose] public section

namespace StationaryEnds

open Matrix Filter Topology

/-! ### Kaluza–Klein orbit reconstruction from the Ernst potentials -/

section KaluzaKlein

/-- `χ = √(1/4 + Z_M² + Z_J²)`, the third coordinate on the hyperboloid. -/
noncomputable def ernstChi (ZM ZJ : ℝ) : ℝ := √(1 / 4 + ZM ^ 2 + ZJ ^ 2)

/-- The norm of the Killing field, `V = (2 (χ + Z_M))⁻¹`. -/
noncomputable def ernstV (ZM ZJ : ℝ) : ℝ := (2 * (ernstChi ZM ZJ + ZM))⁻¹

/-- The twist potential `ω = 2 V Z_J`. -/
noncomputable def ernstOmega (ZM ZJ : ℝ) : ℝ := 2 * ernstV ZM ZJ * ZJ

variable {ZM ZJ : ℝ}

theorem ernstChi_sq (ZM ZJ : ℝ) : ernstChi ZM ZJ ^ 2 = 1 / 4 + ZM ^ 2 + ZJ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem ernstChi_pos (ZM ZJ : ℝ) : 0 < ernstChi ZM ZJ := Real.sqrt_pos.mpr (by positivity)

/-- `χ + Z_M > 0`, since `χ > |Z_M|`. -/
theorem ernstChi_add_pos (ZM ZJ : ℝ) : 0 < ernstChi ZM ZJ + ZM := by
  have h1 := ernstChi_sq ZM ZJ
  have h2 := ernstChi_pos ZM ZJ
  by_contra h
  push Not at h
  have h3 : ernstChi ZM ZJ ^ 2 ≤ ZM ^ 2 := by nlinarith
  nlinarith [sq_nonneg ZJ]

theorem ernstV_pos (ZM ZJ : ℝ) : 0 < ernstV ZM ZJ := by
  unfold ernstV
  have := ernstChi_add_pos ZM ZJ
  positivity

/-- The reconstructed potentials lie on the Ernst hyperboloid `Z_M² + Z_J² - χ² = -1/4`. -/
theorem ernst_hyperboloid (ZM ZJ : ℝ) : ZM ^ 2 + ZJ ^ 2 - ernstChi ZM ZJ ^ 2 = -1 / 4 := by
  rw [ernstChi_sq]; ring

/-- **`(1 - V² - ω²)/(4V) = Z_M`**: the Kaluza–Klein reconstruction inverts the potentials. -/
theorem ernst_ZM_recover (ZM ZJ : ℝ) :
    (1 - ernstV ZM ZJ ^ 2 - ernstOmega ZM ZJ ^ 2) / (4 * ernstV ZM ZJ) = ZM := by
  have hc := ernstChi_add_pos ZM ZJ
  have h1 := ernstChi_sq ZM ZJ
  unfold ernstOmega ernstV
  field_simp
  linear_combination (4 : ℝ) * h1

/-- **`ω / (2V) = Z_J`**. -/
theorem ernst_ZJ_recover (ZM ZJ : ℝ) : ernstOmega ZM ZJ / (2 * ernstV ZM ZJ) = ZJ := by
  have hV := (ernstV_pos ZM ZJ).ne'
  unfold ernstOmega
  field_simp

theorem ernstV_inv (ZM ZJ : ℝ) : (ernstV ZM ZJ)⁻¹ = 2 * (ernstChi ZM ZJ + ZM) := by
  rw [ernstV, inv_inv]

/-- **The Ernst metric pullback for fields** (`Two-harmonic-functions.tex`, lines 161–181):
for differentiable potentials `Z_M, Z_J` and the reconstructed `V`, `ω`, `χ`,
`(dV ⊗ dV + dω ⊗ dω)/(2V²) = 2 (dZ_M ⊗ dZ_M + dZ_J ⊗ dZ_J - dχ ⊗ dχ)` as bilinear forms. -/
theorem ernst_metric_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ZMf ZJf : E → ℝ} {x : E} (hM : DifferentiableAt ℝ ZMf x) (hJ : DifferentiableAt ℝ ZJf x)
    (u v : E) :
    (fderiv ℝ (fun y => ernstV (ZMf y) (ZJf y)) x u *
        fderiv ℝ (fun y => ernstV (ZMf y) (ZJf y)) x v +
      fderiv ℝ (fun y => ernstOmega (ZMf y) (ZJf y)) x u *
        fderiv ℝ (fun y => ernstOmega (ZMf y) (ZJf y)) x v) /
        (2 * ernstV (ZMf x) (ZJf x) ^ 2) =
      2 * (fderiv ℝ ZMf x u * fderiv ℝ ZMf x v + fderiv ℝ ZJf x u * fderiv ℝ ZJf x v -
        fderiv ℝ (fun y => ernstChi (ZMf y) (ZJf y)) x u *
          fderiv ℝ (fun y => ernstChi (ZMf y) (ZJf y)) x v) := by
  set χf := fun y => ernstChi (ZMf y) (ZJf y) with hχf
  set Bf := fun y => 2 * (χf y + ZMf y) with hBf
  have hq : HasFDerivAt (fun y => 1 / 4 + ZMf y ^ 2 + ZJf y ^ 2)
      ((2 * ZMf x) • fderiv ℝ ZMf x + (2 * ZJf x) • fderiv ℝ ZJf x) x := by
    have := ((hasFDerivAt_const (1 / 4 : ℝ) x).fun_add (hM.hasFDerivAt.pow 2)).fun_add
      (hJ.hasFDerivAt.pow 2)
    simpa using this
  have hqx : (1 / 4 + ZMf x ^ 2 + ZJf x ^ 2) ≠ 0 := by positivity
  have hχd : DifferentiableAt ℝ χf x := (hq.sqrt hqx).differentiableAt
  have hχ : HasFDerivAt χf (fderiv ℝ χf x) x := hχd.hasFDerivAt
  -- tangency `χ dχ = Z_M dZ_M + Z_J dZ_J`, from `χ² = 1/4 + Z_M² + Z_J²`
  have htan : ∀ w, ZMf x * fderiv ℝ ZMf x w + ZJf x * fderiv ℝ ZJf x w -
      χf x * fderiv ℝ χf x w = 0 := fun w => by
    have h1 : HasFDerivAt (fun y => χf y ^ 2) ((2 * χf x) • fderiv ℝ χf x) x := by
      simpa using hχ.pow 2
    have h2 : HasFDerivAt (fun y => χf y ^ 2)
        ((2 * ZMf x) • fderiv ℝ ZMf x + (2 * ZJf x) • fderiv ℝ ZJf x) x :=
      hq.congr_of_eventuallyEq (Eventually.of_forall fun y => ernstChi_sq _ _)
    have h := congrArg (fun L : E →L[ℝ] ℝ => L w) (h1.unique h2)
    simp only [_root_.smul_apply, smul_eq_mul, _root_.add_apply] at h
    linarith
  have hBx : Bf x ≠ 0 := by
    have := ernstChi_add_pos (ZMf x) (ZJf x); simp only [hBf, hχf]; positivity
  have hB : HasFDerivAt Bf ((2 : ℝ) • (fderiv ℝ χf x + fderiv ℝ ZMf x)) x :=
    (hχ.fun_add hM.hasFDerivAt).const_mul 2
  have hV : HasFDerivAt (fun y => ernstV (ZMf y) (ZJf y))
      ((-(Bf x ^ 2)⁻¹) • ((2 : ℝ) • (fderiv ℝ χf x + fderiv ℝ ZMf x))) x :=
    (hasDerivAt_inv hBx).comp_hasFDerivAt x hB
  have hω : HasFDerivAt (fun y => ernstOmega (ZMf y) (ZJf y))
      ((2 * ZJf x) • ((-(Bf x ^ 2)⁻¹) • ((2 : ℝ) • (fderiv ℝ χf x + fderiv ℝ ZMf x))) +
        (2 * ernstV (ZMf x) (ZJf x)) • fderiv ℝ ZJf x) x := by
    have := (hV.const_mul 2).fun_mul hJ.hasFDerivAt
    simp only [ernstOmega]
    convert this using 1
    ext w
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  -- the quadratic identity on each vector
  have hquad : ∀ w, (fderiv ℝ (fun y => ernstV (ZMf y) (ZJf y)) x w ^ 2 +
      fderiv ℝ (fun y => ernstOmega (ZMf y) (ZJf y)) x w ^ 2) /
        (2 * ernstV (ZMf x) (ZJf x) ^ 2) =
      2 * (fderiv ℝ ZMf x w ^ 2 + fderiv ℝ ZJf x w ^ 2 - fderiv ℝ χf x w ^ 2) := fun w => by
    have h := ernst_hyperboloid_metric_pullback (ZM := ZMf x) (ZJ := ZJf x) (chi := χf x)
      (dZM := fderiv ℝ ZMf x w) (dZJ := fderiv ℝ ZJf x w) (dchi := fderiv ℝ χf x w)
      (by have := ernst_hyperboloid (ZMf x) (ZJf x); simp only [hχf]; linarith) (htan w)
      (by simpa [hBf] using hBx)
    simp only at h
    rw [hV.fderiv, hω.fderiv]
    convert h using 2
    · simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hBf, ernstV, hχf]
      field_simp
      ring
    · simp only [ernstV, hχf]
      field_simp
  -- polarization
  have hpol : ∀ (f g : E → ℝ) (A : E → ℝ) (c : ℝ), (∀ w, (f w ^ 2 + g w ^ 2) / c = A w) →
      (∀ w w', f (w + w') = f w + f w') → (∀ w w', g (w + w') = g w + g w') →
      c ≠ 0 → (f u * f v + g u * g v) / c = (A (u + v) - A u - A v) / 2 := fun f g A c hA hf hg hc => by
    rw [← hA, ← hA, ← hA, hf, hg]
    field_simp
    ring
  have hc : (2 * ernstV (ZMf x) (ZJf x) ^ 2) ≠ 0 := by
    have := ernstV_pos (ZMf x) (ZJf x); positivity
  rw [hpol _ _ _ _ hquad (fun w w' => map_add _ w w') (fun w w' => map_add _ w w') hc]
  simp only [map_add]
  ring

end KaluzaKlein

/-! ### The explicit four-dimensional stationary metric -/

section Metric4D

variable {V : ℝ} {α : Fin 3 → ℝ} {γ γi : Matrix (Fin 3) (Fin 3) ℝ}

/-- **The stationary metric** `-V (dt + α)² + V⁻¹ γ` in coordinates `(t, y)`:
`g₀₀ = -V`, `g₀ᵢ = -V αᵢ`, `gᵢⱼ = V⁻¹ γᵢⱼ - V αᵢ αⱼ`. -/
noncomputable def stationaryMetric4D (V : ℝ) (α : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-V, -V * α 0, -V * α 1, -V * α 2;
    -V * α 0, V⁻¹ * γ 0 0 - V * α 0 * α 0, V⁻¹ * γ 0 1 - V * α 0 * α 1,
      V⁻¹ * γ 0 2 - V * α 0 * α 2;
    -V * α 1, V⁻¹ * γ 1 0 - V * α 1 * α 0, V⁻¹ * γ 1 1 - V * α 1 * α 1,
      V⁻¹ * γ 1 2 - V * α 1 * α 2;
    -V * α 2, V⁻¹ * γ 2 0 - V * α 2 * α 0, V⁻¹ * γ 2 1 - V * α 2 * α 1,
      V⁻¹ * γ 2 2 - V * α 2 * α 2]

/-- **Its inverse**: `g⁰⁰ = -V⁻¹ + V αᵀγ⁻¹α`, `g⁰ʲ = -V (αᵀγ⁻¹)ⱼ`, `gⁱ⁰ = -V (γ⁻¹α)ᵢ`,
`gⁱʲ = V γ⁻¹ᵢⱼ` (for symmetric `γ⁻¹` the two mixed rows agree). -/
noncomputable def stationaryMetric4DInv (V : ℝ) (α : Fin 3 → ℝ) (γi : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-V⁻¹ + V * (α ⬝ᵥ (γi *ᵥ α)), -V * (α ᵥ* γi) 0, -V * (α ᵥ* γi) 1, -V * (α ᵥ* γi) 2;
    -V * (γi *ᵥ α) 0, V * γi 0 0, V * γi 0 1, V * γi 0 2;
    -V * (γi *ᵥ α) 1, V * γi 1 0, V * γi 1 1, V * γi 1 2;
    -V * (γi *ᵥ α) 2, V * γi 2 0, V * γi 2 1, V * γi 2 2]

theorem stationaryMetric4D_zero_zero : stationaryMetric4D V α γ 0 0 = -V := rfl

theorem stationaryMetric4D_zero_succ (j : Fin 3) :
    stationaryMetric4D V α γ 0 j.succ = -V * α j := by
  fin_cases j <;> rfl

theorem stationaryMetric4D_succ_zero (i : Fin 3) :
    stationaryMetric4D V α γ i.succ 0 = -V * α i := by
  fin_cases i <;> rfl

theorem stationaryMetric4D_succ_succ (i j : Fin 3) :
    stationaryMetric4D V α γ i.succ j.succ = V⁻¹ * γ i j - V * α i * α j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The shift `(t, y) ↦ (t + α·y, y)`: `P = [[1, αᵀ], [0, I]]`. -/
noncomputable def shiftMat (α : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, α 0, α 1, α 2; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The block-diagonal part `diag(-V, V⁻¹ γ)`. -/
noncomputable def blockMat (V : ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-V, 0, 0, 0; 0, V⁻¹ * γ 0 0, V⁻¹ * γ 0 1, V⁻¹ * γ 0 2;
    0, V⁻¹ * γ 1 0, V⁻¹ * γ 1 1, V⁻¹ * γ 1 2; 0, V⁻¹ * γ 2 0, V⁻¹ * γ 2 1, V⁻¹ * γ 2 2]

/-- The block-diagonal inverse `diag(-V⁻¹, V γ⁻¹)`. -/
noncomputable def blockMatInv (V : ℝ) (γi : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-V⁻¹, 0, 0, 0; 0, V * γi 0 0, V * γi 0 1, V * γi 0 2;
    0, V * γi 1 0, V * γi 1 1, V * γi 1 2; 0, V * γi 2 0, V * γi 2 1, V * γi 2 2]

/-- **Factorization** `g = Pᵀ diag(-V, V⁻¹γ) P`. -/
theorem stationaryMetric4D_eq (V : ℝ) (α : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    stationaryMetric4D V α γ = (shiftMat α)ᵀ * blockMat V γ * shiftMat α := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, shiftMat, blockMat, stationaryMetric4D] <;> ring

theorem shiftMat_mul (α β : Fin 3 → ℝ) : shiftMat α * shiftMat β = shiftMat (α + β) := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.mul_apply, Fin.sum_univ_four, shiftMat] <;> ring

theorem shiftMat_zero : shiftMat 0 = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [shiftMat]

theorem blockMat_mul_inv (hV : V ≠ 0) (hγ : γ * γi = 1) : blockMat V γ * blockMatInv V γi = 1 := by
  have h00 := congrFun (congrFun hγ 0) 0
  have h01 := congrFun (congrFun hγ 0) 1
  have h02 := congrFun (congrFun hγ 0) 2
  have h10 := congrFun (congrFun hγ 1) 0
  have h11 := congrFun (congrFun hγ 1) 1
  have h12 := congrFun (congrFun hγ 1) 2
  have h20 := congrFun (congrFun hγ 2) 0
  have h21 := congrFun (congrFun hγ 2) 1
  have h22 := congrFun (congrFun hγ 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, blockMat, blockMatInv, hV] <;>
    field_simp <;>
    first
    | linear_combination h00
    | linear_combination h01
    | linear_combination h02
    | linear_combination h10
    | linear_combination h11
    | linear_combination h12
    | linear_combination h20
    | linear_combination h21
    | linear_combination h22

/-- The inverse factorizes as `P⁻¹ diag(-V⁻¹, V γ⁻¹) P⁻ᵀ` with `P⁻¹ = shiftMat (-α)`. -/
theorem stationaryMetric4DInv_eq (V : ℝ) (α : Fin 3 → ℝ) (γi : Matrix (Fin 3) (Fin 3) ℝ) :
    stationaryMetric4DInv V α γi = shiftMat (-α) * blockMatInv V γi * (shiftMat (-α))ᵀ := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, shiftMat, blockMatInv, stationaryMetric4DInv,
      dotProduct, Matrix.mulVec, Matrix.vecMul, Fin.sum_univ_three] <;> ring

/-- **`g · g⁻¹ = 1`** for `V ≠ 0` and `γ γ⁻¹ = 1`. -/
theorem stationaryMetric4D_mul_inv (hV : V ≠ 0) (hγ : γ * γi = 1) :
    stationaryMetric4D V α γ * stationaryMetric4DInv V α γi = 1 := by
  rw [stationaryMetric4D_eq, stationaryMetric4DInv_eq]
  have h1 : shiftMat α * shiftMat (-α) = 1 := by rw [shiftMat_mul, add_neg_cancel, shiftMat_zero]
  have h2 : shiftMat (-α) * shiftMat α = 1 := by rw [shiftMat_mul, neg_add_cancel, shiftMat_zero]
  calc (shiftMat α)ᵀ * blockMat V γ * shiftMat α *
        (shiftMat (-α) * blockMatInv V γi * (shiftMat (-α))ᵀ)
      = (shiftMat α)ᵀ * blockMat V γ * (shiftMat α * shiftMat (-α)) * blockMatInv V γi *
          (shiftMat (-α))ᵀ := by simp only [Matrix.mul_assoc]
    _ = (shiftMat α)ᵀ * (blockMat V γ * blockMatInv V γi) * (shiftMat (-α))ᵀ := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (shiftMat (-α) * shiftMat α)ᵀ := by
          rw [blockMat_mul_inv hV hγ, Matrix.mul_one, Matrix.transpose_mul]
    _ = 1 := by rw [h2, Matrix.transpose_one]

theorem det_shiftMat (α : Fin 3 → ℝ) : (shiftMat α).det = 1 := by
  have hsub : (shiftMat α).submatrix (Fin.succAbove 0) Fin.succ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shiftMat]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, hsub]
  simp [shiftMat, Fin.sum_univ_three]

theorem det_blockMat (V : ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockMat V γ).det = -V * (V⁻¹ ^ 3 * γ.det) := by
  have hsub : (blockMat V γ).submatrix (Fin.succAbove 0) Fin.succ = V⁻¹ • γ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockMat]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, hsub, Matrix.det_smul]
  simp [blockMat, Fin.sum_univ_three]

/-- **The determinant** `det g = -V⁻² det γ`. -/
theorem det_stationaryMetric4D (V : ℝ) (α : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    (stationaryMetric4D V α γ).det = -(V ^ 2)⁻¹ * γ.det := by
  rw [stationaryMetric4D_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_shiftMat,
    det_blockMat]
  rcases eq_or_ne V 0 with rfl | hV
  · simp
  · field_simp

/-- **The quadratic form** `g(w, w) = -V (w₀ + α·w⃗)² + V⁻¹ w⃗ᵀ γ w⃗`, `w⃗ = (w₁, w₂, w₃)`. -/
theorem stationaryMetric4D_quad (V : ℝ) (α : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ)
    (w : Fin 4 → ℝ) :
    w ⬝ᵥ (stationaryMetric4D V α γ *ᵥ w) =
      -V * (w 0 + α ⬝ᵥ Fin.tail w) ^ 2 + V⁻¹ * (Fin.tail w ⬝ᵥ (γ *ᵥ Fin.tail w)) := by
  simp [stationaryMetric4D, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.tail]
  ring

theorem stationaryMetric4D_transpose (hγ : γᵀ = γ) :
    (stationaryMetric4D V α γ)ᵀ = stationaryMetric4D V α γ := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [stationaryMetric4D, symm_apply_of_transpose hγ 0 1, symm_apply_of_transpose hγ 0 2,
      symm_apply_of_transpose hγ 1 2] <;> ring

/-- A real `4 × 4` symmetric matrix of **Lorentzian signature** `(-, +, +, +)`: a negative
(timelike) vector and a three-dimensional positive-definite subspace. -/
def IsLorentzian (g : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  gᵀ = g ∧ (∃ t : Fin 4 → ℝ, t ⬝ᵥ (g *ᵥ t) < 0) ∧
    ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), ∀ u, u ≠ 0 → 0 < L u ⬝ᵥ (g *ᵥ L u)

/-- The vector `(-α·u, u)`, the `g`-orthogonal complement of `∂ₜ`. -/
noncomputable def spatialLift (α : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u := ![-(α ⬝ᵥ u), u 0, u 1, u 2]
  map_add' u v := by
    ext μ; fin_cases μ <;> simp [dotProduct_add]; ring
  map_smul' c u := by
    ext μ; fin_cases μ <;> simp [dotProduct_smul]

/-- **Lorentzian signature, invertibility and timelike `∂ₜ`**: for `V > 0` and a symmetric
positive-definite `γ`, `g = -V (dt + α)² + V⁻¹ γ` has signature `(-, +, +, +)`, negative
determinant `-V⁻² det γ`, and `g(∂ₜ, ∂ₜ) = -V < 0`. -/
theorem stationaryMetric4D_lorentzian (hV : 0 < V) (hγ : γ.PosDef) :
    IsLorentzian (stationaryMetric4D V α γ) ∧ (stationaryMetric4D V α γ).det < 0 ∧
      Pi.single 0 1 ⬝ᵥ (stationaryMetric4D V α γ *ᵥ Pi.single 0 1) = -V := by
  have hsym : γᵀ = γ := by
    have := hγ.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hquad : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (γ *ᵥ u) := fun u hu => by
    have := (Matrix.posDef_iff_dotProduct_mulVec.mp hγ).2 hu
    simpa using this
  have he0 : Pi.single 0 1 ⬝ᵥ (stationaryMetric4D V α γ *ᵥ Pi.single 0 1) = -V := by
    rw [stationaryMetric4D_quad]
    simp [Fin.tail, dotProduct]
  refine ⟨⟨stationaryMetric4D_transpose hsym, ⟨Pi.single 0 1, by rw [he0]; linarith⟩,
    spatialLift α, fun u hu => ?_⟩, ?_, he0⟩
  · rw [stationaryMetric4D_quad]
    have ht : Fin.tail (spatialLift α u) = u := by
      ext i; fin_cases i <;> simp [spatialLift, Fin.tail]
    have h0 : spatialLift α u 0 = -(α ⬝ᵥ u) := by simp [spatialLift]
    rw [ht, h0, neg_add_cancel]
    have := hquad u hu
    have : 0 < V⁻¹ := inv_pos.mpr hV
    nlinarith
  · rw [det_stationaryMetric4D]
    have := hγ.det_pos
    have : 0 < (V ^ 2)⁻¹ := by positivity
    nlinarith

end Metric4D

/-! ### The exact Schwarzschild radial-gauge solution (`eq:schwarz`) -/

section Schwarzschild

/-- The compact Schwarzschild metric in radial gauge, `g = I - m² (s I - x xᵀ)` with `s = |x|²`. -/
noncomputable def schwG (m : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - m ^ 2 • (radS x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - vecMulVec x x)

/-- Its inverse `(1 - m² s)⁻¹ (I - m² x xᵀ)`. -/
noncomputable def schwGinv (m : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - m ^ 2 * radS x)⁻¹ • (1 - m ^ 2 • vecMulVec x x)

/-- The compact Schwarzschild mass potential `U_M = m / (1 - m² s)`. -/
noncomputable def schwPot (m : ℝ) (x : Fin 3 → ℝ) : ℝ := m / (1 - m ^ 2 * radS x)

/-- The compact Schwarzschild potential pair `U = (m / (1 - m² s), 0)`. -/
noncomputable def schwU (m : ℝ) (x : Fin 3 → ℝ) : ℝ × ℝ := (schwPot m x, 0)

theorem schwG_apply (m : ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) :
    schwG m x a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b -
      m ^ 2 * ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b -
        x a * x b) := by
  simp [schwG, radS, dotProduct, Fin.sum_univ_three, vecMulVec_apply]

/-- **The radial gauge** `g x = x`. -/
theorem schwG_mulVec_self (m : ℝ) (x : Fin 3 → ℝ) : schwG m x *ᵥ x = x := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, schwG_apply, Matrix.one_apply] <;> ring

theorem schwG_transpose (m : ℝ) (x : Fin 3 → ℝ) : (schwG m x)ᵀ = schwG m x := by
  simp [schwG, Matrix.transpose_sub, Matrix.transpose_smul, transpose_vecMulVec]

/-- The quadratic form `uᵀ g u = |u|² - m² (s |u|² - (x·u)²)`. -/
theorem schwG_quad (m : ℝ) (x u : Fin 3 → ℝ) :
    u ⬝ᵥ (schwG m x *ᵥ u) = u ⬝ᵥ u - m ^ 2 * (radS x * (u ⬝ᵥ u) - (x ⬝ᵥ u) ^ 2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, schwG_apply, Matrix.one_apply, radS]
  ring

theorem schwG_mul_inv {m : ℝ} {x : Fin 3 → ℝ} (h : m ^ 2 * radS x ≠ 1) :
    schwG m x * schwGinv m x = 1 := by
  have hD : 1 - m ^ 2 * radS x ≠ 0 := fun h0 => h (by linarith)
  have hB : schwG m x * (1 - m ^ 2 • vecMulVec x x) = (1 - m ^ 2 * radS x) • 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, schwG_apply, vecMulVec_apply, Matrix.one_apply,
        radS, dotProduct] <;> ring
  rw [schwGinv, Matrix.mul_smul, hB, smul_smul, inv_mul_cancel₀ hD, one_smul]

theorem schwU_zero (m : ℝ) : schwU m 0 = (m, 0) := by simp [schwU, schwPot, radS]

theorem contDiff_schwG_apply (m : ℝ) (a b : Fin 3) : ContDiff ℝ 2 fun y => schwG m y a b := by
  simp only [schwG_apply]
  fun_prop

/-- **The Schwarzschild compact metric is a radial-gauge metric** near every point with
`m² s ≠ 1`, so the radial Jacobi identity applies to it. -/
theorem schwG_radialGaugeNear {m : ℝ} {x : Fin 3 → ℝ} (h : m ^ 2 * radS x ≠ 1) :
    RadialGaugeNear (schwG m) (schwGinv m) x := by
  have hc : Continuous fun y : Fin 3 → ℝ => m ^ 2 * radS y := by
    simp only [radS, dotProduct]; fun_prop
  have hev : ∀ᶠ y in 𝓝 x, m ^ 2 * radS y ≠ 1 := hc.continuousAt.eventually_ne h
  refine ⟨fun a b => (contDiff_schwG_apply m a b).contDiffAt, fun a b => ?_,
    hev.mono fun y hy => schwG_mul_inv hy, Eventually.of_forall (schwG_transpose m),
    Eventually.of_forall (schwG_mulVec_self m)⟩
  have hne : 1 - m ^ 2 * radS x ≠ 0 := fun h0 => h (by linarith)
  have hd : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => 1 - m ^ 2 * radS y) x := by
    simp only [radS, dotProduct]; fun_prop
  have e : (fun y => schwGinv m y a b) = fun y =>
      (1 - m ^ 2 * radS y)⁻¹ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) a b - m ^ 2 * (y a * y b)) := by
    funext y; simp [schwGinv, vecMulVec_apply]
  rw [e]
  exact (hd.inv hne).mul (by fun_prop)

/-- The Schwarzschild compact metric is not the flat metric for `m ≠ 0`. -/
theorem schwG_ne_one {m : ℝ} (hm : m ≠ 0) : schwG m ![1 / 8, 0, 0] ≠ 1 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  rw [schwG_apply] at h11
  simp at h11
  exact hm h11

end Schwarzschild

/-! ### Rank-zero jets: the monopole moments are values at the origin -/

section RankZero

open XSpace

theorem degSet_zero : degSet 0 = {(0 : QIdx)} := by
  ext m
  rw [mem_degSet, Finset.mem_singleton]
  constructor
  · intro h
    unfold qDeg at h
    ext i
    · fin_cases i <;> simp <;> omega
    · simp; omega
  · rintro rfl; rfl

theorem monoJet_zero_zero : monoJet 0 (0 : QIdx) = unitTensor0 := by
  have h0 : qDeg (0 : QIdx) = 0 := rfl
  have hraw : ∀ j, rawJet (0 : QIdx) j = 1 := fun j => by
    change (if (j ∘ Fin.castAdd (2 * (0 : QIdx).2) : Fin (xdeg (0 : QIdx).1) → Fin 3) =
      xword (0 : QIdx).1 then (1 : ℝ) else 0) * 1 = 1
    split_ifs with h
    · exact one_mul 1
    · exact absurd (funext fun k => (Nat.not_lt_zero _ k.2).elim) h
  have hsym : symz (rawJet (0 : QIdx)) = rawJet 0 :=
    symz_of_isSymm fun σ i => by rw [hraw, hraw]
  rw [monoJet, dite_eq_left_of_eq_true (eq_true h0), hsym]
  ext i
  simp [reindex_apply, hraw, unitTensor0]

/-- The rank-zero jet of `g` is its constant coefficient times the unit tensor. -/
theorem jetAtZero_rank_zero {p : ℕ} (g : XSpace p) : jetAtZero 0 g = coeff g 0 • unitTensor0 := by
  rw [jetAtZero_eq, degSet_zero, Finset.sum_singleton, monoJet_zero_zero]

/-- Every rank-zero tensor is symmetric and trace-free. -/
theorem stf_zero_eq_top : stf 0 = ⊤ := by
  rw [eq_top_iff]
  intro T _
  exact ⟨fun _ _ => congrArg _ (Subsingleton.elim _ _), fun _ p => Fin.elim0 p⟩

theorem stfProj_rank_zero (T : Tensor 0) : stfProj 0 T = T :=
  stfProj_of_mem (by rw [stf_zero_eq_top]; trivial)

/-- **The monopole of a prescribed-moment potential is its value at the origin**: if the rank-`0`
STF jet of `g` is `c T`, then `g(0) · 1 = c T`. -/
theorem evalX_zero_of_rank_zero_jet {p : ℕ} {g : XSpace p} {c : ℝ} {T : Tensor 0}
    (h : stfProj 0 (jetAtZero 0 g) = c • T) : evalX g 0 • unitTensor0 = c • T := by
  rwa [stfProj_rank_zero, jetAtZero_rank_zero, ← evalX_zero_point] at h

end RankZero

/-! ### Kelvin inversion and the lifted spacetime metric -/

section KelvinLift

/-- The Euclidean radius `|y| = √(yᵀ y)` (the default norm on `Fin 3 → ℝ` is the sup norm). -/
noncomputable def eucR (y : Fin 3 → ℝ) : ℝ := √(radS y)

/-- The Kelvin inversion `x = y / |y|²`. -/
noncomputable def kelvin (y : Fin 3 → ℝ) : Fin 3 → ℝ := (radS y)⁻¹ • y

/-- The reflection `Σ = I - 2 y yᵀ / |y|²`, the orthogonal part of the Jacobian of `kelvin`. -/
noncomputable def reflMat (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 * (radS y)⁻¹) • vecMulVec y y

/-- The physical potential `Z(y) = |x| u(x)` at `x = y / |y|²`. -/
noncomputable def kelvinPot (u : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (eucR y)⁻¹ * u (kelvin y)

/-- The physical spatial metric `γ(y) = Σ g(x) Σ`: the pullback of `|x|⁻⁴ g(x)` under the
inversion `x = y / |y|²` (whose Jacobian is `|y|⁻² Σ`). -/
noncomputable def kelvinMetric (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  reflMat y * g (kelvin y) * reflMat y

/-- **The lifted spacetime metric** on `ℝ × ℝ³`: `-V (dt + α)² + V⁻¹ γ` with
`V = (2 (χ + Z_M))⁻¹` reconstructed from the physical Ernst potentials `Z = |x| u(x)` of the
compact data `(u_M, u_J)`, `γ = Σ g(x) Σ` from the compact metric `g`, and shift components `α`.
It does not depend on `t`. -/
noncomputable def liftMetric (uM uJ : (Fin 3 → ℝ) → ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (α : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ)) : Matrix (Fin 4) (Fin 4) ℝ :=
  stationaryMetric4D (ernstV (kelvinPot uM p.2) (kelvinPot uJ p.2)) (α p.2) (kelvinMetric g p.2)

theorem radS_smul (c : ℝ) (y : Fin 3 → ℝ) : radS (c • y) = c ^ 2 * radS y := by
  simp only [radS, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem radS_kelvin (y : Fin 3 → ℝ) : radS (kelvin y) = (radS y)⁻¹ := by
  rw [kelvin, radS_smul]
  rcases eq_or_ne (radS y) 0 with h | h
  · simp [h]
  · field_simp

theorem eucR_nonneg (y : Fin 3 → ℝ) : 0 ≤ eucR y := Real.sqrt_nonneg _

theorem eucR_sq (y : Fin 3 → ℝ) : eucR y ^ 2 = radS y := Real.sq_sqrt (XSpace.radS_nonneg y)

theorem eucR_kelvin (y : Fin 3 → ℝ) : eucR (kelvin y) = (eucR y)⁻¹ := by
  rw [eucR, radS_kelvin, Real.sqrt_inv, eucR]

theorem abs_le_eucR (y : Fin 3 → ℝ) (i : Fin 3) : |y i| ≤ eucR y := by
  refine Real.abs_le_sqrt ?_
  rw [XSpace.radS_eq_sum]
  exact Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg (y j))
    (Finset.mem_univ i)

theorem norm_le_eucR (y : Fin 3 → ℝ) : ‖y‖ ≤ eucR y :=
  (pi_norm_le_iff_of_nonneg (eucR_nonneg y)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact abs_le_eucR y i

theorem radS_ne_zero_of_eucR_pos {y : Fin 3 → ℝ} (h : 0 < eucR y) : radS y ≠ 0 := by
  intro h0; rw [eucR, h0, Real.sqrt_zero] at h; exact lt_irrefl _ h

theorem norm_kelvin_le (y : Fin 3 → ℝ) : ‖kelvin y‖ ≤ (eucR y)⁻¹ :=
  (norm_le_eucR _).trans (eucR_kelvin y).le

/-- Outside the radius `4` the inverted point lies in the open quarter-cube. -/
theorem kelvin_mem_box {y : Fin 3 → ℝ} (hy : 4 < eucR y) : ∀ i, |kelvin y i| < 1 / 4 := fun i => by
  have h1 := (abs_le_eucR (kelvin y) i).trans (eucR_kelvin y).le
  have h2 : (eucR y)⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; exact hy
  linarith

theorem tendsto_inv_eucR : Tendsto (fun y => (eucR y)⁻¹) (comap eucR atTop) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_comap

theorem tendsto_kelvin : Tendsto kelvin (comap eucR atTop) (𝓝 0) :=
  squeeze_zero_norm (fun y => norm_kelvin_le y) tendsto_inv_eucR

theorem eventually_eucR_gt (c : ℝ) : ∀ᶠ y in comap eucR atTop, c < eucR y :=
  tendsto_comap.eventually (eventually_gt_atTop c)

/-- Physical potentials decay: `Z = |x| u(x) → 0` for `u` continuous at the origin. -/
theorem tendsto_kelvinPot {u : (Fin 3 → ℝ) → ℝ} (hu : ContinuousAt u 0) :
    Tendsto (kelvinPot u) (comap eucR atTop) (𝓝 0) := by
  have h := tendsto_inv_eucR.mul (hu.tendsto.comp tendsto_kelvin)
  rw [zero_mul] at h
  exact h

/-- **The monopole coefficient**: `|y| Z(y) → u(0)`. -/
theorem tendsto_eucR_mul_kelvinPot {u : (Fin 3 → ℝ) → ℝ} (hu : ContinuousAt u 0) :
    Tendsto (fun y => eucR y * kelvinPot u y) (comap eucR atTop) (𝓝 (u 0)) := by
  refine (hu.tendsto.comp tendsto_kelvin).congr' ((eventually_eucR_gt 0).mono fun y hy => ?_)
  simp only [Function.comp_apply, kelvinPot]
  rw [← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]

theorem reflMat_transpose (y : Fin 3 → ℝ) : (reflMat y)ᵀ = reflMat y := by
  simp [reflMat, Matrix.transpose_sub, Matrix.transpose_smul, transpose_vecMulVec]

theorem reflMat_mulVec (y w : Fin 3 → ℝ) :
    reflMat y *ᵥ w = w - (2 * (radS y)⁻¹ * (y ⬝ᵥ w)) • y := by
  ext i
  fin_cases i <;>
    simp [reflMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vecMulVec_apply,
      Matrix.one_apply, Matrix.sub_apply] <;> ring

theorem reflMat_dot_self {y : Fin 3 → ℝ} (hy : radS y ≠ 0) (w : Fin 3 → ℝ) :
    (reflMat y *ᵥ w) ⬝ᵥ (reflMat y *ᵥ w) = w ⬝ᵥ w := by
  rw [reflMat_mulVec]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hs : y ⬝ᵥ y = radS y := rfl
  rw [dotProduct_comm w y, hs]
  field_simp
  ring

theorem dot_reflMat {y : Fin 3 → ℝ} (hy : radS y ≠ 0) (w : Fin 3 → ℝ) :
    y ⬝ᵥ (reflMat y *ᵥ w) = -(y ⬝ᵥ w) := by
  rw [reflMat_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hs : y ⬝ᵥ y = radS y := rfl
  rw [hs]
  field_simp
  ring

theorem reflMat_mulVec_self {y : Fin 3 → ℝ} (hy : radS y ≠ 0) : reflMat y *ᵥ y = -y := by
  rw [reflMat_mulVec]
  have hs : y ⬝ᵥ y = radS y := rfl
  rw [hs, show 2 * (radS y)⁻¹ * radS y = 2 by field_simp]
  module

theorem reflMat_ne_zero {y : Fin 3 → ℝ} (hy : radS y ≠ 0) {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    reflMat y *ᵥ w ≠ 0 := by
  intro h
  have := reflMat_dot_self hy w
  rw [h, dotProduct_zero] at this
  exact hw (dotProduct_self_eq_zero.mp this.symm)

/-- The quadratic form of `Σ g Σ` is that of `g` at the reflected vector. -/
theorem kelvinMetric_quad (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (y w : Fin 3 → ℝ) :
    w ⬝ᵥ (kelvinMetric g y *ᵥ w) = (reflMat y *ᵥ w) ⬝ᵥ (g (kelvin y) *ᵥ (reflMat y *ᵥ w)) := by
  rw [kelvinMetric, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, reflMat_transpose]

theorem kelvinMetric_transpose {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}
    (hg : (g (kelvin y))ᵀ = g (kelvin y)) : (kelvinMetric g y)ᵀ = kelvinMetric g y := by
  rw [kelvinMetric, Matrix.transpose_mul, Matrix.transpose_mul, reflMat_transpose, hg,
    Matrix.mul_assoc]

/-- **The physical radial gauge**: `g(x) x = x` at `x = y/|y|²` gives `γ(y) y = y`. -/
theorem kelvinMetric_mulVec_self {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}
    (hy : radS y ≠ 0) (hg : g (kelvin y) *ᵥ kelvin y = kelvin y) :
    kelvinMetric g y *ᵥ y = y := by
  have hyx : y = radS y • kelvin y := by rw [kelvin, smul_smul, mul_inv_cancel₀ hy, one_smul]
  have hgy : g (kelvin y) *ᵥ y = y := by
    have e : g (kelvin y) *ᵥ y = g (kelvin y) *ᵥ (radS y • kelvin y) := congrArg _ hyx
    rw [e, Matrix.mulVec_smul, hg, ← hyx]
  rw [kelvinMetric, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, reflMat_mulVec_self hy,
    Matrix.mulVec_neg, hgy, Matrix.mulVec_neg, reflMat_mulVec_self hy, neg_neg]

/-- **Coercivity near the identity**: entries within `1/6` of `δᵢⱼ` give `uᵀ g u ≥ |u|²/2`. -/
theorem quad_ge_of_near_one {g : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j, |g i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6) (u : Fin 3 → ℝ) :
    (1 / 2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (g *ᵥ u) := by
  have key : ∀ e a b : ℝ, |e| ≤ 1 / 6 → -(1 / 12) * (a ^ 2 + b ^ 2) ≤ e * a * b := by
    intro e a b he
    have h1 : |e * a * b| ≤ 1 / 6 * (|a| * |b|) := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    have h2 : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
      have := two_mul_le_add_sq |a| |b|
      rw [sq_abs, sq_abs] at this; linarith
    linarith [neg_abs_le (e * a * b)]
  have e : ∀ i j, g i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      (g i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := fun i j => by ring
  have hq : u ⬝ᵥ (g *ᵥ u) = u ⬝ᵥ u + ∑ i, ∑ j,
      (g i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) * u i * u j := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.one_apply]
    simp
    ring
  rw [hq]
  simp only [Fin.sum_univ_three, dotProduct]
  have := key _ (u 0) (u 0) (h 0 0)
  have := key _ (u 0) (u 1) (h 0 1)
  have := key _ (u 0) (u 2) (h 0 2)
  have := key _ (u 1) (u 0) (h 1 0)
  have := key _ (u 1) (u 1) (h 1 1)
  have := key _ (u 1) (u 2) (h 1 2)
  have := key _ (u 2) (u 0) (h 2 0)
  have := key _ (u 2) (u 1) (h 2 1)
  have := key _ (u 2) (u 2) (h 2 2)
  nlinarith

/-- **Positive definiteness of the physical metric** when `g(x)` is coercive and symmetric. -/
theorem kelvinMetric_posDef {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}
    (hy : radS y ≠ 0) (hs : (g (kelvin y))ᵀ = g (kelvin y))
    (hq : ∀ v, (1 / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (g (kelvin y) *ᵥ v)) : (kelvinMetric g y).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun w hw => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact kelvinMetric_transpose hs
  · have hw' := reflMat_ne_zero hy hw
    have h1 := hq (reflMat y *ᵥ w)
    have h2 : 0 < (reflMat y *ᵥ w) ⬝ᵥ (reflMat y *ᵥ w) := by
      have hnn : 0 ≤ (reflMat y *ᵥ w) ⬝ᵥ (reflMat y *ᵥ w) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rcases hnn.lt_or_eq with h | h
      · exact h
      · exact absurd (dotProduct_self_eq_zero.mp h.symm) hw'
    simp only [star_trivial]
    rw [kelvinMetric_quad]
    linarith

theorem continuous_ernstV : Continuous fun p : ℝ × ℝ => ernstV p.1 p.2 := by
  have h : Continuous fun p : ℝ × ℝ => 2 * (ernstChi p.1 p.2 + p.1) := by
    unfold ernstChi; fun_prop
  exact h.inv₀ fun p => by have := ernstChi_add_pos p.1 p.2; positivity

theorem ernstV_zero : ernstV 0 0 = 1 := by
  have h : ernstChi 0 0 = 1 / 2 := by
    rw [ernstChi, show (1 / 4 + (0 : ℝ) ^ 2 + 0 ^ 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [ernstV, h]; norm_num

/-- **Asymptotic flatness of the lapse**: `g₀₀ = -V → -1` at spatial infinity. -/
theorem tendsto_liftMetric_zero_zero {uM uJ : (Fin 3 → ℝ) → ℝ} (hM : ContinuousAt uM 0)
    (hJ : ContinuousAt uJ 0) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (α : (Fin 3 → ℝ) → Fin 3 → ℝ) (t : ℝ) :
    Tendsto (fun y => liftMetric uM uJ g α (t, y) 0 0) (comap eucR atTop) (𝓝 (-1)) := by
  have h := (continuous_ernstV.tendsto (0, 0)).comp
    ((tendsto_kelvinPot hM).prodMk_nhds (tendsto_kelvinPot hJ))
  rw [ernstV_zero] at h
  exact h.neg

/-- **The twist decays faster than `1/|y|`** when the compact twist potential vanishes at the
origin (`J₀ = 0`): `|y| ω → 0`. -/
theorem tendsto_eucR_mul_ernstOmega {uM uJ : (Fin 3 → ℝ) → ℝ} (hM : ContinuousAt uM 0)
    (hJ : ContinuousAt uJ 0) (hJ0 : uJ 0 = 0) :
    Tendsto (fun y => eucR y * ernstOmega (kelvinPot uM y) (kelvinPot uJ y)) (comap eucR atTop)
      (𝓝 0) := by
  have hV := (continuous_ernstV.tendsto (0, 0)).comp
    ((tendsto_kelvinPot hM).prodMk_nhds (tendsto_kelvinPot hJ))
  have hZ := tendsto_eucR_mul_kelvinPot hJ
  rw [hJ0] at hZ
  have h := (hV.const_mul 2).mul hZ
  rw [mul_zero] at h
  refine h.congr fun y => ?_
  simp only [Function.comp_apply, ernstOmega]
  ring

/-- **Lorentzian signature of the lifted metric** at a point where the compact metric is
symmetric and coercive: signature `(-, +, +, +)`, `det < 0`, `∂ₜ` timelike with
`g(∂ₜ, ∂ₜ) = -V < 0`, and invariance under `t ↦ t'` (so `∂ₜ` is Killing). -/
theorem liftMetric_lorentzian {uM uJ : (Fin 3 → ℝ) → ℝ}
    {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {α : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {y : Fin 3 → ℝ} (hy : radS y ≠ 0) (hs : (g (kelvin y))ᵀ = g (kelvin y))
    (hq : ∀ v, (1 / 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (g (kelvin y) *ᵥ v)) (t : ℝ) :
    IsLorentzian (liftMetric uM uJ g α (t, y)) ∧ (liftMetric uM uJ g α (t, y)).det < 0 ∧
      Pi.single 0 1 ⬝ᵥ (liftMetric uM uJ g α (t, y) *ᵥ Pi.single 0 1) < 0 ∧
      liftMetric uM uJ g α (t, y) 0 0 = -ernstV (kelvinPot uM y) (kelvinPot uJ y) ∧
      ∀ t', liftMetric uM uJ g α (t', y) = liftMetric uM uJ g α (t, y) := by
  obtain ⟨hL, hdet, h00⟩ := stationaryMetric4D_lorentzian (α := α y)
    (ernstV_pos (kelvinPot uM y) (kelvinPot uJ y)) (kelvinMetric_posDef hy hs hq)
  refine ⟨hL, hdet, ?_, rfl, fun _ => rfl⟩
  rw [liftMetric, h00]
  linarith [ernstV_pos (kelvinPot uM y) (kelvinPot uJ y)]

end KelvinLift

/-! ### Inversion of the Schwarzschild data -/

section SchwarzschildInversion

variable {m : ℝ} {y : Fin 3 → ℝ}

theorem eucR_pos_of_abs_lt (hR : |m| < eucR y) : 0 < eucR y := (abs_nonneg m).trans_lt hR

theorem sq_lt_eucR_sq (hR : |m| < eucR y) : m ^ 2 < eucR y ^ 2 := by
  have := eucR_pos_of_abs_lt hR
  rw [← sq_abs]
  exact pow_lt_pow_left₀ hR (abs_nonneg m) two_ne_zero

/-- **The inverted Schwarzschild mass potential** `Z_M = |x| U_M(x) = m R / (R² - m²)`,
`R = |y|`. -/
theorem schw_kelvinPot (hR : |m| < eucR y) :
    kelvinPot (schwPot m) y = m * eucR y / (eucR y ^ 2 - m ^ 2) := by
  have hR0 := eucR_pos_of_abs_lt hR
  have hd : eucR y ^ 2 - m ^ 2 ≠ 0 := (sub_pos.mpr (sq_lt_eucR_sq hR)).ne'
  have e : 1 - m ^ 2 * (radS y)⁻¹ = (eucR y ^ 2 - m ^ 2) / eucR y ^ 2 := by
    rw [← eucR_sq]; field_simp
  rw [kelvinPot, schwPot, radS_kelvin, e]
  field_simp

theorem kelvinPot_zero (y : Fin 3 → ℝ) : kelvinPot (fun _ => 0) y = 0 := by
  simp [kelvinPot]

/-- `χ = (R² + m²) / (2 (R² - m²))` on the Schwarzschild exterior. -/
theorem schw_ernstChi (hR : |m| < eucR y) :
    ernstChi (kelvinPot (schwPot m) y) 0 = (eucR y ^ 2 + m ^ 2) / (2 * (eucR y ^ 2 - m ^ 2)) := by
  have hd : 0 < eucR y ^ 2 - m ^ 2 := sub_pos.mpr (sq_lt_eucR_sq hR)
  have hn : 0 < eucR y ^ 2 + m ^ 2 := by nlinarith [sq_nonneg m]
  rw [schw_kelvinPot hR, ernstChi, Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos hn (by linarith))]
  field_simp
  ring

/-- **The inverted Schwarzschild lapse** `V = (R - m) / (R + m)`. -/
theorem schw_ernstV (hR : |m| < eucR y) :
    ernstV (kelvinPot (schwPot m) y) (kelvinPot (fun _ => 0) y) =
      (eucR y - m) / (eucR y + m) := by
  have hp : 0 < eucR y + m := by linarith [neg_abs_le m]
  have hq : 0 < eucR y - m := by linarith [le_abs_self m]
  have hd : eucR y ^ 2 - m ^ 2 = (eucR y - m) * (eucR y + m) := by ring
  have hsum : (eucR y ^ 2 + m ^ 2) / (2 * ((eucR y - m) * (eucR y + m))) +
      m * eucR y / ((eucR y - m) * (eucR y + m)) = (eucR y + m) / (2 * (eucR y - m)) := by
    field_simp; ring
  rw [kelvinPot_zero, ernstV, schw_ernstChi hR, schw_kelvinPot hR, hd, hsum]
  field_simp

/-- **The lifted Schwarzschild line element**: with `U = (m/(1 - m² s), 0)`, `g = g_schw`, `α = 0`,
the spacetime metric at `|y| = R > |m|` is
`-(R - m)/(R + m) dt² + (R + m)/(R - m) dR² + (R + m)² dΩ²`, i.e. Schwarzschild in harmonic
coordinates: on `w = (w₀, w⃗)`, with `w_R = y·w⃗ / R`,
`g(w, w) = -(R - m)/(R + m) w₀² + (R + m)/(R - m) w_R² + ((R + m)/R)² (|w⃗|² - w_R²)`. -/
theorem schwarzschild_lift_quad (hR : |m| < eucR y) (t : ℝ) (w : Fin 4 → ℝ) :
    w ⬝ᵥ (liftMetric (schwPot m) (fun _ => 0) (schwG m) (fun _ => 0) (t, y) *ᵥ w) =
      -((eucR y - m) / (eucR y + m)) * w 0 ^ 2 +
        (eucR y + m) / (eucR y - m) * ((y ⬝ᵥ Fin.tail w) ^ 2 / eucR y ^ 2) +
        ((eucR y + m) / eucR y) ^ 2 *
          (Fin.tail w ⬝ᵥ Fin.tail w - (y ⬝ᵥ Fin.tail w) ^ 2 / eucR y ^ 2) := by
  have hR0 := eucR_pos_of_abs_lt hR
  have hy : radS y ≠ 0 := radS_ne_zero_of_eucR_pos hR0
  have hp : 0 < eucR y + m := by linarith [neg_abs_le m]
  have hq : 0 < eucR y - m := by linarith [le_abs_self m]
  set v := Fin.tail w
  rw [liftMetric, stationaryMetric4D_quad, schw_ernstV hR, zero_dotProduct, add_zero,
    kelvinMetric_quad, schwG_quad, reflMat_dot_self hy, radS_kelvin, kelvin, smul_dotProduct,
    dot_reflMat hy, ← eucR_sq]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- **Non-vacuity: Schwarzschild with `m = 1 > 0`** at `y = (2, 0, 0)`: the reconstructed lapse
is `V = (R - m)/(R + m) = 1/3`, and the compact metric there is not flat. -/
theorem schwarzschild_lapse_witness :
    ∃ (m : ℝ) (y : Fin 3 → ℝ), 0 < m ∧ eucR y = 2 ∧
      ernstV (kelvinPot (schwPot m) y) (kelvinPot (fun _ => 0) y) = (eucR y - m) / (eucR y + m) ∧
      (eucR y - m) / (eucR y + m) = 1 / 3 ∧ schwG m (kelvin y) ≠ 1 := by
  have hR : eucR ![2, 0, 0] = 2 := by
    rw [eucR, show radS ![2, 0, 0] = 2 ^ 2 by simp [radS, dotProduct, Fin.sum_univ_three]; norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨1, ![2, 0, 0], one_pos, hR, schw_ernstV (by rw [hR]; norm_num), by rw [hR]; norm_num,
    fun h => ?_⟩
  have h11 := congrFun (congrFun h 1) 1
  rw [schwG_apply] at h11
  simp [kelvin, radS, dotProduct, Fin.sum_univ_three] at h11

/-- **Non-vacuity of the curved conservation and Jacobi hypotheses**: a radial-gauge metric
(hence `MetricNear`) that is not the identity, namely Schwarzschild with `m = 1` at
`x = (1/8, 0, 0)`. -/
theorem curved_metric_witness :
    ∃ (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ),
      RadialGaugeNear g gi x ∧ MetricNear g gi x ∧ g x ≠ 1 := by
  have h : (1 : ℝ) ^ 2 * radS ![1 / 8, 0, 0] ≠ 1 := by
    simp [radS, dotProduct, Fin.sum_univ_three]; norm_num
  exact ⟨schwG 1, schwGinv 1, ![1 / 8, 0, 0], schwG_radialGaugeNear h,
    (schwG_radialGaugeNear h).metricNear, schwG_ne_one one_ne_zero⟩

theorem pd_const_fun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) (k : Fin 3)
    (y : Fin 3 → ℝ) : pd k (fun _ : Fin 3 → ℝ => c) y = 0 :=
  pd_eventually_const (Eventually.of_forall fun _ => rfl) k

theorem covLap_const_fun (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (x : Fin 3 → ℝ) : covLap γ γi (fun _ => c) x = 0 := by
  have h2 : ∀ j, pd j (fun _ : Fin 3 → ℝ => c) = fun _ => 0 := fun j => funext (pd_const_fun c j)
  simp [covLap, covLapAt, covHessAt, h2, pd_const_fun]

/-- **Non-vacuity of the curved conservation law with a curved metric**: the Schwarzschild
compact metric (not the identity) and the constant Ernst point `(Z_M, Z_J, χ) = (0, 0, ½)` on the
hyperboloid satisfy every hypothesis of `curved_conservation_law`. -/
theorem curved_conservation_witness :
    ∃ (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Y : (Fin 3 → ℝ) → Fin 3 → ℝ)
      (x : Fin 3 → ℝ), MetricNear γ γi x ∧ γ x ≠ 1 ∧ ContDiffOn ℝ 2 Y Set.univ ∧
      (∀ y ∈ Set.univ, minkowski21L (Y y) (Y y) = -1 / 4) ∧
      covLap γ γi (fun y => Y y 0) x = 2 * curvedTrace γi minkowski21L Y x * Y x 0 ∧
      covLap γ γi (fun y => Y y 1) x = 2 * curvedTrace γi minkowski21L Y x * Y x 1 ∧
      0 < Y x 2 ∧ ∀ j, covDiv γ γi (einsteinStress γ γi minkowski21L Y) j x = 0 := by
  obtain ⟨g, gi, x, -, hN, hne⟩ := curved_metric_witness
  set Y : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ => ![0, 0, 1 / 2]
  have hY : ContDiffOn ℝ 2 Y Set.univ := contDiffOn_const
  have hc : ∀ y ∈ Set.univ, minkowski21L (Y y) (Y y) = -1 / 4 := fun _ _ => minkowski21_flat_point
  have h0 : covLap g gi (fun y => Y y 0) x = 2 * curvedTrace gi minkowski21L Y x * Y x 0 := by
    rw [covLap_const_fun]; simp [Y]
  have h1 : covLap g gi (fun y => Y y 1) x = 2 * curvedTrace gi minkowski21L Y x * Y x 1 := by
    rw [covLap_const_fun]; simp [Y]
  have h2 : 0 < Y x 2 := by simp [Y]
  exact ⟨g, gi, Y, x, hN, hne, hY, hc, h0, h1, h2,
    curved_conservation_law isOpen_univ hY hc (Set.mem_univ x) hN h0 h1 h2⟩

/-- The radial Jacobi identity for the Schwarzschild compact metric. -/
theorem schwarzschild_radial_jacobi {x : Fin 3 → ℝ} (h : m ^ 2 * radS x ≠ 1) :
    schwG m x * jacobiEnd (schwG m) (schwGinv m) x =
      -(1 / 2 : ℝ) • (eulerMat (schwG m) x + ∑ a, x a • dMat (eulerMat (schwG m)) a x) +
        (1 / 4 : ℝ) • (eulerMat (schwG m) x * schwGinv m x * eulerMat (schwG m) x) :=
  radial_jacobi_identity (schwG_radialGaugeNear h)

end SchwarzschildInversion

/-! ### Assembly of the exterior spacetime from the prescribed-moment solution -/

section Assembly

open XSpace

/-- The compact radial-gauge metric `g = 1 + 𝒢(a(U))` of a potential pair, evaluated at `x`. -/
noncomputable def compactMetric (U : Pot2) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => evalX (gm (aFix U) i j) x

/-- The components `αᵢ(y) = α(y)(eᵢ)` of a one-form on Euclidean `ℝ³`. -/
noncomputable def shiftComp (α : E3 → E3 →L[ℝ] ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => α (WithLp.toLp 2 y) (EuclideanSpace.single i 1)

/-- **The exterior spacetime metric** `-V (dt + α)² + V⁻¹ γ` assembled from a compact potential
pair `U` (through `Z = |x| U(x)`, the Kaluza–Klein lapse `V` and the Kelvin pullback `γ` of the
radial-gauge metric of `U`) and a shift one-form `α`. -/
noncomputable def exteriorMetric (U : Pot2) (α : E3 → E3 →L[ℝ] ℝ) :
    ℝ × (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  liftMetric (evalX U.1) (evalX U.2) (compactMetric U) (shiftComp α)

theorem norm_toLp_eq_eucR (y : Fin 3 → ℝ) : ‖(WithLp.toLp 2 y : E3)‖ = eucR y := by
  rw [EuclideanSpace.norm_eq, eucR, radS_eq_sum]
  simp [Real.norm_eq_abs, sq_abs]

theorem evalX_gm_zero (a : Inn) (i j : Fin 3) :
    evalX (gm a i j) 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have hs : evalX sE 0 = 0 := by rw [evalX_sElem]; simp [radS]
  have hx : ∀ k, evalX (xv k) 0 = 0 := fun k => by rw [xv, evalX_xcoord_one]; rfl
  rw [← evalRingHom_apply inBox_zero]
  simp only [gm, gG, XX, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, vecMulVec_apply,
    smul_eq_mul, map_add, map_mul, evalRingHom_apply, hs, hx, zero_mul, mul_zero, add_zero]
  by_cases h : i = j
  · subst h; simp [evalX_one]
  · simp [Matrix.one_apply_ne h]

theorem continuousAt_evalX_zero {p : ℕ} (f : XSpace p) : ContinuousAt (evalX f) 0 :=
  (analyticOnNhd_evalX f 0 fun i => by simp).continuousAt

theorem compactMetric_near_one (U : Pot2) :
    ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), ∀ i j,
      |compactMetric U x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6 := by
  rw [Filter.eventually_all]; intro i
  rw [Filter.eventually_all]; intro j
  have h := (continuousAt_evalX_zero (gm (aFix U) i j)).eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 6))
  refine h.mono fun x hx => ?_
  rw [Real.dist_eq, evalX_gm_zero] at hx
  exact hx.le

theorem compactMetric_transpose {U : Pot2} (hU : ‖U‖ ≤ delta0) (x : Fin 3 → ℝ) :
    (compactMetric U x)ᵀ = compactMetric U x := by
  have hs := gm_symm (norm_aFix_le delta0_pos le_rfl hU).2
  ext i j
  simp only [compactMetric, Matrix.transpose_apply, Matrix.of_apply]
  rw [← Matrix.transpose_apply (gm (aFix U)) i j, hs]

/-- **The decaying closed two-form `F = 0`** (static data) satisfies the shift-primitive
hypotheses. -/
theorem decayingClosedForm_zero {R₀ K : ℝ} (hR₀ : 0 < R₀) (hK : 0 ≤ K) :
    DecayingClosedForm (fun _ : E3 => (0 : E3 →L[ℝ] E3 →L[ℝ] ℝ)) R₀ K := by
  refine ⟨hR₀, hK, contDiffOn_const, fun y u v => ?_, fun y _ u v w => ?_, fun _ _ => ?_,
    fun _ _ => ?_⟩
  · simp only [_root_.zero_apply, neg_zero]
  · simp only [fderiv_const_apply, _root_.zero_apply, add_zero]
  · rw [ContinuousLinearMap.opNorm_zero]; positivity
  · rw [fderiv_const_apply]
    exact (ContinuousLinearMap.opNorm_zero (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E3)
      (F := E3 →L[ℝ] E3 →L[ℝ] ℝ)).le.trans (by positivity)

/-- **Theorem (the explicit exterior spacetime).** For STF moment data `(Mₙ, Jₙ)` of factorial
class with `J₀ = 0`, and a closed two-form `F` with `|F| = O(R⁻³)`, `|DF| = O(R⁻⁴)` (the twist
field strength), there are a dilation `ρ > 0`, the prescribed-moment potential pair `U`
(`prescribed_moments_einsteinErnst`, jets `ρⁿ⁺¹ Mₙ`, `ρⁿ⁺¹ Jₙ`), a shift `α` with `dα = F`
(`exists_shift_primitive`) and a radius `R_ext` such that on `ℝ × {|y| > R_ext}` the explicit
metric `g₄ = exteriorMetric U α`:

* has `dα = F`, `α(y) y = 0`, `|α| ≤ K/|y|²` and the physical radial gauge `γ(y) y = y`;
* is Lorentzian of signature `(-, +, +, +)` with `det g₄ < 0`;
* has the Killing field `∂ₜ` (components independent of `t`), timelike: `g₄(∂ₜ, ∂ₜ) < 0`;
* is asymptotically flat in the lapse: `g₀₀ = -V → -1`;
* has monopole `|y| Z_M → c` with `c · 1 = ρ M₀`, and twist `|y| ω → 0` (from `J₀ = 0`). -/
theorem exterior_spacetime_assembly {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 = 0)
    {F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R₀ K : ℝ} (hF : DecayingClosedForm F R₀ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
      ∃ α : E3 → E3 →L[ℝ] ℝ, ∃ Rext : ℝ, 4 ≤ Rext ∧ R₀ ≤ Rext ∧
        (∀ y : Fin 3 → ℝ, Rext < eucR y →
          (∀ u v, fderiv ℝ α (WithLp.toLp 2 y) u v - fderiv ℝ α (WithLp.toLp 2 y) v u =
            F (WithLp.toLp 2 y) u v) ∧
          α (WithLp.toLp 2 y) (WithLp.toLp 2 y) = 0 ∧
          ‖α (WithLp.toLp 2 y)‖ ≤ K / eucR y ^ 2 ∧
          kelvinMetric (compactMetric U) y *ᵥ y = y ∧
          ∀ t : ℝ, IsLorentzian (exteriorMetric U α (t, y)) ∧
            (exteriorMetric U α (t, y)).det < 0 ∧
            Pi.single 0 1 ⬝ᵥ (exteriorMetric U α (t, y) *ᵥ Pi.single 0 1) < 0 ∧
            ∀ t', exteriorMetric U α (t', y) = exteriorMetric U α (t, y)) ∧
        (∀ t, Tendsto (fun y => exteriorMetric U α (t, y) 0 0) (comap eucR atTop) (𝓝 (-1))) ∧
        (∃ c : ℝ, c • unitTensor0 = ρ • M 0 ∧
          Tendsto (fun y => eucR y * kelvinPot (evalX U.1) y) (comap eucR atTop) (𝓝 c)) ∧
        Tendsto (fun y => eucR y * ernstOmega (kelvinPot (evalX U.1) y) (kelvinPot (evalX U.2) y))
          (comap eucR atTop) (𝓝 0) := by
  obtain ⟨ρ, hρ, U, hU, -, -, hjM, hjJ, -, -, -⟩ :=
    prescribed_moments_einsteinErnst hM hJ hFM hFJ
  obtain ⟨α, hα⟩ := exists_shift_primitive hF
  have hcM := continuousAt_evalX_zero U.1
  have hcJ := continuousAt_evalX_zero U.2
  have hJz : evalX U.2 0 = 0 := by
    have h := evalX_zero_of_rank_zero_jet (hjJ 0)
    rw [hJ0, smul_zero] at h
    exact (smul_eq_zero.mp h).resolve_right unitTensor0_ne_zero
  obtain ⟨N, hN⟩ : ∃ N, ∀ y, N ≤ eucR y → ∀ i j,
      |compactMetric U (kelvin y) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6 := by
    have h := tendsto_kelvin.eventually (compactMetric_near_one U)
    rw [Filter.eventually_comap, Filter.eventually_atTop] at h
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun y hy => hN _ hy y rfl⟩
  refine ⟨ρ, hρ, U, hU, hjM, hjJ, α, max (max N 4) R₀, (le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _, fun y hy => ?_, fun t => tendsto_liftMetric_zero_zero hcM hcJ _ _ t,
    ⟨evalX U.1 0, by simpa using evalX_zero_of_rank_zero_jet (hjM 0),
      tendsto_eucR_mul_kelvinPot hcM⟩, tendsto_eucR_mul_ernstOmega hcM hcJ hJz⟩
  have hN' : N < eucR y := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hy)
  have h4 : 4 < eucR y := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hy)
  have hR₀ : R₀ < eucR y := (le_max_right _ _).trans_lt hy
  have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
  have hext : WithLp.toLp 2 y ∈ (exterior R₀ : Set E3) := by
    show R₀ < ‖(WithLp.toLp 2 y : E3)‖
    rw [norm_toLp_eq_eucR]; exact hR₀
  obtain ⟨-, hdα, hrad, hbd⟩ := hα _ hext
  rw [norm_toLp_eq_eucR] at hbd
  have hbox : InBox (kelvin y) := fun i => (kelvin_mem_box h4 i).le
  refine ⟨hdα, hrad, hbd, kelvinMetric_mulVec_self hy0 (gFix_radial_eval hU hbox), fun t => ?_⟩
  obtain ⟨hL, hdet, hneg, -, hK⟩ := liftMetric_lorentzian (uM := evalX U.1) (uJ := evalX U.2)
    (α := shiftComp α) hy0 (compactMetric_transpose hU _)
    (quad_ge_of_near_one (hN y hN'.le)) t
  exact ⟨hL, hdet, hneg, hK⟩

/-- **Non-vacuity of the assembly**: for the unit monopole (`M₀ = 1`, all other moments zero),
`J = 0` and the static two-form `F = 0`, the assembled exterior metric has a nonzero potential
pair, monopole coefficient `|y| Z_M → ρ > 0`, and is Lorentzian with `det < 0` at a point of the
exterior region. -/
theorem exterior_spacetime_witness :
    ∃ (ρ : ℝ) (U : Pot2) (α : E3 → E3 →L[ℝ] ℝ) (y : Fin 3 → ℝ), 0 < ρ ∧ U ≠ 0 ∧
      IsLorentzian (exteriorMetric U α (0, y)) ∧ (exteriorMetric U α (0, y)).det < 0 ∧
      Tendsto (fun y => eucR y * kelvinPot (evalX U.1) y) (comap eucR atTop) (𝓝 ρ) := by
  obtain ⟨ρ, hρ, U, -, hjM, -, α, Rext, h4, -, hy, -, ⟨c, hc, hlim⟩, -⟩ :=
    exterior_spacetime_assembly monopoleSeq_mem_stf
      (fun n => (stf n).smul_mem 0 (monopoleSeq_mem_stf n)) factorialClass_monopoleSeq
      (factorialClass_smul 0 factorialClass_monopoleSeq) (zero_smul ℝ _)
      (decayingClosedForm_zero (R₀ := 1) (K := 0) one_pos le_rfl)
  have hcρ : c = ρ := by
    have h : (c - ρ) • unitTensor0 = 0 := by
      rw [sub_smul, hc]
      exact sub_self _
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right unitTensor0_ne_zero)
  have hyR : eucR ![Rext + 1, 0, 0] = Rext + 1 := by
    rw [eucR, show radS ![Rext + 1, 0, 0] = (Rext + 1) ^ 2 by
      simp [radS, dotProduct, Fin.sum_univ_three]; ring, Real.sqrt_sq (by linarith)]
  obtain ⟨-, -, -, -, ht⟩ := hy ![Rext + 1, 0, 0] (by rw [hyR]; linarith)
  obtain ⟨hL, hdet, -, -⟩ := ht 0
  refine ⟨ρ, U, α, ![Rext + 1, 0, 0], hρ, ?_, hL, hdet, hcρ ▸ hlim⟩
  exact pot_ne_zero_of_jet (T := unitTensor0) hρ unitTensor0_ne_zero (hjM 0)

end Assembly

end StationaryEnds
