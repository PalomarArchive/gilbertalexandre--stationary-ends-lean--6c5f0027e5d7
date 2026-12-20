module

public import StationaryEnds.VacuumEndComplete
public import StationaryEnds.FunctionSurface
public import StationaryEnds.AsymptoticChart

/-!
# Undilated moments, the paper twist sign, and the ADM mass of the constructed vacuum end

`prescribed_moments_4d_vacuum` realizes the dilated moments `ρⁿ⁺¹ (Mₙ, Jₙ)` with the twist sign
`dα = +V⁻² ⋆_γ dω`. This module removes both discrepancies with `Stationary-Ends.tex` and computes
the ADM mass of the constructed end.

* **Coordinate covariance.** `ricci_linear_pull`: under `z ↦ A z` the coordinate Ricci tensor of
  `Aᵀ g(Az) A` is `Σ A_{lb} A_{jd} Ric_{lj}(Az)`; `ricci_dilate`: `Ric(g(s ·))(x) = s² Ric(g)(s x)`.
  `metricC3_vacuumMetric4`: the exterior metric with its literal matrix inverse is a `C³` field.
* **Paper twist sign** (`Stationary-Ends.tex`, (1.2), line 479: `dω = -V² ⋆_γ dα`). `paperTwist`,
  `twistFormPaper`: `F_{ij} = -√det γ V⁻² ε_{ijk} γ^{kl} ∂_l ω`, so `twistFormPaper = -twistFormE3`.
  The paper shift is `-α`; `ricci_vacuumMetric4_neg`: the time reversal `t ↦ -t` (`timeRev`)
  carries `-V (dt + α)² + V⁻¹ γ` to `-V (dt - α)² + V⁻¹ γ`, so Ricci flatness transfers.
* **Undilation by homothety** `(t, y) = (ρ t̃, ρ ỹ)`. `undilPot`: `ũ(x̃) = ρ⁻¹ u(ρ⁻¹ x̃)`
  (`x̃ = ρ x`); `undilV`, `undilOmega`, `undilGamma` are the Kelvin data of `ũ` and
  `g̃(x̃) = g(ρ⁻¹ x̃)`; `undilMetric4_eq`: `g̃₄(t̃, ỹ) = g₄(ρ t̃, ρ ỹ)`; `undilTwistPaper_eq`:
  `F̃(ỹ) = ρ F(ρ ỹ)`; `taylorTensor_undilPot`: `∂ⁿ ũ(0) = ρ^{-(n+1)} ∂ⁿ u(0)`.
* **`prescribed_moments_4d_vacuum_exact`**: for `J₀ = 0`, the undilated potentials have STF
  Taylor tensors exactly `(Mₙ, Jₙ)`, and `g̃₄ = -Ṽ (dt̃ + α̃)² + Ṽ⁻¹ γ̃` is Ricci flat (literal
  inverse), Lorentzian with `det < 0`, stationary, with `dα̃ = F̃ = -Ṽ⁻² ⋆_γ̃ dω̃`,
  `‖α̃‖ = O(|ỹ|⁻²)`, `g̃₄ → η₄`, and mass monopole `|ỹ| Z̃_M → M₀` exactly.
* **`prescribed_moments_nut_obstruction_exact`**: for `J₀ ≠ 0`, `F̃` is `+2 J₀` times the Dirac
  monopole form up to `O(|ỹ|⁻³)`, its outward flux through large spheres tends to `8π J₀`
  (`monopole_flux_tendsto`), and no `C¹` shift primitive exists on any exterior region.
* Non-vacuity: `kerr_exact_4d_vacuum_witness` (any `m > 0`, `a ≠ 0`: moments exactly
  `m Mₙ^{Kerr}(a)`, `m Jₙ^{Kerr}(a)`, `ũ_M(0) = m`) and `zero_mass_dipole_exact_witness`.
* **Decay rates and ADM mass.** `decay_of_scaled`: a scaled representation `f(μ⁻¹ z) = μᵖ H(μ, z)`
  with `H` of class `C¹` through `μ = 0` gives `|f| = O(|y|⁻ᵖ)`, `‖Df‖ = O(|y|⁻ᵖ⁻¹)` by compactness
  of `[0, r₀/2] × S²`. `vSc_inv_eq`, `gamSc_sub_one`, `rep_v`, `rep_vinv`, `rep_gamma`, `rep_rest`
  give such representations with `p = 2` for `V - (1 - 2m/|y|)`, `V⁻¹ - (1 + 2m/|y|)`, `γ - I` and
  `V⁻¹ γ - (1 + 2m/|y|) I` (the remainder `G` of `g(x) - I = |x|² A + Z x xᵀ`, the integral Taylor
  quotient of `u_M`, and `2χ - 1 = 4 Z²/(2χ + 1)`). **`constructed_end_adm_mass_eq_M0`**: on the
  constructed end, `|Ṽ - (1 - 2M₀/|ỹ|)|`, `|Ṽ⁻¹ - (1 + 2M₀/|ỹ|)|`, `|γ̃ - I|` are `O(|ỹ|⁻²)`, the
  rest-space metric is `k = Ṽ⁻¹ γ̃ = (1 + 2M₀/|ỹ|) I + h` with `|h| = O(|ỹ|⁻²)`, `‖∂h‖ = O(|ỹ|⁻³)`,
  `|g̃₄ - η₄| = O(|ỹ|⁻¹)` entrywise, and the ADM flux of `k` (`AsymptoticChart.adm_flux_limit`)
  tends to `M₀` exactly.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Set MeasureTheory XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-! ### The Ricci tensor under linear changes of coordinates -/

section LinearPull

variable {n : ℕ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

theorem affMap_zero_eq (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    affMap 0 A z = A *ᵥ z := by
  simp [affMap]

/-- **The Ricci tensor under a linear change of coordinates** `z ↦ A z`: with the pulled-back
metric `Aᵀ g(Az) A` and inverse `A⁻¹ g⁻¹(Az) A⁻ᵀ`,
`Ric_{bd}(x) = Σ A_{lb} A_{jd} Ric_{lj}(Ax)`. -/
theorem ricci_linear_pull {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) {x : Fin n → ℝ}
    (h : MetricC3 g gi (A *ᵥ x)) (b d : Fin n) :
    ricci (fun z => Aᵀ * g (A *ᵥ z) * A) (fun z => A⁻¹ * gi (A *ᵥ z) * A⁻¹ᵀ) b d x =
      ∑ l, ∑ j, A l b * A j d * ricci g gi l j (A *ᵥ x) := by
  have h' : MetricC3 g gi (affMap 0 A x) := by rwa [affMap_zero_eq]
  have hP := h'.pull_affMap hA
  have e1 : (fun z => Aᵀ * g (A *ᵥ z) * A) = pullMetric (affMap 0 A) g := by
    rw [pullMetric_affMap]; funext z; rw [affMap_zero_eq]
  have e2 : (fun z => A⁻¹ * gi (A *ᵥ z) * A⁻¹ᵀ) =
      fun z => A⁻¹ * gi (affMap 0 A z) * A⁻¹ᵀ := by
    funext z; rw [affMap_zero_eq]
  rw [e1, e2, ricci_pull h' (contDiff_affMap 0 A).contDiffAt
    (fun p q => (hP.smoothInv p q).differentiableAt (by norm_num)) ?_ b d]
  · simp only [jacMat_affMap, affMap_zero_eq]
  · filter_upwards [hP.inv] with z hz
    exact mul_eq_one_comm.mp hz

/-- **The Ricci tensor under a homothety** `z ↦ s z` of the coordinates (components evaluated at
`s z`): `Ric(g ∘ s)(x) = s² Ric(g)(s x)`. -/
theorem ricci_dilate {s : ℝ} (hs : s ≠ 0) {x : Fin n → ℝ} (h : MetricC3 g gi (s • x))
    (b d : Fin n) :
    ricci (fun z => g (s • z)) (fun z => gi (s • z)) b d x = s ^ 2 * ricci g gi b d (s • x) := by
  set A : Matrix (Fin n) (Fin n) ℝ := s • 1 with hAdef
  have hAv : ∀ z, A *ᵥ z = s • z := fun z => by
    rw [hAdef, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAt : Aᵀ = A := by rw [hAdef, Matrix.transpose_smul, Matrix.transpose_one]
  have hAdet : IsUnit A.det := by
    rw [hAdef, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ hs).isUnit
  have hAinv : A⁻¹ = s⁻¹ • 1 := Matrix.inv_eq_right_inv (by
    rw [hAdef, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hs,
      one_smul])
  have hs2 : (s ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hs)
  have e1 : (fun z => g (s • z)) = fun z => (s ^ 2)⁻¹ • (Aᵀ * g (A *ᵥ z) * A) := by
    funext z
    rw [hAt, hAv, hAdef, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, smul_smul]
    rw [show (s ^ 2)⁻¹ * s * s = 1 by field_simp, one_smul]
  have e2 : (fun z => gi (s • z)) = fun z => ((s ^ 2)⁻¹)⁻¹ • (A⁻¹ * gi (A *ᵥ z) * A⁻¹ᵀ) := by
    funext z
    rw [hAv, hAinv, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    rw [show ((s ^ 2)⁻¹)⁻¹ * s⁻¹ * s⁻¹ = 1 by field_simp, one_smul]
  have hA' : MetricC3 g gi (A *ᵥ x) := by rwa [hAv]
  rw [e1, e2, ricci_smul hs2, ricci_linear_pull hAdet hA' b d, hAv]
  have hdiag : ∀ l j, A l b * A j d = if l = b ∧ j = d then s * s else 0 := fun l j => by
    simp only [hAdef, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hl : l = b <;> by_cases hj : j = d <;> simp [hl, hj]
  simp only [hdiag, ite_mul, zero_mul]
  rw [Finset.sum_eq_single b (fun l _ hl => Finset.sum_eq_zero fun j _ => by simp [hl])
    (by simp), Finset.sum_eq_single d (fun j _ hj => by simp [hj]) (by simp)]
  simp only [and_self, ↓reduceIte]
  ring

end LinearPull

/-! ### The literal inverse of the exterior vacuum metric -/

section LiteralInverse

variable {U : Pot2}

/-- The exterior stationary metric is a `C³` metric field with its literal matrix inverse. -/
theorem metricC3_vacuumMetric4 (hU : ‖U‖ ≤ delta0) {α : E3 → E3 →L[ℝ] ℝ} {R : ℝ} (hR : 4 ≤ R)
    (hα : ContDiffOn ℝ 3 α (exterior R)) {p : Fin 4 → ℝ} (hp : R < eucR (spat p)) :
    MetricC3 (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) p := by
  have hy4 : 4 < eucR (spat p) := hR.trans_lt hp
  have hy0 : radS (spat p) ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
  have hk := kelvin_mem_punctCube hy4
  have hY : ContDiffAt ℝ 3 (kelvinErnstY (evalX U.1) (evalX U.2)) (spat p) :=
    (contDiffAt_ernstY_of hk.2 ((analyticAt_evalX U.1 hk.1).contDiffAt)
      ((analyticAt_evalX U.2 hk.1).contDiffAt)).comp (spat p) (contDiffAt_kelvin hy0)
  obtain ⟨hV, -⟩ := contDiffAt_ernstVf hY
  have hC := metricC3_stat4 hV (ernstV_pos _ _).ne' (fun i => contDiffAt_shiftComp hα hp i)
    (metricC3_kelvin_gEv hU hy4)
  have hinv : ∀ᶠ q in 𝓝 p, stat4Inv (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)))
      (shiftComp α) (kelvinInv fun x => (gEv U x)⁻¹) q = (vacuumMetric4 U α q)⁻¹ := by
    filter_upwards [hC.inv] with q hq
    exact (Matrix.inv_eq_right_inv hq).symm
  refine ⟨hC.smooth, fun a b => (hC.smoothInv a b).congr_of_eventuallyEq ?_, ?_, hC.symm⟩
  · filter_upwards [hinv] with q hq
    rw [hq]
  · filter_upwards [hC.inv, hinv] with q h1 h2
    rw [← h2]; exact h1

end LiteralInverse

/-! ### Time reversal -/

section TimeReversal

/-- The time reversal `t ↦ -t` of `ℝ × ℝ³`. -/
def timeRev : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

theorem timeRev_transpose : timeRevᵀ = timeRev := by
  rw [timeRev, Matrix.diagonal_transpose]

theorem timeRev_mul_self : timeRev * timeRev = 1 := by
  rw [timeRev, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem isUnit_det_timeRev : IsUnit timeRev.det := by
  have h := congrArg Matrix.det timeRev_mul_self
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h

theorem timeRev_inv : timeRev⁻¹ = timeRev :=
  Matrix.inv_eq_right_inv timeRev_mul_self

theorem spat_timeRev (p : Fin 4 → ℝ) : spat (timeRev *ᵥ p) = spat p := by
  funext i
  simp only [spat, timeRev, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

/-- **Time reversal reverses the shift**: `Tᵀ (-V (dt + α)² + V⁻¹ γ) T = -V (dt - α)² + V⁻¹ γ`. -/
theorem timeRev_conj_stationaryMetric4D (V : ℝ) (a : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    timeRevᵀ * stationaryMetric4D V a γ * timeRev = stationaryMetric4D V (-a) γ := by
  rw [timeRev_transpose, timeRev]
  ext μ ν
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases μ <;> fin_cases ν <;> simp [stationaryMetric4D]

theorem vacuumMetric4_neg_eq {U : Pot2} (α : E3 → E3 →L[ℝ] ℝ) :
    vacuumMetric4 U (-α) = fun z => timeRevᵀ * vacuumMetric4 U α (timeRev *ᵥ z) * timeRev := by
  funext z
  have hs : shiftComp (-α) (spat z) = -shiftComp α (spat z) := by
    funext i; simp [shiftComp]
  simp only [vacuumMetric4, stat4, spat_timeRev, timeRev_conj_stationaryMetric4D, hs]

/-- **Ricci flatness is invariant under time reversal**: if `-V (dt + α)² + V⁻¹ γ` is Ricci flat at
`(t, y)` (literal inverse), so is the reversed metric `-V (dt - α)² + V⁻¹ γ` at `(-t, y)`. -/
theorem ricci_vacuumMetric4_neg {U : Pot2} {α : E3 → E3 →L[ℝ] ℝ} {p : Fin 4 → ℝ}
    (hC : MetricC3 (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) (timeRev *ᵥ p))
    (hR : ∀ μ ν, ricci (vacuumMetric4 U α) (fun q => (vacuumMetric4 U α q)⁻¹) μ ν
      (timeRev *ᵥ p) = 0) (μ ν : Fin 4) :
    ricci (vacuumMetric4 U (-α)) (fun q => (vacuumMetric4 U (-α) q)⁻¹) μ ν p = 0 := by
  have einv : (fun q => (vacuumMetric4 U (-α) q)⁻¹) =
      fun z => timeRev⁻¹ * (vacuumMetric4 U α (timeRev *ᵥ z))⁻¹ * timeRev⁻¹ᵀ := by
    funext z
    rw [vacuumMetric4_neg_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [timeRev_transpose, timeRev_inv, Matrix.mul_assoc]
  rw [einv, vacuumMetric4_neg_eq, ricci_linear_pull isUnit_det_timeRev hC μ ν]
  simp [hR]

end TimeReversal

/-! ### The paper twist sign `F = -V⁻² ⋆_γ dω` -/

section PaperTwist

variable {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {V w : (Fin 3 → ℝ) → ℝ}

/-- **The paper twist matrix** `F_{ij} = -√det γ V⁻² Σ_{k,l} ε_{ijk} γ^{kl} ∂_l ω`, the components
of `F = -V⁻² ⋆_γ dω` (`Stationary-Ends.tex`, (1.2) and line 479: `dω = -V² ⋆_γ dα`). -/
noncomputable def paperTwistMat (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (V w : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    -(√((γ y).det) * (V y ^ 2)⁻¹ * ∑ k, ∑ l, levi i j k * γi y k l * pd l w y)

/-- The paper twist two-form on `E3`. -/
noncomputable def paperTwist (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (V w : (Fin 3 → ℝ) → ℝ) (y : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  matBil (paperTwistMat γ γi V w (WithLp.ofLp y))

theorem paperTwistMat_eq_neg (y : Fin 3 → ℝ) :
    paperTwistMat γ γi V w y = -Matrix.of fun i j => twistComp γ γi V w y i j := by
  ext i j
  rfl

theorem matBil_neg (A : Matrix (Fin 3) (Fin 3) ℝ) : matBil (-A) = -matBil A := by
  rw [show -A = (-1 : ℝ) • A by simp, matBil_smul, neg_one_smul]

/-- **The twist two-form with the paper's sign**: `F_paper = -V⁻² ⋆_γ dω` for the exterior data
`(γ, V, ω)` of the prescribed-moment potential pair `U`. -/
noncomputable def twistFormPaper (U : Pot2) : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  paperTwist (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹)
    (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)))
    (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2)))

/-- The paper sign is opposite to the sign of `twistFormE3`. -/
theorem twistFormPaper_eq_neg (U : Pot2) (y : E3) : twistFormPaper U y = -twistFormE3 U y := by
  rw [twistFormPaper, paperTwist, twistFormE3, paperTwistMat_eq_neg, matBil_neg]
  rfl

/-- The components of the paper twist form:
`F_paper(eᵢ, eⱼ) = -√det γ V⁻² Σ_{k,l} ε_{ijk} γ^{kl} ∂_l ω`. -/
theorem twistFormPaper_single (U : Pot2) (z : Fin 3 → ℝ) (i j : Fin 3) :
    twistFormPaper U (WithLp.toLp 2 z) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -(√((kelvinMetric (gEv U) z).det) *
        (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) z ^ 2)⁻¹ *
        ∑ k, ∑ l, levi i j k * kelvinInv (fun x => (gEv U x)⁻¹) z k l *
          pd l (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) z) := by
  rw [twistFormPaper, paperTwist, WithLp.ofLp_toLp, matBil_single]
  rfl

end PaperTwist

/-! ### Dilations of the coordinates -/

section Dilation

variable {n : ℕ}

/-- The dilation `z ↦ c z` as a continuous linear equivalence. -/
noncomputable def dilCLE (c : ℝ) (hc : c ≠ 0) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) c hc
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

theorem dilCLE_apply {c : ℝ} (hc : c ≠ 0) (z : Fin n → ℝ) : dilCLE c hc z = c • z := rfl

/-- `∂ₗ (f ∘ c)(z) = c (∂ₗ f)(c z)`, with no differentiability hypothesis. -/
theorem pd_comp_smul {f : (Fin n → ℝ) → ℝ} {c : ℝ} (hc : c ≠ 0) (z : Fin n → ℝ) (l : Fin n) :
    pd l (fun w => f (c • w)) z = c * pd l f (c • z) := by
  have h := (dilCLE c hc).comp_right_fderiv (f := f) (x := z)
  have e : (fun w => f (c • w)) = f ∘ dilCLE c hc := rfl
  rw [pd, e, h, pd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, dilCLE_apply, map_smul,
    smul_eq_mul]

theorem spat_smul (c : ℝ) (p : Fin 4 → ℝ) : spat (c • p) = c • spat p := by
  funext i; simp [spat]

theorem eucR_spat_smul {c : ℝ} (hc : 0 < c) (p : Fin 4 → ℝ) :
    eucR (spat (c • p)) = c * eucR (spat p) := by
  rw [spat_smul, eucR_smul, abs_of_pos hc]

end Dilation

/-! ### The undilated end -/

section Undilated

/-- **The undilated compact potential** `ũ(x̃) = ρ⁻¹ u(ρ⁻¹ x̃)`: the Hansen potential of the
homothetic end `ỹ = y/ρ` in its inverted chart `x̃ = ỹ/|ỹ|² = ρ x`. -/
noncomputable def undilPot (ρ : ℝ) (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ρ⁻¹ * u (ρ⁻¹ • x)

/-- The undilated compact metric `g̃(x̃) = g(ρ⁻¹ x̃)`. -/
noncomputable def undilMat (ρ : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  g (ρ⁻¹ • x)

theorem kelvinErnstY_undil {ρ : ℝ} (hρ : 0 < ρ) (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) :
    kelvinErnstY (undilPot ρ uM) (undilPot ρ uJ) y = kelvinErnstY uM uJ (ρ • y) := by
  simp only [kelvinErnstY, kelvin_smul, ernstY, undilPot, ernstPF]
  rw [sqrt_sqR_smul (inv_nonneg.2 hρ.le), sqR_smul]
  funext i
  fin_cases i <;> simp <;> ring_nf

variable (ρ : ℝ) (U : Pot2)

/-- The norm `Ṽ` of the undilated end. -/
noncomputable def undilV : (Fin 3 → ℝ) → ℝ :=
  ernstVf (kelvinErnstY (undilPot ρ (evalX U.1)) (undilPot ρ (evalX U.2)))

/-- The twist potential `ω̃` of the undilated end. -/
noncomputable def undilOmega : (Fin 3 → ℝ) → ℝ :=
  ernstOmegaf (kelvinErnstY (undilPot ρ (evalX U.1)) (undilPot ρ (evalX U.2)))

/-- The orbit metric `γ̃ = Σ g̃(x̃) Σ` of the undilated end. -/
noncomputable def undilGamma : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
  kelvinMetric (undilMat ρ (gEv U))

/-- Its inverse field. -/
noncomputable def undilGammaInv : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
  kelvinInv (undilMat ρ fun x => (gEv U x)⁻¹)

/-- The undilated shift one-form `α̃(ỹ) = α(ρ ỹ)` (components `α̃ᵢ(ỹ) = αᵢ(ρ ỹ)`). -/
noncomputable def undilShift (α : E3 → E3 →L[ℝ] ℝ) : E3 → E3 →L[ℝ] ℝ := fun y => α (ρ • y)

/-- **The undilated stationary metric** `g̃₄ = -Ṽ (dt̃ + α̃)² + Ṽ⁻¹ γ̃` with shift one-form `α̃`. -/
noncomputable def undilMetric4 (αt : E3 → E3 →L[ℝ] ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  stat4 (undilV ρ U) (shiftComp αt) (undilGamma ρ U)

/-- The paper twist two-form `F̃ = -Ṽ⁻² ⋆_γ̃ dω̃` of the undilated end. -/
noncomputable def undilTwistPaper : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  paperTwist (undilGamma ρ U) (undilGammaInv ρ U) (undilV ρ U) (undilOmega ρ U)

variable {ρ}

theorem undilV_eq (hρ : 0 < ρ) (y : Fin 3 → ℝ) :
    undilV ρ U y = ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) (ρ • y) := by
  simp only [undilV, ernstVf, kelvinErnstY_undil hρ]

theorem undilOmega_eq (hρ : 0 < ρ) :
    undilOmega ρ U = fun y => ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2)) (ρ • y) := by
  funext y
  simp only [undilOmega, ernstOmegaf, kelvinErnstY_undil hρ]

theorem undilGamma_eq (hρ : 0 < ρ) (y : Fin 3 → ℝ) :
    undilGamma ρ U y = kelvinMetric (gEv U) (ρ • y) := by
  simp only [undilGamma, kelvinMetric, undilMat, reflMat_smul hρ.ne', kelvin_smul]

theorem undilGammaInv_eq (hρ : 0 < ρ) (y : Fin 3 → ℝ) :
    undilGammaInv ρ U y = kelvinInv (fun x => (gEv U x)⁻¹) (ρ • y) := by
  simp only [undilGammaInv, kelvinInv, undilMat, reflMat_smul hρ.ne', kelvin_smul]

theorem shiftComp_undilShift (α : E3 → E3 →L[ℝ] ℝ) (y : Fin 3 → ℝ) :
    shiftComp (undilShift ρ α) y = shiftComp α (ρ • y) := by
  funext i
  simp [shiftComp, undilShift]

/-- **The undilated metric is the homothetic rescaling** `g̃₄(t̃, ỹ) = ρ⁻² (Φ^* g₄)(t̃, ỹ)
= g₄(ρ t̃, ρ ỹ)` of the dilated one, `Φ(t̃, ỹ) = (ρ t̃, ρ ỹ)`. -/
theorem undilMetric4_eq (hρ : 0 < ρ) (α : E3 → E3 →L[ℝ] ℝ) :
    undilMetric4 ρ U (undilShift ρ α) = fun p => vacuumMetric4 U α (ρ • p) := by
  funext p
  simp only [undilMetric4, vacuumMetric4, stat4, undilV_eq U hρ, undilGamma_eq U hρ,
    shiftComp_undilShift, spat_smul]

/-- **Scaling of the paper twist form**: `F̃(ỹ) = ρ F(ρ ỹ)`. -/
theorem undilTwistPaper_eq (hρ : 0 < ρ) (y : E3) :
    undilTwistPaper ρ U y = ρ • twistFormPaper U (ρ • y) := by
  have hm : paperTwistMat (undilGamma ρ U) (undilGammaInv ρ U) (undilV ρ U) (undilOmega ρ U)
      (WithLp.ofLp y) = ρ • paperTwistMat (kelvinMetric (gEv U))
        (kelvinInv fun x => (gEv U x)⁻¹) (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)))
        (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) (ρ • WithLp.ofLp y) := by
    ext i j
    simp only [paperTwistMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      undilGamma_eq U hρ, undilV_eq U hρ, undilGammaInv_eq U hρ, undilOmega_eq U hρ,
      pd_comp_smul hρ.ne']
    have e : ∀ (f : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ),
        ∑ k, ∑ l, f k l * (ρ * d l) = ρ * ∑ k, ∑ l, f k l * d l := fun f d => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    ring
  rw [undilTwistPaper, paperTwist, hm, matBil_smul, twistFormPaper, paperTwist, WithLp.ofLp_smul]

end Undilated

/-! ### Exact undilated moments -/

section Moments

/-- **Taylor tensors of the undilated potential**: `∂ⁿ ũ(0) = ρ^{-(n+1)} ∂ⁿ u(0)`. -/
theorem taylorTensor_undilPot {ρ : ℝ} (hρ : ρ ≠ 0) {u : (Fin 3 → ℝ) → ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ n u 0) :
    taylorTensor n (undilPot ρ u) = (ρ ^ (n + 1))⁻¹ • taylorTensor n u := by
  set L := dilCLE (n := 3) ρ⁻¹ (inv_ne_zero hρ)
  have e : undilPot ρ u = (ρ⁻¹ • u) ∘ L := by funext x; rfl
  have h1 := L.iteratedFDerivWithin_comp_right (ρ⁻¹ • u) uniqueDiffOn_univ (mem_univ (L 0)) n
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h1
  have h2 : iteratedFDeriv ℝ n (ρ⁻¹ • u) 0 = ρ⁻¹ • iteratedFDeriv ℝ n u 0 :=
    iteratedFDeriv_const_smul_apply hu
  have hL0 : L 0 = 0 := map_zero L
  ext i
  simp only [taylorTensor, PiLp.smul_apply, smul_eq_mul]
  rw [e, h1, hL0, h2]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    _root_.smul_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  have hm := (iteratedFDeriv ℝ n u 0).map_smul_univ (fun _ => ρ⁻¹)
    (fun k => (Pi.single (i k) 1 : Fin 3 → ℝ))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hm
  have hLk : (fun k => L (Pi.single (i k) 1)) = fun k => ρ⁻¹ • (Pi.single (i k) 1 : Fin 3 → ℝ) :=
    rfl
  rw [hLk, hm]
  rw [pow_succ, mul_inv, inv_pow]
  ring

theorem contDiffAt_evalX_zero {p : ℕ} (f : XSpace p) {n : ℕ} : ContDiffAt ℝ n (evalX f) 0 :=
  (analyticAt_evalX f (fun i => by simp)).contDiffAt

/-- **Exact undilated moments**: if the dilated potential has rescaled STF jets
`ρⁿ⁺¹ Tₙ`, the undilated potential `ũ` has STF Taylor tensors exactly `Tₙ`. -/
theorem stfProj_taylorTensor_undilPot {ρ : ℝ} (hρ : 0 < ρ) {p : ℕ} {f : XSpace p}
    {T : (n : ℕ) → Tensor n} (hT : ∀ n, stfProj n (jetAtZero n f) = ρ ^ (n + 1) • T n) (n : ℕ) :
    stfProj n (taylorTensor n (undilPot ρ (evalX f))) = T n := by
  rw [taylorTensor_undilPot hρ.ne' (contDiffAt_evalX_zero f), map_smul, taylorTensor_evalX,
    hT n, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), one_smul]

end Moments

/-! ### The flux of a monopole-like two-form -/

section MonopoleFlux

open Real in
/-- **The flux of a monopole-like two-form**: if `F` is continuous on `{‖y‖ > R₀}` and agrees with
`c ⟨y, u × v⟩ ‖y‖⁻³` up to `K ‖y‖⁻³ ‖u‖ ‖v‖`, then its flux
`∫₀^π ∫₀^{2π} F_σ(σ_θ, σ_φ) dφ dθ` through the outward-oriented sphere of radius `R` tends to
`4π c` (with error at most `2π² K / R`). -/
theorem monopole_flux_tendsto {F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R₀ c K : ℝ} (hK : 0 ≤ K)
    (hFc : ContinuousOn F (exterior R₀))
    (hF : ∀ y : E3, R₀ < ‖y‖ → ∀ u v : E3,
      |F y u v - c / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) :
    Tendsto (fun R => ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), fluxG F R θ φ) atTop
      (𝓝 (4 * π * c)) := by
  have hbound : ∀ R, R₀ < R → 0 < R →
      |(∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), fluxG F R θ φ) - 4 * π * c| ≤
        K / R * (2 * π) * π := by
    intro R hRR hR0
    have hGc : Continuous (Function.uncurry (fluxG F R)) := by
      have h1 : Continuous fun p : ℝ × ℝ => F (sph R p.1 p.2) :=
        hFc.comp_continuous continuous_sph fun p => sph_mem_exterior hR0 hRR p.1 p.2
      exact (h1.clm_apply continuous_sphT).clm_apply continuous_sphP
    have hrc : Continuous (Function.uncurry (fluxRem F R c)) :=
      hGc.sub (continuous_const.mul (continuous_sin.comp continuous_fst))
    have hr : ∀ θ φ, |fluxRem F R c θ φ| ≤ K / R := fun θ φ => by
      have h := hF (sph R θ φ) (by rw [norm_sph hR0]; exact hRR) (sphT R θ φ) (sphP R θ φ)
      rw [triple_sph, norm_sph hR0, norm_sphT hR0] at h
      have hR3 : c / R ^ 3 * (R ^ 3 * sin θ) = c * sin θ := by field_simp
      rw [hR3] at h
      calc |fluxRem F R c θ φ| ≤ K / R ^ 3 * (R * ‖sphP R θ φ‖) := h
        _ ≤ K / R ^ 3 * (R * R) := by
            gcongr
            exact norm_sphP_le hR0 θ φ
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
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
      (C := K / R * |2 * π - 0|) (f := fun θ => ∫ φ in (0 : ℝ)..(2 * π), fluxRem F R c θ φ)
      fun θ _ => intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => hr θ φ
    rw [Real.norm_eq_abs, sub_zero, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos pi_pos] at h
    rw [hsplit, add_sub_cancel_left]
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (((tendsto_const_nhds (x := K)).div_atTop tendsto_id).mul_const (2 * π) |>.mul_const π |>.trans
      (by simp))
  filter_upwards [eventually_gt_atTop (max R₀ 0)] with R hR
  rw [Real.norm_eq_abs]
  exact hbound R (lt_of_le_of_lt (le_max_left _ _) hR) (lt_of_le_of_lt (le_max_right _ _) hR)

end MonopoleFlux

/-! ### The paper-sign shift and the undilated four-dimensional vacuum end -/

section VacuumExact

theorem fderiv_neg_fun {α : E3 → E3 →L[ℝ] ℝ} (y : E3) : fderiv ℝ (-α) y = -fderiv ℝ α y := by
  rw [fderiv_neg]

theorem fderiv_undilShift {ρ : ℝ} {β : E3 → E3 →L[ℝ] ℝ} {y : E3}
    (hd : DifferentiableAt ℝ β (ρ • y)) (u v : E3) :
    fderiv ℝ (undilShift ρ β) y u v = ρ * fderiv ℝ β (ρ • y) u v := by
  have h : HasFDerivAt (undilShift ρ β) ((fderiv ℝ β (ρ • y)).comp
      (ρ • ContinuousLinearMap.id ℝ E3)) y :=
    hd.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul ρ)
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

theorem tendsto_smul_comap_eucR {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun y : Fin 3 → ℝ => ρ • y) (comap eucR atTop) (comap eucR atTop) := by
  refine tendsto_comap_iff.2 ?_
  have h : (eucR ∘ fun y : Fin 3 → ℝ => ρ • y) = fun y => ρ * eucR y := by
    funext y; simp [eucR_smul, abs_of_pos hρ]
  rw [h]
  exact tendsto_comap.const_mul_atTop hρ

theorem tendsto_smul_comap_spat {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun p : Fin 4 → ℝ => ρ • p) (comap (fun p => eucR (spat p)) atTop)
      (comap (fun p => eucR (spat p)) atTop) := by
  refine tendsto_comap_iff.2 ?_
  have h : ((fun p : Fin 4 → ℝ => eucR (spat p)) ∘ fun p => ρ • p) =
      fun p => ρ * eucR (spat p) := by
    funext p; simp [eucR_spat_smul hρ]
  rw [h]
  exact tendsto_comap.const_mul_atTop hρ

theorem continuousAt_undilPot {ρ : ℝ} {u : (Fin 3 → ℝ) → ℝ} (hu : ContinuousAt u 0) :
    ContinuousAt (undilPot ρ u) 0 :=
  continuousAt_const.mul (ContinuousAt.comp_of_eq hu (continuous_const_smul ρ⁻¹).continuousAt
    (smul_zero _))

/-- **The four-dimensional vacuum end with exact undilated moments and the paper twist sign.**
For every STF pair `(M, J)` of factorial class with `J₀ = 0` (any mass `M₀`, including `M₀ = 0`)
there are a potential pair `U` and a dilation `ρ > 0` such that the undilated Hansen potentials
`ũ(x̃) = ρ⁻¹ u(ρ⁻¹ x̃)` have STF Taylor tensors **exactly** `(Mₙ, Jₙ)`, and, with the undilated
data `(Ṽ, ω̃, γ̃)` of `ũ` and a `C³` shift `α̃` on `{|ỹ| > R}`, the metric
`g̃₄ = -Ṽ (dt̃ + α̃)² + Ṽ⁻¹ γ̃`:

* is **Ricci flat**, `Ric(g̃₄)_{μν} = 0`, with the literal matrix inverse;
* is symmetric, Lorentzian, `det g̃₄ < 0`, `g̃₀₀ = -Ṽ < 0`, `γ̃` positive definite, stationary;
* has the **paper twist sign** `dα̃ = F̃ = -Ṽ⁻² ⋆_γ̃ dω̃` (`undilTwistPaper`), `α̃_ỹ(ỹ) = 0`,
  `‖α̃‖ ≤ K |ỹ|⁻²`;
* is asymptotically flat (`Ṽ → 1`, `g̃₄ → η₄`) with mass monopole `|ỹ| Z̃_M → M₀` exactly. -/
theorem prescribed_moments_4d_vacuum_exact {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.1))) = M n) ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.2))) = J n) ∧
      ∃ Rext K : ℝ, 0 < Rext ∧ 0 ≤ K ∧ ∃ αt : E3 → E3 →L[ℝ] ℝ,
        ContDiffOn ℝ 3 αt (exterior Rext) ∧
        (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
          (undilMetric4 ρ U αt p)ᵀ = undilMetric4 ρ U αt p ∧
          IsLorentzian (undilMetric4 ρ U αt p) ∧ (undilMetric4 ρ U αt p).det < 0 ∧
          undilMetric4 ρ U αt p 0 0 < 0 ∧ (undilGamma ρ U (spat p)).PosDef ∧
          ∀ q : Fin 4 → ℝ, spat q = spat p → undilMetric4 ρ U αt q = undilMetric4 ρ U αt p) ∧
        (∀ y ∈ exterior Rext,
          (∀ u v, fderiv ℝ αt y u v - fderiv ℝ αt y v u = undilTwistPaper ρ U y u v) ∧
          αt y y = 0 ∧ ‖αt y‖ ≤ K / ‖y‖ ^ 2) ∧
        Tendsto (undilV ρ U) (comap eucR atTop) (𝓝 1) ∧
        Tendsto (undilMetric4 ρ U αt) (comap (fun p => eucR (spat p)) atTop) (𝓝 eta4) ∧
        ∃ c : ℝ, c • unitTensor0 = M 0 ∧
          Tendsto (fun y => eucR y * kelvinPot (undilPot ρ (evalX U.1)) y) (comap eucR atTop)
            (𝓝 c) := by
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, K, hR, hK, α, hα, hpt, hαp, hdec, hV1, -, -⟩ :=
    prescribed_moments_4d_vacuum hM hJ hFM hFJ hJ0
  set R := max Rext 4 with hRdef
  have hR4 : 4 ≤ R := le_max_right _ _
  have hRR : Rext ≤ R := le_max_left _ _
  have hsub : exterior R ⊆ exterior (E := E3) Rext := fun y hy => hRR.trans_lt hy
  have hαR : ContDiffOn ℝ 3 α (exterior R) := hα.mono hsub
  -- the paper shift `αP = -α` on the dilated end
  set αP : E3 → E3 →L[ℝ] ℝ := -α with hαPdef
  have hαP : ContDiffOn ℝ 3 αP (exterior R) := hαR.neg
  have hricP : ∀ p : Fin 4 → ℝ, R < eucR (spat p) → ∀ μ ν,
      ricci (vacuumMetric4 U αP) (fun q => (vacuumMetric4 U αP q)⁻¹) μ ν p = 0 := by
    intro p hp μ ν
    have hp' : R < eucR (spat (timeRev *ᵥ p)) := by rwa [spat_timeRev]
    exact ricci_vacuumMetric4_neg (metricC3_vacuumMetric4 hU hR4 hαR hp')
      (hpt _ (hRR.trans_lt hp')).1 μ ν
  -- undilation
  set αt : E3 → E3 →L[ℝ] ℝ := undilShift ρ αP with hαtdef
  have hρ0 := hρ.ne'
  have hext : ∀ y : E3, y ∈ exterior (R / ρ) → ρ • y ∈ exterior R := fun y hy => by
    show R < ‖ρ • y‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    have : R / ρ < ‖y‖ := hy
    rwa [div_lt_iff₀ hρ, mul_comm] at this
  have hspat : ∀ p : Fin 4 → ℝ, R / ρ < eucR (spat p) → R < eucR (spat (ρ • p)) := fun p hp => by
    rw [eucR_spat_smul hρ]
    rwa [div_lt_iff₀ hρ, mul_comm] at hp
  have hαt : ContDiffOn ℝ 3 αt (exterior (R / ρ)) := by
    have h1 : ContDiffOn ℝ 3 (fun y : E3 => ρ • y) (exterior (R / ρ)) :=
      (contDiff_const_smul ρ).contDiffOn
    exact hαP.comp h1 fun y hy => hext y hy
  have hmetric := undilMetric4_eq U hρ αP
  have hdecP : ∀ y : Fin 3 → ℝ, Rext < eucR y → ∀ i, |shiftComp αP y i| ≤ K / eucR y ^ 2 :=
    fun y hy i => by
      have e : shiftComp αP y i = -shiftComp α y i := by simp [hαPdef, shiftComp]
      rw [e, abs_neg]; exact hdec y hy i
  refine ⟨ρ, hρ, U, hU, stfProj_taylorTensor_undilPot hρ hjM,
    stfProj_taylorTensor_undilPot hρ hjJ, R / ρ, K / ρ ^ 2, div_pos (by linarith) hρ,
    by positivity, αt, hαt, fun p hp => ?_, fun y hy => ?_, ?_, ?_, ?_⟩
  · -- the pointwise vacuum and signature statements
    have hp' := hspat p hp
    have hγp : (undilGamma ρ U (spat p)).PosDef := by
      rw [undilGamma_eq U hρ, ← spat_smul]
      exact (hpt _ (hRR.trans_lt hp')).2.2.2.2.2.1
    have hV : 0 < undilV ρ U (spat p) := ernstV_pos _ _
    obtain ⟨hL, hdet, -⟩ := stationaryMetric4D_lorentzian (α := shiftComp αt (spat p)) hV hγp
    refine ⟨fun μ ν => ?_, hL.1, hL, hdet, ?_, hγp, fun q hq => by
      simp only [undilMetric4, stat4, hq]⟩
    · rw [hmetric]
      have hC := metricC3_vacuumMetric4 hU hR4 hαP hp'
      refine (ricci_dilate (g := vacuumMetric4 U αP)
        (gi := fun q => (vacuumMetric4 U αP q)⁻¹) hρ0 hC μ ν).trans ?_
      rw [hricP _ hp' μ ν, mul_zero]
    · show -undilV ρ U (spat p) < 0
      exact neg_lt_zero.2 hV
  · -- the paper twist equation and the decay of the shift
    have hy' := hext y hy
    have hdα : DifferentiableAt ℝ α (ρ • y) :=
      (hα.contDiffAt ((isOpen_exterior Rext).mem_nhds (hsub hy'))).differentiableAt (by simp)
    have hdP : DifferentiableAt ℝ αP (ρ • y) := hdα.neg
    obtain ⟨htw, hself, hbd⟩ := hαp _ (hsub hy')
    refine ⟨fun u v => ?_, ?_, ?_⟩
    · rw [fderiv_undilShift hdP, fderiv_undilShift hdP, undilTwistPaper_eq U hρ,
        twistFormPaper_eq_neg, hαPdef, fderiv_neg_fun]
      simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul]
      rw [← htw u v]
      ring
    · show αP (ρ • y) y = 0
      have h1 : α (ρ • y) (ρ • y) = 0 := hself
      rw [map_smul, smul_eq_mul] at h1
      simp only [hαPdef, Pi.neg_apply, _root_.neg_apply, neg_eq_zero]
      exact (mul_eq_zero.mp h1).resolve_left hρ0
    · show ‖αP (ρ • y)‖ ≤ K / ρ ^ 2 / ‖y‖ ^ 2
      have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (div_pos (by linarith) hρ).le hy
      simp only [hαPdef, Pi.neg_apply, norm_neg]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hbd
      calc ‖α (ρ • y)‖ ≤ K / (ρ * ‖y‖) ^ 2 := hbd
        _ = K / ρ ^ 2 / ‖y‖ ^ 2 := by rw [mul_pow, div_div]
  · -- `Ṽ → 1`
    have e : undilV ρ U = fun y => ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) (ρ • y) :=
      funext fun y => undilV_eq U hρ y
    rw [e]
    exact hV1.comp (tendsto_smul_comap_eucR hρ)
  · -- `g̃₄ → η₄`
    rw [hmetric]
    exact (tendsto_vacuumMetric4 hdecP).comp (tendsto_smul_comap_spat hρ)
  · -- the mass monopole is exactly `M₀`
    have hc := evalX_zero_of_rank_zero_jet (hjM 0)
    refine ⟨undilPot ρ (evalX U.1) 0, ?_,
      tendsto_eucR_mul_kelvinPot (continuousAt_undilPot (continuousAt_evalX_zero U.1))⟩
    rw [undilPot, smul_zero, mul_smul, hc, pow_one, smul_smul, inv_mul_cancel₀ hρ0, one_smul]

/-- **The NUT obstruction with exact undilated moments and the paper sign.** For every STF pair
of factorial class with `J₀ ≠ 0`, the paper twist form `F̃ = -Ṽ⁻² ⋆_γ̃ dω̃` of the undilated end
(whose Hansen potentials have STF Taylor tensors exactly `(Mₙ, Jₙ)`) is `+2 J₀` times the Dirac
monopole form `⟨ỹ, u × v⟩ |ỹ|⁻³` up to `O(|ỹ|⁻³)` (outward flux `8π J₀`), and on no exterior
region is there a `C¹` shift one-form with `dα̃ = F̃`. -/
theorem prescribed_moments_nut_obstruction_exact {M J : (n : ℕ) → Tensor n}
    (hM : ∀ n, M n ∈ stf n) (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M)
    (hFJ : FactorialClass J) {J₀ : ℝ} (hJ0 : J 0 = J₀ • unitTensor0) (hJ0' : J₀ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.1))) = M n) ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.2))) = J n) ∧
      ∃ Rext K : ℝ, 0 < Rext ∧ 0 ≤ K ∧
        (∀ y : E3, Rext < ‖y‖ → ∀ u v : E3,
          |undilTwistPaper ρ U y u v - 2 * J₀ / ‖y‖ ^ 3 * triple y u v| ≤
            K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) ∧
        Tendsto (fun R => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          fluxG (undilTwistPaper ρ U) R θ φ) atTop (𝓝 (8 * Real.pi * J₀)) ∧
        ∀ R₀ : ℝ, Rext ≤ R₀ → ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α (exterior R₀) ∧
          ∀ y ∈ exterior R₀, ∀ u v,
            fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v := by
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, Rext₀, K, hR₀, hK, hmono, -⟩ :=
    prescribed_moments_nut_obstruction hM hJ hFM hFJ hJ0 hJ0'
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  have hD := compactData_U hU hr0 hr1 hnear
  set Rext := max Rext₀ r₀⁻¹ with hRextdef
  have hR : 0 < Rext := lt_of_lt_of_le hR₀ (le_max_left _ _)
  have hmono0 : ∀ y : E3, Rext < ‖y‖ → ∀ u v : E3,
      |twistFormE3 U y u v - (-2 * ρ * J₀) / ‖y‖ ^ 3 * triple y u v| ≤
        K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖) := fun y hy =>
    hmono y ((le_max_left _ _).trans_lt hy)
  clear hmono
  have hmono' : ∀ y : E3, Rext / ρ < ‖y‖ → ∀ u v : E3,
      |undilTwistPaper ρ U y u v - 2 * J₀ / ‖y‖ ^ 3 * triple y u v| ≤
        K / ρ ^ 2 / ‖y‖ ^ 3 * (‖u‖ * ‖v‖) := by
    intro y hy u v
    have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (div_pos hR hρ).le hy
    have hy' : Rext < ‖ρ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      rwa [div_lt_iff₀ hρ, mul_comm] at hy
    have h := hmono0 (ρ • y) hy' u v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, triple_smul] at h
    have e : undilTwistPaper ρ U y u v - 2 * J₀ / ‖y‖ ^ 3 * triple y u v =
        -ρ * (twistFormE3 U (ρ • y) u v - -2 * ρ * J₀ / (ρ * ‖y‖) ^ 3 * (ρ * triple y u v)) := by
      rw [undilTwistPaper_eq U hρ, twistFormPaper_eq_neg]
      simp only [_root_.smul_apply, _root_.neg_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, abs_mul, abs_neg, abs_of_pos hρ]
    calc ρ * |twistFormE3 U (ρ • y) u v - -2 * ρ * J₀ / (ρ * ‖y‖) ^ 3 * (ρ * triple y u v)|
        ≤ ρ * (K / (ρ * ‖y‖) ^ 3 * (‖u‖ * ‖v‖)) := by gcongr
      _ = K / ρ ^ 2 / ‖y‖ ^ 3 * (‖u‖ * ‖v‖) := by field_simp
  -- continuity of the undilated paper twist form
  have hcont : ContinuousOn (undilTwistPaper ρ U) (exterior (Rext / ρ)) := by
    intro y hy
    have hy' : r₀⁻¹ < ‖ρ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      have : Rext / ρ < ‖y‖ := hy
      rw [div_lt_iff₀ hρ, mul_comm] at this
      exact (le_max_right _ _).trans_lt this
    have hc := (contDiffAt_twistFormE3 hD hy').continuousAt
    have e : undilTwistPaper ρ U = fun w => ρ • -twistFormE3 U (ρ • w) := by
      funext w; rw [undilTwistPaper_eq U hρ, twistFormPaper_eq_neg]
    rw [e]
    exact ((ContinuousAt.comp_of_eq hc (continuous_const_smul ρ).continuousAt rfl).neg.const_smul
      ρ).continuousWithinAt
  have hflux := monopole_flux_tendsto (by positivity) hcont hmono'
  rw [show 4 * Real.pi * (2 * J₀) = 8 * Real.pi * J₀ by ring] at hflux
  refine ⟨ρ, hρ, U, hU, stfProj_taylorTensor_undilPot hρ hjM,
    stfProj_taylorTensor_undilPot hρ hjJ, Rext / ρ, K / ρ ^ 2, div_pos hR hρ, by positivity,
    hmono', hflux, fun R₀ hR₀ => ?_⟩
  have hc : 2 * J₀ ≠ 0 := mul_ne_zero two_ne_zero hJ0'
  exact nut_flux_obstruction hc (by positivity) fun y hy u v => hmono' y (hR₀.trans_lt hy) u v

end VacuumExact

/-! ### Non-vacuity with exact moments -/

section ExactWitnesses

theorem taylorTensor_rank_zero (f : (Fin 3 → ℝ) → ℝ) : taylorTensor 0 f = f 0 • unitTensor0 := by
  ext i
  simp [taylorTensor, unitTensor0]

/-- The value at the origin of a potential with exact rank-zero STF jet `c • 1`. -/
theorem undilPot_zero_of_exact {u : (Fin 3 → ℝ) → ℝ} {c : ℝ}
    (h : stfProj 0 (taylorTensor 0 u) = c • unitTensor0) : u 0 = c := by
  rw [stfProj_rank_zero, taylorTensor_rank_zero] at h
  exact smul_left_injective ℝ unitTensor0_ne_zero h

theorem ne_zero_of_exact_jet {u : (Fin 3 → ℝ) → ℝ} {n : ℕ} {T : Tensor n} (hT : T ≠ 0)
    (h : stfProj n (taylorTensor n u) = T) : u ≠ 0 := by
  rintro rfl
  rw [taylorTensor_zero_fun, map_zero] at h
  exact hT h.symm

/-- **Non-vacuity: Kerr with exact moments.** For every mass `m > 0` and spin parameter `a ≠ 0`,
the undilated end has STF moments exactly `m Mₙ^{Kerr}(a)`, `m Jₙ^{Kerr}(a)`, mass monopole exactly
`m` (`ũ_M(0) = m`, `|ỹ| Z̃_M → m`), a nonzero current potential, and a Ricci-flat Lorentzian
four-metric `-Ṽ (dt̃ + α̃)² + Ṽ⁻¹ γ̃` with the paper twist sign `dα̃ = F̃`. -/
theorem kerr_exact_4d_vacuum_witness {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.1))) = kerrMm m a n) ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.2))) = kerrJm m a n) ∧
      undilPot ρ (evalX U.1) 0 = m ∧ undilPot ρ (evalX U.2) ≠ 0 ∧
      ∃ Rext : ℝ, 0 < Rext ∧ ∃ αt : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 3 αt (exterior Rext) ∧
        (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (undilMetric4 ρ U αt p) ∧ (undilMetric4 ρ U αt p).det < 0) ∧
        (∀ y ∈ exterior Rext, ∀ u v,
          fderiv ℝ αt y u v - fderiv ℝ αt y v u = undilTwistPaper ρ U y u v) ∧
        Tendsto (fun y => eucR y * kelvinPot (undilPot ρ (evalX U.1)) y) (comap eucR atTop)
          (𝓝 m) := by
  obtain ⟨hM, hJ, hFM, hFJ, hMm0, -, hJm0, -, hJm1, -⟩ := kerr_stationary_end_witness hm ha
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, K, hR, -, αt, hαt, hpt, hαp, -, -, -⟩ :=
    prescribed_moments_4d_vacuum_exact hM hJ hFM hFJ hJm0
  have h0 : undilPot ρ (evalX U.1) 0 = m := undilPot_zero_of_exact (by rw [hjM 0, hMm0])
  refine ⟨ρ, hρ, U, hU, hjM, hjJ, h0, ne_zero_of_exact_jet hJm1 (hjJ 1), Rext, hR, αt, hαt,
    fun p hp => ?_, fun y hy => (hαp y hy).1, ?_⟩
  · obtain ⟨h1, -, h3, h4, -⟩ := hpt p hp
    exact ⟨h1, h3, h4⟩
  · rw [← h0]
    exact tendsto_eucR_mul_kelvinPot (continuousAt_undilPot (continuousAt_evalX_zero U.1))

/-- **Non-vacuity at zero mass with exact moments: orthogonal dipoles** (`M₀ = J₀ = 0`,
`M₁ = e₀`, `J₁ = e₁`). The undilated end has these moments exactly, zero mass monopole
(`|ỹ| Z̃_M → 0`), nonzero potentials, and a Ricci-flat Lorentzian four-metric with the paper twist
sign. -/
theorem zero_mass_dipole_exact_witness :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.1))) = dipoleM n) ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.2))) = dipoleJ n) ∧
      undilPot ρ (evalX U.1) ≠ 0 ∧ undilPot ρ (evalX U.2) ≠ 0 ∧
      ∃ Rext : ℝ, 0 < Rext ∧ ∃ αt : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 3 αt (exterior Rext) ∧
        (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (undilMetric4 ρ U αt p) ∧ (undilMetric4 ρ U αt p).det < 0) ∧
        (∀ y ∈ exterior Rext, ∀ u v,
          fderiv ℝ αt y u v - fderiv ℝ αt y v u = undilTwistPaper ρ U y u v) ∧
        Tendsto (fun y => eucR y * kelvinPot (undilPot ρ (evalX U.1)) y) (comap eucR atTop)
          (𝓝 0) := by
  obtain ⟨hM, hJ, hFM, hFJ, hM0, hJ0, hM1, hJ1, -⟩ := zero_mass_orthogonal_dipole_witness
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, Rext, K, hR, -, αt, hαt, hpt, hαp, -, -, -⟩ :=
    prescribed_moments_4d_vacuum_exact hM hJ hFM hFJ hJ0
  have h0 : undilPot ρ (evalX U.1) 0 = 0 :=
    undilPot_zero_of_exact (by rw [hjM 0, hM0, zero_smul])
  refine ⟨ρ, hρ, U, hU, hjM, hjJ, ne_zero_of_exact_jet hM1 (hjM 1),
    ne_zero_of_exact_jet hJ1 (hjJ 1), Rext, hR, αt, hαt, fun p hp => ?_,
    fun y hy => (hαp y hy).1, ?_⟩
  · obtain ⟨h1, -, h3, h4, -⟩ := hpt p hp
    exact ⟨h1, h3, h4⟩
  · rw [← h0]
    exact tendsto_eucR_mul_kelvinPot (continuousAt_undilPot (continuousAt_evalX_zero U.1))

end ExactWitnesses

/-! ### Decay from scaled representations -/

section ScaledDecay

/-- **Decay from a scaled representation.** If `f(μ⁻¹ z) = μᵖ H(μ, z)` for `μ > 0` on the scaled
domain `|μ| < r₀ |z|`, with `H` of class `C¹` there (through `μ = 0`), then beyond `|y| = 2/r₀` the
function `f` is `C¹`, `|f(y)| ≤ C |y|⁻ᵖ` and `‖Df(y)‖ ≤ C |y|⁻ᵖ⁻¹`: near `y`, with `μ = |y|⁻¹`
fixed, `f(w) = μᵖ H(μ, μ w)`, and `H`, `DH` are bounded on the compact set `[0, r₀/2] × S²`. -/
theorem decay_of_scaled {f : (Fin 3 → ℝ) → ℝ} {H : ℝ × (Fin 3 → ℝ) → ℝ} {r₀ : ℝ} (hr : 0 < r₀)
    (p : ℕ) (hH : ContDiffOn ℝ 1 H (scDom r₀))
    (hf : ∀ μ : ℝ, 0 < μ → ∀ z, (μ, z) ∈ scDom r₀ → f (μ⁻¹ • z) = μ ^ p * H (μ, z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 2 / r₀ < eucR y →
      ContDiffAt ℝ 1 f y ∧ |f y| ≤ C / eucR y ^ p ∧ ‖fderiv ℝ f y‖ ≤ C / eucR y ^ (p + 1) := by
  have hO := isOpen_scDom r₀
  obtain ⟨C₀, hC₀⟩ := (isCompact_paramSet r₀).exists_bound_of_continuousOn
    (hH.continuousOn.mono (paramSet_subset hr))
  obtain ⟨C₁, hC₁⟩ := (isCompact_paramSet r₀).exists_bound_of_continuousOn
    ((hH.continuousOn_fderiv_of_isOpen hO le_rfl).mono (paramSet_subset hr))
  refine ⟨max (max C₀ C₁) 0, le_max_right _ _, fun y hy => ?_⟩
  obtain ⟨hq, hμ, hyz⟩ := polar_mem hr hy
  set μ := (eucR y)⁻¹ with hμdef
  have hy0 : 0 < eucR y := (div_pos two_pos hr).trans hy
  have hqs : (μ, μ • y) ∈ scDom r₀ := paramSet_subset hr hq
  -- the local representation with `μ` frozen
  set φ : (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun w => (μ, μ • w) with hφ
  have hφc : Continuous φ := continuous_const.prodMk (continuous_const_smul μ)
  have hφd : HasFDerivAt φ ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (μ • ContinuousLinearMap.id ℝ _)) y :=
    (hasFDerivAt_const μ y).prodMk ((hasFDerivAt_id y).const_smul μ)
  have hloc : f =ᶠ[𝓝 y] fun w => μ ^ p * H (φ w) := by
    filter_upwards [hφc.continuousAt.preimage_mem_nhds (hO.mem_nhds hqs)] with w hw
    have h := hf μ hμ (μ • w) hw
    rwa [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at h
  have hHd : HasFDerivAt H (fderiv ℝ H (φ y)) (φ y) :=
    ((hH.differentiableOn one_ne_zero) _ hqs).differentiableAt (hO.mem_nhds hqs) |>.hasFDerivAt
  have hcomp : HasFDerivAt (fun w => μ ^ p * H (φ w))
      (μ ^ p • (fderiv ℝ H (φ y)).comp
        ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (μ • ContinuousLinearMap.id ℝ _))) y :=
    (hHd.comp y hφd).const_mul (μ ^ p)
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContDiffAt ℝ 1 (fun w => μ ^ p * H (φ w)) y :=
      contDiffAt_const.mul ((hH.contDiffAt (hO.mem_nhds hqs)).comp y
        (contDiffAt_const.prodMk (contDiffAt_id.const_smul μ)))
    exact hc.congr_of_eventuallyEq hloc
  · rw [hloc.self_of_nhds, abs_mul, abs_of_pos (pow_pos hμ p)]
    have h1 : |H (φ y)| ≤ max (max C₀ C₁) 0 :=
      (Real.norm_eq_abs _ ▸ hC₀ _ hq).trans ((le_max_left _ _).trans (le_max_left _ _))
    calc μ ^ p * |H (φ y)| ≤ μ ^ p * max (max C₀ C₁) 0 := by gcongr
      _ = max (max C₀ C₁) 0 / eucR y ^ p := by rw [hμdef, inv_pow]; ring
  · rw [hloc.fderiv_eq, hcomp.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hμ p)]
    have hL : ‖(0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (μ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))‖ ≤ μ := by
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero]
      refine max_le hμ.le ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
      exact mul_le_of_le_one_right hμ.le ContinuousLinearMap.norm_id_le
    have h1 : ‖fderiv ℝ H (φ y)‖ ≤ max (max C₀ C₁) 0 :=
      (hC₁ _ hq).trans ((le_max_right _ _).trans (le_max_left _ _))
    calc μ ^ p * ‖(fderiv ℝ H (φ y)).comp
          ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ).prod (μ • ContinuousLinearMap.id ℝ _))‖
        ≤ μ ^ p * (‖fderiv ℝ H (φ y)‖ * μ) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      _ ≤ μ ^ p * (max (max C₀ C₁) 0 * μ) := by gcongr
      _ = max (max C₀ C₁) 0 / eucR y ^ (p + 1) := by rw [hμdef, inv_pow, pow_succ]; field_simp

/-- **Transport of a scaled representation under a homothety**: if `f(μ⁻¹ z) = μᵖ H(μ, z)` on
`scDom r₀`, then `f(ρ ·)` has the representation `μᵖ ρ⁻ᵖ H(μ/ρ, z)` on `scDom (ρ r₀)`. -/
theorem scaled_rep_smul {f : (Fin 3 → ℝ) → ℝ} {H : ℝ × (Fin 3 → ℝ) → ℝ} {r₀ ρ : ℝ} (hρ : 0 < ρ)
    (p : ℕ) (hH : ContDiffOn ℝ 1 H (scDom r₀))
    (hf : ∀ μ : ℝ, 0 < μ → ∀ z, (μ, z) ∈ scDom r₀ → f (μ⁻¹ • z) = μ ^ p * H (μ, z)) :
    ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => (ρ ^ p)⁻¹ * H (q.1 / ρ, q.2)) (scDom (ρ * r₀)) ∧
      ∀ μ : ℝ, 0 < μ → ∀ z, (μ, z) ∈ scDom (ρ * r₀) →
        f (ρ • μ⁻¹ • z) = μ ^ p * ((ρ ^ p)⁻¹ * H (μ / ρ, z)) := by
  have hmaps : ∀ q ∈ scDom (ρ * r₀), (q.1 / ρ, q.2) ∈ scDom r₀ := fun q hq => by
    show |q.1 / ρ| < r₀ * eucR q.2
    have h : |q.1| < ρ * r₀ * eucR q.2 := hq
    rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ]
    linarith
  refine ⟨contDiffOn_const.mul (hH.comp (by fun_prop) hmaps), fun μ hμ z hz => ?_⟩
  have h := hf (μ / ρ) (div_pos hμ hρ) z (hmaps (μ, z) hz)
  rw [smul_smul, show ρ * μ⁻¹ = (μ / ρ)⁻¹ by field_simp, h, div_pow]
  field_simp

end ScaledDecay

/-! ### Scaled representations of the exterior fields -/

section ScaledFields

variable (U : Pot2)

/-- `P = u_M(x)² + u_J(x)²` at the scaled inverted point `x = μ x(z)`. -/
noncomputable def pScU (q : ℝ × (Fin 3 → ℝ)) : ℝ := evalX U.1 (kq q) ^ 2 + evalX U.2 (kq q) ^ 2

/-- `2χ = √(1 + 4 (Z_M² + Z_J²))` in scaled variables. -/
noncomputable def chi2Sc (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  √(1 + 4 * (zSc (evalX U.1) q ^ 2 + zSc (evalX U.2) q ^ 2))

/-- The first-order Taylor quotient `D_M = h_M(μ x) x` of `u_M` (`u_M(μ x) = m + μ D_M`). -/
noncomputable def dMSc (q : ℝ × (Fin 3 → ℝ)) : ℝ := divQuot (evalX U.1) (kq q) (kelvin q.2)

/-- The scaled quadratic remainder of `V⁻¹`: `V⁻¹ = 1 + 2 μ |x| m + μ² Q`. -/
noncomputable def qSc (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  4 * sqR (kelvin q.2) * pScU U q / (1 + chi2Sc U q) + 2 * √(sqR (kelvin q.2)) * dMSc U q

/-- The scaled quadratic remainder of the compact metric: `g(μ x) - I = μ² G`. -/
noncomputable def gRemSc (q : ℝ × (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => sqR (kelvin q.2) * evalX (E2 ((aFix U).1 i j)) (kq q) +
    evalX (E2 (aFix U).2) (kq q) * (kelvin q.2 i * kelvin q.2 j)

/-- The scaled quadratic remainder of the orbit metric: `γ - I = μ² Σ G Σ`. -/
noncomputable def gamRemSc (q : ℝ × (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  reflMat q.2 * gRemSc U q * reflMat q.2

/-- The scaled remainder of the rest-space metric `V⁻¹ γ = (1 + 2m/|y|) I + μ² H`. -/
noncomputable def hSc (q : ℝ × (Fin 3 → ℝ)) (i j : Fin 3) : ℝ :=
  (vSc (evalX U.1) (evalX U.2) q)⁻¹ * gamRemSc U q i j + qSc U q * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j

/-- The scaled remainder of the norm: `V = 1 - 2 μ |x| m + μ² W`. -/
noncomputable def vRemSc (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  vSc (evalX U.1) (evalX U.2) q * (4 * sqR (kelvin q.2) * evalX U.1 0 ^ 2 -
    qSc U q * (1 - 2 * q.1 * √(sqR (kelvin q.2)) * evalX U.1 0))

variable {U} {r₀ : ℝ}

theorem sqR_nonneg' (x : Fin 3 → ℝ) : 0 ≤ sqR x := by
  unfold sqR; positivity

/-- **The norm in scaled variables**: `V⁻¹(μ⁻¹ z) = 1 + 2 μ |x(z)| m + μ² Q(μ, z)`. -/
theorem vSc_inv_eq (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r₀)
    {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) :
    (vSc (evalX U.1) (evalX U.2) q)⁻¹ =
      1 + 2 * q.1 * √(sqR (kelvin q.2)) * evalX U.1 0 + q.1 ^ 2 * qSc U q := by
  have hk := scDom_eucR_kq hD.pos hq
  have hdq := divQuot_spec hD.smoothM hk
  have hdiv : divQuot (evalX U.1) (kq q) (kq q) = q.1 * dMSc U q := by
    have e : divQuot (evalX U.1) (kq q) (kq q) =
        divQuot (evalX U.1) (kq q) (q.1 • kelvin q.2) := rfl
    rw [e, map_smul, smul_eq_mul, dMSc]
  set a := √(sqR (kelvin q.2)) with ha
  have ha2 : a ^ 2 = sqR (kelvin q.2) := Real.sq_sqrt (sqR_nonneg' _)
  set ZM := zSc (evalX U.1) q with hZMdef
  set ZJ := zSc (evalX U.2) q with hZJdef
  have hZM : ZM = q.1 * a * (evalX U.1 0 + q.1 * dMSc U q) := by
    rw [hZMdef, zSc, ← ha, hdq, hdiv]; ring
  have hs : ZM ^ 2 + ZJ ^ 2 = q.1 ^ 2 * (sqR (kelvin q.2) * pScU U q) := by
    rw [hZMdef, hZJdef, zSc, zSc, pScU, ← ha, ← ha2]; ring
  have hchi : chi2Sc U q = 2 * ernstChi ZM ZJ := by
    rw [chi2Sc, ernstChi, ← hZMdef, ← hZJdef,
      show 1 + 4 * (ZM ^ 2 + ZJ ^ 2) = 2 ^ 2 * (1 / 4 + ZM ^ 2 + ZJ ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hc2 : chi2Sc U q ^ 2 = 1 + 4 * (ZM ^ 2 + ZJ ^ 2) := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + chi2Sc U q := by
    have := Real.sqrt_nonneg (1 + 4 * (ZM ^ 2 + ZJ ^ 2)); rw [chi2Sc]; linarith
  have hvinv : (vSc (evalX U.1) (evalX U.2) q)⁻¹ = chi2Sc U q + 2 * ZM := by
    rw [vSc, ernstV, inv_inv, ← hZMdef, ← hZJdef, hchi]; ring
  rw [hvinv, qSc, ← ha, hZM]
  rw [hs] at hc2
  field_simp
  linear_combination hc2

theorem eucR_lt_quarter_of_scDom (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) :
    kq q ∈ openCube :=
  mem_openCube_of_eucR ((scDom_eucR_kq hD.pos hq).trans_le hr1)

/-- **The orbit metric in scaled variables**: `γ(μ⁻¹ z) - I = μ² Σ(z) G(μ, z) Σ(z)`. -/
theorem gamSc_sub_one (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) :
    gamSc (gEv U) q - 1 = q.1 ^ 2 • gamRemSc U q := by
  have hz := scDom_ne_zero hD.pos hq
  have hS := reflMat_mul_self (radS_ne_zero_of_ne hz)
  have hbox := inBox_of_mem_openCube (eucR_lt_quarter_of_scDom hD hr1 hq)
  have hg : gEv U (kq q) - 1 = q.1 ^ 2 • gRemSc U q := by
    ext i j
    rw [Matrix.sub_apply, gEv_apply hbox, Matrix.smul_apply, gRemSc, Matrix.of_apply,
      show kq q = q.1 • kelvin q.2 from rfl, radS_smul, radS_eq_sqR]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  calc gamSc (gEv U) q - 1 = reflMat q.2 * (gEv U (kq q) - 1) * reflMat q.2 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS]; rfl
    _ = q.1 ^ 2 • gamRemSc U q := by
        rw [hg, Matrix.mul_smul, Matrix.smul_mul, gamRemSc]

end ScaledFields

/-! ### Smoothness of the scaled remainders and the dilated representations -/

section ScaledSmooth

variable {U : Pot2} {r₀ : ℝ}

theorem contDiffAt_scaled_pieces (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) :
    ContDiffAt ℝ ∞ (vSc (evalX U.1) (evalX U.2)) q ∧ ContDiffAt ℝ ∞ (qSc U) q ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => √(sqR (kelvin q.2))) q ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => sqR (kelvin q.2)) q ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun q => gamRemSc U q i j) q := by
  have hz := scDom_ne_zero hD.pos hq
  have hk := scDom_eucR_kq hD.pos hq
  have hcube := eucR_lt_quarter_of_scDom hD hr1 hq
  have hM : ContDiffAt ℝ ∞ (evalX U.1) (kq q) := hD.smoothM _ hk
  have hJ : ContDiffAt ℝ ∞ (evalX U.2) (kq q) := hD.smoothJ _ hk
  have hkq : ContDiffAt ℝ ∞ kq q := contDiffAt_kq hz
  have hkel : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => kelvin q.2) q :=
    (contDiffAt_kelvin (radS_ne_zero_of_ne hz)).comp q contDiffAt_snd
  have hsq : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => sqR (kelvin q.2)) q :=
    (contDiff_sqR.contDiffAt.of_le le_top).comp q hkel
  have hrk : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => √(sqR (kelvin q.2))) q :=
    contDiffAt_rkel hz
  have hM' := hM.comp q hkq
  have hJ' := hJ.comp q hkq
  have hP : ContDiffAt ℝ ∞ (pScU U) q := (hM'.pow 2).add (hJ'.pow 2)
  have hZM : ContDiffAt ℝ ∞ (zSc (evalX U.1)) q := contDiffAt_zSc hz hM
  have hZJ : ContDiffAt ℝ ∞ (zSc (evalX U.2)) q := contDiffAt_zSc hz hJ
  have hpos : 0 < 1 + 4 * (zSc (evalX U.1) q ^ 2 + zSc (evalX U.2) q ^ 2) := by positivity
  have hchi : ContDiffAt ℝ ∞ (chi2Sc U) q :=
    (Real.contDiffAt_sqrt hpos.ne').comp q
      (contDiffAt_const.add (contDiffAt_const.mul ((hZM.pow 2).add (hZJ.pow 2))))
  have hchi0 : 1 + chi2Sc U q ≠ 0 := by
    have := Real.sqrt_nonneg (1 + 4 * (zSc (evalX U.1) q ^ 2 + zSc (evalX U.2) q ^ 2))
    rw [chi2Sc]; positivity
  have hdq : ContDiffAt ℝ ∞ (fun q => divQuot (evalX U.1) (kq q)) q :=
    (contDiffAt_divQuot hD.smoothM hk).comp q hkq
  have hdM : ContDiffAt ℝ ∞ (dMSc U) q := hdq.clm_apply hkel
  have hQ : ContDiffAt ℝ ∞ (qSc U) q :=
    (((contDiffAt_const.mul hsq).mul hP).div (contDiffAt_const.add hchi) hchi0).add
      ((contDiffAt_const.mul hrk).mul hdM)
  have hG : ∀ i j, ContDiffAt ℝ ∞ (fun q => gRemSc U q i j) q := fun i j => by
    simp only [gRemSc, Matrix.of_apply]
    exact (hsq.mul (((analyticAt_evalX _ hcube).contDiffAt).comp q hkq)).add
      ((((analyticAt_evalX _ hcube).contDiffAt).comp q hkq).mul
        ((contDiffAt_pi.1 hkel i).mul (contDiffAt_pi.1 hkel j)))
  have hy0 := radS_ne_zero_of_ne hz
  refine ⟨contDiffAt_vSc hz hM hJ, hQ, hrk, hsq, fun a b => ?_⟩
  simp only [gamRemSc, Matrix.mul_apply]
  exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ =>
    ((contDiffAt_reflMat hy0 a i).comp q contDiffAt_snd).mul (hG i j)).mul
      ((contDiffAt_reflMat hy0 j b).comp q contDiffAt_snd)

theorem contDiffOn_hSc_smooth (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun q => hSc U q i j) (scDom r₀) := fun q hq => by
  obtain ⟨hV, hQ, -, -, hG⟩ := contDiffAt_scaled_pieces hD hr1 hq
  exact (((hV.inv (ernstV_pos _ _).ne').mul (hG i j)).add (hQ.mul contDiffAt_const)).contDiffWithinAt

theorem contDiffOn_hSc (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) (i j : Fin 3) :
    ContDiffOn ℝ 1 (fun q => hSc U q i j) (scDom r₀) :=
  (contDiffOn_hSc_smooth hD hr1 i j).of_le (by simp)

theorem contDiffOn_qSc (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) : ContDiffOn ℝ 1 (qSc U) (scDom r₀) :=
  fun _ hq => ((contDiffAt_scaled_pieces hD hr1 hq).2.1.of_le (by simp)).contDiffWithinAt

theorem contDiffOn_gamRemSc_smooth (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun q => gamRemSc U q i j) (scDom r₀) :=
  fun _ hq => ((contDiffAt_scaled_pieces hD hr1 hq).2.2.2.2 i j).contDiffWithinAt

theorem contDiffOn_gamRemSc (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) (i j : Fin 3) :
    ContDiffOn ℝ 1 (fun q => gamRemSc U q i j) (scDom r₀) :=
  (contDiffOn_gamRemSc_smooth hD hr1 i j).of_le (by simp)

theorem contDiffOn_vRemSc_smooth (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) : ContDiffOn ℝ ∞ (vRemSc U) (scDom r₀) :=
  fun q hq => by
    obtain ⟨hV, hQ, hrk, hsq, -⟩ := contDiffAt_scaled_pieces hD hr1 hq
    exact (hV.mul (((contDiffAt_const.mul hsq).mul contDiffAt_const).sub (hQ.mul
      (contDiffAt_const.sub (((contDiffAt_const.mul contDiffAt_fst).mul hrk).mul
        contDiffAt_const))))).contDiffWithinAt

theorem contDiffOn_vRemSc (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hr1 : r₀ ≤ 1 / 4) : ContDiffOn ℝ 1 (vRemSc U) (scDom r₀) :=
  (contDiffOn_vRemSc_smooth hD hr1).of_le (by simp)

theorem two_m_div_eucR_inv_smul {μ : ℝ} (hμ : 0 < μ) {z : Fin 3 → ℝ} (hz : z ≠ 0) (m : ℝ) :
    2 * m / eucR (μ⁻¹ • z) = 2 * μ * √(sqR (kelvin z)) * m := by
  have hz' : eucR z ≠ 0 := (eucR_pos_iff.2 hz).ne'
  rw [eucR_smul, abs_inv, abs_of_pos hμ, sqrt_sqR_kelvin]
  field_simp

/-- **Dilated representation of `V⁻¹`**: `V⁻¹ - (1 + 2m/|y|) = μ² Q` at `y = μ⁻¹ z`. -/
theorem rep_vinv (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r₀)
    {μ : ℝ} (hμ : 0 < μ) {z : Fin 3 → ℝ} (hq : (μ, z) ∈ scDom r₀) :
    (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) (μ⁻¹ • z))⁻¹ -
      (1 + 2 * evalX U.1 0 / eucR (μ⁻¹ • z)) = μ ^ 2 * qSc U (μ, z) := by
  have hz := scDom_ne_zero hD.pos hq
  rw [ernstVf_scale hμ, vSc_inv_eq hD hq, two_m_div_eucR_inv_smul hμ hz]
  ring

/-- **Dilated representation of `V`**: `V - (1 - 2m/|y|) = μ² W` at `y = μ⁻¹ z`. -/
theorem rep_v (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r₀)
    {μ : ℝ} (hμ : 0 < μ) {z : Fin 3 → ℝ} (hq : (μ, z) ∈ scDom r₀) :
    ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) (μ⁻¹ • z) -
      (1 - 2 * evalX U.1 0 / eucR (μ⁻¹ • z)) = μ ^ 2 * vRemSc U (μ, z) := by
  have hz := scDom_ne_zero hD.pos hq
  rw [ernstVf_scale hμ, two_m_div_eucR_inv_smul hμ hz, vRemSc]
  have hv0 : vSc (evalX U.1) (evalX U.2) (μ, z) ≠ 0 := (ernstV_pos _ _).ne'
  have h1 : vSc (evalX U.1) (evalX U.2) (μ, z) *
      (1 + 2 * μ * √(sqR (kelvin z)) * evalX U.1 0 + μ ^ 2 * qSc U (μ, z)) = 1 := by
    have := vSc_inv_eq hD hq
    simp only at this
    rw [← this, mul_inv_cancel₀ hv0]
  have ha2 : √(sqR (kelvin z)) ^ 2 = sqR (kelvin z) := Real.sq_sqrt (sqR_nonneg' _)
  simp only
  linear_combination (1 - 2 * μ * √(sqR (kelvin z)) * evalX U.1 0) * h1 +
    4 * μ ^ 2 * vSc (evalX U.1) (evalX U.2) (μ, z) * evalX U.1 0 ^ 2 * ha2

/-- **Dilated representation of the orbit metric**: `γ - I = μ² Σ G Σ` at `y = μ⁻¹ z`. -/
theorem rep_gamma (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r₀)
    (hr1 : r₀ ≤ 1 / 4) {μ : ℝ} (hμ : 0 < μ) {z : Fin 3 → ℝ} (hq : (μ, z) ∈ scDom r₀)
    (i j : Fin 3) :
    kelvinMetric (gEv U) (μ⁻¹ • z) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j =
      μ ^ 2 * gamRemSc U (μ, z) i j := by
  have h := congrFun (congrFun (gamSc_sub_one hD hr1 hq) i) j
  rw [kelvinMetric_scale hμ.ne']
  simpa [Matrix.sub_apply, Matrix.smul_apply] using h

/-- **Dilated representation of the rest-space metric**:
`V⁻¹ γ - (1 + 2m/|y|) I = μ² H` at `y = μ⁻¹ z`. -/
theorem rep_rest (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r₀)
    (hr1 : r₀ ≤ 1 / 4) {μ : ℝ} (hμ : 0 < μ) {z : Fin 3 → ℝ} (hq : (μ, z) ∈ scDom r₀)
    (i j : Fin 3) :
    (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) (μ⁻¹ • z))⁻¹ *
        kelvinMetric (gEv U) (μ⁻¹ • z) i j -
      (1 + 2 * evalX U.1 0 / eucR (μ⁻¹ • z)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j =
      μ ^ 2 * hSc U (μ, z) i j := by
  have h1 := rep_vinv hD hμ hq
  have h2 := rep_gamma hD hr1 hμ hq i j
  rw [hSc, ← ernstVf_scale (uM := evalX U.1) (uJ := evalX U.2) hμ z]
  linear_combination (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) (μ⁻¹ • z))⁻¹ * h2 +
    (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * h1

end ScaledSmooth

/-! ### Decay rates and the ADM mass of the undilated end -/

section ADMMass

/-- Transport of a dilated scaled representation to the undilated end, with decay. -/
theorem undil_decay {f : (Fin 3 → ℝ) → ℝ} {H : ℝ × (Fin 3 → ℝ) → ℝ} {r₀ ρ : ℝ} (hr : 0 < r₀)
    (hρ : 0 < ρ) (p : ℕ) (hH : ContDiffOn ℝ 1 H (scDom r₀))
    (hf : ∀ μ : ℝ, 0 < μ → ∀ z, (μ, z) ∈ scDom r₀ → f (μ⁻¹ • z) = μ ^ p * H (μ, z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 2 / (ρ * r₀) < eucR y →
      ContDiffAt ℝ 1 (fun w => f (ρ • w)) y ∧ |f (ρ • y)| ≤ C / eucR y ^ p ∧
        ‖fderiv ℝ (fun w => f (ρ • w)) y‖ ≤ C / eucR y ^ (p + 1) := by
  obtain ⟨hH', hf'⟩ := scaled_rep_smul hρ p hH hf
  exact decay_of_scaled (f := fun w => f (ρ • w)) (mul_pos hρ hr) p hH' hf'

theorem norm_ofLp_le (y : E3) : ‖WithLp.ofLp y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => ?_
  exact PiLp.norm_apply_le y i

theorem norm_ofLpL_le : ‖ofLpL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [ofLpL_apply, one_mul]; exact norm_ofLp_le y

/-- Functions of the Cartesian coordinates as functions on `E3`. -/
theorem e3_transfer {f : (Fin 3 → ℝ) → ℝ} {y : E3} (hf : ContDiffAt ℝ 1 f (WithLp.ofLp y)) :
    ContDiffAt ℝ 1 (fun w : E3 => f (WithLp.ofLp w)) y ∧
      ‖fderiv ℝ (fun w : E3 => f (WithLp.ofLp w)) y‖ ≤ ‖fderiv ℝ f (WithLp.ofLp y)‖ := by
  have hd : HasFDerivAt (fun w : E3 => f (WithLp.ofLp w))
      ((fderiv ℝ f (WithLp.ofLp y)).comp ofLpL) y :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt.comp y ofLpL.hasFDerivAt
  refine ⟨hf.comp y ofLpL.contDiff.contDiffAt, ?_⟩
  rw [hd.fderiv]
  calc ‖(fderiv ℝ f (WithLp.ofLp y)).comp ofLpL‖ ≤ ‖fderiv ℝ f (WithLp.ofLp y)‖ * ‖ofLpL‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f (WithLp.ofLp y)‖ * 1 := by gcongr; exact norm_ofLpL_le
    _ = _ := mul_one _

/-- **The rest-space metric** `k = Ṽ⁻¹ γ̃` of the undilated end (on `E3`): the metric measuring
lengths in the local rest spaces of the stationary observers. -/
noncomputable def restMetric (ρ : ℝ) (U : Pot2) (i j : Fin 3) (y : E3) : ℝ :=
  (undilV ρ U (WithLp.ofLp y))⁻¹ * undilGamma ρ U (WithLp.ofLp y) i j

/-- The deviation `h = k - (1 + 2M₀/|ỹ|) I` of the rest-space metric. -/
noncomputable def restRem (ρ : ℝ) (U : Pot2) (M₀ : ℝ) (i j : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  (undilV ρ U y)⁻¹ * undilGamma ρ U y i j -
    (1 + 2 * M₀ / eucR y) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j

theorem two_mass_div_eucR_smul {ρ : ℝ} (hρ : 0 < ρ) (M₀ : ℝ) (y : Fin 3 → ℝ) :
    2 * (ρ * M₀) / eucR (ρ • y) = 2 * M₀ / eucR y := by
  rw [eucR_smul, abs_of_pos hρ, show 2 * (ρ * M₀) = ρ * (2 * M₀) by ring,
    mul_div_mul_left _ _ hρ.ne']

/-- **Entrywise asymptotics of the stationary metric** in terms of `t = 1/r ≤ 1`: if
`V = 1 - 2M₀ t + O(t²)`, `V⁻¹ γ = (1 + 2M₀ t) I + O(t²)` and `α = O(t²)`, then
`-V (dt + α)² + V⁻¹ γ - η₄ = O(t)`. -/
theorem abs_stationaryMetric4D_sub_eta4_le {V M₀ t CV Ch K : ℝ} {a : Fin 3 → ℝ}
    {γ : Matrix (Fin 3) (Fin 3) ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hCV : 0 ≤ CV) (hCh : 0 ≤ Ch)
    (hK : 0 ≤ K) (hV : |V - (1 - 2 * M₀ * t)| ≤ CV * t ^ 2)
    (hh : ∀ i j, |V⁻¹ * γ i j - (1 + 2 * M₀ * t) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ Ch * t ^ 2)
    (ha : ∀ i, |a i| ≤ K * t ^ 2) (μ ν : Fin 4) :
    |stationaryMetric4D V a γ μ ν - eta4 μ ν| ≤
      (CV + Ch + 2 * |M₀| + (1 + 2 * |M₀| + CV) * (K + K ^ 2)) * t := by
  set B := 1 + 2 * |M₀| + CV with hB
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hM : |2 * M₀ * t| = 2 * |M₀| * t := by
    rw [abs_mul, abs_mul, abs_of_pos ht0]; norm_num
  have hVB : |V| ≤ B := by
    have h1 : |V| ≤ |V - (1 - 2 * M₀ * t)| + |1 - 2 * M₀ * t| := by
      simpa using abs_add_le (V - (1 - 2 * M₀ * t)) (1 - 2 * M₀ * t)
    have h2 : |1 - 2 * M₀ * t| ≤ 1 + 2 * |M₀| * t := by
      have := abs_sub (1 : ℝ) (2 * M₀ * t); rw [hM, abs_one] at this; exact this
    nlinarith [abs_nonneg M₀]
  have hB0 : 0 ≤ B := by positivity
  have hshift : ∀ i, |V * a i| ≤ B * K * t := fun i => by
    rw [abs_mul]
    calc |V| * |a i| ≤ B * (K * t ^ 2) := mul_le_mul hVB (ha i) (abs_nonneg _) hB0
      _ ≤ B * K * t := by nlinarith [mul_nonneg hB0 hK]
  have hfin : 0 ≤ (1 + 2 * |M₀| + CV) * (K + K ^ 2) := by positivity
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp only [stationaryMetric4D_zero_zero, eta4, blk4_zero_zero]
    have h1 : |-V - -1| ≤ |V - (1 - 2 * M₀ * t)| + |2 * M₀ * t| := by
      have := abs_add_le (-(V - (1 - 2 * M₀ * t))) (2 * M₀ * t)
      rw [abs_neg] at this
      calc |-V - -1| = |-(V - (1 - 2 * M₀ * t)) + 2 * M₀ * t| := by ring_nf
        _ ≤ _ := this
    rw [hM] at h1
    nlinarith [abs_nonneg M₀]
  · simp only [stationaryMetric4D_zero_succ, eta4, blk4_zero_succ, Pi.zero_apply, sub_zero,
      neg_mul, abs_neg]
    have := hshift j
    nlinarith [abs_nonneg M₀, mul_nonneg (mul_nonneg hB0 hK) ht0.le,
      mul_nonneg (mul_nonneg hB0 (sq_nonneg K)) ht0.le]
  · simp only [stationaryMetric4D_succ_zero, eta4, blk4_succ_zero, Pi.zero_apply, sub_zero,
      neg_mul, abs_neg]
    have := hshift i
    nlinarith [abs_nonneg M₀, mul_nonneg (mul_nonneg hB0 hK) ht0.le,
      mul_nonneg (mul_nonneg hB0 (sq_nonneg K)) ht0.le]
  · simp only [stationaryMetric4D_succ_succ, eta4, blk4_succ_succ]
    have hδ : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have hq : |V * a i * a j| ≤ B * K ^ 2 * t := by
      rw [abs_mul, abs_mul]
      calc |V| * |a i| * |a j| ≤ B * (K * t ^ 2) * (K * t ^ 2) :=
            mul_le_mul (mul_le_mul hVB (ha i) (abs_nonneg _) hB0) (ha j) (abs_nonneg _)
              (by positivity)
        _ ≤ B * K ^ 2 * t := by
            have ht4 : t ^ 4 ≤ t := by nlinarith [pow_le_one₀ ht0.le ht1 (n := 3)]
            nlinarith [mul_nonneg hB0 (sq_nonneg K)]
    have hm : |2 * M₀ * t * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 2 * |M₀| * t := by
      rw [abs_mul, hM]; exact mul_le_of_le_one_right (by positivity) hδ
    have e : V⁻¹ * γ i j - V * a i * a j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j =
        (V⁻¹ * γ i j - (1 + 2 * M₀ * t) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) +
          2 * M₀ * t * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - V * a i * a j := by ring
    rw [e]
    have h1 := abs_sub (V⁻¹ * γ i j - (1 + 2 * M₀ * t) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      2 * M₀ * t * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) (V * a i * a j)
    have h2 := abs_add_le (V⁻¹ * γ i j - (1 + 2 * M₀ * t) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (2 * M₀ * t * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    have h3 := hh i j
    nlinarith [abs_nonneg M₀, mul_nonneg (mul_nonneg hB0 hK) ht0.le]

/-- **The ADM mass of the constructed vacuum end is exactly `M₀`.** For every STF pair `(M, J)` of
factorial class with `J₀ = 0` and `M₀ = M₀ • 1`, the four-dimensional vacuum end of
`prescribed_moments_4d_vacuum_exact` (exact undilated moments `(Mₙ, Jₙ)`, Ricci flat, Lorentzian,
paper twist sign) satisfies, beyond a radius `R` and with one constant `C`:

* `|Ṽ - (1 - 2M₀/|ỹ|)| ≤ C |ỹ|⁻²`, `|Ṽ⁻¹ - (1 + 2M₀/|ỹ|)| ≤ C |ỹ|⁻²`, `|γ̃ᵢⱼ - δᵢⱼ| ≤ C |ỹ|⁻²`;
* the rest-space metric is `k = Ṽ⁻¹ γ̃ = (1 + 2M₀/|ỹ|) δ + h` with `|h| ≤ C |ỹ|⁻²` and
  `‖∂h‖ ≤ C |ỹ|⁻³`, `h` of class `C¹`;
* `|g̃₄ - η₄| ≤ C |ỹ|⁻¹` entrywise;
* **the ADM flux** `(16π)⁻¹ ∮_{|ỹ|=R} (∂ⱼ kᵢⱼ - ∂ᵢ kⱼⱼ) nⁱ dA` of `k` tends to `M₀` exactly. -/
theorem constructed_end_adm_mass_eq_M0 {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 = 0)
    {M₀ : ℝ} (hM0 : M 0 = M₀ • unitTensor0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.1))) = M n) ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.2))) = J n) ∧
      ∃ Rext C : ℝ, 0 < Rext ∧ 0 ≤ C ∧ ∃ αt : E3 → E3 →L[ℝ] ℝ,
        ContDiffOn ℝ 3 αt (exterior Rext) ∧
        (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
          (∀ μ ν, ricci (undilMetric4 ρ U αt) (fun q => (undilMetric4 ρ U αt q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (undilMetric4 ρ U αt p) ∧
          ∀ μ ν, |undilMetric4 ρ U αt p μ ν - eta4 μ ν| ≤ C / eucR (spat p)) ∧
        (∀ y ∈ exterior Rext, ∀ u v,
          fderiv ℝ αt y u v - fderiv ℝ αt y v u = undilTwistPaper ρ U y u v) ∧
        (∀ y : Fin 3 → ℝ, Rext < eucR y →
          |undilV ρ U y - (1 - 2 * M₀ / eucR y)| ≤ C / eucR y ^ 2 ∧
          |(undilV ρ U y)⁻¹ - (1 + 2 * M₀ / eucR y)| ≤ C / eucR y ^ 2 ∧
          ∀ i j, |undilGamma ρ U y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C / eucR y ^ 2 ∧
            ContDiffAt ℝ 1 (restRem ρ U M₀ i j) y ∧ |restRem ρ U M₀ i j y| ≤ C / eucR y ^ 2 ∧
            ‖fderiv ℝ (restRem ρ U M₀ i j) y‖ ≤ C / eucR y ^ 3) ∧
        Tendsto (admFlux (restMetric ρ U)) atTop (𝓝 M₀) := by
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, R₁, K, hR₁, hK, αt, hαt, hpt, hαp, -, -, -⟩ :=
    prescribed_moments_4d_vacuum_exact hM hJ hFM hFJ hJ0
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  have hD := compactData_U hU hr0 hr1 hnear
  -- the dilated mass `m = ρ M₀`
  have hm : evalX U.1 0 = ρ * M₀ := by
    have h0 := undilPot_zero_of_exact (u := undilPot ρ (evalX U.1)) (c := M₀)
      (by rw [hjM 0, hM0])
    rw [undilPot, smul_zero] at h0
    field_simp at h0
    linarith
  set V := ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) with hVdef
  set γ := kelvinMetric (gEv U) with hγdef
  -- the four decay estimates on the undilated end
  obtain ⟨C₁, hC₁, hd₁⟩ := undil_decay (f := fun y => V y - (1 - 2 * evalX U.1 0 / eucR y))
    hr0 hρ 2 (contDiffOn_vRemSc hD hr1) fun μ hμ z hq => rep_v hD hμ hq
  obtain ⟨C₂, hC₂, hd₂⟩ := undil_decay (f := fun y => (V y)⁻¹ - (1 + 2 * evalX U.1 0 / eucR y))
    hr0 hρ 2 (contDiffOn_qSc hD hr1) fun μ hμ z hq => rep_vinv hD hμ hq
  have hd₃ : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 2 / (ρ * r₀) < eucR y →
      ContDiffAt ℝ 1 (fun w => γ (ρ • w) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y ∧
      |γ (ρ • y) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C / eucR y ^ 2 ∧
      ‖fderiv ℝ (fun w => γ (ρ • w) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y‖ ≤
        C / eucR y ^ (2 + 1) := fun i j =>
    undil_decay (f := fun y => γ y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) hr0 hρ 2
      (contDiffOn_gamRemSc hD hr1 i j) fun μ hμ z hq => rep_gamma hD hr1 hμ hq i j
  have hd₄ : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 2 / (ρ * r₀) < eucR y →
      ContDiffAt ℝ 1 (fun w => (V (ρ • w))⁻¹ * γ (ρ • w) i j -
        (1 + 2 * evalX U.1 0 / eucR (ρ • w)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y ∧
      |(V (ρ • y))⁻¹ * γ (ρ • y) i j -
        (1 + 2 * evalX U.1 0 / eucR (ρ • y)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤
          C / eucR y ^ 2 ∧
      ‖fderiv ℝ (fun w => (V (ρ • w))⁻¹ * γ (ρ • w) i j -
        (1 + 2 * evalX U.1 0 / eucR (ρ • w)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y‖ ≤
          C / eucR y ^ (2 + 1) := fun i j =>
    undil_decay (f := fun y => (V y)⁻¹ * γ y i j -
        (1 + 2 * evalX U.1 0 / eucR y) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) hr0 hρ 2
      (contDiffOn_hSc hD hr1 i j) fun μ hμ z hq => rep_rest hD hr1 hμ hq i j
  choose C₃ hC₃ hd₃' using hd₃
  choose C₄ hC₄ hd₄' using hd₄
  set C₃' := ∑ i, ∑ j, C₃ i j with hC₃'def
  set C₄' := ∑ i, ∑ j, C₄ i j with hC₄'def
  have hC₃le : ∀ i j, C₃ i j ≤ C₃' := fun i j =>
    (Finset.single_le_sum (f := fun j => C₃ i j) (fun j _ => hC₃ i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C₃ i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hC₃ i j) (Finset.mem_univ i))
  have hC₄le : ∀ i j, C₄ i j ≤ C₄' := fun i j =>
    (Finset.single_le_sum (f := fun j => C₄ i j) (fun j _ => hC₄ i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C₄ i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hC₄ i j) (Finset.mem_univ i))
  have hC₃'0 : 0 ≤ C₃' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC₃ i j
  have hC₄'0 : 0 ≤ C₄' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC₄ i j
  -- identification with the undilated fields
  have hVeq : ∀ y, undilV ρ U y = V (ρ • y) := fun y => undilV_eq U hρ y
  have hγeq : ∀ y, undilGamma ρ U y = γ (ρ • y) := fun y => undilGamma_eq U hρ y
  have hmass : ∀ y : Fin 3 → ℝ, 2 * evalX U.1 0 / eucR (ρ • y) = 2 * M₀ / eucR y := fun y => by
    rw [hm, two_mass_div_eucR_smul hρ]
  have hrest : ∀ i j, restRem ρ U M₀ i j = fun w => (V (ρ • w))⁻¹ * γ (ρ • w) i j -
      (1 + 2 * evalX U.1 0 / eucR (ρ • w)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    funext w; simp only [restRem, hVeq, hγeq, hmass]
  -- the radius and the constant
  set R := max R₁ (max (2 / (ρ * r₀)) 1) with hRdef
  have hRR₁ : R₁ ≤ R := le_max_left _ _
  have hR2 : 2 / (ρ * r₀) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR1 : 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  set Cd := max (max C₁ C₂) (max C₃' C₄') with hCddef
  have hCd0 : 0 ≤ Cd := le_max_of_le_left (le_max_of_le_left hC₁)
  set C := Cd + Cd + 2 * |M₀| + (1 + 2 * |M₀| + Cd) * (K + K ^ 2) with hCdef
  have hCdC : Cd ≤ C := by
    have : 0 ≤ (1 + 2 * |M₀| + Cd) * (K + K ^ 2) := by positivity
    nlinarith [abs_nonneg M₀]
  have hC0 : 0 ≤ C := hCd0.trans hCdC
  -- the three-dimensional decay estimates
  have h3 : ∀ y : Fin 3 → ℝ, R < eucR y →
      |undilV ρ U y - (1 - 2 * M₀ / eucR y)| ≤ Cd / eucR y ^ 2 ∧
      |(undilV ρ U y)⁻¹ - (1 + 2 * M₀ / eucR y)| ≤ Cd / eucR y ^ 2 ∧
      ∀ i j, |undilGamma ρ U y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ Cd / eucR y ^ 2 ∧
        ContDiffAt ℝ 1 (restRem ρ U M₀ i j) y ∧ |restRem ρ U M₀ i j y| ≤ Cd / eucR y ^ 2 ∧
        ‖fderiv ℝ (restRem ρ U M₀ i j) y‖ ≤ Cd / eucR y ^ 3 := by
    intro y hy
    have hy2 : 2 / (ρ * r₀) < eucR y := hR2.trans_lt hy
    have hy0 : 0 < eucR y := lt_of_le_of_lt (by positivity) hy2
    have hle2 : ∀ c, c ≤ Cd → c / eucR y ^ 2 ≤ Cd / eucR y ^ 2 := fun c hc =>
      div_le_div_of_nonneg_right hc (by positivity)
    have hle3 : ∀ c, c ≤ Cd → c / eucR y ^ 3 ≤ Cd / eucR y ^ 3 := fun c hc =>
      div_le_div_of_nonneg_right hc (by positivity)
    obtain ⟨-, h1, -⟩ := hd₁ y hy2
    obtain ⟨-, h2, -⟩ := hd₂ y hy2
    simp only [hmass] at h1 h2
    refine ⟨by rw [hVeq]; exact h1.trans (hle2 _ (le_max_of_le_left (le_max_left _ _))),
      by rw [hVeq]; exact h2.trans (hle2 _ (le_max_of_le_left (le_max_right _ _))),
      fun i j => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hγeq]
      exact (hd₃' i j y hy2).2.1.trans (hle2 _ ((hC₃le i j).trans
        (le_max_of_le_right (le_max_left _ _))))
    · rw [hrest]; exact (hd₄' i j y hy2).1
    · rw [hrest]
      exact (hd₄' i j y hy2).2.1.trans (hle2 _ ((hC₄le i j).trans
        (le_max_of_le_right (le_max_right _ _))))
    · rw [hrest]
      exact (hd₄' i j y hy2).2.2.trans (hle3 _ ((hC₄le i j).trans
        (le_max_of_le_right (le_max_right _ _))))
  refine ⟨ρ, hρ, U, hU, hjM, hjJ, R, C, by linarith, hC0, αt,
    hαt.mono fun y hy => hRR₁.trans_lt hy, fun p hp => ?_, fun y hy => (hαp y (hRR₁.trans_lt hy)).1,
    fun y hy => ?_, ?_⟩
  · -- the four-dimensional statements
    obtain ⟨hric, -, hL, -⟩ := hpt p (hRR₁.trans_lt hp)
    refine ⟨hric, hL, fun μ ν => ?_⟩
    have hr : 1 ≤ eucR (spat p) := hR1.trans hp.le
    have hr0' : 0 < eucR (spat p) := by linarith
    obtain ⟨hV1, -, hrest3⟩ := h3 (spat p) hp
    have ha : ∀ i, |shiftComp αt (spat p) i| ≤ K * (eucR (spat p))⁻¹ ^ 2 := fun i => by
      have h := (hαp _ (toLp_mem_exterior (hRR₁.trans_lt hp))).2.2
      rw [norm_toLp_eq_eucR] at h
      rw [inv_pow, ← div_eq_mul_inv]
      exact (norm_shiftComp_le _ i).trans h
    have key := abs_stationaryMetric4D_sub_eta4_le (V := undilV ρ U (spat p)) (M₀ := M₀)
      (a := shiftComp αt (spat p)) (γ := undilGamma ρ U (spat p)) (t := (eucR (spat p))⁻¹)
      (inv_pos.2 hr0') (inv_le_one_of_one_le₀ hr) hCd0 hCd0 hK
      (by simpa only [div_eq_mul_inv, inv_pow] using hV1)
      (fun i j => by simpa only [restRem, div_eq_mul_inv, inv_pow] using (hrest3 i j).2.2.1)
      ha μ ν
    calc |undilMetric4 ρ U αt p μ ν - eta4 μ ν|
        ≤ (Cd + Cd + 2 * |M₀| + (1 + 2 * |M₀| + Cd) * (K + K ^ 2)) * (eucR (spat p))⁻¹ := key
      _ = C / eucR (spat p) := by rw [hCdef, div_eq_mul_inv]
  · obtain ⟨h1, h2, h3'⟩ := h3 y hy
    have hy0 : 0 < eucR y := by linarith [hR1.trans hy.le]
    have hle2 : Cd / eucR y ^ 2 ≤ C / eucR y ^ 2 :=
      div_le_div_of_nonneg_right hCdC (by positivity)
    have hle3 : Cd / eucR y ^ 3 ≤ C / eucR y ^ 3 :=
      div_le_div_of_nonneg_right hCdC (by positivity)
    exact ⟨h1.trans hle2, h2.trans hle2, fun i j => ⟨(h3' i j).1.trans hle2, (h3' i j).2.1,
      (h3' i j).2.2.1.trans hle2, (h3' i j).2.2.2.trans hle3⟩⟩
  · -- the ADM flux
    refine adm_flux_limit (h := fun i j y => restRem ρ U M₀ i j (WithLp.ofLp y)) (R₀ := R)
      (C := Cd) (by linarith) (fun i j y hy => ?_) (fun i j y hy => ?_) (fun i j y hy => ?_)
    · simp only [restMetric, restRem, norm_eq_eucR_ofLp, Matrix.one_apply]; ring
    · have hy' : R < eucR (WithLp.ofLp y) := by rw [← norm_eq_eucR_ofLp]; exact hy
      exact (e3_transfer ((h3 _ hy').2.2 i j).2.1).1.contDiffWithinAt
    · have hy' : R < eucR (WithLp.ofLp y) := by rw [← norm_eq_eucR_ofLp]; exact hy
      rw [norm_eq_eucR_ofLp]
      exact (e3_transfer ((h3 _ hy').2.2 i j).2.1).2.trans ((h3 _ hy').2.2 i j).2.2.2

end ADMMass

end StationaryEnds
