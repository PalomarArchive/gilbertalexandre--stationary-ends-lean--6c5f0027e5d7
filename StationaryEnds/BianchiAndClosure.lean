module

public import StationaryEnds.ConformalCurvature
public import StationaryEnds.EvaluatedEinsteinErnst
public import StationaryEnds.OrbitEquations

/-!
# Proposition 8: radial closure and the three-dimensional Ricci–Ernst equation

* `MetricC3.jacobi_eq_KopR`, `MetricC3.KopR_ricci_radial`: in the radial gauge `g x = x` of a
  `C³` metric on `ℝ³`, vanishing of the Weyl tensor gives `g R(·, X) X = 𝒦_g(Ric_g)
  = -½ (W + E W) + ¼ W g⁻¹ W`.
* `MetricC3.ricci_phys`, `MetricC3.covLap_phys_rad_mul`: the two equations of `eq:transform` for
  `γ = s⁻² g`.
* `KopR_ricci_gEv_sub_ernstStress`: `𝒦(Ric_γ - T) = 0` for the evaluated solution.
* `radial_closure_residual`: a residual with `𝒦(D) = 0` and `γ`-divergence-free trace reversal,
  bounded along rays, vanishes (closure along the rays).
* `stressT_ernstY`, `covDiv_residualEv`: `T = 2 ⟨dY, dY⟩_{2,1}` for `Y = (r u_M, r u_J, √d/2)`, and
  the contracted Bianchi identity minus the conservation law.
* `ricci_gEv_eq_ernstStress`, `prescribed_moments_ricci_ernst`: `Ric_γ = T` on the punctured cube.
-/
@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix XSpace

section RadialCurvature

variable {n : ℕ}

theorem curvMat_antisymm (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (i j : Fin n) : curvMat Γ dΓ j i = -curvMat Γ dΓ i j := by
  simp only [curvMat]; abel

/-- **The radial Jacobi operator in dimension three**: at a point of the radial gauge
`g x = x`, `g R(·, X) X = 𝒦_g(Ric_g)`, by vanishing of the Weyl tensor. -/
theorem MetricC3.jacobi_eq_KopR {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (h : MetricC3 g gi x) (hgx : g x *ᵥ x = x) :
    g x * jacobiEnd g gi x =
      KopR (x ⬝ᵥ x) x (g x) (gi x) (Matrix.of fun l j => ricci g gi l j x) := by
  have hN := h.metricNear
  have hGH : g x * gi x = 1 := hN.inv.self_of_nhds
  have hHG : gi x * g x = 1 := hN.inv_mul
  have hG : (g x)ᵀ = g x := hN.symm_at
  have hH : (gi x)ᵀ = gi x := hN.inv_symm
  have hHx : gi x *ᵥ x = x := by
    calc gi x *ᵥ x = gi x *ᵥ (g x *ᵥ x) := by rw [hgx]
      _ = x := by rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]
  set G := g x with hGdef
  set H := gi x with hHdef
  set F := curvMat (chrArr g gi x) (dchrArr g gi x) with hFdef
  set A : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun k l i j => (F i j * H) k l with hA
  have hFH : ∀ i j, (F i j * H)ᵀ = -(F i j * H) := fun i j => by
    have hp : G * F i j + (F i j)ᵀ * G = 0 := h.pair_antisymm i j
    have hT : (F i j)ᵀ = -(G * F i j * H) := by
      calc (F i j)ᵀ = (F i j)ᵀ * G * H := by rw [Matrix.mul_assoc, hGH, Matrix.mul_one]
        _ = -(G * F i j) * H := by rw [eq_neg_of_add_eq_zero_right hp]
        _ = -(G * F i j * H) := by rw [Matrix.neg_mul]
    rw [Matrix.transpose_mul, hT, hH, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHG,
      Matrix.one_mul]
  have h1 : ∀ k l i j, A l k i j = -A k l i j := fun k l i j => by
    have := congrFun (congrFun (hFH i j) k) l
    simpa [hA] using this
  have h2 : ∀ k l i j, A k l j i = -A k l i j := fun k l i j => by
    simp only [hA, hFdef, curvMat_antisymm _ _ i j, Matrix.neg_mul, Matrix.neg_apply]
  -- the curvature in terms of `A`
  have hRA : ∀ k l v j, riemann g gi k l v j x = ∑ b, A k b v j * G b l := fun k l v j => by
    rw [riemann_eq_riemAt, riemAt_eq_curvMat]
    have e : F v j = F v j * H * G := by rw [Matrix.mul_assoc, hHG, Matrix.mul_one]
    calc F v j k l = (F v j * H * G) k l := by rw [← e]
      _ = _ := by simp only [Matrix.mul_apply, hA]
  have hJk : ∀ k v, jacobiEnd g gi x k v = ∑ j, ∑ b, x j * x b * A k b v j := fun k v => by
    simp only [jacobiEnd, Matrix.of_apply, hRA]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb : ∀ b, ∑ l, G b l * x l = x b := fun b => by
      have := congrFun hgx b; simpa [Matrix.mulVec, dotProduct] using this
    calc ∑ l, x j * x l * ∑ b, A k b v j * G b l
        = ∑ b, x j * A k b v j * ∑ l, G b l * x l := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ b, x j * x b * A k b v j := Finset.sum_congr rfl fun b _ => by rw [hb]; ring
  set Ric : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun l j => ricci g gi l j x with hRic
  have hRs : Ricᵀ = Ric := by
    ext l j; simp only [hRic, Matrix.transpose_apply, Matrix.of_apply, h.ricci_symm j l]
  have hmix : ∀ l j, mixRic A l j = (H * Ric) l j := fun l j => by
    simp only [mixRic, hA, Matrix.mul_apply, hRic, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [symm_apply_of_transpose hH l b, mul_comm, ricci_eq_ricAt, ricAt, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [riemAt_eq_curvMat]
  set R := (H * Ric).trace with hR
  set P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun l j => mixSchouten A l j with hPdef
  have hP : P = H * Ric - (R / 4) • 1 := by
    have hsc : mixScal A = R := by
      simp only [mixScal, hmix, hR, Matrix.trace, Matrix.diag]
    ext l j
    simp only [hPdef, Matrix.of_apply, mixSchouten, hmix, hsc, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hW : ∀ k l i j, A k l i j = (if k = i then P l j else 0) + (if l = j then P k i else 0) -
      (if k = j then P l i else 0) - (if l = i then P k j else 0) := weyl3_mixed A h1 h2
  have hJ : jacobiEnd g gi x = (x ⬝ᵥ (P *ᵥ x)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (x ⬝ᵥ x) • P - vecMulVec x (Pᵀ *ᵥ x) - vecMulVec (P *ᵥ x) x := by
    ext k v
    rw [hJk]
    simp only [hW]
    fin_cases k <;> fin_cases v <;>
      simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct, vecMulVec_apply] <;>
      ring
  have e1 : Pᵀ *ᵥ x = Ric *ᵥ x - (R / 4) • x := by
    rw [hP, Matrix.transpose_sub, Matrix.transpose_mul, hRs, hH, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hHx, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have e2 : G *ᵥ (P *ᵥ x) = Ric *ᵥ x - (R / 4) • x := by
    rw [hP, Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hGH, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, hgx]
  have hxH : x ᵥ* H = x := by rw [← hH, Matrix.vecMul_transpose, hHx]
  have e3 : x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (Ric *ᵥ x) - (R / 4) * (x ⬝ᵥ x) := by
    rw [hP, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, Matrix.dotProduct_mulVec, hxH, dotProduct_smul, smul_eq_mul]
  have e4 : G * P = Ric - (R / 4) • G := by
    rw [hP, Matrix.mul_sub, ← Matrix.mul_assoc, hGH, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one]
  have hexp : G * jacobiEnd g gi x = (x ⬝ᵥ (P *ᵥ x)) • G + (x ⬝ᵥ x) • (G * P) -
      vecMulVec (G *ᵥ x) (Pᵀ *ᵥ x) - vecMulVec (G *ᵥ (P *ᵥ x)) x := by
    rw [hJ]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, mul_vecMulVec]
  rw [hexp, e1, e2, e3, e4, hgx]
  ext a b
  simp only [KopR, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hR]
  ring

end RadialCurvature

section PhysicalMetric

variable {n : ℕ}

theorem MetricC3.radialGaugeNear {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : MetricC3 g gi x) (hgauge : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y) : RadialGaugeNear g gi x where
  smooth a b := (h.smooth a b).of_le (by norm_num)
  diffInv a b := (h.smoothInv a b).differentiableAt (by norm_num)
  inv := h.inv
  symm := h.symm
  gauge := hgauge

/-- **`𝒦_g(Ric_g) = -½ (W + E W) + ¼ W g⁻¹ W`** (eq. `jacobi`) in the radial gauge on `ℝ³`. -/
theorem MetricC3.KopR_ricci_radial {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (h : MetricC3 g gi x) (hgauge : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y) :
    KopR (x ⬝ᵥ x) x (g x) (gi x) (Matrix.of fun l j => ricci g gi l j x) =
      -(1 / 2 : ℝ) • (eulerMat g x + ∑ a, x a • dMat (eulerMat g) a x) +
        (1 / 4 : ℝ) • (eulerMat g x * gi x * eulerMat g x) := by
  rw [← h.jacobi_eq_KopR hgauge.self_of_nhds, radial_jacobi_identity (h.radialGaugeNear hgauge)]

/-- **The radial Christoffel contraction** `Γᵐⱼₗ xₘ = δⱼₗ - gⱼₗ - ½ Wⱼₗ` in the gauge `g x = x`. -/
theorem MetricC3.sum_christoffel_mul_self {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (h : MetricC3 g gi x) (hgauge : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y) (j l : Fin n) :
    ∑ m, christoffel g gi m j l x * x m =
      (if j = l then 1 else 0) - g x j l - (1 / 2) * eulerMat g x j l := by
  have hN := h.metricNear
  have hgx := hgauge.self_of_nhds
  have hHx : gi x *ᵥ x = x := by
    calc gi x *ᵥ x = gi x *ᵥ (g x *ᵥ x) := by rw [hgx]
      _ = x := by rw [Matrix.mulVec_mulVec, hN.inv_mul, Matrix.one_mulVec]
  have hxH : ∀ p, ∑ m, x m * gi x m p = x p := fun p => by
    have := congrFun hHx p
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => by rw [symm_apply_of_transpose hN.inv_symm m p]; ring
  have hsymd : ∀ i a b, dMat g i x a b = dMat g i x b a := fun i a b =>
    symm_apply_of_transpose (hN.dMat_symm i) a b
  have g1 := gauge_pd hN.diff hgauge j l
  have g2 := gauge_pd hN.diff hgauge l j
  have e : ∑ m, christoffel g gi m j l x * x m = (1 / 2) * ∑ p, x p *
      (dMat g j x p l + dMat g l x p j - dMat g p x j l) := by
    simp only [christoffel, chrAt, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hxH p, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ p, x p * dMat g j x p l = (if l = j then 1 else 0) - g x l j := by
    rw [← g1]; exact Finset.sum_congr rfl fun p _ => by rw [hsymd j p l]; ring
  have e2 : ∑ p, x p * dMat g l x p j = (if j = l then 1 else 0) - g x j l := by
    rw [← g2]; exact Finset.sum_congr rfl fun p _ => by rw [hsymd l p j]; ring
  have e3 : ∑ p, x p * dMat g p x j l = eulerMat g x j l := by
    rw [eulerMat_apply]; rfl
  rw [e1, e2, e3, symm_apply_of_transpose hN.symm_at l j]
  by_cases hjl : j = l
  · subst hjl; simp; ring
  · simp [hjl, Ne.symm hjl]; ring

/-! ### The physical metric `γ = s⁻² g` -/

theorem sqR_eq_sum_mul (y : Fin 3 → ℝ) : sqR y = ∑ i, y i * y i := by
  simp only [sqR, sq]

theorem sqR_eq_dot (y : Fin 3 → ℝ) : sqR y = y ⬝ᵥ y := by
  simp only [sqR_eq_sum_mul, dotProduct]

theorem sqR_pos {y : Fin 3 → ℝ} (hy : y ≠ 0) : 0 < sqR y := by
  rw [sqR]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have hpos : 0 < y i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i))

theorem contDiff_sqR : ContDiff ℝ ⊤ sqR := by
  rw [show sqR = fun y : Fin 3 → ℝ => ∑ i, y i * y i from funext sqR_eq_sum_mul]
  exact ContDiff.sum fun i _ =>
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i)

theorem pd_sqR (y : Fin 3 → ℝ) (l : Fin 3) : pd l sqR y = 2 * y l := by
  rw [show sqR = fun y : Fin 3 → ℝ => ∑ i, y i * y i from funext sqR_eq_sum_mul,
    pd_sum _ (fun i _ => (differentiableAt_coord i y).fun_mul (differentiableAt_coord i y))]
  simp only [pd_mul (differentiableAt_coord _ y) (differentiableAt_coord _ y), pd_coord]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The conformal factor `s⁻²` of the physical metric `γ = s⁻² g`. -/
noncomputable def invSq (y : Fin 3 → ℝ) : ℝ := (sqR y ^ 2)⁻¹

theorem invSq_ne_zero {y : Fin 3 → ℝ} (hy : y ≠ 0) : invSq y ≠ 0 :=
  inv_ne_zero (pow_ne_zero 2 (sqR_pos hy).ne')

theorem contDiffAt_invSq {y : Fin 3 → ℝ} (hy : y ≠ 0) : ContDiffAt ℝ 3 invSq y :=
  ((contDiff_sqR.pow 2).contDiffAt.inv (pow_ne_zero 2 (sqR_pos hy).ne')).of_le le_top

/-- **The conformal one-form of `s⁻²`**: `φ = d log s⁻¹ = -2 x / s`. -/
theorem confPhi_invSq {y : Fin 3 → ℝ} (hy : y ≠ 0) (l : Fin 3) :
    confPhi invSq l y = -2 * y l / sqR y := by
  have hs := (sqR_pos hy).ne'
  have hne : ∀ᶠ z in 𝓝 y, sqR z ≠ 0 :=
    contDiff_sqR.continuous.continuousAt.eventually_ne hs
  have hev : (fun z => invSq z * sqR z ^ 2) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
    hne.mono fun z hz => by simp only [invSq]; field_simp
  have hcd : DifferentiableAt ℝ invSq y := (contDiffAt_invSq hy).differentiableAt (by norm_num)
  have hsd : DifferentiableAt ℝ sqR y := contDiff_sqR.contDiffAt.differentiableAt (by simp)
  have hs2 : DifferentiableAt ℝ (fun z => sqR z ^ 2) y := hsd.pow 2
  have h0 := pd_eventually_const hev l
  rw [pd_mul hcd hs2, show (fun z => sqR z ^ 2) = fun z => sqR z * sqR z from
    funext fun z => sq (sqR z), pd_mul hsd hsd, pd_sqR] at h0
  simp only [confPhi, invSq] at h0 ⊢
  field_simp at h0 ⊢
  linear_combination h0

theorem confPhi_invSq_eventually {x : Fin 3 → ℝ} (hx : x ≠ 0) (l : Fin 3) :
    confPhi invSq l =ᶠ[𝓝 x] fun y => -2 * y l / sqR y := by
  have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  exact hne.mono fun y hy => confPhi_invSq hy l

theorem pd_confPhi_invSq {x : Fin 3 → ℝ} (hx : x ≠ 0) (j l : Fin 3) :
    pd j (confPhi invSq l) x = -2 * (if l = j then 1 else 0) / sqR x +
      4 * x j * x l / sqR x ^ 2 := by
  have hs := (sqR_pos hx).ne'
  have hsd : DifferentiableAt ℝ sqR x := contDiff_sqR.contDiffAt.differentiableAt (by simp)
  have hq : DifferentiableAt ℝ (fun y => -2 * y l / sqR y) x :=
    ((contDiffAt_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) l).contDiffAt (n := ⊤)).div
      contDiff_sqR.contDiffAt hs).differentiableAt (by simp)
  have hne : ∀ᶠ y in 𝓝 x, sqR y ≠ 0 := contDiff_sqR.continuous.continuousAt.eventually_ne hs
  have hev : (fun y => -2 * y l / sqR y * sqR y) =ᶠ[𝓝 x] fun y => -2 * y l :=
    hne.mono fun y hy => by field_simp
  have h0 := pd_congr hev j
  rw [pd_mul hq hsd, pd_const_mul (differentiableAt_coord l x), pd_coord, pd_sqR] at h0
  rw [pd_congr (confPhi_invSq_eventually hx l) j]
  generalize pd j (fun y => -2 * y l / sqR y) x = P at h0 ⊢
  field_simp at h0 ⊢
  linear_combination h0

theorem eulerMat_transpose {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hd : ∀ a, (dMat g a x)ᵀ = dMat g a x) : (eulerMat g x)ᵀ = eulerMat g x := by
  simp only [eulerMat, Matrix.transpose_sum, Matrix.transpose_smul, hd]

namespace MetricC3

variable {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}

theorem inv_mulVec_self (h : MetricC3 g gi x) (hgx : g x *ᵥ x = x) : gi x *ᵥ x = x := by
  calc gi x *ᵥ x = gi x *ᵥ (g x *ᵥ x) := by rw [hgx]
    _ = x := by rw [Matrix.mulVec_mulVec, h.metricNear.inv_mul, Matrix.one_mulVec]

/-- The covariant Hessian of `log s⁻¹` in the radial gauge:
`∂ₐφ_b - Γᵐₐ_b φₘ = 4 xₐ x_b / s² - 2 gₐ_b / s - Wₐ_b / s`. -/
theorem hess_confPhi_invSq (h : MetricC3 g gi x) (hgauge : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y)
    (hx : x ≠ 0) (a b : Fin 3) :
    pd a (confPhi invSq b) x - ∑ m, christoffel g gi m a b x * confPhi invSq m x =
      4 * x a * x b / sqR x ^ 2 - 2 * g x a b / sqR x - eulerMat g x a b / sqR x := by
  have hs := (sqR_pos hx).ne'
  have hc := h.sum_christoffel_mul_self hgauge a b
  have e : ∑ m, christoffel g gi m a b x * confPhi invSq m x =
      (-2 / sqR x) * ∑ m, christoffel g gi m a b x * x m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [confPhi_invSq hx]; ring
  rw [pd_confPhi_invSq hx, e, hc]
  by_cases hab : a = b
  · subst hab; simp; field_simp; ring
  · simp [hab, Ne.symm hab]; field_simp; ring

/-- **The Ricci tensor of the physical metric** `γ = s⁻² g` in the radial gauge on `ℝ³`:
`Ric_γ = Ric_g + (W + Σ g)/s` with `W = E g`, `Σ = tr(g⁻¹ W)` (first equation of
`eq:transform`). -/
theorem ricci_phys (h : MetricC3 g gi x) (hgauge : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y) (hx : x ≠ 0)
    (l j : Fin 3) :
    ricci (confMetric invSq g) (confInv invSq gi) l j x = ricci g gi l j x +
      (eulerMat g x l j + (gi x * eulerMat g x).trace * g x l j) / sqR x := by
  have hN := h.metricNear
  have hs := (sqR_pos hx).ne'
  have hgx := hgauge.self_of_nhds
  have hHx := h.inv_mulVec_self hgx
  have hW : (eulerMat g x)ᵀ = eulerMat g x := eulerMat_transpose hN.dMat_symm
  have hHess := h.hess_confPhi_invSq hgauge hx
  have hT1 : pd j (confPhi invSq l) x - ∑ m, christoffel g gi m j l x * confPhi invSq m x -
      confPhi invSq j x * confPhi invSq l x = -(2 * g x j l + eulerMat g x j l) / sqR x := by
    rw [hHess, confPhi_invSq hx, confPhi_invSq hx]
    field_simp
    ring
  have hxHx : ∑ i, ∑ k, gi x i k * (x i * x k) = sqR x := by
    have hrow : ∀ i, ∑ k, gi x i k * x k = x i := fun i => by
      have := congrFun hHx i; simpa [Matrix.mulVec, dotProduct] using this
    rw [sqR_eq_sum_mul x]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ k, gi x i k * (x i * x k) = x i * ∑ k, gi x i k * x k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = x i * x i := by rw [hrow i]
  have hHG3 : ∑ i, ∑ k, gi x i k * g x i k = 3 := by
    have := sum_sum_mul_inv_trace hN.symm_at hN.inv_mul
    simpa using this
  have hHW : ∑ i, ∑ k, gi x i k * eulerMat g x i k = (gi x * eulerMat g x).trace := by
    rw [sum_sum_mul_eq_trace, hW]
  have hT2 : ∑ i, ∑ k, gi x i k * (pd i (confPhi invSq k) x -
      ∑ m, christoffel g gi m i k x * confPhi invSq m x) =
      (-2 - (gi x * eulerMat g x).trace) / sqR x := by
    simp only [hHess]
    have e : ∀ i k, gi x i k * (4 * x i * x k / sqR x ^ 2 - 2 * g x i k / sqR x -
        eulerMat g x i k / sqR x) = (4 / sqR x ^ 2) * (gi x i k * (x i * x k)) -
        (2 / sqR x) * (gi x i k * g x i k) - (1 / sqR x) * (gi x i k * eulerMat g x i k) :=
      fun i k => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hxHx, hHG3, hHW]
    field_simp
    ring
  have hT3 : ∑ m, confPhi invSq m x * (gi x *ᵥ fun l => confPhi invSq l x) m = 4 / sqR x := by
    have e : (fun l => confPhi invSq l x) = (-2 / sqR x) • x := by
      funext l; rw [confPhi_invSq hx]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, Matrix.mulVec_smul, hHx]
    simp only [Pi.smul_apply, smul_eq_mul, confPhi_invSq hx]
    have : ∑ m, -2 * x m / sqR x * (-2 / sqR x * x m) = (4 / sqR x ^ 2) * sqR x := by
      rw [sqR_eq_sum_mul x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [this]
    field_simp
  rw [h.ricci_conf (contDiffAt_invSq hx) (invSq_ne_zero hx), hT1, hT2, hT3,
    symm_apply_of_transpose hN.symm_at j l, symm_apply_of_transpose hW j l]
  push_cast
  field_simp
  ring

end MetricC3

end PhysicalMetric

section Closure

namespace MetricC3

variable {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}

/-- **`𝒦(Ric_γ) = ½ (W - E W) + ¼ W g⁻¹ W`** for the physical metric `γ = s⁻² g`. -/
theorem KopR_ricci_phys (h : MetricC3 g gi x) (hgauge : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y)
    (hx : x ≠ 0) :
    KopR (sqR x) x (g x) (gi x)
        (Matrix.of fun l j => ricci (confMetric invSq g) (confInv invSq gi) l j x) =
      (1 / 2 : ℝ) • (eulerMat g x - eulerMat (eulerMat g) x) +
        (1 / 4 : ℝ) • (eulerMat g x * gi x * eulerMat g x) := by
  have hN := h.metricNear
  have hs := (sqR_pos hx).ne'
  have hgx := hgauge.self_of_nhds
  have hxx : x ⬝ᵥ x = sqR x := (sqR_eq_dot x).symm
  have hWx : eulerMat g x *ᵥ x = 0 := eulerMat_mulVec_self hN.diff hgauge
  have hmat : (Matrix.of fun l j => ricci (confMetric invSq g) (confInv invSq gi) l j x) =
      (Matrix.of fun l j => ricci g gi l j x) +
        (1 / sqR x) • (eulerMat g x + (gi x * eulerMat g x).trace • g x) := by
    ext l j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      h.ricci_phys hgauge hx l j]
    field_simp
  rw [hmat, KopR_add, KopR_conformal hs hxx hgx hN.inv_mul hWx, ← hxx,
    h.KopR_ricci_radial hgauge]
  simp only [eulerMat]
  module

end MetricC3

/-! ### The residual `Ric_γ - T` of the evaluated solution -/

section Residual

/-- The Ernst stress `T = 2 (p/(sd) bb + (bv + vb)/d + s H)` of `eq:radialT`, with `p = u·u`,
`v = ½ dp`, `d = 1 + 4sp`, `H = du·du - (4s/d) v v`. -/
noncomputable def ernstStress (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  radialT (sqR x) (1 + 4 * sqR x * ernstPF uM uJ x) (ernstPF uM uJ x) x
    (fun a => pd a (ernstPF uM uJ) x / 2) (ernstHF uM uJ x)

theorem radialKF_eq_KopR (x : Fin 3 → ℝ) (g D : Matrix (Fin 3) (Fin 3) ℝ) :
    radialKF x g D = KopR (sqR x) x g g⁻¹ D := by
  simp only [radialKF, KopR, smul_eq_mul]

theorem KopR_sub (s : ℝ) (x : Fin 3 → ℝ) (g ginv D D' : Matrix (Fin 3) (Fin 3) ℝ) :
    KopR s x g ginv (D - D') = KopR s x g ginv D - KopR s x g ginv D' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ D', KopR_add, KopR_smul, neg_one_smul, ← sub_eq_add_neg]

/-- **`eq:KT` for the Ernst stress**: `𝒦(T) = Π (s g - bb) + 2 s 𝒦(H)`. -/
theorem KopR_ernstStress {uM uJ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    {g ginv : Matrix (Fin 3) (Fin 3) ℝ} (hx : x ≠ 0) (hgi : ginv *ᵥ x = x)
    (hxg : x ᵥ* ginv = x) :
    KopR (sqR x) x g ginv (ernstStress uM uJ x) =
      ernstPiF uM uJ x • (sqR x • g - vecMulVec x x) +
        (2 * sqR x) • KopR (sqR x) x g ginv (ernstHF uM uJ x) := by
  rw [ernstStress, KopR_radialT (sqR_pos hx).ne' (sqR_eq_dot x).symm hgi hxg]
  congr 2
  rw [ernstPiF]
  congr 2
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

variable {U : Pot2} {x : Fin 3 → ℝ}

/-- The evaluated metric is a `C³` metric field on the open cube. -/
theorem metricC3_gEv (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) :
    MetricC3 (gEv U) (fun y => (gEv U y)⁻¹) x where
  smooth a b := (analyticAt_evalX (gm (aFix U) a b) hx).contDiffAt
  smoothInv a b := by
    refine (analyticAt_evalX (gi (aFix U) a b) hx).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [openCube_mem_nhds hx] with y hy
    rw [inv_gEv hU (inBox_of_mem_openCube hy)]
    rfl
  inv := by
    filter_upwards [openCube_mem_nhds hx] with y hy
    rw [inv_gEv hU (inBox_of_mem_openCube hy), gEv_mul_giEv hU (inBox_of_mem_openCube hy)]
  symm := Filter.Eventually.of_forall fun y => gEv_transpose hU y

theorem gEv_gauge_eventually (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) :
    ∀ᶠ y in 𝓝 x, gEv U y *ᵥ y = y := by
  filter_upwards [openCube_mem_nhds hx] with y hy
  exact gEv_mulVec_self hU (inBox_of_mem_openCube hy)

/-- **The residual of the evaluated solution is annihilated by `𝒦`**: with `γ = s⁻² g`,
`𝒦(Ric_γ - T) = 0` on the punctured open cube. -/
theorem KopR_ricci_gEv_sub_ernstStress (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) (hx0 : x ≠ 0) :
    KopR (sqR x) x (gEv U x) (gEv U x)⁻¹
      ((Matrix.of fun l j => ricci (confMetric invSq (gEv U))
          (confInv invSq fun y => (gEv U y)⁻¹) l j x) -
        ernstStress (evalX U.1) (evalX U.2) x) = 0 := by
  have h := metricC3_gEv hU hx
  have hN := h.metricNear
  have hgi : (gEv U x)⁻¹ *ᵥ x = x := inv_gEv_mulVec_self hU (inBox_of_mem_openCube hx)
  have hxg : x ᵥ* (gEv U x)⁻¹ = x := by
    have hH : ((gEv U x)⁻¹)ᵀ = (gEv U x)⁻¹ := hN.inv_symm
    calc x ᵥ* (gEv U x)⁻¹ = x ᵥ* ((gEv U x)⁻¹)ᵀ := by rw [hH]
      _ = x := by rw [Matrix.vecMul_transpose, hgi]
  have hmet := radial_metric_equation_eval hU hx
  rw [metricRHS, radialKF_eq_KopR] at hmet
  rw [KopR_sub, h.KopR_ricci_phys (gEv_gauge_eventually hU hx) hx0,
    KopR_ernstStress hx0 hgi hxg]
  ext i j
  have hij := congrFun (congrFun hmet i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.zero_apply] at hij ⊢
  linarith

end Residual

/-! ### The divergence of the radial ansatz -/

section RadialDivergence

theorem pd_coord' (i j : Fin 3) (y : Fin 3 → ℝ) :
    pd i (fun z : Fin 3 → ℝ => z j) y = if i = j then 1 else 0 := by
  rw [pd_coord]; simp only [eq_comm]

theorem pd_div_sqR {f : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f y)
    (hy : y ≠ 0) (i : Fin 3) :
    pd i (fun z => f z / sqR z) y = pd i f y / sqR y - f y * (2 * y i) / sqR y ^ 2 := by
  have hs := (sqR_pos hy).ne'
  have hsd : DifferentiableAt ℝ sqR y := contDiff_sqR.contDiffAt.differentiableAt (by simp)
  have hq : DifferentiableAt ℝ (fun z => f z / sqR z) y :=
    (hf.mul (hsd.inv hs)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [div_eq_mul_inv])
  have hne : ∀ᶠ z in 𝓝 y, sqR z ≠ 0 := contDiff_sqR.continuous.continuousAt.eventually_ne hs
  have hev : (fun z => f z / sqR z * sqR z) =ᶠ[𝓝 y] f := hne.mono fun z hz => by field_simp
  have h0 := pd_congr hev i
  rw [pd_mul hq hsd, pd_sqR] at h0
  generalize pd i (fun z => f z / sqR z) y = P at h0 ⊢
  field_simp at h0 ⊢
  linear_combination h0

/-- The radial ansatz `Q = (b w + w b - v bb)/s` for the trace-reversed residual. -/
noncomputable def radialQ (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (v : (Fin 3 → ℝ) → ℝ) (m l : Fin 3)
    (z : Fin 3 → ℝ) : ℝ :=
  (z m * w z l + w z m * z l - v z * z m * z l) / sqR z

theorem pd_radialQ {w : (Fin 3 → ℝ) → Fin 3 → ℝ} {v : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ}
    (hy : y ≠ 0) (hw : ∀ m, DifferentiableAt ℝ (fun z => w z m) y)
    (hv : DifferentiableAt ℝ v y) (i m l : Fin 3) :
    pd i (radialQ w v m l) y =
      ((if i = m then w y l else 0) + y m * pd i (fun z => w z l) y +
          pd i (fun z => w z m) y * y l + (if i = l then w y m else 0) -
          pd i v y * y m * y l - v y * (if i = m then y l else 0) -
          v y * y m * (if i = l then 1 else 0)) / sqR y -
        (y m * w y l + w y m * y l - v y * y m * y l) * (2 * y i) / sqR y ^ 2 := by
  have hc : ∀ k, DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z k) y :=
    fun k => differentiableAt_coord k y
  have h1 : DifferentiableAt ℝ (fun z => z m * w z l) y := (hc m).mul (hw l)
  have h2 : DifferentiableAt ℝ (fun z => w z m * z l) y := (hw m).mul (hc l)
  have h3 : DifferentiableAt ℝ (fun z => v z * z m) y := hv.mul (hc m)
  have h4 : DifferentiableAt ℝ (fun z => v z * z m * z l) y := h3.mul (hc l)
  have h12 : DifferentiableAt ℝ (fun z => z m * w z l + w z m * z l) y := h1.add h2
  show pd i (fun z => (z m * w z l + w z m * z l - v z * z m * z l) / sqR z) y = _
  rw [pd_div_sqR (f := fun z => z m * w z l + w z m * z l - v z * z m * z l) (h12.sub h4) hy,
    pd_sub h12 h4, pd_add h1 h2, pd_mul (hc m) (hw l),
    pd_mul (hw m) (hc l), pd_mul h3 (hc l), pd_mul hv (hc m), pd_coord', pd_coord']
  split_ifs <;> ring

set_option maxHeartbeats 400000 in
theorem radial_div_identity
    {H G W : Matrix (Fin 3) (Fin 3) ℝ} {Γ : Fin 3 → Fin 3 → Fin 3 → ℝ}
    {y w dv : Fin 3 → ℝ} {dw : Fin 3 → Fin 3 → ℝ} {v s : ℝ}
    (hs : s ≠ 0) (hyy : ∑ m, y m * y m = s)
    (hHs : ∀ i m, H i m = H m i) (hHy : ∀ i, ∑ m, H i m * y m = y i)
    (hyw : ∑ m, y m * w m = 0)
    (hΓy : ∀ i m, ∑ k, Γ k i m * y k = (if i = m then 1 else 0) - G i m - (1 / 2) * W i m)
    (hyΓ : ∀ k j, ∑ i, y i * Γ k i j = (1 / 2) * ∑ a, H k a * W a j)
    (hHG : ∀ a j, ∑ i, H a i * G i j = if a = j then 1 else 0) (hGs : ∀ i m, G i m = G m i)
    (hGy : ∀ j, ∑ i, y i * G i j = y j) (hWy : ∀ j, ∑ i, y i * W i j = 0)
    (j : Fin 3) :
    s * (∑ i, ∑ m, H i m * ((((if i = m then w j else 0) + y m * dw i j + dw i m * y j +
          (if i = j then w m else 0) - dv i * y m * y j - v * (if i = m then y j else 0) -
          v * y m * (if i = j then 1 else 0)) / s -
          (y m * w j + w m * y j - v * y m * y j) * (2 * y i) / s ^ 2) -
        ∑ k, Γ k i m * ((y k * w j + w k * y j - v * y k * y j) / s) -
        ∑ k, Γ k i j * ((y m * w k + w m * y k - v * y m * y k) / s))) - 2 * w j =
      ∑ a, y a * dw a j + (1 / 2) * (∑ a, ∑ b, H a b * W a b) * w j +
        ((∑ i, ∑ m, H i m * (dw i m - ∑ k, Γ k i m * w k)) - ∑ a, y a * dv a -
          (2 + (1 / 2) * ∑ a, ∑ b, H a b * W a b) * v) * y j := by
  set S := ∑ a, ∑ b, H a b * W a b with hS
  set trH := ∑ i, H i i with htrH
  set Hw : Fin 3 → ℝ := fun i => ∑ m, H i m * w m with hHw
  have hHyc : ∀ m, ∑ i, H i m * y i = y m := fun m => by
    rw [← hHy m]; exact Finset.sum_congr rfl fun i _ => by rw [hHs]
  -- the derivative part
  have f1 : ∑ i, ∑ m, H i m * (if i = m then w j else 0) = trH * w j := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, htrH,
      Finset.sum_mul]
  have f2 : ∑ i, ∑ m, H i m * (y m * dw i j) = ∑ i, y i * dw i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hHy i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  have f3 : ∑ i, ∑ m, H i m * (dw i m * y j) = (∑ i, ∑ m, H i m * dw i m) * y j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  have f4 : ∑ i, ∑ m, H i m * (if i = j then w m else 0) = Hw j := by
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hHw]
  have f5 : ∑ i, ∑ m, H i m * (dv i * y m * y j) = (∑ i, y i * dv i) * y j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hHy i, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  have f6 : ∑ i, ∑ m, H i m * (v * (if i = m then y j else 0)) = v * trH * y j := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, htrH,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have f7 : ∑ i, ∑ m, H i m * (v * y m * (if i = j then 1 else 0)) = v * y j := by
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hHy j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have f8 : ∑ i, ∑ m, H i m * ((y m * w j + w m * y j - v * y m * y j) * (2 * y i)) =
      2 * s * (w j - v * y j) := by
    rw [Finset.sum_comm]
    have e : ∀ m, ∑ i, H i m * ((y m * w j + w m * y j - v * y m * y j) * (2 * y i)) =
        2 * (y m * w j + w m * y j - v * y m * y j) * y m := fun m => by
      calc ∑ i, H i m * ((y m * w j + w m * y j - v * y m * y j) * (2 * y i))
          = 2 * (y m * w j + w m * y j - v * y m * y j) * ∑ i, H i m * y i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hHyc m]
    simp only [e]
    have e' : ∀ m, 2 * (y m * w j + w m * y j - v * y m * y j) * y m =
        2 * w j * (y m * y m) + 2 * y j * (y m * w m) - 2 * v * y j * (y m * y m) := fun m => by
      ring
    simp only [e', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hyy, hyw]
    ring
  have hA1 : ∑ i, ∑ m, H i m * ((((if i = m then w j else 0) + y m * dw i j + dw i m * y j +
          (if i = j then w m else 0) - dv i * y m * y j - v * (if i = m then y j else 0) -
          v * y m * (if i = j then 1 else 0)) / s -
          (y m * w j + w m * y j - v * y m * y j) * (2 * y i) / s ^ 2)) =
      (trH * w j + ∑ i, y i * dw i j + (∑ i, ∑ m, H i m * dw i m) * y j + Hw j -
        (∑ i, y i * dv i) * y j - v * trH * y j - v * y j) / s - (2 / s) * (w j - v * y j) := by
    have e : ∀ i m, H i m * ((((if i = m then w j else 0) + y m * dw i j + dw i m * y j +
          (if i = j then w m else 0) - dv i * y m * y j - v * (if i = m then y j else 0) -
          v * y m * (if i = j then 1 else 0)) / s -
          (y m * w j + w m * y j - v * y m * y j) * (2 * y i) / s ^ 2)) =
        (1 / s) * (H i m * (if i = m then w j else 0) + H i m * (y m * dw i j) +
          H i m * (dw i m * y j) + H i m * (if i = j then w m else 0) -
          H i m * (dv i * y m * y j) - H i m * (v * (if i = m then y j else 0)) -
          H i m * (v * y m * (if i = j then 1 else 0))) -
        (1 / s ^ 2) * (H i m * ((y m * w j + w m * y j - v * y m * y j) * (2 * y i))) :=
      fun i m => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [f1, f2, f3, f4, f5, f6, f7, f8]
    field_simp
  -- the first Christoffel part
  have hHG3 : ∑ i, ∑ m, H i m * G i m = 3 := by
    have h1 : ∀ i, ∑ m, H i m * G i m = 1 := fun i => by
      have := hHG i i
      simp only [ite_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun m _ => by rw [hGs]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have g1 : ∑ i, ∑ m, H i m * (if i = m then 1 else 0) = trH := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, htrH]
  have g3 : ∑ i, ∑ m, H i m * W i m = S := rfl
  have e2 : ∀ i m, ∑ k, Γ k i m * ((y k * w j + w k * y j - v * y k * y j) / s) =
      ((∑ k, Γ k i m * y k) * (w j - v * y j) + (∑ k, Γ k i m * w k) * y j) / s := fun i m => by
    simp only [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hA2 : ∑ i, ∑ m, H i m * ∑ k, Γ k i m * ((y k * w j + w k * y j - v * y k * y j) / s) =
      ((trH - 3 - (1 / 2) * S) * (w j - v * y j) +
        (∑ i, ∑ m, H i m * ∑ k, Γ k i m * w k) * y j) / s := by
    simp only [e2, hΓy]
    have e : ∀ i m, H i m * ((((if i = m then 1 else 0) - G i m - 1 / 2 * W i m) *
          (w j - v * y j) + (∑ k, Γ k i m * w k) * y j) / s) =
        (1 / s) * ((w j - v * y j) * (H i m * (if i = m then 1 else 0)) -
          (w j - v * y j) * (H i m * G i m) - (1 / 2 * (w j - v * y j)) * (H i m * W i m) +
          y j * (H i m * ∑ k, Γ k i m * w k)) := fun i m => by ring
    simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [g1, hHG3, g3]
    field_simp
  -- the second Christoffel part
  have e3 : ∀ i k, ∑ m, H i m * ((y m * w k + w m * y k - v * y m * y k) / s) =
      (y i * w k + Hw i * y k - v * y i * y k) / s := fun i k => by
    have : ∑ m, H i m * ((y m * w k + w m * y k - v * y m * y k) / s) =
        ((∑ m, H i m * y m) * w k + (∑ m, H i m * w m) * y k -
          v * (∑ m, H i m * y m) * y k) / s := by
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [this, hHy i]
  have e4 : ∀ i, ∑ m, H i m * ∑ k, Γ k i j * ((y m * w k + w m * y k - v * y m * y k) / s) =
      ∑ k, Γ k i j * ((y i * w k + Hw i * y k - v * y i * y k) / s) := fun i => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e3 i k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hT1 : ∑ i, ∑ k, y i * Γ k i j * w k = (1 / 2) * ∑ i, Hw i * W i j := by
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ i, y i * Γ k i j * w k = (1 / 2) * ∑ a, H k a * W a j * w k := fun k => by
      rw [← Finset.sum_mul, hyΓ k j, mul_assoc, Finset.sum_mul]
    simp only [e, ← Finset.mul_sum]
    congr 1
    simp only [hHw, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by rw [hHs]; ring
  have hHwG : ∑ i, Hw i * G i j = w j := by
    simp only [hHw, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ m, ∑ i, H i m * w m * G i j = w m * (if m = j then 1 else 0) := fun m => by
      rw [← hHG m j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hHs]; ring
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hT2 : ∑ i, Hw i * ∑ k, Γ k i j * y k = Hw j - w j - (1 / 2) * ∑ i, Hw i * W i j := by
    have e : ∀ i, Hw i * ∑ k, Γ k i j * y k = Hw i * (if i = j then 1 else 0) -
        Hw i * G i j - (1 / 2) * (Hw i * W i j) := fun i => by
      rw [hΓy i j]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hHwG]
  have hT3 : ∑ i, y i * ∑ k, Γ k i j * y k = 0 := by
    have e : ∀ i, y i * ∑ k, Γ k i j * y k = y i * (if i = j then 1 else 0) -
        y i * G i j - (1 / 2) * (y i * W i j) := fun i => by
      rw [hΓy i j]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hGy, hWy]
    ring
  have hA3 : ∑ i, ∑ m, H i m * ∑ k, Γ k i j * ((y m * w k + w m * y k - v * y m * y k) / s) =
      (Hw j - w j) / s := by
    simp only [e4]
    have e : ∀ i k, Γ k i j * ((y i * w k + Hw i * y k - v * y i * y k) / s) =
        (1 / s) * (y i * Γ k i j * w k + Hw i * (Γ k i j * y k) - v * (y i * (Γ k i j * y k))) :=
      fun i k => by ring
    simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hT1, hT2, hT3]
    field_simp
    ring
  -- assembly
  have hsplit : ∀ i m, H i m * ((((if i = m then w j else 0) + y m * dw i j + dw i m * y j +
          (if i = j then w m else 0) - dv i * y m * y j - v * (if i = m then y j else 0) -
          v * y m * (if i = j then 1 else 0)) / s -
          (y m * w j + w m * y j - v * y m * y j) * (2 * y i) / s ^ 2) -
        ∑ k, Γ k i m * ((y k * w j + w k * y j - v * y k * y j) / s) -
        ∑ k, Γ k i j * ((y m * w k + w m * y k - v * y m * y k) / s)) =
      H i m * ((((if i = m then w j else 0) + y m * dw i j + dw i m * y j +
          (if i = j then w m else 0) - dv i * y m * y j - v * (if i = m then y j else 0) -
          v * y m * (if i = j then 1 else 0)) / s -
          (y m * w j + w m * y j - v * y m * y j) * (2 * y i) / s ^ 2)) -
        H i m * ∑ k, Γ k i m * ((y k * w j + w k * y j - v * y k * y j) / s) -
        H i m * ∑ k, Γ k i j * ((y m * w k + w m * y k - v * y m * y k) / s) :=
    fun i m => by ring
  simp only [hsplit, Finset.sum_sub_distrib]
  rw [hA1, hA2, hA3]
  simp only [mul_sub, Finset.sum_sub_distrib]
  field_simp
  ring


theorem covDiv_congr {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {Q Q' : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ}
    (h : ∀ m l, Q m l =ᶠ[𝓝 y] Q' m l) (j : Fin 3) :
    covDiv γ γi Q j y = covDiv γ γi Q' j y := by
  have hv : ∀ m l, Q m l y = Q' m l y := fun m l => (h m l).eq_of_nhds
  simp only [covDiv, hv]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  rw [pd_congr (h m j) i]

namespace MetricC3

variable {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}
  {w : (Fin 3 → ℝ) → Fin 3 → ℝ} {v : (Fin 3 → ℝ) → ℝ}

/-- **The divergence identity of the radial ansatz**: in the gauge `g x = x`, with `x · w = 0`,
`s div_g Q - 2 w = E w + ½ Σ w + (div_g w - E v - (2 + ½ Σ) v) x`. -/
theorem radialQ_div (h : MetricC3 g gi y) (hgauge : ∀ᶠ z in 𝓝 y, g z *ᵥ z = z) (hy : y ≠ 0)
    (hw : ∀ m, DifferentiableAt ℝ (fun z => w z m) y) (hv : DifferentiableAt ℝ v y)
    (hyw : ∑ m, y m * w y m = 0) (j : Fin 3) :
    sqR y * covDiv g gi (radialQ w v) j y - 2 * w y j =
      ∑ a, y a * pd a (fun z => w z j) y + (1 / 2) * (gi y * eulerMat g y).trace * w y j +
        ((∑ i, ∑ m, gi y i m * (pd i (fun z => w z m) y -
            ∑ k, christoffel g gi k i m y * w y k)) -
          ∑ a, y a * pd a v y - (2 + (1 / 2) * (gi y * eulerMat g y).trace) * v y) * y j := by
  have hN := h.metricNear
  have hgx := hgauge.self_of_nhds
  have hHx := h.inv_mulVec_self hgx
  have hW : (eulerMat g y)ᵀ = eulerMat g y := eulerMat_transpose hN.dMat_symm
  have hWx : eulerMat g y *ᵥ y = 0 := eulerMat_mulVec_self hN.diff hgauge
  have htr : (gi y * eulerMat g y).trace = ∑ a, ∑ b, gi y a b * eulerMat g y a b := by
    rw [sum_sum_mul_eq_trace, hW]
  have hHs : ∀ i m, gi y i m = gi y m i := symm_apply_of_transpose hN.inv_symm
  have hGs : ∀ i m, g y i m = g y m i := symm_apply_of_transpose hN.symm_at
  have hWs : ∀ i m, eulerMat g y i m = eulerMat g y m i := symm_apply_of_transpose hW
  have hHy : ∀ i, ∑ m, gi y i m * y m = y i := fun i => by
    have := congrFun hHx i; simpa [Matrix.mulVec, dotProduct] using this
  have hGy : ∀ j, ∑ i, y i * g y i j = y j := fun j => by
    have := congrFun hgx j
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [hGs]; ring
  have hWy : ∀ j, ∑ i, y i * eulerMat g y i j = 0 := fun j => by
    have := congrFun hWx j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [hWs]; ring
  have hHG : ∀ a j, ∑ i, gi y a i * g y i j = if a = j then 1 else 0 := fun a j => by
    have := congrFun (congrFun hN.inv_mul a) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hΓs : ∀ k i j, christoffel g gi k i j y = christoffel g gi k j i y :=
    fun k i j => chrAt_symm (fun l => hN.dMat_symm l) k i j
  have hyΓ : ∀ k j, ∑ i, y i * christoffel g gi k i j y =
      (1 / 2) * ∑ a, gi y k a * eulerMat g y a j := fun k j => by
    have := congrFun (congrFun (rayConn_eq (gi := gi) hN.diff hN.symm_at hgauge) k) j
    simp only [rayConn, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [hΓs]; ring
  have key := radial_div_identity (H := gi y) (G := g y) (W := eulerMat g y)
    (Γ := fun k i m => christoffel g gi k i m y) (y := y) (w := w y)
    (dv := fun i => pd i v y) (dw := fun i m => pd i (fun z => w z m) y) (v := v y)
    (s := sqR y) (sqR_pos hy).ne' (sqR_eq_sum_mul y).symm hHs hHy hyw
    (h.sum_christoffel_mul_self hgauge) hyΓ hHG hGs hGy hWy j
  rw [htr]
  simp only [covDiv, pd_radialQ hy hw hv]
  exact key

/-- **The conformal step for the radial ansatz**: `div_γ Q = s² (div_g Q - 2 w / s)` for
`γ = s⁻² g`. -/
theorem covDiv_phys_radialQ (h : MetricC3 g gi y) (hgauge : ∀ᶠ z in 𝓝 y, g z *ᵥ z = z)
    (hy : y ≠ 0) (hyw : ∑ m, y m * w y m = 0) (j : Fin 3) :
    covDiv (confMetric invSq g) (confInv invSq gi) (radialQ w v) j y =
      sqR y ^ 2 * (covDiv g gi (radialQ w v) j y - 2 * w y j / sqR y) := by
  have hN := h.metricNear
  have hs := (sqR_pos hy).ne'
  have hHx := h.inv_mulVec_self hgauge.self_of_nhds
  have hHy : ∀ i, ∑ m, gi y i m * y m = y i := fun i => by
    have := congrFun hHx i; simpa [Matrix.mulVec, dotProduct] using this
  have hHs : ∀ i m, gi y i m = gi y m i := symm_apply_of_transpose hN.inv_symm
  have hHyc : ∀ m, ∑ i, gi y i m * y i = y m := fun m => by
    rw [← hHy m]; exact Finset.sum_congr rfl fun i _ => by rw [hHs]
  have hQs : ∀ a b, radialQ w v a b y = radialQ w v b a y := fun a b => by
    simp only [radialQ]; ring
  have hyy := (sqR_eq_sum_mul y).symm
  have e1 : ∑ k, ∑ p, gi y k p * confPhi invSq p y * radialQ w v k j y =
      (-2 / sqR y) * (w y j - v y * y j) := by
    have e : ∀ k, ∑ p, gi y k p * confPhi invSq p y * radialQ w v k j y =
        (-2 / sqR y) * (y k * radialQ w v k j y) := fun k => by
      calc ∑ p, gi y k p * confPhi invSq p y * radialQ w v k j y
          = (-2 / sqR y) * (∑ p, gi y k p * y p) * radialQ w v k j y := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by rw [confPhi_invSq hy]; ring
        _ = _ := by rw [hHy k]; ring
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum]
    simp only [radialQ]
    have : ∑ k, y k * ((y k * w y j + w y k * y j - v y * y k * y j) / sqR y) =
        ((∑ k, y k * y k) * w y j + (∑ k, y k * w y k) * y j -
          v y * (∑ k, y k * y k) * y j) / sqR y := by
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hyy, hyw]
    field_simp
    ring
  have e2 : ∑ a, ∑ b, gi y a b * radialQ w v a b y = -v y := by
    have e : ∀ b, ∑ a, gi y a b * radialQ w v a b y =
        (y b * w y b + (∑ a, gi y a b * w y a) * y b - v y * y b * y b) / sqR y := fun b => by
      have : ∑ a, gi y a b * radialQ w v a b y =
          ((∑ a, gi y a b * y a) * w y b + (∑ a, gi y a b * w y a) * y b -
            v y * (∑ a, gi y a b * y a) * y b) / sqR y := by
        simp only [radialQ, Finset.sum_mul, Finset.mul_sum, Finset.sum_div,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hHyc b]
    rw [Finset.sum_comm]
    simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hw2 : ∑ b, (∑ a, gi y a b * w y a) * y b = 0 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ a, ∑ b, gi y a b * w y a * y b = w y a * y a := fun a => by
        rw [← hHy a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp only [this]
      rw [← hyw]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hv2 : ∑ b, v y * y b * y b = v y * sqR y := by
      rw [← hyy, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hw2, hv2, show ∑ b, y b * w y b = 0 from hyw]
    field_simp
    ring
  rw [covDiv_conf ((contDiffAt_invSq hy).differentiableAt (by norm_num)) (invSq_ne_zero hy)
    hN.diff hN.symm_at hN.inv_symm hN.inv_mul (radialQ w v) hQs j, e1, e2, confPhi_invSq hy,
    invSq, inv_inv]
  push_cast
  field_simp
  ring

end MetricC3

end RadialDivergence

/-! ### Closure along the rays -/

section RayClosure

/-- **Gronwall uniqueness at a singular endpoint**: a function on `(0, 1]` with
`|f'| ≤ M |f|` and `f → 0` at `0⁺` vanishes identically. -/
theorem eq_zero_of_abs_deriv_le {f f' : ℝ → ℝ} {M : ℝ}
    (hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |f' t| ≤ M * |f t|)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 0)) : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t = 0 := by
  set G : ℝ → ℝ := fun t => f t ^ 2 * Real.exp (-(2 * M) * t) with hGdef
  set G' : ℝ → ℝ := fun t => 2 * f t * f' t * Real.exp (-(2 * M) * t) +
    f t ^ 2 * (Real.exp (-(2 * M) * t) * (-(2 * M))) with hG'def
  have hG : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt G (G' t) t := fun t ht => by
    have h1 := (hd t ht).pow 2
    have h2 : HasDerivAt (fun t => Real.exp (-(2 * M) * t)) (Real.exp (-(2 * M) * t) * (-(2 * M))) t :=
      by simpa using ((hasDerivAt_id t).const_mul (-(2 * M))).exp
    convert h1.mul h2 using 1
    simp only [hG'def, Pi.pow_apply]
    push_cast
    ring
  have hneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, G' t ≤ 0 := fun t ht => by
    have hE := Real.exp_pos (-(2 * M) * t)
    have hff : f t * f' t ≤ M * f t ^ 2 := by
      calc f t * f' t ≤ |f t * f' t| := le_abs_self _
        _ = |f t| * |f' t| := abs_mul _ _
        _ ≤ |f t| * (M * |f t|) := mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg _)
        _ = M * f t ^ 2 := by rw [← sq_abs (f t)]; ring
    simp only [hG'def]
    nlinarith
  have hanti : AntitoneOn G (Set.Ioc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1) (f' := G')
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ioc] at ht
      exact (hG t (Set.Ioo_subset_Ioc_self ht)).hasDerivWithinAt
    · rw [interior_Ioc] at ht
      exact hneg t (Set.Ioo_subset_Ioc_self ht)
  have hGlim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => Real.exp (-(2 * M) * t) := by fun_prop
    have := (hlim.pow 2).mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    simp only [zero_pow two_ne_zero, zero_mul] at this
    exact this
  intro t ht
  have hle : G t ≤ 0 := by
    refine ge_of_tendsto hGlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
    exact hanti ⟨hε.1, hε.2.le.trans ht.2⟩ ht hε.2.le
  have hE := Real.exp_pos (-(2 * M) * t)
  have h0 : f t ^ 2 * Real.exp (-(2 * M) * t) = 0 := le_antisymm hle (by positivity)
  have h2 : f t ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right hE.ne'
  exact pow_eq_zero_iff two_ne_zero |>.mp h2

theorem clm_apply_eq_sum (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (u : Fin 3 → ℝ) :
    L u = ∑ a, u a * L (Pi.single a 1) := by
  conv_lhs => rw [show u = ∑ a, u a • Pi.single a (1 : ℝ) by ext j; simp [Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The derivative along a ray: `d/dt F(t y₀) = Σₐ y₀ₐ ∂ₐ F(t y₀)`. -/
theorem hasDerivAt_ray {F : (Fin 3 → ℝ) → ℝ} {y₀ : Fin 3 → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (t • y₀)) :
    HasDerivAt (fun r => F (r • y₀)) (∑ a, y₀ a * pd a F (t • y₀)) t := by
  have h := hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const y₀)
  rw [one_smul, clm_apply_eq_sum] at h
  exact h


/-- **Proposition 8, radial closure**: on a star-shaped punctured neighbourhood of `0` in the
gauge `g x = x`, a symmetric `C¹` residual `D` with `𝒦(D) = 0` whose trace reversal with respect
to `γ = s⁻² g` is `γ`-divergence free, which is bounded near `0` (together with `g⁻¹`) and whose
`Σ = tr_g E g` is `O(r²)` along rays, vanishes identically. -/
theorem radial_closure_residual {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    (h0 : (0 : Fin 3 → ℝ) ∉ Ω) (hstar : ∀ y ∈ Ω, ∀ t ∈ Set.Ioc (0 : ℝ) 1, t • y ∈ Ω)
    {g gi D : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ y ∈ Ω, MetricC3 g gi y) (hgauge : ∀ y ∈ Ω, g y *ᵥ y = y)
    (hDd : ∀ y ∈ Ω, ∀ a b, DifferentiableAt ℝ (fun z => D z a b) y)
    (hDs : ∀ y ∈ Ω, (D y)ᵀ = D y)
    (hK : ∀ y ∈ Ω, KopR (sqR y) y (g y) (gi y) (D y) = 0)
    (hdiv : ∀ y ∈ Ω, ∀ j, covDiv (confMetric invSq g) (confInv invSq gi)
      (fun m l z => D z m l - (1 / 2) * (∑ a, ∑ b, confInv invSq gi z a b * D z a b) *
        confMetric invSq g z m l) j y = 0)
    (hbd : ∀ y ∈ Ω, ∃ C : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ a b,
      |D (t • y) a b| ≤ C ∧ |gi (t • y) a b| ≤ C)
    (hSig : ∀ y ∈ Ω, ∃ M : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |(gi (t • y) * eulerMat g (t • y)).trace| ≤ M * t) :
    ∀ y ∈ Ω, D y = 0 := by
  set w : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => D z *ᵥ z with hwdef
  set v : (Fin 3 → ℝ) → ℝ := fun z => (1 / 2) * (gi z * D z).trace with hvdef
  have hne : ∀ y ∈ Ω, y ≠ 0 := fun y hy h => h0 (h ▸ hy)
  have hgev : ∀ y ∈ Ω, ∀ᶠ z in 𝓝 y, g z *ᵥ z = z := fun y hy =>
    Filter.eventually_of_mem (hΩ.mem_nhds hy) hgauge
  have hgi : ∀ y ∈ Ω, gi y *ᵥ y = y := fun y hy => (hg y hy).inv_mulVec_self (hgauge y hy)
  have hxg : ∀ y ∈ Ω, y ᵥ* gi y = y := fun y hy => by
    have hH : (gi y)ᵀ = gi y := (hg y hy).metricNear.inv_symm
    calc y ᵥ* gi y = y ᵥ* (gi y)ᵀ := by rw [hH]
      _ = y := by rw [Matrix.vecMul_transpose, hgi y hy]
  -- the algebraic decomposition of `𝒦(D) = 0`
  have hdec : ∀ y ∈ Ω, y ⬝ᵥ w y = 0 ∧ D y = (1 / sqR y) • (vecMulVec y (w y) +
      vecMulVec (w y) y) + v y • (g y - (1 / sqR y) • vecMulVec y y) := fun y hy =>
    KopR_eq_zero_decomp (sqR_pos (hne y hy)).ne' (sqR_eq_dot y).symm (hgi y hy) (hxg y hy)
      (hg y hy).metricNear.inv_mul (hK y hy)
  have hyw : ∀ y ∈ Ω, ∑ m, y m * w y m = 0 := fun y hy => (hdec y hy).1
  -- differentiability of `w` and `v`
  have hwd : ∀ y ∈ Ω, ∀ m, DifferentiableAt ℝ (fun z => w z m) y := fun y hy m =>
    (HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      ((hDd y hy m b).fun_mul (differentiableAt_coord b y)).hasFDerivAt).differentiableAt
  have hvd : ∀ y ∈ Ω, DifferentiableAt ℝ v y := fun y hy => by
    have : DifferentiableAt ℝ (fun z => ∑ i, ∑ k, gi z i k * D z k i) y :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        ((((hg y hy).smoothInv i k).differentiableAt (by norm_num)).fun_mul
          (hDd y hy k i)).hasFDerivAt)).differentiableAt
    exact (this.const_mul (1 / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [hvdef, Matrix.trace, Matrix.mul_apply])
  -- the trace reversal is the radial ansatz
  have hQ : ∀ y ∈ Ω, ∀ m l, (fun z => D z m l - (1 / 2) *
      (∑ a, ∑ b, confInv invSq gi z a b * D z a b) * confMetric invSq g z m l) =ᶠ[𝓝 y]
      radialQ w v m l := fun y hy m l => by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    have hs := (sqR_pos (hne z hz)).ne'
    have hI := invSq_ne_zero (hne z hz)
    have htr : ∑ a, ∑ b, gi z a b * D z a b = (gi z * D z).trace := by
      rw [sum_sum_mul_eq_trace, hDs z hz]
    have hDml := congrFun (congrFun (hdec z hz).2 m) l
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
      smul_eq_mul] at hDml
    simp only [confInv, confMetric, Matrix.smul_apply, smul_eq_mul, radialQ]
    have e : ∑ a, ∑ b, (invSq z)⁻¹ * gi z a b * D z a b = (invSq z)⁻¹ * (gi z * D z).trace := by
      rw [← htr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; ring_nf
    rw [e, hDml]
    simp only [hvdef]
    field_simp
    ring
  -- the divergence of the radial ansatz
  have hdivg : ∀ y ∈ Ω, ∀ j, sqR y * covDiv g gi (radialQ w v) j y - 2 * w y j = 0 :=
    fun y hy j => by
    have h1 := hdiv y hy j
    rw [covDiv_congr (hQ y hy) j,
      (hg y hy).covDiv_phys_radialQ (hgev y hy) (hne y hy) (hyw y hy) j] at h1
    have hs := (sqR_pos (hne y hy)).ne'
    have h2 : covDiv g gi (radialQ w v) j y - 2 * w y j / sqR y = 0 :=
      (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hs)
    field_simp at h2
    linarith
  -- `E(x · w) = 0` gives `x · E w = 0`
  have hxEw : ∀ y ∈ Ω, ∑ m, y m * ∑ a, y a * pd a (fun z => w z m) y = 0 := fun y hy => by
    have hcomp : ∀ a, w y a + ∑ m, y m * pd a (fun z => w z m) y = 0 := fun a => by
      have hz : (fun z => ∑ m, z m * w z m) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hΩ.mem_nhds hy) fun z hz => hyw z hz
      have h1 := pd_eventually_const hz a
      rw [pd_sum (f := fun m z => z m * w z m) _
        (fun m _ => (differentiableAt_coord m y).fun_mul (hwd y hy m))] at h1
      simp only [pd_mul (differentiableAt_coord _ y) (hwd y hy _), pd_coord'] at h1
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h1
      exact h1
    calc ∑ m, y m * ∑ a, y a * pd a (fun z => w z m) y
        = ∑ a, y a * ∑ m, y m * pd a (fun z => w z m) y := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ a, y a * (-w y a) := Finset.sum_congr rfl fun a _ => by
          rw [show ∑ m, y m * pd a (fun z => w z m) y = -w y a by linarith [hcomp a]]
      _ = 0 := by
          simp only [mul_neg, Finset.sum_neg_distrib, hyw y hy, neg_zero]
  -- the transport equations: `E w = -½ Σ w` and the scalar remainder vanishes
  have htrans : ∀ y ∈ Ω, (∀ j, ∑ a, y a * pd a (fun z => w z j) y =
      -((1 / 2) * (gi y * eulerMat g y).trace) * w y j) ∧
      (∑ i, ∑ m, gi y i m * (pd i (fun z => w z m) y -
          ∑ k, christoffel g gi k i m y * w y k)) -
        ∑ a, y a * pd a v y - (2 + (1 / 2) * (gi y * eulerMat g y).trace) * v y = 0 :=
    fun y hy => by
    set c := (∑ i, ∑ m, gi y i m * (pd i (fun z => w z m) y -
          ∑ k, christoffel g gi k i m y * w y k)) -
        ∑ a, y a * pd a v y - (2 + (1 / 2) * (gi y * eulerMat g y).trace) * v y with hc
    have hj : ∀ j, ∑ a, y a * pd a (fun z => w z j) y +
        (1 / 2) * (gi y * eulerMat g y).trace * w y j + c * y j = 0 := fun j => by
      rw [← (hg y hy).radialQ_div (hgev y hy) (hne y hy) (hwd y hy) (hvd y hy) (hyw y hy) j]
      exact hdivg y hy j
    have hc0 : c = 0 := by
      have hsum : ∑ j, y j * (∑ a, y a * pd a (fun z => w z j) y +
          (1 / 2) * (gi y * eulerMat g y).trace * w y j + c * y j) = 0 := by
        simp only [hj, mul_zero, Finset.sum_const_zero]
      have e : ∀ j, y j * (∑ a, y a * pd a (fun z => w z j) y +
          (1 / 2) * (gi y * eulerMat g y).trace * w y j + c * y j) =
          y j * ∑ a, y a * pd a (fun z => w z j) y +
          (1 / 2) * (gi y * eulerMat g y).trace * (y j * w y j) + c * (y j * y j) :=
        fun j => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hxEw y hy, hyw y hy,
        ← sqR_eq_sum_mul] at hsum
      have hs := (sqR_pos (hne y hy)).ne'
      have : c * sqR y = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hs
    refine ⟨fun j => ?_, hc0⟩
    have := hj j
    rw [hc0, zero_mul, add_zero] at this
    linarith
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact ⟨ht.1, ht.2.le⟩
  -- Step 1: `w = 0`
  have hw0 : ∀ y₀ ∈ Ω, w y₀ = 0 := fun y₀ hy₀ => by
    obtain ⟨M, hM⟩ := hSig y₀ hy₀
    obtain ⟨C, hC⟩ := hbd y₀ hy₀
    funext j
    have hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => w (r • y₀) j)
        (∑ a, y₀ a * pd a (fun z => w z j) (t • y₀)) t := fun t ht =>
      hasDerivAt_ray (F := fun z => w z j) (hwd _ (hstar y₀ hy₀ t ht) j)
    have hb : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |∑ a, y₀ a * pd a (fun z => w z j) (t • y₀)| ≤
        (M / 2) * |w (t • y₀) j| := fun t ht => by
      have hp := hstar y₀ hy₀ t ht
      have hE := (htrans _ hp).1 j
      have e : ∑ a, (t • y₀) a * pd a (fun z => w z j) (t • y₀) =
          t * ∑ a, y₀ a * pd a (fun z => w z j) (t • y₀) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by simp [smul_eq_mul]; ring
      rw [e] at hE
      have ht0 : 0 < t := ht.1
      have hderiv : ∑ a, y₀ a * pd a (fun z => w z j) (t • y₀) =
          -((1 / 2) * (gi (t • y₀) * eulerMat g (t • y₀)).trace / t) * w (t • y₀) j := by
        field_simp; linarith
      rw [hderiv, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos ht0]
      have h1 := hM t ht
      have : |1 / 2| * |(gi (t • y₀) * eulerMat g (t • y₀)).trace| / t ≤ M / 2 := by
        rw [div_le_iff₀ ht0]; norm_num; linarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hlim : Filter.Tendsto (fun r : ℝ => w (r • y₀) j) (𝓝[>] 0) (𝓝 0) := by
      have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖w (t • y₀) j‖ ≤ t * (C * ∑ b, |y₀ b|) := by
        filter_upwards [hsmall] with t ht
        rw [Real.norm_eq_abs]
        have ht0 : 0 ≤ t := ht.1.le
        calc |w (t • y₀) j| = |∑ b, D (t • y₀) j b * (t • y₀) b| := rfl
          _ ≤ ∑ b, |D (t • y₀) j b * (t • y₀) b| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b, C * (t * |y₀ b|) := Finset.sum_le_sum fun b _ => by
              rw [abs_mul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
              exact mul_le_mul_of_nonneg_right (hC t ht j b).1
                (mul_nonneg ht0 (abs_nonneg _))
          _ = t * (C * ∑ b, |y₀ b|) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
      refine squeeze_zero_norm' hbound ?_
      have : Filter.Tendsto (fun t : ℝ => t * (C * ∑ b, |y₀ b|)) (𝓝 0) (𝓝 (0 * _)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := eq_zero_of_abs_deriv_le hd hb hlim 1 ⟨one_pos, le_rfl⟩
    simpa using this
  -- Step 2: `v = 0`
  have hv0 : ∀ y₀ ∈ Ω, v y₀ = 0 := fun y₀ hy₀ => by
    obtain ⟨M, hM⟩ := hSig y₀ hy₀
    obtain ⟨C, hC⟩ := hbd y₀ hy₀
    have hEv : ∀ y ∈ Ω, ∑ a, y a * pd a v y =
        -(2 + (1 / 2) * (gi y * eulerMat g y).trace) * v y := fun y hy => by
      have h2 := (htrans y hy).2
      have hz : ∀ m i, pd i (fun z => w z m) y = 0 := fun m i =>
        pd_eventually_const (Filter.eventually_of_mem (hΩ.mem_nhds hy) fun z hz => by
          show w z m = 0; rw [hw0 z hz]; rfl) i
      simp only [hz, hw0 y hy, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
        zero_sub] at h2
      linarith
    have hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => r ^ 2 * v (r • y₀))
        (2 * t * v (t • y₀) + t ^ 2 * ∑ a, y₀ a * pd a v (t • y₀)) t := fun t ht => by
      have h1 := (hasDerivAt_pow 2 t).mul (hasDerivAt_ray (hvd _ (hstar y₀ hy₀ t ht)))
      convert h1 using 1
      push_cast
      ring
    have hb : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |2 * t * v (t • y₀) + t ^ 2 * ∑ a, y₀ a * pd a v (t • y₀)| ≤
        (M / 2) * |t ^ 2 * v (t • y₀)| := fun t ht => by
      have hp := hstar y₀ hy₀ t ht
      have hE := hEv _ hp
      have e : ∑ a, (t • y₀) a * pd a v (t • y₀) = t * ∑ a, y₀ a * pd a v (t • y₀) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by simp [smul_eq_mul]; ring
      rw [e] at hE
      have ht0 : 0 < t := ht.1
      have hexpr : 2 * t * v (t • y₀) + t ^ 2 * ∑ a, y₀ a * pd a v (t • y₀) =
          -((1 / 2) * (gi (t • y₀) * eulerMat g (t • y₀)).trace / t) * (t ^ 2 * v (t • y₀)) := by
        have : t ^ 2 * ∑ a, y₀ a * pd a v (t • y₀) =
            t * (-(2 + (1 / 2) * (gi (t • y₀) * eulerMat g (t • y₀)).trace) * v (t • y₀)) := by
          rw [← hE]; ring
        rw [this]; field_simp; ring
      rw [hexpr, abs_mul (-(_ / t)), abs_neg, abs_div, abs_mul, abs_of_pos ht0]
      have h1 := hM t ht
      have : |1 / 2| * |(gi (t • y₀) * eulerMat g (t • y₀)).trace| / t ≤ M / 2 := by
        rw [div_le_iff₀ ht0]; norm_num; linarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hlim : Filter.Tendsto (fun r : ℝ => r ^ 2 * v (r • y₀)) (𝓝[>] 0) (𝓝 0) := by
      have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t ^ 2 * v (t • y₀)‖ ≤ t ^ 2 * (9 / 2 * C ^ 2) := by
        filter_upwards [hsmall] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        have hC : ∀ a b, |gi (t • y₀) a b * D (t • y₀) b a| ≤ C ^ 2 := fun a b => by
          obtain ⟨h1, h2⟩ := hC t ht b a
          obtain ⟨h3, h4⟩ := hC t ht a b
          rw [abs_mul, sq]
          exact mul_le_mul h4 h1 (abs_nonneg _) ((abs_nonneg _).trans h4)
        have htr : v (t • y₀) = (1 / 2) * ∑ a, ∑ b, gi (t • y₀) a b * D (t • y₀) b a := by
          simp [hvdef, Matrix.trace, Matrix.mul_apply]
        rw [htr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have : |∑ a, ∑ b, gi (t • y₀) a b * D (t • y₀) b a| ≤ 9 * C ^ 2 := by
          calc |∑ a, ∑ b, gi (t • y₀) a b * D (t • y₀) b a|
              ≤ ∑ a, |∑ b, gi (t • y₀) a b * D (t • y₀) b a| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, C ^ 2 := Finset.sum_le_sum fun a _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hC a b)
            _ = 9 * C ^ 2 := by simp; ring
        linarith
      refine squeeze_zero_norm' hbound ?_
      have : Filter.Tendsto (fun t : ℝ => t ^ 2 * (9 / 2 * C ^ 2)) (𝓝 0) (𝓝 (0 ^ 2 * _)) :=
        ((continuous_pow 2).mul continuous_const).tendsto 0
      rw [zero_pow two_ne_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := eq_zero_of_abs_deriv_le hd hb hlim 1 ⟨one_pos, le_rfl⟩
    simpa using this
  intro y hy
  rw [(hdec y hy).2, hw0 y hy, hv0 y hy]
  simp

end RayClosure

end Closure

section Analyticity

variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem analyticOnNhd_pd {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) (i : Fin n) :
    AnalyticOnNhd ℝ (pd i f) U := fun x hx => by
  have h := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) :
    ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).analyticAt (fderiv ℝ f x)).comp (hf.fderiv x hx)
  exact h

variable {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

theorem analyticOnNhd_christoffel (hg : ∀ a b, AnalyticOnNhd ℝ (fun y => g y a b) U)
    (hgi : ∀ a b, AnalyticOnNhd ℝ (fun y => gi y a b) U) (k i j : Fin n) :
    AnalyticOnNhd ℝ (christoffel g gi k i j) U := by
  intro x hx
  have h1 : ∀ a b, AnalyticAt ℝ (fun y => gi y a b) x := fun a b => hgi a b x hx
  have h2 : ∀ c a b, AnalyticAt ℝ (fun y => pd c (fun z => g z a b) y) x :=
    fun c a b => analyticOnNhd_pd (hg a b) c x hx
  show AnalyticAt ℝ (fun y => (1 / 2) * ∑ l, gi y k l *
    (pd i (fun z => g z l j) y + pd j (fun z => g z l i) y - pd l (fun z => g z i j) y)) x
  fun_prop

theorem analyticOnNhd_ricci (hg : ∀ a b, AnalyticOnNhd ℝ (fun y => g y a b) U)
    (hgi : ∀ a b, AnalyticOnNhd ℝ (fun y => gi y a b) U) (l j : Fin n) :
    AnalyticOnNhd ℝ (fun y => ricci g gi l j y) U := by
  intro x hx
  have hc : ∀ k i j, AnalyticAt ℝ (christoffel g gi k i j) x :=
    fun k i j => analyticOnNhd_christoffel hg hgi k i j x hx
  have hdc : ∀ c k i j, AnalyticAt ℝ (pd c (christoffel g gi k i j)) x :=
    fun c k i j => analyticOnNhd_pd (analyticOnNhd_christoffel hg hgi k i j) c x hx
  show AnalyticAt ℝ (fun y => ∑ k, (pd k (christoffel g gi k j l) y -
    pd j (christoffel g gi k k l) y + ∑ m, christoffel g gi k k m y * christoffel g gi m j l y -
    ∑ m, christoffel g gi k j m y * christoffel g gi m k l y)) x
  fun_prop

end Analyticity

section EvaluatedAnalyticity

@[fun_prop] theorem analyticAt_coord (c : Fin 3) (y : Fin 3 → ℝ) :
    AnalyticAt ℝ (fun z : Fin 3 → ℝ => z c) y :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c).analyticAt y

theorem analyticAt_sqR (y : Fin 3 → ℝ) : AnalyticAt ℝ sqR y := by
  show AnalyticAt ℝ (fun y : Fin 3 → ℝ => ∑ i, y i ^ 2) y
  fun_prop

theorem analyticAt_invSq {y : Fin 3 → ℝ} (hy : y ≠ 0) : AnalyticAt ℝ invSq y :=
  ((analyticAt_sqR y).pow 2).inv (pow_ne_zero 2 (sqR_pos hy).ne')

theorem analyticAt_ernstStress {uM uJ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hM : AnalyticAt ℝ uM x) (hJ : AnalyticAt ℝ uJ x)
    (hdM : ∀ a, AnalyticAt ℝ (pd a uM) x) (hdJ : ∀ a, AnalyticAt ℝ (pd a uJ) x)
    (hdp : ∀ a, AnalyticAt ℝ (pd a (ernstPF uM uJ)) x) (hx : x ≠ 0) (a b : Fin 3) :
    AnalyticAt ℝ (fun y => ernstStress uM uJ y a b) x := by
  have hs : sqR x ≠ 0 := (sqR_pos hx).ne'
  have hp0 : 0 ≤ ernstPF uM uJ x := by simp only [ernstPF]; positivity
  have hd : 1 + 4 * sqR x * ernstPF uM uJ x ≠ 0 := by
    have := (sqR_pos hx).le; positivity
  have hsq : AnalyticAt ℝ sqR x := analyticAt_sqR x
  have hp : AnalyticAt ℝ (ernstPF uM uJ) x := by
    show AnalyticAt ℝ (fun y => uM y ^ 2 + uJ y ^ 2) x; fun_prop
  have hsi : AnalyticAt ℝ (fun y => (sqR y)⁻¹) x := hsq.inv hs
  have hdi : AnalyticAt ℝ (fun y => (1 + 4 * sqR y * ernstPF uM uJ y)⁻¹) x :=
    AnalyticAt.inv (f := fun y => 1 + 4 * sqR y * ernstPF uM uJ y) (by fun_prop) hd
  have e : (fun y => ernstStress uM uJ y a b) = fun y =>
      2 * (ernstPF uM uJ y * (sqR y)⁻¹ * (1 + 4 * sqR y * ernstPF uM uJ y)⁻¹ * (y a * y b) +
        (1 + 4 * sqR y * ernstPF uM uJ y)⁻¹ *
          (y a * ((1 / 2) * pd b (ernstPF uM uJ) y) + (1 / 2) * pd a (ernstPF uM uJ) y * y b) +
        sqR y * (pd a uM y * pd b uM y + pd a uJ y * pd b uJ y -
          4 * sqR y * (1 + 4 * sqR y * ernstPF uM uJ y)⁻¹ *
            ((1 / 2) * pd a (ernstPF uM uJ) y * ((1 / 2) * pd b (ernstPF uM uJ) y)))) := by
    funext y
    simp only [ernstStress, radialT, ernstHF, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, vecMulVec_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  rw [e]
  have hpa := hdp a
  have hpb := hdp b
  have hMa := hdM a
  have hMb := hdM b
  have hJa := hdJ a
  have hJb := hdJ b
  fun_prop

end EvaluatedAnalyticity

section LaplacianProduct

variable {n : ℕ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

/-- **Product rule for the covariant Laplacian**:
`Δ(f h) = f Δh + h Δf + 2 ⟨df, dh⟩_g`. -/
theorem covLap_mul {f h : (Fin n → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x)
    (hH : (gi x)ᵀ = gi x) :
    covLap g gi (fun y => f y * h y) x = f x * covLap g gi h x + h x * covLap g gi f x +
      2 * ∑ i, ∑ j, gi x i j * (pd i f x * pd j h x) := by
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hhd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y :=
    (hh.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hfx : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hhx : DifferentiableAt ℝ h x := hh.differentiableAt (by norm_num)
  have hdf : ∀ j, DifferentiableAt ℝ (pd j f) x := fun j =>
    (contDiffAt_pd (m := 1) hf (by norm_num) j).differentiableAt (by norm_num)
  have hdh : ∀ j, DifferentiableAt ℝ (pd j h) x := fun j =>
    (contDiffAt_pd (m := 1) hh (by norm_num) j).differentiableAt (by norm_num)
  have h1 : ∀ j, pd j (fun z => f z * h z) =ᶠ[𝓝 x] fun y => pd j f y * h y + f y * pd j h y :=
    fun j => (hfd.and hhd).mono fun y hy => pd_mul hy.1 hy.2 j
  have h2 : ∀ i j, pd i (pd j (fun z => f z * h z)) x =
      pd i (pd j f) x * h x + pd j f x * pd i h x + (pd i f x * pd j h x + f x * pd i (pd j h) x) :=
    fun i j => by
    rw [pd_congr (h1 j) i, pd_add ((hdf j).fun_mul hhx) (hfx.fun_mul (hdh j)), pd_mul (hdf j) hhx,
      pd_mul hfx (hdh j)]
  have hHs : ∀ i j, gi x i j = gi x j i := symm_apply_of_transpose hH
  have hsym : ∑ i, ∑ j, gi x i j * (pd j f x * pd i h x) =
      ∑ i, ∑ j, gi x i j * (pd i f x * pd j h x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hHs]
  simp only [covLap, covLapAt, covHessAt, smul_eq_mul, h2, pd_mul hfx hhx]
  have e : ∀ i j, gi x i j * (pd i (pd j f) x * h x + pd j f x * pd i h x +
      (pd i f x * pd j h x + f x * pd i (pd j h) x) -
      ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j * (pd k f x * h x + f x * pd k h x)) =
      f x * (gi x i j * (pd i (pd j h) x - ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j *
        pd k h x)) +
      h x * (gi x i j * (pd i (pd j f) x - ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j *
        pd k f x)) +
      gi x i j * (pd j f x * pd i h x) + gi x i j * (pd i f x * pd j h x) := fun i j => by
    have : ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j * (pd k f x * h x + f x * pd k h x) =
        h x * ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j * pd k f x +
        f x * ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j * pd k h x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsym]
  ring

end LaplacianProduct

section RadialLaplacian

theorem pd_div' {n : ℕ} {f h : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} (hf : DifferentiableAt ℝ f z)
    (hh : DifferentiableAt ℝ h z) (h0 : h z ≠ 0) (i : Fin n) :
    pd i (fun y => f y / h y) z = (pd i f z * h z - f z * pd i h z) / h z ^ 2 := by
  have hq : DifferentiableAt ℝ (fun y => f y / h y) z :=
    (hf.mul (hh.inv h0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [div_eq_mul_inv])
  have hne : ∀ᶠ y in 𝓝 z, h y ≠ 0 := hh.continuousAt.eventually_ne h0
  have hev : (fun y => f y / h y * h y) =ᶠ[𝓝 z] f := hne.mono fun y hy => by field_simp
  have e0 := pd_congr hev i
  rw [pd_mul hq hh] at e0
  generalize pd i (fun y => f y / h y) z = P at e0 ⊢
  field_simp at e0 ⊢
  linear_combination e0

theorem contDiffAt_rad {z : Fin 3 → ℝ} (hz : z ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun y => √(sqR y)) z :=
  (Real.contDiffAt_sqrt (sqR_pos hz).ne').comp z (analyticAt_sqR z).contDiffAt

theorem pd_rad {z : Fin 3 → ℝ} (hz : z ≠ 0) (j : Fin 3) :
    pd j (fun y => √(sqR y)) z = z j / √(sqR z) := by
  have hs := (sqR_pos hz).ne'
  have hsd : DifferentiableAt ℝ sqR z := (analyticAt_sqR z).differentiableAt
  rw [pd_of_hasFDerivAt (hsd.hasFDerivAt.sqrt hs)]
  simp only [smul_apply, smul_eq_mul]
  have : fderiv ℝ sqR z (Pi.single j 1) = 2 * z j := pd_sqR z j
  rw [this]
  have hr : 0 < √(sqR z) := Real.sqrt_pos.mpr (sqR_pos hz)
  field_simp

theorem pd_rad_eventually {z : Fin 3 → ℝ} (hz : z ≠ 0) (j : Fin 3) :
    pd j (fun y => √(sqR y)) =ᶠ[𝓝 z] fun y => y j / √(sqR y) := by
  have hne : ∀ᶠ y in 𝓝 z, y ≠ 0 := isOpen_ne.mem_nhds hz
  exact hne.mono fun y hy => pd_rad hy j

namespace MetricC3

variable {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {z : Fin 3 → ℝ}

/-- `Δ_g r = (2 + ½ Σ)/r` in the radial gauge. -/
theorem covLap_rad (h : MetricC3 g gi z) (hgauge : ∀ᶠ y in 𝓝 z, g y *ᵥ y = y) (hz : z ≠ 0) :
    covLap g gi (fun y => √(sqR y)) z =
      (2 + (1 / 2) * (gi z * eulerMat g z).trace) / √(sqR z) := by
  have hN := h.metricNear
  have hs := (sqR_pos hz).ne'
  have hr : 0 < √(sqR z) := Real.sqrt_pos.mpr (sqR_pos hz)
  have hr2 : √(sqR z) ^ 2 = sqR z := Real.sq_sqrt (sqR_pos hz).le
  have hrd : DifferentiableAt ℝ (fun y => √(sqR y)) z :=
    (contDiffAt_rad hz (k := 1)).differentiableAt (by norm_num)
  have h2 : ∀ i j, pd i (pd j (fun y => √(sqR y))) z =
      ((if i = j then 1 else 0) * √(sqR z) - z j * (z i / √(sqR z))) / √(sqR z) ^ 2 :=
    fun i j => by
    rw [pd_congr (pd_rad_eventually hz j) i, pd_div' (differentiableAt_coord j z) hrd hr.ne' i,
      pd_coord', pd_rad hz]
  have hHx := h.inv_mulVec_self hgauge.self_of_nhds
  have hHy : ∀ i, ∑ m, gi z i m * z m = z i := fun i => by
    have := congrFun hHx i; simpa [Matrix.mulVec, dotProduct] using this
  have hW : (eulerMat g z)ᵀ = eulerMat g z := eulerMat_transpose hN.dMat_symm
  have hxHx : ∑ i, ∑ j, gi z i j * (z i * z j) = sqR z := by
    rw [sqR_eq_sum_mul z]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j, gi z i j * (z i * z j) = z i * ∑ j, gi z i j * z j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = z i * z i := by rw [hHy i]
  have hHG3 : ∑ i, ∑ j, gi z i j * g z i j = 3 := by
    have := sum_sum_mul_inv_trace hN.symm_at hN.inv_mul; simpa using this
  have hHW : ∑ i, ∑ j, gi z i j * eulerMat g z i j = (gi z * eulerMat g z).trace := by
    rw [sum_sum_mul_eq_trace, hW]
  have hΓ : ∀ i j, ∑ k, christoffel g gi k i j z * pd k (fun y => √(sqR y)) z =
      ((if i = j then 1 else 0) - g z i j - (1 / 2) * eulerMat g z i j) / √(sqR z) := fun i j => by
    rw [← h.sum_christoffel_mul_self hgauge i j, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [pd_rad hz]; ring
  simp only [covLap, covLapAt, covHessAt, smul_eq_mul, h2]
  have e : ∀ i j, gi z i j * (((if i = j then 1 else 0) * √(sqR z) - z j * (z i / √(sqR z))) /
      √(sqR z) ^ 2 - ∑ k, chrAt (gi z) (fun l => dMat g l z) k i j *
        pd k (fun y => √(sqR y)) z) =
      (1 / √(sqR z)) * (gi z i j * (if i = j then 1 else 0)) -
        (1 / √(sqR z) ^ 3) * (gi z i j * (z i * z j)) -
        (1 / √(sqR z)) * (gi z i j * (if i = j then 1 else 0)) +
        (1 / √(sqR z)) * (gi z i j * g z i j) +
        (1 / 2 / √(sqR z)) * (gi z i j * eulerMat g z i j) := fun i j => by
    have := hΓ i j
    simp only [christoffel] at this
    rw [this]
    field_simp
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hxHx, hHG3,
    hHW]
  generalize √(sqR z) = r at hr hr2 ⊢
  rw [← hr2]
  field_simp
  ring

/-- **The conformal Laplacian of `r u`** (second equation of `eq:transform`):
`Δ_γ (r u) = s² r (Δ_g u + Σ u/(2s))` for `γ = s⁻² g`. -/
theorem covLap_phys_rad_mul (h : MetricC3 g gi z) (hgauge : ∀ᶠ y in 𝓝 z, g y *ᵥ y = y)
    (hz : z ≠ 0) {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiffAt ℝ 2 u z) :
    covLap (confMetric invSq g) (confInv invSq gi) (fun y => √(sqR y) * u y) z =
      sqR z ^ 2 * √(sqR z) * (covLap g gi u z +
        (gi z * eulerMat g z).trace / (2 * sqR z) * u z) := by
  have hN := h.metricNear
  have hs := (sqR_pos hz).ne'
  have hr : 0 < √(sqR z) := Real.sqrt_pos.mpr (sqR_pos hz)
  have hr2 : √(sqR z) ^ 2 = sqR z := Real.sq_sqrt (sqR_pos hz).le
  have hrc : ContDiffAt ℝ 2 (fun y => √(sqR y)) z := contDiffAt_rad hz
  have hrd : DifferentiableAt ℝ (fun y => √(sqR y)) z := hrc.differentiableAt (by norm_num)
  have hud : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hHx := h.inv_mulVec_self hgauge.self_of_nhds
  have hHs : ∀ i j, gi z i j = gi z j i := symm_apply_of_transpose hN.inv_symm
  have hHyc : ∀ j, ∑ i, gi z i j * z i = z j := fun j => by
    have := congrFun hHx j
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [hHs]
  rw [covLap_conf ((contDiffAt_invSq hz).differentiableAt (by norm_num)) (invSq_ne_zero hz)
    hN.diff hN.symm_at hN.inv_symm hN.inv_mul, covLap_mul hrc hu hN.inv_symm,
    h.covLap_rad hgauge hz]
  have e1 : ∑ i, ∑ j, gi z i j * (pd i (fun y => √(sqR y)) z * pd j u z) =
      (1 / √(sqR z)) * ∑ j, z j * pd j u z := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ i, gi z i j * (pd i (fun y => √(sqR y)) z * pd j u z) =
        (1 / √(sqR z)) * (∑ i, gi z i j * z i) * pd j u z := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [pd_rad hz]; ring
    rw [this, hHyc j]; ring
  have e2 : ∑ i, ∑ j, gi z i j * confPhi invSq i z * pd j (fun y => √(sqR y) * u y) z =
      (-2 / sqR z) * (√(sqR z) * u z + √(sqR z) * ∑ j, z j * pd j u z) := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, gi z i j * confPhi invSq i z * pd j (fun y => √(sqR y) * u y) z =
        (-2 / sqR z) * (z j * (z j / √(sqR z) * u z + √(sqR z) * pd j u z)) := fun j => by
      rw [pd_mul hrd hud, pd_rad hz]
      calc ∑ i, gi z i j * confPhi invSq i z * (z j / √(sqR z) * u z + √(sqR z) * pd j u z)
          = (-2 / sqR z) * (∑ i, gi z i j * z i) *
            (z j / √(sqR z) * u z + √(sqR z) * pd j u z) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [confPhi_invSq hz]; ring
        _ = _ := by rw [hHyc j]; ring
    simp only [this, ← Finset.mul_sum]
    congr 1
    have e3 : ∀ j, z j * (z j / √(sqR z) * u z + √(sqR z) * pd j u z) =
        (u z / √(sqR z)) * (z j * z j) + √(sqR z) * (z j * pd j u z) := fun j => by ring
    simp only [e3, Finset.sum_add_distrib, ← Finset.mul_sum, ← sqR_eq_sum_mul]
    generalize √(sqR z) = r at hr hr2 ⊢
    rw [← hr2]
    field_simp
  rw [e1, e2, invSq, inv_inv]
  push_cast
  generalize √(sqR z) = r at hr hr2 ⊢
  rw [← hr2]
  field_simp
  ring

end MetricC3

end RadialLaplacian

section ErnstSigmaModel

/-- The Ernst hyperboloid point `Y = (Z_M, Z_J, χ) = (r u_M, r u_J, √(1 + 4 s p)/2)`. -/
noncomputable def ernstY (uM uJ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![√(sqR z) * uM z, √(sqR z) * uJ z, √(1 + 4 * sqR z * ernstPF uM uJ z) / 2]

variable {uM uJ : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}

theorem ernstPF_nonneg (z : Fin 3 → ℝ) : 0 ≤ ernstPF uM uJ z := by
  simp only [ernstPF]; positivity

theorem ernstD_pos (z : Fin 3 → ℝ) : 0 < 1 + 4 * sqR z * ernstPF uM uJ z := by
  have h1 : 0 ≤ sqR z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  have h2 := ernstPF_nonneg (uM := uM) (uJ := uJ) z
  have h3 : 0 ≤ 4 * sqR z * ernstPF uM uJ z := mul_nonneg (mul_nonneg (by norm_num) h1) h2
  linarith

theorem contDiffAt_ernstY (hz : z ≠ 0) (hM : ContDiffAt ℝ 2 uM z) (hJ : ContDiffAt ℝ 2 uJ z) :
    ContDiffAt ℝ 2 (ernstY uM uJ) z := by
  have hr : ContDiffAt ℝ 2 (fun y => √(sqR y)) z := contDiffAt_rad hz
  have hs : ContDiffAt ℝ 2 sqR z := (analyticAt_sqR z).contDiffAt
  have hp : ContDiffAt ℝ 2 (fun y => 1 + 4 * sqR y * ernstPF uM uJ y) z := by
    show ContDiffAt ℝ 2 (fun y => 1 + 4 * sqR y * (uM y ^ 2 + uJ y ^ 2)) z
    fun_prop
  have hsq : ContDiffAt ℝ 2 (fun x : ℝ => √x) (1 + 4 * sqR z * ernstPF uM uJ z) :=
    Real.contDiffAt_sqrt (ernstD_pos (uM := uM) (uJ := uJ) z).ne'
  have hχ : ContDiffAt ℝ 2 (fun y => √(1 + 4 * sqR y * ernstPF uM uJ y) / 2) z :=
    (hsq.comp z hp).div_const 2
  have h0 : ContDiffAt ℝ 2 (fun y => √(sqR y) * uM y) z := hr.mul hM
  have h1 : ContDiffAt ℝ 2 (fun y => √(sqR y) * uJ y) z := hr.mul hJ
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · simpa [ernstY] using h0
  · simpa [ernstY] using h1
  · simpa [ernstY] using hχ

theorem pd_apply_pi {n : ℕ} {Y : (Fin n → ℝ) → Fin 3 → ℝ} {x : Fin n → ℝ}
    (hY : DifferentiableAt ℝ Y x) (a : Fin n) (k : Fin 3) :
    pd a Y x k = pd a (fun y => Y y k) x := by
  have h : HasFDerivAt (fun y => Y y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp (fderiv ℝ Y x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.comp x
      hY.hasFDerivAt
  rw [pd_of_hasFDerivAt h]
  rfl

theorem pd_ernstPF' (hM : DifferentiableAt ℝ uM z) (hJ : DifferentiableAt ℝ uJ z) (a : Fin 3) :
    pd a (ernstPF uM uJ) z = 2 * (uM z * pd a uM z + uJ z * pd a uJ z) := by
  show pd a (fun y => uM y ^ 2 + uJ y ^ 2) z = _
  simp only [sq]
  rw [pd_add (hM.fun_mul hM) (hJ.fun_mul hJ), pd_mul hM hM, pd_mul hJ hJ]
  ring

/-- **`T = 2 ⟨dY, dY⟩_{2,1}`**: the sigma-model stress of `Y = (r u_M, r u_J, √d/2)` is the
radial Ernst stress `eq:radialT`. -/
theorem stressT_ernstY (hz : z ≠ 0) (hM : ContDiffAt ℝ 2 uM z) (hJ : ContDiffAt ℝ 2 uJ z)
    (a b : Fin 3) :
    stressT minkowski21L (ernstY uM uJ) a b z = ernstStress uM uJ z a b := by
  have hs := (sqR_pos hz).ne'
  have hr : 0 < √(sqR z) := Real.sqrt_pos.mpr (sqR_pos hz)
  have hr2 : √(sqR z) ^ 2 = sqR z := Real.sq_sqrt (sqR_pos hz).le
  have hdpos := ernstD_pos (uM := uM) (uJ := uJ) z
  have hq : 0 < √(1 + 4 * sqR z * ernstPF uM uJ z) := Real.sqrt_pos.mpr hdpos
  have hq2 : √(1 + 4 * sqR z * ernstPF uM uJ z) ^ 2 = 1 + 4 * sqR z * ernstPF uM uJ z :=
    Real.sq_sqrt hdpos.le
  have hMd : DifferentiableAt ℝ uM z := hM.differentiableAt (by norm_num)
  have hJd : DifferentiableAt ℝ uJ z := hJ.differentiableAt (by norm_num)
  have hrd : DifferentiableAt ℝ (fun y => √(sqR y)) z :=
    (contDiffAt_rad hz (k := 1)).differentiableAt (by norm_num)
  have hsd : DifferentiableAt ℝ sqR z := (analyticAt_sqR z).differentiableAt
  have hpd : DifferentiableAt ℝ (ernstPF uM uJ) z := by
    show DifferentiableAt ℝ (fun y => uM y ^ 2 + uJ y ^ 2) z
    exact (hMd.pow 2).add (hJd.pow 2)
  have hdd : DifferentiableAt ℝ (fun y => 1 + 4 * sqR y * ernstPF uM uJ y) z :=
    (differentiableAt_const _).add ((hsd.const_mul 4).mul hpd)
  have hYd : DifferentiableAt ℝ (ernstY uM uJ) z :=
    (contDiffAt_ernstY hz hM hJ).differentiableAt (by norm_num)
  have hZ : ∀ (u : (Fin 3 → ℝ) → ℝ), DifferentiableAt ℝ u z → ∀ c,
      pd c (fun y => √(sqR y) * u y) z = z c / √(sqR z) * u z + √(sqR z) * pd c u z :=
    fun u hu c => by rw [pd_mul hrd hu, pd_rad hz]
  have hdχ : ∀ c, pd c (fun y => √(1 + 4 * sqR y * ernstPF uM uJ y) / 2) z =
      (z c * ernstPF uM uJ z + sqR z * (uM z * pd c uM z + uJ z * pd c uJ z)) * 2 /
        √(1 + 4 * sqR z * ernstPF uM uJ z) := fun c => by
    have hsq : DifferentiableAt ℝ (fun y => √(1 + 4 * sqR y * ernstPF uM uJ y)) z :=
      (hdd.hasFDerivAt.sqrt hdpos.ne').differentiableAt
    rw [show (fun y => √(1 + 4 * sqR y * ernstPF uM uJ y) / 2) =
        fun y => (1 / 2) * √(1 + 4 * sqR y * ernstPF uM uJ y) from funext fun y => by ring,
      pd_const_mul hsq, pd_of_hasFDerivAt (hdd.hasFDerivAt.sqrt hdpos.ne')]
    simp only [smul_apply, smul_eq_mul]
    have e : fderiv ℝ (fun y => 1 + 4 * sqR y * ernstPF uM uJ y) z (Pi.single c 1) =
        pd c (fun y => 1 + 4 * sqR y * ernstPF uM uJ y) z := rfl
    rw [e, pd_const_add,
      show (fun y => 4 * sqR y * ernstPF uM uJ y) = fun y => (4 * sqR y) * ernstPF uM uJ y from rfl,
      pd_mul (hsd.const_mul 4) hpd, pd_const_mul hsd, pd_sqR, pd_ernstPF' hMd hJd]
    field_simp
    ring
  have e0 : ∀ c, pd c (ernstY uM uJ) z 0 = z c / √(sqR z) * uM z + √(sqR z) * pd c uM z :=
    fun c => by rw [pd_apply_pi hYd]; exact hZ uM hMd c
  have e1 : ∀ c, pd c (ernstY uM uJ) z 1 = z c / √(sqR z) * uJ z + √(sqR z) * pd c uJ z :=
    fun c => by rw [pd_apply_pi hYd]; exact hZ uJ hJd c
  have e2 : ∀ c, pd c (ernstY uM uJ) z 2 =
      (z c * ernstPF uM uJ z + sqR z * (uM z * pd c uM z + uJ z * pd c uJ z)) * 2 /
        √(1 + 4 * sqR z * ernstPF uM uJ z) := fun c => by
    rw [pd_apply_pi hYd]; exact hdχ c
  have hχχ : pd a (ernstY uM uJ) z 2 * pd b (ernstY uM uJ) z 2 =
      (z a * ernstPF uM uJ z + sqR z * (uM z * pd a uM z + uJ z * pd a uJ z)) *
        (z b * ernstPF uM uJ z + sqR z * (uM z * pd b uM z + uJ z * pd b uJ z)) * 4 /
        (1 + 4 * sqR z * ernstPF uM uJ z) := by
    rw [e2, e2]
    generalize √(1 + 4 * sqR z * ernstPF uM uJ z) = q at hq hq2 ⊢
    have hq0 := hq.ne'
    rw [← hq2]
    field_simp
    ring
  simp only [stressT, minkowski21L_apply, minkowski21, hχχ, e0, e1, ernstStress, radialT,
    ernstHF, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
    smul_eq_mul, pd_ernstPF' hMd hJd]
  simp only [ernstPF] at hdpos ⊢
  generalize √(sqR z) = r at hr hr2 ⊢
  rw [← hr2] at hdpos ⊢
  generalize hDdef : 1 + 4 * r ^ 2 * (uM z ^ 2 + uJ z ^ 2) = D at hdpos ⊢
  have hD0 := hdpos.ne'
  have hr0 := hr.ne'
  field_simp
  rw [← hDdef]
  ring

end ErnstSigmaModel

section ResidualDivergence

theorem covDiv_sub' {n : ℕ} {γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {A B : Fin n → Fin n → (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hA : ∀ m l, DifferentiableAt ℝ (A m l) y) (hB : ∀ m l, DifferentiableAt ℝ (B m l) y)
    (j : Fin n) :
    covDiv γ γi (fun m l z => A m l z - B m l z) j y = covDiv γ γi A j y - covDiv γ γi B j y := by
  simp only [covDiv, pd_sub (hA _ _) (hB _ _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem ernstStress_symm (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) :
    ernstStress uM uJ x a b = ernstStress uM uJ x b a := by
  simp only [ernstStress, radialT, ernstHF, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
  ring

/-- The residual `D = Ric_γ - T` of the evaluated solution, `γ = s⁻² g`. -/
noncomputable def residualEv (U : Pot2) (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of fun l j => ricci (confMetric invSq (gEv U)) (confInv invSq fun y => (gEv U y)⁻¹)
    l j z) - ernstStress (evalX U.1) (evalX U.2) z

/-- The punctured open cube. -/
def punctCube : Set (Fin 3 → ℝ) := {y | y ∈ openCube ∧ y ≠ 0}

theorem isOpen_punctCube : IsOpen punctCube := isOpen_openCube.inter isOpen_ne

variable {U : Pot2} {x : Fin 3 → ℝ}

theorem analyticAt_gEv (hx : x ∈ openCube) (a b : Fin 3) :
    AnalyticAt ℝ (fun y => gEv U y a b) x := analyticAt_evalX _ hx

theorem analyticAt_gEv_inv (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) (a b : Fin 3) :
    AnalyticAt ℝ (fun y => (gEv U y)⁻¹ a b) x := by
  refine (analyticAt_evalX (gi (aFix U) a b) hx).congr ?_
  filter_upwards [openCube_mem_nhds hx] with y hy
  rw [inv_gEv hU (inBox_of_mem_openCube hy)]
  rfl

theorem analyticOnNhd_phys_gEv : ∀ a b, AnalyticOnNhd ℝ
    (fun y => confMetric invSq (gEv U) y a b) punctCube := fun a b _ hy =>
  (analyticAt_invSq hy.2).mul (analyticAt_gEv hy.1 a b)

theorem analyticOnNhd_physInv_gEv (hU : ‖U‖ ≤ delta0) : ∀ a b, AnalyticOnNhd ℝ
    (fun y => confInv invSq (fun y => (gEv U y)⁻¹) y a b) punctCube := fun a b _ hy =>
  ((analyticAt_invSq hy.2).inv (invSq_ne_zero hy.2)).mul (analyticAt_gEv_inv hU hy.1 a b)

theorem analyticAt_evalX_pd (f : XSpace p) (hx : x ∈ openCube) (a : Fin 3) :
    AnalyticAt ℝ (pd a (evalX f)) x := analyticOnNhd_pd (analyticOnNhd_evalX f) a x hx

theorem analyticAt_ernstPF_pd (hx : x ∈ openCube) (a : Fin 3) :
    AnalyticAt ℝ (pd a (ernstPF (evalX U.1) (evalX U.2))) x := by
  have h : AnalyticOnNhd ℝ (ernstPF (evalX U.1) (evalX U.2)) openCube := fun y hy => by
    have h1 := analyticAt_evalX U.1 hy
    have h2 := analyticAt_evalX U.2 hy
    show AnalyticAt ℝ (fun z => evalX U.1 z ^ 2 + evalX U.2 z ^ 2) y
    fun_prop
  exact analyticOnNhd_pd h a x hx

theorem analyticAt_ernstStress_gEv (hx : x ∈ openCube) (hx0 : x ≠ 0) (a b : Fin 3) :
    AnalyticAt ℝ (fun y => ernstStress (evalX U.1) (evalX U.2) y a b) x :=
  analyticAt_ernstStress (analyticAt_evalX _ hx) (analyticAt_evalX _ hx)
    (analyticAt_evalX_pd _ hx) (analyticAt_evalX_pd _ hx) (analyticAt_ernstPF_pd hx) hx0 a b

theorem metricC3_phys_gEv (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) (hx0 : x ≠ 0) :
    MetricC3 (confMetric invSq (gEv U)) (confInv invSq fun y => (gEv U y)⁻¹) x :=
  (metricC3_gEv hU hx).conf (contDiffAt_invSq hx0) (invSq_ne_zero hx0)

theorem ernstY_hyperboloid (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) :
    minkowski21L (ernstY uM uJ y) (ernstY uM uJ y) = -1 / 4 := by
  have h1 : 0 ≤ sqR y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have h2 := Real.sq_sqrt h1
  have h3 := Real.sq_sqrt (ernstD_pos (uM := uM) (uJ := uJ) y).le
  simp only [minkowski21L_apply, minkowski21, ernstY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [ernstPF] at h3 ⊢
  linear_combination (uM y ^ 2 + uJ y ^ 2) * h2 - (1 / 4 : ℝ) * h3

/-- **The Ernst equations in the physical metric**: `Δ_γ Z = 2 λ Z` for `Z = r u`, `λ = tr_γ T`. -/
theorem covLap_phys_ernst_gEv (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hx : x ∈ openCube) (hx0 : x ≠ 0)
    {u : (Fin 3 → ℝ) → ℝ} (hu : u ∈ [evalX U.1, evalX U.2]) (huc : ContDiffAt ℝ 2 u x) :
    covLap (confMetric invSq (gEv U)) (confInv invSq fun y => (gEv U y)⁻¹)
        (fun y => √(sqR y) * u y) x =
      2 * (∑ a, ∑ b, confInv invSq (fun y => (gEv U y)⁻¹) x a b *
        ernstStress (evalX U.1) (evalX U.2) x a b) * (√(sqR x) * u x) := by
  have h := metricC3_gEv hU hx
  have hN := h.metricNear
  have hs := (sqR_pos hx0).ne'
  have hgi : (gEv U x)⁻¹ *ᵥ x = x := inv_gEv_mulVec_self hU (inBox_of_mem_openCube hx)
  have hxg : x ᵥ* (gEv U x)⁻¹ = x := by
    have hH : ((gEv U x)⁻¹)ᵀ = (gEv U x)⁻¹ := hN.inv_symm
    calc x ᵥ* (gEv U x)⁻¹ = x ᵥ* ((gEv U x)⁻¹)ᵀ := by rw [hH]
      _ = x := by rw [Matrix.vecMul_transpose, hgi]
  have hT : ∑ a, ∑ b, confInv invSq (fun y => (gEv U y)⁻¹) x a b *
      ernstStress (evalX U.1) (evalX U.2) x a b =
      sqR x ^ 2 * (2 * (ernstPiF (evalX U.1) (evalX U.2) x +
        sqR x * ((gEv U x)⁻¹ * ernstHF (evalX U.1) (evalX U.2) x).trace)) := by
    have e1 : ∑ a, ∑ b, confInv invSq (fun y => (gEv U y)⁻¹) x a b *
        ernstStress (evalX U.1) (evalX U.2) x a b =
        sqR x ^ 2 * ∑ a, ∑ b, (gEv U x)⁻¹ a b * ernstStress (evalX U.1) (evalX U.2) x a b := by
      simp only [confInv, Matrix.smul_apply, smul_eq_mul, invSq, inv_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hTs : (ernstStress (evalX U.1) (evalX U.2) x)ᵀ = ernstStress (evalX U.1) (evalX U.2) x := by
      ext a b; exact ernstStress_symm _ _ x b a
    rw [e1, sum_sum_mul_eq_trace, hTs, ernstStress,
      trace_radialT hs (sqR_eq_dot x).symm hgi hxg]
    congr 3
    rw [ernstPiF]
    congr 2
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hE := ernst_equation_eval hU hlap hx u hu
  rw [h.covLap_phys_rad_mul (gEv_gauge_eventually hU hx) hx0 huc, hT]
  have hΔ : covLap (gEv U) (fun y => (gEv U y)⁻¹) u x =
      ((4 * sqR x * (ernstPiF (evalX U.1) (evalX U.2) x + sqR x *
        ((gEv U x)⁻¹ * ernstHF (evalX U.1) (evalX U.2) x).trace) -
        1 / 2 * ((gEv U x)⁻¹ * eulerMat (gEv U) x).trace) * u x) / sqR x := by
    rw [← hE]; field_simp
  rw [hΔ]
  field_simp
  ring


/-- **Contracted Bianchi minus conservation**: the trace reversal of the residual `D = Ric_γ - T`
is `γ`-divergence free on the punctured cube. -/
theorem covDiv_residualEv (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hx : x ∈ punctCube) (j : Fin 3) :
    covDiv (confMetric invSq (gEv U)) (confInv invSq fun y => (gEv U y)⁻¹)
      (fun m l z => residualEv U z m l - (1 / 2) *
        (∑ a, ∑ b, confInv invSq (fun y => (gEv U y)⁻¹) z a b * residualEv U z a b) *
          confMetric invSq (gEv U) z m l) j x = 0 := by
  set γ := confMetric invSq (gEv U) with hγ
  set γi := confInv invSq fun y => (gEv U y)⁻¹ with hγi
  set uM := evalX U.1
  set uJ := evalX U.2
  have hγa := analyticOnNhd_phys_gEv (U := U)
  have hγia := analyticOnNhd_physInv_gEv hU
  have hRa : ∀ a b, AnalyticOnNhd ℝ (fun y => ricci γ γi a b y) punctCube :=
    analyticOnNhd_ricci hγa hγia
  have hTa : ∀ a b, AnalyticOnNhd ℝ (fun y => ernstStress uM uJ y a b) punctCube :=
    fun a b y hy => analyticAt_ernstStress_gEv hy.1 hy.2 a b
  have hfun : (fun m l z => residualEv U z m l - (1 / 2) *
        (∑ a, ∑ b, γi z a b * residualEv U z a b) * γ z m l) =
      fun m l z => einsteinTensor γ γi m l z -
        (ernstStress uM uJ z m l - (1 / 2) * (∑ a, ∑ b, γi z a b * ernstStress uM uJ z a b) *
          γ z m l) := by
    funext m l z
    simp only [residualEv, einsteinTensor, scalarCurv, Matrix.sub_apply, Matrix.of_apply,
      mul_sub, Finset.sum_sub_distrib]
    ring
  have hA : ∀ m l, DifferentiableAt ℝ (einsteinTensor γ γi m l) x := fun m l => by
    have : AnalyticAt ℝ (fun z => ricci γ γi m l z - (1 / 2) *
        (∑ a, ∑ b, γi z a b * ricci γ γi a b z) * γ z m l) x := by
      have h1 := hRa m l x hx
      have h2 : ∀ a b, AnalyticAt ℝ (fun z => γi z a b * ricci γ γi a b z) x :=
        fun a b => (hγia a b x hx).mul (hRa a b x hx)
      have h3 := hγa m l x hx
      fun_prop
    exact this.differentiableAt
  have hB : ∀ m l, DifferentiableAt ℝ (fun z => ernstStress uM uJ z m l - (1 / 2) *
      (∑ a, ∑ b, γi z a b * ernstStress uM uJ z a b) * γ z m l) x := fun m l => by
    have h1 := hTa m l x hx
    have h2 : ∀ a b, AnalyticAt ℝ (fun z => γi z a b * ernstStress uM uJ z a b) x :=
      fun a b => (hγia a b x hx).mul (hTa a b x hx)
    have h3 := hγa m l x hx
    have : AnalyticAt ℝ (fun z => ernstStress uM uJ z m l - (1 / 2) *
      (∑ a, ∑ b, γi z a b * ernstStress uM uJ z a b) * γ z m l) x := by fun_prop
    exact this.differentiableAt
  have hC3 := metricC3_phys_gEv hU hx.1 hx.2
  rw [hfun, covDiv_sub' hA hB, hC3.covDiv_einsteinTensor j, zero_sub, neg_eq_zero]
  -- the conservation law for the Ernst stress
  have huc : ∀ y ∈ openCube, ContDiffAt ℝ 2 uM y ∧ ContDiffAt ℝ 2 uJ y := fun y hy =>
    ⟨(analyticAt_evalX U.1 hy).contDiffAt, (analyticAt_evalX U.2 hy).contDiffAt⟩
  have hY : ContDiffOn ℝ 2 (ernstY uM uJ) punctCube := fun y hy =>
    (contDiffAt_ernstY hy.2 (huc y hy.1).1 (huc y hy.1).2).contDiffWithinAt
  have hev : ∀ m l, einsteinStress γ γi minkowski21L (ernstY uM uJ) m l =ᶠ[𝓝 x]
      fun z => ernstStress uM uJ z m l - (1 / 2) *
        (∑ a, ∑ b, γi z a b * ernstStress uM uJ z a b) * γ z m l := fun m l => by
    filter_upwards [isOpen_punctCube.mem_nhds hx] with z hz
    simp only [einsteinStress, curvedTrace,
      stressT_ernstY hz.2 (huc z hz.1).1 (huc z hz.1).2]
  rw [← covDiv_congr hev j]
  have hZ : ∀ u ∈ [uM, uJ], ∀ k : Fin 3, (fun y => ernstY uM uJ y k) = (fun y => √(sqR y) * u y) →
      covLap γ γi (fun y => ernstY uM uJ y k) x =
        2 * curvedTrace γi minkowski21L (ernstY uM uJ) x * ernstY uM uJ x k := by
    intro u hu k hk
    have hcur : curvedTrace γi minkowski21L (ernstY uM uJ) x =
        ∑ a, ∑ b, γi x a b * ernstStress uM uJ x a b := by
      simp only [curvedTrace, stressT_ernstY hx.2 (huc x hx.1).1 (huc x hx.1).2]
    have huc' : ContDiffAt ℝ 2 u x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact (huc x hx.1).1
      · exact (huc x hx.1).2
    rw [hk, covLap_phys_ernst_gEv hU hlap hx.1 hx.2 hu huc', hcur, congrFun hk x]
  exact curved_conservation_law isOpen_punctCube hY (fun y _ => ernstY_hyperboloid uM uJ y) hx
    hC3.metricNear (hZ uM (by simp) 0 rfl) (hZ uJ (by simp) 1 rfl)
    (by simp only [ernstY, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact half_pos (Real.sqrt_pos.mpr (ernstD_pos x))) j

end ResidualDivergence

section RayBounds

/-- Boundedness of a function of `t` on `(0, 1]`. -/
def RayBdd (f : ℝ → ℝ) : Prop := ∃ C, ∀ t ∈ Set.Ioc (0 : ℝ) 1, |f t| ≤ C

theorem RayBdd.const (c : ℝ) : RayBdd fun _ => c := ⟨|c|, fun _ _ => le_rfl⟩

theorem RayBdd.id' : RayBdd fun t => t :=
  ⟨1, fun t ht => by rw [abs_of_pos ht.1]; exact ht.2⟩

theorem RayBdd.add {f g : ℝ → ℝ} (hf : RayBdd f) (hg : RayBdd g) : RayBdd fun t => f t + g t := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun t ht => (abs_add_le _ _).trans (add_le_add (hC t ht) (hD t ht))⟩

theorem RayBdd.neg {f : ℝ → ℝ} (hf : RayBdd f) : RayBdd fun t => -f t := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun t ht => by rw [abs_neg]; exact hC t ht⟩

theorem RayBdd.sub {f g : ℝ → ℝ} (hf : RayBdd f) (hg : RayBdd g) : RayBdd fun t => f t - g t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem RayBdd.mul {f g : ℝ → ℝ} (hf : RayBdd f) (hg : RayBdd g) : RayBdd fun t => f t * g t := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC t ht) (hD t ht) (abs_nonneg _) ((abs_nonneg _).trans (hC t ht))

theorem RayBdd.congr {f g : ℝ → ℝ} (hf : RayBdd f) (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t = g t) :
    RayBdd g := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun t ht => by rw [← h t ht]; exact hC t ht⟩

theorem smul_mem_openCube {y : Fin 3 → ℝ} (hy : y ∈ openCube) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • y ∈ openCube := fun i => by
  have := hy i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
  nlinarith [abs_nonneg (y i), ht.2]

theorem smul_mem_punctCube {y : Fin 3 → ℝ} (hy : y ∈ punctCube) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) : t • y ∈ punctCube :=
  ⟨smul_mem_openCube hy.1 ⟨ht.1.le, ht.2⟩, smul_ne_zero ht.1.ne' hy.2⟩

/-- A function continuous on the open cube is bounded along every ray segment. -/
theorem rayBdd_of_continuousOn {f : (Fin 3 → ℝ) → ℝ} (hf : ContinuousOn f openCube)
    {y : Fin 3 → ℝ} (hy : y ∈ openCube) : RayBdd fun t => f (t • y) := by
  have hc : ContinuousOn (fun t : ℝ => f (t • y)) (Set.Icc 0 1) :=
    hf.comp (by fun_prop : Continuous fun t : ℝ => t • y).continuousOn
      fun t ht => smul_mem_openCube hy ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ⟨ht.1.le, ht.2⟩⟩

theorem rayBdd_of_analytic {f : (Fin 3 → ℝ) → ℝ} (hf : ∀ y ∈ openCube, AnalyticAt ℝ f y)
    {y : Fin 3 → ℝ} (hy : y ∈ openCube) : RayBdd fun t => f (t • y) :=
  rayBdd_of_continuousOn (fun z hz => (hf z hz).continuousAt.continuousWithinAt) hy

variable {U : Pot2}

/-- `Σ / s = tr(g⁻¹ Ã) + z̃`. -/
noncomputable def sigmaEv (U : Pot2) (p : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ k, (gEv U p)⁻¹ i k * evalX ((aFix U).1 k i) p + evalX (aFix U).2 p

theorem trace_eq_sqR_mul_sigmaEv (hU : ‖U‖ ≤ delta0) {p : Fin 3 → ℝ} (hp : p ∈ openCube) :
    ((gEv U p)⁻¹ * eulerMat (gEv U) p).trace = sqR p * sigmaEv U p := by
  rw [eulerMat_gEv hp, trace_inv_mul_wEv hU (inBox_of_mem_openCube hp)]
  simp only [sigmaEv, Matrix.trace, Matrix.diag, Matrix.mul_apply, evM_apply]
  ring

theorem wEv_apply' {p : Fin 3 → ℝ} (hp : p ∈ openCube) (a b : Fin 3) :
    wEv U p a b = sqR p * evalX ((aFix U).1 a b) p + evalX (aFix U).2 p * (p a * p b) := by
  have hb := inBox_of_mem_openCube hp
  have hW : wEv U p = sqR p • evM hb (aFix U).1 + evalX (aFix U).2 p • vecMulVec p p := by
    rw [← evM_Wf hb, Wf, evM_add, evM_smulX, evM_smulX, evM_XX, evalX_sE]
  rw [hW]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, evM_apply, vecMulVec_apply]

theorem analyticAt_sigmaEv (hU : ‖U‖ ≤ delta0) {p : Fin 3 → ℝ} (hp : p ∈ openCube) :
    AnalyticAt ℝ (sigmaEv U) p := by
  have h1 : ∀ i k, AnalyticAt ℝ (fun y => (gEv U y)⁻¹ i k) p := analyticAt_gEv_inv hU hp
  have h2 : ∀ k i, AnalyticAt ℝ (evalX ((aFix U).1 k i)) p := fun k i => analyticAt_evalX _ hp
  have h3 : AnalyticAt ℝ (evalX (aFix U).2) p := analyticAt_evalX _ hp
  show AnalyticAt ℝ (fun p => ∑ i, ∑ k, (gEv U p)⁻¹ i k * evalX ((aFix U).1 k i) p +
    evalX (aFix U).2 p) p
  fun_prop

/-- **`Σ = O(r²)` along rays**. -/
theorem sigma_ray_bound (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : y ∈ punctCube) :
    ∃ M : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |((gEv U (t • y))⁻¹ * eulerMat (gEv U) (t • y)).trace| ≤ M * t := by
  obtain ⟨C, hC⟩ := rayBdd_of_analytic (fun p hp => analyticAt_sigmaEv hU hp) hy.1
  refine ⟨sqR y * |C|, fun t ht => ?_⟩
  have hp := smul_mem_openCube hy.1 ⟨ht.1.le, ht.2⟩
  rw [trace_eq_sqR_mul_sigmaEv hU hp]
  have hs : sqR (t • y) = t ^ 2 * sqR y := by
    simp only [sqR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hy0 : 0 ≤ sqR y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  rw [hs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg t) hy0)]
  have h1 := (hC t ht).trans (le_abs_self C)
  have ht0 := ht.1.le
  calc t ^ 2 * sqR y * |sigmaEv U (t • y)| ≤ t ^ 2 * sqR y * |C| :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg t) hy0)
    _ ≤ sqR y * |C| * t := by
        have : t ^ 2 ≤ t := by nlinarith [ht.2]
        nlinarith [abs_nonneg C, mul_nonneg hy0 (abs_nonneg C)]


theorem uniform_rayBdd {P : Fin 3 → Fin 3 → ℝ → ℝ} (h : ∀ a b, RayBdd (P a b)) :
    ∃ C, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ a b, |P a b t| ≤ C := by
  choose C hC using h
  refine ⟨∑ a, ∑ b, |C a b|, fun t ht a b => ?_⟩
  calc |P a b t| ≤ C a b := hC a b t ht
    _ ≤ |C a b| := le_abs_self _
    _ ≤ ∑ b, |C a b| := Finset.single_le_sum (f := fun b => |C a b|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ b)
    _ ≤ ∑ a, ∑ b, |C a b| := Finset.single_le_sum (f := fun a => ∑ b, |C a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)

/-- **The residual and `g⁻¹` are bounded along rays.** -/
theorem residual_ray_bound (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : y ∈ punctCube) :
    ∃ C : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ a b,
      |residualEv U (t • y) a b| ≤ C ∧ |(gEv U (t • y))⁻¹ a b| ≤ C := by
  set uM := evalX U.1
  set uJ := evalX U.2
  have hcube : ∀ p ∈ openCube, (∀ a b, AnalyticAt ℝ (fun z => gEv U z a b) p) ∧
      (∀ a b, AnalyticAt ℝ (fun z => (gEv U z)⁻¹ a b) p) := fun p hp =>
    ⟨analyticAt_gEv hp, analyticAt_gEv_inv hU hp⟩
  have hRic : ∀ a b, AnalyticOnNhd ℝ (fun z => ricci (gEv U) (fun z => (gEv U z)⁻¹) a b z)
      openCube := analyticOnNhd_ricci (fun a b p hp => (hcube p hp).1 a b)
        (fun a b p hp => (hcube p hp).2 a b)
  have hpp : ∀ p ∈ openCube, AnalyticAt ℝ (ernstPF uM uJ) p := fun p hp => by
    have h1 := analyticAt_evalX U.1 hp
    have h2 := analyticAt_evalX U.2 hp
    show AnalyticAt ℝ (fun z => uM z ^ 2 + uJ z ^ 2) p
    fun_prop
  have hdinv : ∀ p ∈ openCube, AnalyticAt ℝ (fun z => (1 + 4 * sqR z * ernstPF uM uJ z)⁻¹) p :=
    fun p hp => AnalyticAt.inv (f := fun z => 1 + 4 * sqR z * ernstPF uM uJ z)
      (by have := analyticAt_sqR p; have := hpp p hp; fun_prop) (ernstD_pos p).ne'
  have hH : ∀ a b, ∀ p ∈ openCube, AnalyticAt ℝ (fun z => ernstHF uM uJ z a b) p :=
    fun a b p hp => by
    have h1 := analyticAt_evalX_pd U.1 hp a
    have h2 := analyticAt_evalX_pd U.1 hp b
    have h3 := analyticAt_evalX_pd U.2 hp a
    have h4 := analyticAt_evalX_pd U.2 hp b
    have h5 := analyticAt_ernstPF_pd (U := U) hp a
    have h6 := analyticAt_ernstPF_pd (U := U) hp b
    have h7 := analyticAt_sqR p
    have h8 := hdinv p hp
    have e : (fun z => ernstHF uM uJ z a b) = fun z => pd a uM z * pd b uM z +
        pd a uJ z * pd b uJ z - 4 * sqR z * (1 + 4 * sqR z * ernstPF uM uJ z)⁻¹ *
          ((1 / 2) * pd a (ernstPF uM uJ) z * ((1 / 2) * pd b (ernstPF uM uJ) z)) := by
      funext z
      simp only [ernstHF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        vecMulVec_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [e]
    fun_prop
  have hD : ∀ a b, RayBdd fun t => residualEv U (t • y) a b := fun a b => by
    have hF : RayBdd fun t =>
        ricci (gEv U) (fun z => (gEv U z)⁻¹) a b (t • y) + evalX ((aFix U).1 a b) (t • y) +
          evalX (aFix U).2 (t • y) * (y a * y b / sqR y) + sigmaEv U (t • y) * gEv U (t • y) a b -
          2 * (ernstPF uM uJ (t • y) * (1 + 4 * sqR (t • y) * ernstPF uM uJ (t • y))⁻¹ *
              (y a * y b / sqR y) +
            (1 + 4 * sqR (t • y) * ernstPF uM uJ (t • y))⁻¹ *
              (t * y a * ((1 / 2) * pd b (ernstPF uM uJ) (t • y)) +
                (1 / 2) * pd a (ernstPF uM uJ) (t • y) * (t * y b)) +
            sqR (t • y) * ernstHF uM uJ (t • y) a b) := by
      have r1 := rayBdd_of_analytic (fun p hp => hRic a b p hp) hy.1
      have r2 := rayBdd_of_analytic (fun p hp => analyticAt_evalX ((aFix U).1 a b) hp) hy.1
      have r3 := rayBdd_of_analytic (fun p hp => analyticAt_evalX (aFix U).2 hp) hy.1
      have r4 := rayBdd_of_analytic (fun p hp => analyticAt_sigmaEv hU hp) hy.1
      have r5 := rayBdd_of_analytic (fun p hp => (hcube p hp).1 a b) hy.1
      have r6 := rayBdd_of_analytic hpp hy.1
      have r7 := rayBdd_of_analytic hdinv hy.1
      have r8 := rayBdd_of_analytic (fun p hp => analyticAt_ernstPF_pd (U := U) hp b) hy.1
      have r9 := rayBdd_of_analytic (fun p hp => analyticAt_ernstPF_pd (U := U) hp a) hy.1
      have r10 := rayBdd_of_analytic (fun p hp => analyticAt_sqR p) hy.1
      have r11 := rayBdd_of_analytic (hH a b) hy.1
      exact ((((r1.add r2).add (r3.mul (RayBdd.const _))).add (r4.mul r5)).sub
        ((RayBdd.const 2).mul ((((r6.mul r7).mul (RayBdd.const _)).add
          (r7.mul (((RayBdd.id'.mul (RayBdd.const _)).mul ((RayBdd.const _).mul r8)).add
            (((RayBdd.const _).mul r9).mul (RayBdd.id'.mul (RayBdd.const _)))))).add
          (r10.mul r11))))
    refine hF.congr fun t ht => ?_
    have hp := smul_mem_punctCube hy ht
    have hs : sqR (t • y) = t ^ 2 * sqR y := by
      simp only [sqR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsy := (sqR_pos hy.2).ne'
    have hspos := (sqR_pos hp.2).ne'
    have hdpos := (ernstD_pos (uM := uM) (uJ := uJ) (t • y)).ne'
    have ht0 := ht.1.ne'
    have hm := metricC3_gEv hU hp.1
    rw [residualEv, Matrix.sub_apply, Matrix.of_apply,
      hm.ricci_phys (gEv_gauge_eventually hU hp.1) hp.2,
      trace_eq_sqR_mul_sigmaEv hU hp.1, eulerMat_gEv hp.1, wEv_apply' hp.1]
    simp only [ernstStress, radialT, ernstHF, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, vecMulVec_apply, smul_eq_mul, Pi.smul_apply]
    rw [hs] at hspos ⊢
    field_simp
    ring
  have hG : ∀ a b, RayBdd fun t => (gEv U (t • y))⁻¹ a b := fun a b =>
    rayBdd_of_analytic (fun p hp => (hcube p hp).2 a b) hy.1
  obtain ⟨C1, hC1⟩ := uniform_rayBdd hD
  obtain ⟨C2, hC2⟩ := uniform_rayBdd hG
  exact ⟨max C1 C2, fun t ht a b =>
    ⟨(hC1 t ht a b).trans (le_max_left _ _), (hC2 t ht a b).trans (le_max_right _ _)⟩⟩

end RayBounds

/-! ### The three-dimensional Ricci–Ernst equation of the evaluated solution -/

section RicciErnst

variable {U : Pot2} {x : Fin 3 → ℝ}

/-- **The full three-dimensional Ricci–Ernst equation** `Ric_γ = T` for the physical metric
`γ = s⁻² g` of the evaluated solution on the punctured open cube: the converse half of
Proposition 8, from `𝒦(Ric_γ - T) = 0`, the contracted Bianchi identity, the conservation law
of the Ernst stress, and closure along the rays. -/
theorem ricci_gEv_eq_ernstStress (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hx : x ∈ openCube) (hx0 : x ≠ 0) (l j : Fin 3) :
    ricci (confMetric invSq (gEv U)) (confInv invSq fun y => (gEv U y)⁻¹) l j x =
      ernstStress (evalX U.1) (evalX U.2) x l j := by
  have hD : ∀ y ∈ punctCube, residualEv U y = 0 := by
    refine radial_closure_residual isOpen_punctCube (fun h => h.2 rfl)
      (fun y hy t ht => smul_mem_punctCube hy ht) (fun y hy => metricC3_gEv hU hy.1)
      (fun y hy => gEv_mulVec_self hU (inBox_of_mem_openCube hy.1)) ?_ ?_
      (fun y hy => KopR_ricci_gEv_sub_ernstStress hU hy.1 hy.2)
      (fun y hy j => covDiv_residualEv hU hlap hy j) (fun y hy => residual_ray_bound hU hy)
      (fun y hy => sigma_ray_bound hU hy)
    · intro y hy a b
      have h1 := analyticOnNhd_ricci (analyticOnNhd_phys_gEv (U := U))
        (analyticOnNhd_physInv_gEv hU) a b y hy
      have h2 := analyticAt_ernstStress_gEv (U := U) hy.1 hy.2 a b
      exact (h1.sub h2).differentiableAt
    · intro y hy
      ext a b
      simp only [residualEv, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
        (metricC3_phys_gEv hU hy.1 hy.2).ricci_symm b a, ernstStress_symm _ _ y b a]
  have := congrFun (congrFun (hD x ⟨hx, hx0⟩) l) j
  simp only [residualEv, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply] at this
  linarith

/-- **Prescribed moments give a solution of the three-dimensional Ricci–Ernst system**: for every
STF pair of factorial class there are a dilation `ρ > 0` and an evaluated solution with rescaled
jets `ρⁿ⁺¹ (Mₙ, Jₙ)` whose physical metric `γ = s⁻² g` satisfies `Ric_γ = T` on the punctured
open cube. -/
theorem prescribed_moments_ricci_ernst {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n) ∧
      (∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n) ∧
      ∀ x ∈ openCube, x ≠ 0 → ∀ l j,
        ricci (confMetric invSq (gEv U)) (confInv invSq fun y => (gEv U y)⁻¹) l j x =
          ernstStress (evalX U.1) (evalX U.2) x l j := by
  obtain ⟨ρ, hρ, U, hU, -, -, hjM, hjJ, hlap, -, -⟩ := prescribed_moments_einsteinErnst hM hJ hFM hFJ
  exact ⟨ρ, hρ, U, hU, hjM, hjJ, fun x hx hx0 l j => ricci_gEv_eq_ernstStress hU hlap hx hx0 l j⟩

end RicciErnst

end StationaryEnds
