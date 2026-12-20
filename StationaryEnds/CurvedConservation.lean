module

public import StationaryEnds.OrbitConservation

/-!
# The curved-metric conservation law `eq:cons` and the radial Jacobi identity

For a `C¹` Riemannian metric field `γ` with a differentiable inverse field `γ⁻¹` near a point of
`ℝⁿ` (`MetricNear`): the Levi-Civita symbols `Γᵏᵢⱼ = ½ γᵏˡ (∂ᵢγ_{lj} + ∂ⱼγ_{li} - ∂ₗγᵢⱼ)`
(`christoffel`), the covariant Laplacian `Δ_γ Y = γⁱʲ (∂ᵢ∂ⱼY - Γᵏᵢⱼ ∂ₖY)` (`covLap`) and the
covariant divergence of a two-tensor (`covDiv`).

* Point algebra: symmetry and lowering of `Γ`, metric compatibility and the derivative of the
  inverse (`chrAt_metric_compat`, `chrAt_inv_compat`), and the point form of the divergence
  identity (`einsteinDivAt_eq`).
* `curved_divergence_identity`: for every `C²` map `Y` into a space with a symmetric bilinear form
  `B`, `(div_γ (T - ½ λ γ))ⱼ = 2 B(Δ_γ Y, ∂ⱼ Y)`, where `T_{ab} = 2 B(∂ₐY, ∂_bY)` and
  `λ = tr_γ T`.
* On the Ernst hyperboloid `Z_M² + Z_J² - χ² = -¼` (`minkowski21L`, signature `(+, +, -)`):
  `curved_hyperboloid_trace`, `curved_chi_equation` (`Δ_γ Z_M = 2λ Z_M`, `Δ_γ Z_J = 2λ Z_J` and
  `χ > 0` give `Δ_γ χ = 2λ χ`) and `curved_conservation_law` (`div_γ (T - ½ λ γ) = 0`).
* `radial_jacobi_identity` (eq. (4.4)): for a `C²` metric in the radial gauge `g(x) x = x`
  (`RadialGaugeNear`), with the Euler derivative `W = E g` (`eulerMat`), the ray connection
  `Γ_X = ½ g⁻¹ W` (`rayConn_eq`) and the Jacobi endomorphism `R(·, X) X` (`jacobiEnd`),
  `g R_end = -½ (W + E W) + ¼ W g⁻¹ W`.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix

/-! ### Point algebra of the Levi-Civita connection -/

section PointAlgebra

variable {n : ℕ}

/-- Christoffel symbols `Γᵏᵢⱼ = ½ Σₗ hᵏˡ (∂ᵢ g_{lj} + ∂ⱼ g_{li} - ∂ₗ g_{ij})` of the point data
`h = g⁻¹`, `dg i = ∂ᵢ g`. -/
noncomputable def chrAt (h : Matrix (Fin n) (Fin n) ℝ) (dg : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, h k l * (dg i l j + dg j l i - dg l i j)

theorem symm_apply_of_transpose {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (a b : Fin n) :
    M a b = M b a := by
  have := congrFun (congrFun hM b) a
  simpa using this

theorem chrAt_symm {h : Matrix (Fin n) (Fin n) ℝ} {dg : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hdg : ∀ i, (dg i)ᵀ = dg i) (k i j : Fin n) : chrAt h dg k i j = chrAt h dg k j i := by
  unfold chrAt
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [symm_apply_of_transpose (hdg l) i j]
  ring

/-- Contraction with the inverse: `Σₖ (Σₗ hₖₗ cₗ) gₖⱼ = cⱼ` for symmetric `h` with `h g = 1`. -/
theorem sum_inv_contract {g h : Matrix (Fin n) (Fin n) ℝ} (hh : hᵀ = h) (hhg : h * g = 1)
    (c : Fin n → ℝ) (j : Fin n) : ∑ k, (∑ l, h k l * c l) * g k j = c j := by
  calc ∑ k, (∑ l, h k l * c l) * g k j = ∑ l, c l * ∑ k, h l k * g k j := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [symm_apply_of_transpose hh k l]
        ring
    _ = c j := by
        simp only [← Matrix.mul_apply, hhg, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Lowering the upper index: `Σₖ Γᵏᵢⱼ gₖₘ = ½ (∂ᵢ g_{mj} + ∂ⱼ g_{mi} - ∂ₘ g_{ij})`. -/
theorem chrAt_lower {g h : Matrix (Fin n) (Fin n) ℝ} {dg : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hh : hᵀ = h) (hhg : h * g = 1) (i j m : Fin n) :
    ∑ k, chrAt h dg k i j * g k m = (1 / 2) * (dg i m j + dg j m i - dg m i j) := by
  simp only [chrAt, mul_assoc, ← Finset.mul_sum]
  rw [sum_inv_contract hh hhg (fun l => dg i l j + dg j l i - dg l i j) m]

/-- **Metric compatibility** `Dᵢ g = 0`:
`Σₖ Γᵏᵢₘ g_{kj} + Σₖ Γᵏᵢⱼ g_{mk} = ∂ᵢ g_{mj}`. -/
theorem chrAt_metric_compat {g h : Matrix (Fin n) (Fin n) ℝ}
    {dg : Fin n → Matrix (Fin n) (Fin n) ℝ} (hg : gᵀ = g) (hh : hᵀ = h) (hhg : h * g = 1)
    (hdg : ∀ i, (dg i)ᵀ = dg i) (i m j : Fin n) :
    ∑ k, chrAt h dg k i m * g k j + ∑ k, chrAt h dg k i j * g m k = dg i m j := by
  have e : ∑ k, chrAt h dg k i j * g m k = ∑ k, chrAt h dg k i j * g k m :=
    Finset.sum_congr rfl fun k _ => by rw [symm_apply_of_transpose hg m k]
  rw [e, chrAt_lower hh hhg, chrAt_lower hh hhg, symm_apply_of_transpose (hdg i) j m,
    symm_apply_of_transpose (hdg m) j i, symm_apply_of_transpose (hdg j) i m]
  ring

/-- `Σₐ Σ_b A_{ab} T_{ab} = tr (A Tᵀ)`. -/
theorem sum_sum_mul_eq_trace (A T : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, A a b * T a b = (A * Tᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- **Compatibility of the inverse metric** `Dⱼ g⁻¹ = 0`, contracted with a symmetric tensor:
`Σ (h ∂ⱼg h)_{ab} T_{ab} = 2 Σ h_{ab} Γᵏ_{bj} T_{ak}`. Since `∂ⱼ h = -h ∂ⱼg h`, this is
`∂ⱼ(h^{ab}) T_{ab} = -h^{ab} (Γᵏⱼₐ T_{kb} + Γᵏⱼ_b T_{ak})`. -/
theorem chrAt_inv_compat {h : Matrix (Fin n) (Fin n) ℝ} {dg : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hh : hᵀ = h) {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = T) (j : Fin n) :
    ∑ a, ∑ b, (h * dg j * h) a b * T a b =
      2 * ∑ a, ∑ b, h a b * ∑ k, chrAt h dg k b j * T a k := by
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun l b => dg b l j with hP
  set C : Matrix (Fin n) (Fin n) ℝ := P + dg j - Pᵀ with hC
  set M : Matrix (Fin n) (Fin n) ℝ := h * T * h with hM
  have hMt : Mᵀ = M := by
    rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, hh, hT, Matrix.mul_assoc]
  have hG : ∀ k b, chrAt h dg k b j = (1 / 2) * (h * C) k b := fun k b => by
    simp only [chrAt, Matrix.mul_apply, hC, hP, Matrix.add_apply, Matrix.sub_apply,
      Matrix.transpose_apply, Matrix.of_apply]
  have hR : ∑ a, ∑ b, h a b * ∑ k, chrAt h dg k b j * T a k =
      (1 / 2) * (T * (h * C * h)).trace := by
    generalize hHC : h * C = HC at hG ⊢
    have e1 : ∀ a b, h a b * ∑ k, chrAt h dg k b j * T a k =
        (1 / 2) * ∑ k, h a b * HC k b * T a k := fun a b => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hG]
      ring
    simp only [e1, ← Finset.mul_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    rw [symm_apply_of_transpose hh a b]
    ring
  have hL : ∑ a, ∑ b, (h * dg j * h) a b * T a b = (dg j * M).trace := by
    rw [sum_sum_mul_eq_trace, hT, hM, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact Matrix.trace_mul_comm _ _
  have hcyc : (T * (h * C * h)).trace = (M * C).trace := by
    rw [hM, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hPt : (M * Pᵀ).trace = (M * P).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hMt,
      Matrix.trace_mul_comm]
  rw [hL, hR, hcyc, hC, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, hPt,
    Matrix.trace_mul_comm M (dg j)]
  ring

end PointAlgebra

/-! ### The divergence identity for point data -/

section DivergenceAlgebra

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The covariant Hessian `Dᵢ ∂ⱼ Y = ∂ᵢ∂ⱼ Y - Γᵏᵢⱼ ∂ₖ Y` of point data `y = ∂Y`, `Y2 = ∂²Y`. -/
noncomputable def covHessAt (h : Matrix (Fin n) (Fin n) ℝ) (dg : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → W) (Y2 : Fin n → Fin n → W) (i j : Fin n) : W :=
  Y2 i j - ∑ k, chrAt h dg k i j • y k

/-- The covariant Laplacian `Δ_γ Y = hⁱʲ Dᵢ ∂ⱼ Y` of point data. -/
noncomputable def covLapAt (h : Matrix (Fin n) (Fin n) ℝ) (dg : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → W) (Y2 : Fin n → Fin n → W) : W :=
  ∑ i, ∑ j, h i j • covHessAt h dg y Y2 i j

/-- The stress `T_{ab} = 2 B(∂ₐY, ∂_bY)` of point data. -/
noncomputable def stressAt (B : W →L[ℝ] W →L[ℝ] ℝ) (y : Fin n → W) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => 2 * B (y a) (y b)

/-- Its coordinate derivative `∂ᵢ T_{ab} = 2 (B(∂ᵢ∂ₐY, ∂_bY) + B(∂ₐY, ∂ᵢ∂_bY))`. -/
noncomputable def dStressAt (B : W →L[ℝ] W →L[ℝ] ℝ) (y : Fin n → W) (Y2 : Fin n → Fin n → W)
    (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => 2 * (B (Y2 i a) (y b) + B (y a) (Y2 i b))

/-- The trace `λ = h^{ab} T_{ab}`. -/
noncomputable def traceAt (h T : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ a, ∑ b, h a b * T a b

/-- Its derivative `∂ᵢ λ = (∂ᵢ h)^{ab} T_{ab} + h^{ab} ∂ᵢ T_{ab}` with `∂ᵢ h = -h ∂ᵢg h`. -/
noncomputable def dTraceAt (h : Matrix (Fin n) (Fin n) ℝ) (dg : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (dT : Fin n → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ a, ∑ b, (-(h * dg i * h) a b * T a b + h a b * dT i a b)

/-- The divergence `hⁱᵐ (∂ᵢ S_{mj} - Γᵏᵢₘ S_{kj} - Γᵏᵢⱼ S_{mk})` of `S = T - ½ λ g` for point data. -/
noncomputable def einsteinDivAt (g h : Matrix (Fin n) (Fin n) ℝ)
    (dg : Fin n → Matrix (Fin n) (Fin n) ℝ) (B : W →L[ℝ] W →L[ℝ] ℝ) (y : Fin n → W)
    (Y2 : Fin n → Fin n → W) (j : Fin n) : ℝ :=
  ∑ i, ∑ m, h i m *
    ((dStressAt B y Y2 i m j - (1 / 2) * (dTraceAt h dg (stressAt B y) (dStressAt B y Y2) i * g m j +
        traceAt h (stressAt B y) * dg i m j)) -
      ∑ k, chrAt h dg k i m * (stressAt B y k j - (1 / 2) * traceAt h (stressAt B y) * g k j) -
      ∑ k, chrAt h dg k i j * (stressAt B y m k - (1 / 2) * traceAt h (stressAt B y) * g m k))

theorem stressAt_transpose {B : W →L[ℝ] W →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u) (y : Fin n → W) :
    (stressAt B y)ᵀ = stressAt B y := by
  ext a b
  simp [stressAt, hB (y a) (y b)]

theorem sum_mul_two_mul (c x : Fin n → ℝ) : ∑ k, c k * (2 * x k) = 2 * ∑ k, c k * x k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem B_covHessAt_left (B : W →L[ℝ] W →L[ℝ] ℝ) (h : Matrix (Fin n) (Fin n) ℝ)
    (dg : Fin n → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → W) (Y2 : Fin n → Fin n → W)
    (i m : Fin n) (w : W) :
    B (covHessAt h dg y Y2 i m) w = B (Y2 i m) w - ∑ k, chrAt h dg k i m * B (y k) w := by
  simp [covHessAt, map_sub, map_sum, map_smul]

theorem B_covHessAt_right (B : W →L[ℝ] W →L[ℝ] ℝ) (h : Matrix (Fin n) (Fin n) ℝ)
    (dg : Fin n → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → W) (Y2 : Fin n → Fin n → W)
    (i m : Fin n) (w : W) :
    B w (covHessAt h dg y Y2 i m) = B w (Y2 i m) - ∑ k, chrAt h dg k i m * B w (y k) := by
  simp [covHessAt, map_sub, map_sum, map_smul]

/-- **The covariant derivative of the stress**:
`∂ᵢ T_{mj} - Γᵏᵢₘ T_{kj} - Γᵏᵢⱼ T_{mk} = 2 (B(Dᵢ∂ₘY, ∂ⱼY) + B(∂ₘY, Dᵢ∂ⱼY))`. -/
theorem covariant_stress_at (B : W →L[ℝ] W →L[ℝ] ℝ) (h : Matrix (Fin n) (Fin n) ℝ)
    (dg : Fin n → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → W) (Y2 : Fin n → Fin n → W)
    (i m j : Fin n) :
    dStressAt B y Y2 i m j - ∑ k, chrAt h dg k i m * stressAt B y k j -
        ∑ k, chrAt h dg k i j * stressAt B y m k =
      2 * (B (covHessAt h dg y Y2 i m) (y j) + B (y m) (covHessAt h dg y Y2 i j)) := by
  rw [B_covHessAt_left, B_covHessAt_right]
  simp only [dStressAt, stressAt, Matrix.of_apply, sum_mul_two_mul]
  ring

/-- **The trace derivative is covariant**: `∂ⱼ λ = 4 h^{ab} B(∂ₐY, D_b ∂ⱼ Y)`. -/
theorem dTraceAt_eq {h : Matrix (Fin n) (Fin n) ℝ} {dg : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hh : hᵀ = h) {B : W →L[ℝ] W →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u) (y : Fin n → W)
    {Y2 : Fin n → Fin n → W} (hY2 : ∀ i j, Y2 i j = Y2 j i) (j : Fin n) :
    dTraceAt h dg (stressAt B y) (dStressAt B y Y2) j =
      4 * ∑ a, ∑ b, h a b * B (y a) (covHessAt h dg y Y2 b j) := by
  set X1 := ∑ a, ∑ b, h a b * B (y a) (Y2 j b) with hX1
  set X2 := ∑ a, ∑ b, h a b * ∑ k, chrAt h dg k b j * B (y a) (y k) with hX2
  have hinv : ∑ a, ∑ b, (h * dg j * h) a b * stressAt B y a b = 4 * X2 := by
    rw [chrAt_inv_compat hh (stressAt_transpose hB y) j, hX2]
    simp only [stressAt, Matrix.of_apply, sum_mul_two_mul]
    simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
    ring
  have hswap : ∑ a, ∑ b, h a b * B (Y2 j a) (y b) = X1 := by
    rw [hX1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [symm_apply_of_transpose hh b a, hB]
  have hdT : ∑ a, ∑ b, h a b * dStressAt B y Y2 j a b = 4 * X1 := by
    simp only [dStressAt, Matrix.of_apply, mul_add, mul_left_comm _ (2 : ℝ), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hswap]
    ring
  have hrhs : ∑ a, ∑ b, h a b * B (y a) (covHessAt h dg y Y2 b j) = X1 - X2 := by
    rw [hX1, hX2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [B_covHessAt_right, hY2 b j]
    ring
  have hsplit : dTraceAt h dg (stressAt B y) (dStressAt B y Y2) j =
      -∑ a, ∑ b, (h * dg j * h) a b * stressAt B y a b +
        ∑ a, ∑ b, h a b * dStressAt B y Y2 j a b := by
    simp only [dTraceAt, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  rw [hsplit, hinv, hdT, hrhs]
  ring

/-- **The divergence identity for point data**:
`hⁱᵐ (∂ᵢ S_{mj} - Γᵏᵢₘ S_{kj} - Γᵏᵢⱼ S_{mk}) = 2 B(Δ_γ Y, ∂ⱼ Y)` for `S = T - ½ λ g`. -/
theorem einsteinDivAt_eq {g h : Matrix (Fin n) (Fin n) ℝ} {dg : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hg : gᵀ = g) (hh : hᵀ = h) (hhg : h * g = 1) (hdg : ∀ i, (dg i)ᵀ = dg i)
    {B : W →L[ℝ] W →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u) (y : Fin n → W)
    {Y2 : Fin n → Fin n → W} (hY2 : ∀ i j, Y2 i j = Y2 j i) (j : Fin n) :
    einsteinDivAt g h dg B y Y2 j = 2 * B (covLapAt h dg y Y2) (y j) := by
  set lam := traceAt h (stressAt B y) with hlam
  set dl := dTraceAt h dg (stressAt B y) (dStressAt B y Y2) with hdlD
  have hterm : ∀ i m,
      (dStressAt B y Y2 i m j - (1 / 2) * (dl i * g m j + lam * dg i m j)) -
        ∑ k, chrAt h dg k i m * (stressAt B y k j - (1 / 2) * lam * g k j) -
        ∑ k, chrAt h dg k i j * (stressAt B y m k - (1 / 2) * lam * g m k) =
      2 * (B (covHessAt h dg y Y2 i m) (y j) + B (y m) (covHessAt h dg y Y2 i j)) -
        (1 / 2) * dl i * g m j := fun i m => by
    have e1 : ∑ k, chrAt h dg k i m * (stressAt B y k j - (1 / 2) * lam * g k j) =
        ∑ k, chrAt h dg k i m * stressAt B y k j - (1 / 2) * lam * ∑ k, chrAt h dg k i m * g k j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, chrAt h dg k i j * (stressAt B y m k - (1 / 2) * lam * g m k) =
        ∑ k, chrAt h dg k i j * stressAt B y m k - (1 / 2) * lam * ∑ k, chrAt h dg k i j * g m k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2]
    have hc := chrAt_metric_compat hg hh hhg hdg i m j
    have hs := covariant_stress_at B h dg y Y2 i m j
    linear_combination hs + (1 / 2) * lam * hc
  have hdl : dl j = 4 * ∑ a, ∑ b, h a b * B (y a) (covHessAt h dg y Y2 b j) :=
    dTraceAt_eq (dg := dg) hh hB y hY2 j
  have hgδ : ∀ i, ∑ m, h i m * g m j = if i = j then 1 else 0 := fun i => by
    rw [← Matrix.mul_apply, hhg, Matrix.one_apply]
  have hcomm : ∑ i, ∑ m, h i m * B (y m) (covHessAt h dg y Y2 i j) =
      ∑ a, ∑ b, h a b * B (y a) (covHessAt h dg y Y2 b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [symm_apply_of_transpose hh b a]
  have hlap : B (covLapAt h dg y Y2) (y j) =
      ∑ i, ∑ m, h i m * B (covHessAt h dg y Y2 i m) (y j) := by
    simp [covLapAt, map_sum, map_smul]
  have hδ : ∑ i, ∑ m, h i m * ((1 / 2) * dl i * g m j) = (1 / 2) * dl j := by
    have : ∀ i, ∑ m, h i m * ((1 / 2) * dl i * g m j) =
        (1 / 2) * dl i * ∑ m, h i m * g m j := fun i => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp only [this, hgδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hexp : einsteinDivAt g h dg B y Y2 j =
      2 * ∑ i, ∑ m, h i m * B (covHessAt h dg y Y2 i m) (y j) +
        2 * ∑ i, ∑ m, h i m * B (y m) (covHessAt h dg y Y2 i j) -
        ∑ i, ∑ m, h i m * ((1 / 2) * dl i * g m j) := by
    have e : einsteinDivAt g h dg B y Y2 j = ∑ i, ∑ m, (2 * (h i m * B (covHessAt h dg y Y2 i m) (y j)) +
        2 * (h i m * B (y m) (covHessAt h dg y Y2 i j)) - h i m * ((1 / 2) * dl i * g m j)) := by
      unfold einsteinDivAt
      rw [← hlam, ← hdlD]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      rw [hterm i m]
      ring
    rw [e]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexp, hcomm, hδ, hdl, hlap]
  ring

end DivergenceAlgebra

/-! ### Coordinate calculus -/

section PdCalculus

variable {n : ℕ}

theorem pd_of_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {f' : (Fin n → ℝ) →L[ℝ] V} {x : Fin n → ℝ} (hf : HasFDerivAt f f' x)
    (i : Fin n) : pd i f x = f' (Pi.single i 1) := by
  rw [pd, hf.fderiv]

theorem pd_mul {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  rw [pd_of_hasFDerivAt (hf.hasFDerivAt.fun_mul hg.hasFDerivAt), pd, pd]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    pd i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd i (f k) x := by
  rw [pd_of_hasFDerivAt (HasFDerivAt.fun_sum fun k hk => (hf k hk).hasFDerivAt)]
  simp only [FunLike.coe_sum, Finset.sum_apply, pd]

theorem pd_sub {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  rw [pd_of_hasFDerivAt (hf.hasFDerivAt.fun_sub hg.hasFDerivAt), pd, pd]
  rfl

theorem pd_eventually_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {x : Fin n → ℝ} {c : V} (hf : f =ᶠ[𝓝 x] fun _ => c) (i : Fin n) :
    pd i f x = 0 := by
  rw [pd, hf.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

theorem pd_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : (Fin n → ℝ) → V} {x : Fin n → ℝ} (hfg : f =ᶠ[𝓝 x] g) (i : Fin n) :
    pd i f x = pd i g x := by
  rw [pd, pd, hfg.fderiv_eq]

theorem differentiableAt_stressT {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) {Y : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hD : DifferentiableAt ℝ (fderiv ℝ Y) x) (a b : Fin n) :
    DifferentiableAt ℝ (stressT B Y a b) x :=
  ((B.hasFDerivAt_of_bilinear (hasFDerivAt_pd hD a) (hasFDerivAt_pd hD b)).const_mul
    2).differentiableAt

/-- `∂ᵢ T_{ab} = 2 (B(∂ᵢ∂ₐY, ∂_bY) + B(∂ₐY, ∂ᵢ∂_bY))`. -/
theorem pd_stressT {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) {Y : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hD : DifferentiableAt ℝ (fderiv ℝ Y) x) (i a b : Fin n) :
    pd i (stressT B Y a b) x =
      2 * (B (pd i (pd a Y) x) (pd b Y x) + B (pd a Y x) (pd i (pd b Y) x)) := by
  have hbil := (B.hasFDerivAt_of_bilinear (hasFDerivAt_pd hD a) (hasFDerivAt_pd hD b))
  rw [show stressT B Y a b = fun y => 2 * B (pd a Y y) (pd b Y y) from rfl, pd,
    fderiv_const_mul hbil.differentiableAt, _root_.smul_apply, smul_eq_mul,
    fderiv_bil_apply B (hasFDerivAt_pd hD a) (hasFDerivAt_pd hD b), pd_pd hD, pd_pd hD]
  rfl

end PdCalculus

/-! ### The curved conservation law for fields -/

section CurvedFields

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The coordinate derivative `∂ᵢ γ(x)` of a matrix field, entrywise. -/
noncomputable def dMat (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => pd i (fun y => γ y a b) x

/-- The coordinate Christoffel symbols `Γᵏᵢⱼ(x)` of a metric field `γ` with inverse field `γi`. -/
noncomputable def christoffel (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k i j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  chrAt (γi x) (fun l => dMat γ l x) k i j

/-- The covariant Laplacian `Δ_γ Y = γⁱʲ (∂ᵢ∂ⱼ Y - Γᵏᵢⱼ ∂ₖ Y)`. -/
noncomputable def covLap (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Y : (Fin n → ℝ) → W) (x : Fin n → ℝ) : W :=
  covLapAt (γi x) (fun l => dMat γ l x) (fun k => pd k Y x) (fun i j => pd i (pd j Y) x)

/-- The curved trace `λ = tr_γ T = γ^{ab} T_{ab}`. -/
noncomputable def curvedTrace (γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (B : W →L[ℝ] W →L[ℝ] ℝ) (Y : (Fin n → ℝ) → W) (x : Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, γi x a b * stressT B Y a b x

/-- The trace-reversed stress `T - ½ λ γ`. -/
noncomputable def einsteinStress (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (B : W →L[ℝ] W →L[ℝ] ℝ) (Y : (Fin n → ℝ) → W) (m j : Fin n) (x : Fin n → ℝ) : ℝ :=
  stressT B Y m j x - (1 / 2) * curvedTrace γi B Y x * γ x m j

/-- The covariant divergence `(div_γ S)ⱼ = γ^{im} (∂ᵢ S_{mj} - Γᵏᵢₘ S_{kj} - Γᵏᵢⱼ S_{mk})`. -/
noncomputable def covDiv (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (S : Fin n → Fin n → (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ m, γi x i m * (pd i (S m j) x - ∑ k, christoffel γ γi k i m x * S k j x -
    ∑ k, christoffel γ γi k i j x * S m k x)

/-- A `C¹` Riemannian metric field near `x` with a differentiable inverse field. -/
structure MetricNear (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop where
  diff : ∀ a b, DifferentiableAt ℝ (fun y => γ y a b) x
  diffInv : ∀ a b, DifferentiableAt ℝ (fun y => γi y a b) x
  inv : ∀ᶠ y in 𝓝 x, γ y * γi y = 1
  symm : ∀ᶠ y in 𝓝 x, (γ y)ᵀ = γ y

namespace MetricNear

variable {γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

theorem symm_at (hγ : MetricNear γ γi x) : (γ x)ᵀ = γ x := hγ.symm.self_of_nhds

theorem inv_mul (hγ : MetricNear γ γi x) : γi x * γ x = 1 :=
  mul_eq_one_comm.mp hγ.inv.self_of_nhds

theorem inv_symm (hγ : MetricNear γ γi x) : (γi x)ᵀ = γi x := by
  have h1 : (γi x)ᵀ * γ x = 1 := by
    have := congrArg Matrix.transpose hγ.inv.self_of_nhds
    rwa [Matrix.transpose_mul, hγ.symm_at, Matrix.transpose_one] at this
  calc (γi x)ᵀ = (γi x)ᵀ * (γ x * γi x) := by rw [hγ.inv.self_of_nhds, Matrix.mul_one]
    _ = γi x := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem dMat_symm (hγ : MetricNear γ γi x) (i : Fin n) : (dMat γ i x)ᵀ = dMat γ i x := by
  ext a b
  simp only [Matrix.transpose_apply, dMat, Matrix.of_apply]
  exact pd_congr (hγ.symm.mono fun y hy => (symm_apply_of_transpose hy a b).symm) i

/-- **The derivative of the inverse metric** `∂ᵢ γ⁻¹ = -γ⁻¹ ∂ᵢγ γ⁻¹`. -/
theorem dMat_inv (hγ : MetricNear γ γi x) (i : Fin n) :
    dMat γi i x = -(γi x * dMat γ i x * γi x) := by
  have hprod : dMat γ i x * γi x + γ x * dMat γi i x = 0 := by
    ext a b
    have hev : (fun y => ∑ k, γ y a k * γi y k b) =ᶠ[𝓝 x] fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) a b :=
      hγ.inv.mono fun y hy => by
        have := congrFun (congrFun hy a) b
        simpa [Matrix.mul_apply] using this
    have h0 := pd_eventually_const hev i
    rw [pd_sum (f := fun k y => γ y a k * γi y k b) _
      (fun k _ => (hγ.diff a k).fun_mul (hγ.diffInv k b))] at h0
    simp only [pd_mul (hγ.diff _ _) (hγ.diffInv _ _)] at h0
    simp only [Matrix.add_apply, Matrix.mul_apply, dMat, Matrix.of_apply, Matrix.zero_apply,
      ← Finset.sum_add_distrib]
    exact h0
  have h := congrArg (γi x * ·) hprod
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, hγ.inv_mul, Matrix.one_mul] at h
  exact eq_neg_of_add_eq_zero_right h

end MetricNear

theorem differentiableAt_curvedTrace {γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hγ : MetricNear γ γi x) (B : W →L[ℝ] W →L[ℝ] ℝ) {Y : (Fin n → ℝ) → W}
    (hD : DifferentiableAt ℝ (fderiv ℝ Y) x) : DifferentiableAt ℝ (curvedTrace γi B Y) x := by
  unfold curvedTrace
  exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    (hγ.diffInv a b).fun_mul (differentiableAt_stressT B hD a b)

/-- `∂ᵢ λ` equals the point expression `dTraceAt`. -/
theorem pd_curvedTrace {γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hγ : MetricNear γ γi x) (B : W →L[ℝ] W →L[ℝ] ℝ) {Y : (Fin n → ℝ) → W}
    (hD : DifferentiableAt ℝ (fderiv ℝ Y) x) (i : Fin n) :
    pd i (curvedTrace γi B Y) x =
      dTraceAt (γi x) (fun l => dMat γ l x) (stressAt B fun k => pd k Y x)
        (dStressAt B (fun k => pd k Y x) fun i j => pd i (pd j Y) x) i := by
  unfold curvedTrace
  rw [pd_sum (f := fun a y => ∑ b, γi y a b * stressT B Y a b y) _
    fun a _ => DifferentiableAt.fun_sum fun b _ =>
      (hγ.diffInv a b).fun_mul (differentiableAt_stressT B hD a b)]
  unfold dTraceAt
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_sum (f := fun b y => γi y a b * stressT B Y a b y) _
    fun b _ => (hγ.diffInv a b).fun_mul (differentiableAt_stressT B hD a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pd_mul (hγ.diffInv a b) (differentiableAt_stressT B hD a b), pd_stressT B hD]
  have hdi := congrFun (congrFun (hγ.dMat_inv i) a) b
  simp only [dMat, Matrix.of_apply] at hdi
  rw [hdi]
  simp only [stressAt, dStressAt, Matrix.of_apply, stressT, Matrix.neg_apply, dMat]

/-- `∂ᵢ (T - ½ λ γ)_{mj}` in point form. -/
theorem pd_einsteinStress {γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hγ : MetricNear γ γi x) (B : W →L[ℝ] W →L[ℝ] ℝ) {Y : (Fin n → ℝ) → W}
    (hD : DifferentiableAt ℝ (fderiv ℝ Y) x) (i m j : Fin n) :
    pd i (einsteinStress γ γi B Y m j) x =
      dStressAt B (fun k => pd k Y x) (fun i j => pd i (pd j Y) x) i m j -
        (1 / 2) * (dTraceAt (γi x) (fun l => dMat γ l x) (stressAt B fun k => pd k Y x)
          (dStressAt B (fun k => pd k Y x) fun i j => pd i (pd j Y) x) i * γ x m j +
          traceAt (γi x) (stressAt B fun k => pd k Y x) * dMat γ i x m j) := by
  have hlam := differentiableAt_curvedTrace hγ B hD
  have hlamg : DifferentiableAt ℝ (fun y => (1 / 2) * curvedTrace γi B Y y * γ y m j) x :=
    (hlam.const_mul _).fun_mul (hγ.diff m j)
  unfold einsteinStress
  rw [pd_sub (differentiableAt_stressT B hD m j) hlamg, pd_stressT B hD,
    pd_mul (hlam.const_mul _) (hγ.diff m j)]
  rw [show (fun y => (1 / 2 : ℝ) * curvedTrace γi B Y y) = fun y => (1 / 2 : ℝ) * curvedTrace γi B Y y
    from rfl, pd_mul (differentiableAt_const _) hlam, pd_curvedTrace hγ B hD,
    pd_eventually_const (Filter.Eventually.of_forall fun _ => rfl)]
  simp only [dStressAt, Matrix.of_apply, dMat, traceAt, stressAt, curvedTrace, stressT]
  ring

/-- **The curved divergence identity** (`eq:cons`, first equality, line 183 of the companion note).
For any `C¹` metric field `γ` with differentiable inverse `γi` near `x`, any symmetric bilinear
form `B` and any map `Y` that is `C²` at `x`,
`div_γ (T - ½ λ γ)ⱼ = 2 B(Δ_γ Y, ∂ⱼ Y)` with `T = 2 B(dY, dY)`, `λ = tr_γ T` and the Levi-Civita
connection of `γ`. The Christoffel symbols cancel because `Dᵢ ∂ⱼ Y` is symmetric and `Dγ = 0`. -/
theorem curved_divergence_identity {γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hγ : MetricNear γ γi x) {B : W →L[ℝ] W →L[ℝ] ℝ}
    (hB : ∀ u v, B u v = B v u) {Y : (Fin n → ℝ) → W} (hY : ContDiffAt ℝ 2 Y x) (j : Fin n) :
    covDiv γ γi (einsteinStress γ γi B Y) j x = 2 * B (covLap γ γi Y x) (pd j Y x) := by
  have hD := differentiableAt_fderiv_of_contDiffAt hY
  have hsymm := hY.isSymmSndFDerivAt (n := 2) (by simp)
  have hY2 : ∀ i j, pd i (pd j Y) x = pd j (pd i Y) x := fun i j => by
    rw [pd_pd hD, pd_pd hD, hsymm]
  have e : covDiv γ γi (einsteinStress γ γi B Y) j x =
      einsteinDivAt (γ x) (γi x) (fun l => dMat γ l x) B (fun k => pd k Y x)
        (fun i j => pd i (pd j Y) x) j := by
    unfold covDiv einsteinDivAt
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    rw [pd_einsteinStress hγ B hD]
    rfl
  rw [e, einsteinDivAt_eq hγ.symm_at hγ.inv_symm hγ.inv_mul hγ.dMat_symm hB _ hY2]
  rfl

end CurvedFields

/-! ### Components, the curved hyperboloid identity and `eq:cons` -/

section CurvedHyperboloid

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Linear components** commute with the covariant Laplacian: `Δ_γ (ℓ ∘ Y) = ℓ (Δ_γ Y)`. -/
theorem covLap_clm_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ℓ : W →L[ℝ] V) {Y : (Fin n → ℝ) → W}
    {x : Fin n → ℝ} (hY : ContDiffAt ℝ 2 Y x) :
    covLap γ γi (fun y => ℓ (Y y)) x = ℓ (covLap γ γi Y x) := by
  have hD := differentiableAt_fderiv_of_contDiffAt hY
  have hev : ∀ j, pd j (fun y => ℓ (Y y)) =ᶠ[𝓝 x] fun y => ℓ (pd j Y y) := fun j => by
    filter_upwards [hY.eventually (by simp)] with y hy
    rw [pd, pd, fderiv_fun_comp y ℓ.differentiableAt (hy.differentiableAt (by norm_num)),
      ContinuousLinearMap.fderiv]
    rfl
  have h1 : ∀ k, pd k (fun y => ℓ (Y y)) x = ℓ (pd k Y x) := fun k => (hev k).self_of_nhds
  have h2 : ∀ i j, pd i (pd j fun y => ℓ (Y y)) x = ℓ (pd i (pd j Y) x) := fun i j => by
    rw [pd, (hev j).fderiv_eq, fderiv_fun_comp x ℓ.differentiableAt
      (hasFDerivAt_pd hD j).differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  simp only [covLap, h1, h2, covLapAt, covHessAt, map_sum, map_smul, map_sub]

/-- **The curved hyperboloid identity** `2 B(Y, Δ_γ Y) + λ = 0` on an open set where `B(Y, Y)` is
constant (`½ Δ_γ ⟨Y, Y⟩ = ⟨Y, Δ_γ Y⟩ + ½ λ`), for any metric field `γ` with inverse `γi`. -/
theorem curved_hyperboloid_trace {B : W →L[ℝ] W →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {Y : (Fin n → ℝ) → W} (hY : ContDiffOn ℝ 2 Y U)
    {c : ℝ} (hc : ∀ y ∈ U, B (Y y) (Y y) = c) {x : Fin n → ℝ} (hx : x ∈ U)
    (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    2 * B (Y x) (covLap γ γi Y x) + curvedTrace γi B Y x = 0 := by
  have htan : ∀ y ∈ U, ∀ j, B (Y y) (pd j Y y) = 0 := fun y hy =>
    (hyperboloid_tangent_trace hB hU hY hc hy).1
  have hYx : ContDiffAt ℝ 2 Y x := hY.contDiffAt (hU.mem_nhds hx)
  have hD := differentiableAt_fderiv_of_contDiffAt hYx
  have hdY : HasFDerivAt Y (fderiv ℝ Y x) x := (hYx.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : ∀ i j, B (Y x) (pd i (pd j Y) x) = -B (pd i Y x) (pd j Y x) := fun i j => by
    have hz : (fun z => B (Y z) (pd j Y z)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => htan z hz j
    have h0 := pd_eventually_const hz i
    rw [pd, fderiv_bil_apply B hdY (hasFDerivAt_pd hD j)] at h0
    have e : (fderiv ℝ (fderiv ℝ Y) x).flip (Pi.single j 1) (Pi.single i 1) = pd i (pd j Y) x := by
      rw [pd_pd hD]; rfl
    rw [e] at h0
    change B (pd i Y x) (pd j Y x) + B (Y x) (pd i (pd j Y) x) = 0 at h0
    linarith
  have hL : B (Y x) (covLap γ γi Y x) = -∑ i, ∑ j, γi x i j * B (pd i Y x) (pd j Y x) := by
    simp only [covLap, covLapAt, map_sum, map_smul, smul_eq_mul, B_covHessAt_right, htan x hx,
      mul_zero, Finset.sum_const_zero, sub_zero, h2, mul_neg, Finset.sum_neg_distrib]
  rw [hL, curvedTrace]
  simp only [stressT, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
  ring

/-- **`Δ_γ χ = 2λ χ` from the two `Z` components** on the hyperboloid `Z_M² + Z_J² - χ² = -1/4`
with `χ > 0`, for any metric field: then the full vector equation `Δ_γ Y = 2λ Y` holds. -/
theorem curved_chi_equation {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {Y : (Fin n → ℝ) → Fin 3 → ℝ} (hY : ContDiffOn ℝ 2 Y U)
    (hc : ∀ y ∈ U, minkowski21L (Y y) (Y y) = -1 / 4) {x : Fin n → ℝ} (hx : x ∈ U)
    (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hZM : covLap γ γi (fun y => Y y 0) x = 2 * curvedTrace γi minkowski21L Y x * Y x 0)
    (hZJ : covLap γ γi (fun y => Y y 1) x = 2 * curvedTrace γi minkowski21L Y x * Y x 1)
    (hχ : 0 < Y x 2) :
    covLap γ γi (fun y => Y y 2) x = 2 * curvedTrace γi minkowski21L Y x * Y x 2 ∧
      covLap γ γi Y x = (2 * curvedTrace γi minkowski21L Y x) • Y x := by
  have hYx : ContDiffAt ℝ 2 Y x := hY.contDiffAt (hU.mem_nhds hx)
  have hcomp : ∀ k : Fin 3, covLap γ γi (fun y => Y y k) x = covLap γ γi Y x k := fun k => by
    have h := covLap_clm_comp γ γi (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) hYx
    simp only [ContinuousLinearMap.proj_apply] at h
    exact h
  set lam := curvedTrace γi minkowski21L Y x
  have htr := curved_hyperboloid_trace minkowski21L_symm hU hY hc hx γ γi
  have hhyp := hc x hx
  simp only [minkowski21L_apply, minkowski21] at htr hhyp
  rw [← hcomp 0, ← hcomp 1, hZM, hZJ] at htr
  have h2 : covLap γ γi Y x 2 = 2 * lam * Y x 2 := by
    have : Y x 2 * (covLap γ γi Y x 2 - 2 * lam * Y x 2) = 0 := by
      linear_combination (-1 / 2 : ℝ) * htr + (2 * lam) * hhyp
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hχ.ne')
  have h0 : covLap γ γi Y x 0 = 2 * lam * Y x 0 := by rw [← hcomp 0, hZM]
  have h1 : covLap γ γi Y x 1 = 2 * lam * Y x 1 := by rw [← hcomp 1, hZJ]
  refine ⟨by rw [hcomp 2, h2], funext fun k => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- **The curved conservation law `eq:cons`** (`div_γ (T - ½ λ γ) = 2 ⟨Δ_γ Y, dY⟩ = 0`): on the
Ernst hyperboloid with `χ > 0`, `Δ_γ Z_M = 2λ Z_M` and `Δ_γ Z_J = 2λ Z_J` force
`div_γ (T - ½ λ γ) = 0` for any `C¹` metric field `γ` with differentiable inverse, before any
Ricci equation is imposed. -/
theorem curved_conservation_law {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {Y : (Fin n → ℝ) → Fin 3 → ℝ} (hY : ContDiffOn ℝ 2 Y U)
    (hc : ∀ y ∈ U, minkowski21L (Y y) (Y y) = -1 / 4) {x : Fin n → ℝ} (hx : x ∈ U)
    {γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hγ : MetricNear γ γi x)
    (hZM : covLap γ γi (fun y => Y y 0) x = 2 * curvedTrace γi minkowski21L Y x * Y x 0)
    (hZJ : covLap γ γi (fun y => Y y 1) x = 2 * curvedTrace γi minkowski21L Y x * Y x 1)
    (hχ : 0 < Y x 2) (j : Fin n) :
    covDiv γ γi (einsteinStress γ γi minkowski21L Y) j x = 0 := by
  rw [curved_divergence_identity hγ minkowski21L_symm (hY.contDiffAt (hU.mem_nhds hx)) j,
    (curved_chi_equation hU hY hc hx γ γi hZM hZJ hχ).2, map_smul, _root_.smul_apply,
    smul_eq_mul, (hyperboloid_tangent_trace minkowski21L_symm hU hY hc hx).1 j]
  ring

end CurvedHyperboloid

/-! ### The radial Jacobi curvature identity (4.4) -/

section RadialJacobi

variable {n : ℕ}

/-- The Euler derivative `W = E g = Σₐ xₐ ∂ₐ g` of a matrix field. -/
noncomputable def eulerMat (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ a, x a • dMat g a x

/-- The connection matrix along the radial field `X = x`: `(Γ_X)ᵏᵢ = Σⱼ Γᵏᵢⱼ xⱼ`. -/
noncomputable def rayConn (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k i => ∑ j, christoffel g gi k i j x * x j

/-- The coordinate Riemann tensor `Rᵏₗᵢⱼ = ∂ᵢ Γᵏⱼₗ - ∂ⱼ Γᵏᵢₗ + Γᵏᵢₘ Γᵐⱼₗ - Γᵏⱼₘ Γᵐᵢₗ`, so that
`R(∂ᵢ, ∂ⱼ) ∂ₗ = Rᵏₗᵢⱼ ∂ₖ` for `R(X, Y) = [D_X, D_Y] - D_{[X,Y]}`. -/
noncomputable def riemann (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k l i j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  pd i (christoffel g gi k j l) x - pd j (christoffel g gi k i l) x +
    ∑ m, christoffel g gi k i m x * christoffel g gi m j l x -
    ∑ m, christoffel g gi k j m x * christoffel g gi m i l x

/-- The radial Jacobi operator `v ↦ R(v, X) X`, `X = x`, as a matrix: column `v` is
`Σⱼ Σₗ xⱼ xₗ Rᵏₗᵥⱼ`. -/
noncomputable def jacobiEnd (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k v => ∑ j, ∑ l, x j * x l * riemann g gi k l v j x

theorem pd_coord (i j : Fin n) (y : Fin n → ℝ) :
    pd i (fun z : Fin n → ℝ => z j) y = if j = i then 1 else 0 := by
  rw [pd_of_hasFDerivAt (hasFDerivAt_apply j y)]
  simp [Pi.single_apply]

theorem differentiableAt_coord (j : Fin n) (y : Fin n → ℝ) :
    DifferentiableAt ℝ (fun z : Fin n → ℝ => z j) y :=
  (hasFDerivAt_apply j y).differentiableAt

theorem eulerMat_apply (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a b : Fin n) :
    eulerMat g x a b = ∑ c, x c * pd c (fun y => g y a b) x := by
  simp [eulerMat, Matrix.sum_apply, dMat]

/-- **The differentiated gauge** `∂ᵢ (g_{lj} xʲ) = δ_{li}`: `(∂ᵢ g_{lj}) xʲ = δ_{li} - g_{li}`. -/
theorem gauge_pd {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hgd : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y)
    (hgauge : ∀ᶠ z in 𝓝 y, g z *ᵥ z = z) (i l : Fin n) :
    ∑ j, dMat g i y l j * y j = (if l = i then 1 else 0) - g y l i := by
  have hev : (fun z => ∑ j, g z l j * z j) =ᶠ[𝓝 y] fun z => z l :=
    hgauge.mono fun z hz => by
      have := congrFun hz l
      simpa [Matrix.mulVec, dotProduct] using this
  have h := pd_congr hev i
  rw [pd_sum (f := fun j z => g z l j * z j) _
    (fun j _ => (hgd l j).fun_mul (differentiableAt_coord j y))] at h
  simp only [pd_mul (hgd _ _) (differentiableAt_coord _ _), pd_coord, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [dMat, Matrix.of_apply]
  linarith

/-- **The radial field is annihilated by `W`**: `W x = 0` in the gauge `g x = x`. -/
theorem eulerMat_mulVec_self {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hgd : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y)
    (hgauge : ∀ᶠ z in 𝓝 y, g z *ᵥ z = z) : eulerMat g y *ᵥ y = 0 := by
  have hg := hgauge.self_of_nhds
  funext l
  have hl := congrFun hg l
  simp only [Matrix.mulVec, dotProduct] at hl
  simp only [Matrix.mulVec, dotProduct, eulerMat_apply, Pi.zero_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ c, ∑ j, y c * pd c (fun z => g z l j) y * y j =
      y c * ((if l = c then 1 else 0) - g y l c) := fun c => by
    rw [← gauge_pd hgd hgauge c l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [dMat, Matrix.of_apply]; ring
  simp only [e, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← hl]
  simp only [mul_comm]
  ring

/-- **The radial connection matrix** `Γ_X = ½ g⁻¹ W` in the gauge `g x = x`
(so `C = D^g X = I + ½ g⁻¹ W`). -/
theorem rayConn_eq {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hgd : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y) (hsym : (g y)ᵀ = g y)
    (hgauge : ∀ᶠ z in 𝓝 y, g z *ᵥ z = z) :
    rayConn g gi y = (1 / 2 : ℝ) • (gi y * eulerMat g y) := by
  ext k i
  simp only [rayConn, christoffel, chrAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  have e : ∀ l, ∑ j, (dMat g i y l j + dMat g j y l i - dMat g l y i j) * y j =
      eulerMat g y l i := fun l => by
    have h1 := gauge_pd hgd hgauge i l
    have h2 := gauge_pd hgd hgauge l i
    rw [eulerMat_apply]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2,
      symm_apply_of_transpose hsym l i]
    have h3 : ∑ j, dMat g j y l i * y j = ∑ c, y c * pd c (fun z => g z l i) y :=
      Finset.sum_congr rfl fun c _ => by simp only [dMat, Matrix.of_apply]; ring
    rw [h3]
    by_cases hli : l = i
    · subst hli; ring
    · have hil : i ≠ l := Ne.symm hli
      simp only [hli, hil, ↓reduceIte]
      ring
  rw [Finset.mul_sum]
  calc ∑ j, 1 / 2 * (∑ l, gi y k l * (dMat g i y l j + dMat g j y l i - dMat g l y i j)) * y j
      = 1 / 2 * ∑ l, gi y k l * ∑ j, (dMat g i y l j + dMat g j y l i - dMat g l y i j) * y j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ l, 1 / 2 * (gi y k l * eulerMat g y l i) := by
        simp only [e, Finset.mul_sum]

theorem pd_const_mul {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (c : ℝ)
    (i : Fin n) : pd i (fun y => c * f y) x = c * pd i f x := by
  rw [pd_mul (differentiableAt_const c) hf,
    pd_eventually_const (Filter.Eventually.of_forall fun _ => rfl)]
  ring

/-- Hypotheses of the radial Jacobi identity: a `C²` metric field with differentiable inverse, in
the radial gauge `g x = x` near `x`. -/
structure RadialGaugeNear (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Prop where
  smooth : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x
  diffInv : ∀ a b, DifferentiableAt ℝ (fun y => gi y a b) x
  inv : ∀ᶠ y in 𝓝 x, g y * gi y = 1
  symm : ∀ᶠ y in 𝓝 x, (g y)ᵀ = g y
  gauge : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y

namespace RadialGaugeNear

variable {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

theorem metricNear (h : RadialGaugeNear g gi x) : MetricNear g gi x where
  diff a b := (h.smooth a b).differentiableAt (by norm_num)
  diffInv := h.diffInv
  inv := h.inv
  symm := h.symm

theorem diff_eventually (h : RadialGaugeNear g gi x) :
    ∀ᶠ y in 𝓝 x, ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y :=
  Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
    ((h.smooth a b).eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

theorem diff_dMat (h : RadialGaugeNear g gi x) (i a b : Fin n) :
    DifferentiableAt ℝ (fun y => dMat g i y a b) x :=
  (hasFDerivAt_pd (differentiableAt_fderiv_of_contDiffAt (h.smooth a b)) i).differentiableAt

theorem diff_christoffel (h : RadialGaugeNear g gi x) (k i j : Fin n) :
    DifferentiableAt ℝ (christoffel g gi k i j) x := by
  unfold christoffel chrAt
  exact (DifferentiableAt.fun_sum fun l _ => (h.diffInv k l).fun_mul
    (((h.diff_dMat i l j).fun_add (h.diff_dMat j l i)).fun_sub (h.diff_dMat l i j))).const_mul _

theorem diff_eulerMat (h : RadialGaugeNear g gi x) (a b : Fin n) :
    DifferentiableAt ℝ (fun y => eulerMat g y a b) x := by
  simp only [eulerMat_apply]
  exact DifferentiableAt.fun_sum fun c _ => (differentiableAt_coord c x).fun_mul (h.diff_dMat c a b)

theorem rayConn_eventually (h : RadialGaugeNear g gi x) :
    ∀ᶠ y in 𝓝 x, rayConn g gi y = (1 / 2 : ℝ) • (gi y * eulerMat g y) := by
  filter_upwards [h.diff_eventually, h.symm, h.gauge.eventually_nhds] with y hd hs hga
  exact rayConn_eq hd hs hga

theorem rayConn_mulVec_eventually (h : RadialGaugeNear g gi x) :
    ∀ᶠ y in 𝓝 x, rayConn g gi y *ᵥ y = 0 := by
  filter_upwards [h.rayConn_eventually, h.diff_eventually, h.gauge.eventually_nhds] with y hr hd hga
  rw [hr, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, eulerMat_mulVec_self hd hga,
    Matrix.mulVec_zero, smul_zero]

end RadialGaugeNear

theorem sum_ite_eq_mul (v : Fin n) (F : Fin n → ℝ) :
    ∑ j, (if j = v then (1 : ℝ) else 0) * F j = F v := by
  simp

/-- The radial connection `Γ_X` and its Euler derivative `E Γ_X` as real arrays. -/
noncomputable def rayConnF (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k v : Fin n)
    (y : Fin n → ℝ) : ℝ :=
  ∑ l, christoffel g gi k v l y * y l

/-- **The contracted Riemann tensor along rays**: `R(·, X) X = -Γ_X - E Γ_X - Γ_X²`
(equivalently `C - C² - E C` for `C = I + Γ_X`), whenever `Σ xⱼ xₗ Γᵏⱼₗ` vanishes near `x`. -/
theorem jacobiEnd_apply_eq {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hsymΓ : ∀ k i j, christoffel g gi k i j x = christoffel g gi k j i x)
    (hdiffΓ : ∀ k i j, DifferentiableAt ℝ (christoffel g gi k i j) x)
    (hf0 : ∀ k, (fun y => ∑ j, ∑ l, y j * y l * christoffel g gi k j l y) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ)) (k v : Fin n) :
    jacobiEnd g gi x k v = -rayConnF g gi k v x - ∑ a, x a * pd a (rayConnF g gi k v) x -
      ∑ m, rayConnF g gi k m x * rayConnF g gi m v x := by
  set Γ := christoffel g gi with hΓ
  have hfx : ∀ m, ∑ j, ∑ l, x j * x l * Γ m j l x = 0 := fun m => (hf0 m).self_of_nhds
  have hdc := differentiableAt_coord (n := n)
  -- Term 1: `Σ xⱼ xₗ ∂ᵥ Γᵏⱼₗ = -2 (Γ_X)ᵏᵥ`, from `∂ᵥ (Σ yⱼ yₗ Γᵏⱼₗ) = 0`
  have hT1 : ∑ j, ∑ l, x j * x l * pd v (Γ k j l) x = -2 * rayConnF g gi k v x := by
    have hd : ∀ j l, DifferentiableAt ℝ (fun y : Fin n → ℝ => y j * y l * Γ k j l y) x :=
      fun j l => ((hdc j x).fun_mul (hdc l x)).fun_mul (hdiffΓ k j l)
    have h := pd_eventually_const (hf0 k) v
    rw [pd_sum (f := fun j y => ∑ l, y j * y l * Γ k j l y) _
      (fun j _ => DifferentiableAt.fun_sum fun l _ => hd j l)] at h
    have hj : ∀ j, pd v (fun y => ∑ l, y j * y l * Γ k j l y) x =
        ∑ l, ((if j = v then 1 else 0) * (x l * Γ k j l x) +
          (if l = v then 1 else 0) * (x j * Γ k j l x) + x j * x l * pd v (Γ k j l) x) :=
      fun j => by
        rw [pd_sum (f := fun l y => y j * y l * Γ k j l y) _ (fun l _ => hd j l)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [pd_mul ((hdc j x).fun_mul (hdc l x)) (hdiffΓ k j l), pd_mul (hdc j x) (hdc l x),
          pd_coord, pd_coord]
        ring
    simp only [hj, Finset.sum_add_distrib] at h
    have e1 : ∑ j, ∑ l, (if j = v then (1 : ℝ) else 0) * (x l * Γ k j l x) = rayConnF g gi k v x := by
      simp only [← Finset.mul_sum]
      rw [sum_ite_eq_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∑ j, ∑ l, (if l = v then (1 : ℝ) else 0) * (x j * Γ k j l x) = rayConnF g gi k v x := by
      simp only [sum_ite_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hsymΓ k j v]; ring
    rw [e1, e2] at h
    linarith
  -- Term 2: `Σ xⱼ xₗ ∂ⱼ Γᵏᵥₗ = E(Γ_X)ᵏᵥ - (Γ_X)ᵏᵥ`
  have hT2 : ∑ j, ∑ l, x j * x l * pd j (Γ k v l) x =
      ∑ a, x a * pd a (rayConnF g gi k v) x - rayConnF g gi k v x := by
    have ha : ∀ a, pd a (rayConnF g gi k v) x =
        ∑ l, (pd a (Γ k v l) x * x l + Γ k v l x * (if l = a then 1 else 0)) := fun a => by
      unfold rayConnF
      rw [pd_sum (f := fun l y => Γ k v l y * y l) _
        (fun l _ => (hdiffΓ k v l).fun_mul (hdc l x))]
      exact Finset.sum_congr rfl fun l _ => by rw [pd_mul (hdiffΓ k v l) (hdc l x), pd_coord]
    have hsum : ∑ a, x a * pd a (rayConnF g gi k v) x =
        ∑ j, ∑ l, x j * x l * pd j (Γ k v l) x + rayConnF g gi k v x := by
      simp only [ha, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      · unfold rayConnF
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
    linarith
  -- Term 3 vanishes, Term 4 is `Γ_X²`
  have hT3 : ∑ j, ∑ l, x j * x l * ∑ m, Γ k v m x * Γ m j l x = 0 := by
    calc ∑ j, ∑ l, x j * x l * ∑ m, Γ k v m x * Γ m j l x
        = ∑ j, ∑ l, ∑ m, Γ k v m x * (x j * x l * Γ m j l x) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ j, ∑ m, ∑ l, Γ k v m x * (x j * x l * Γ m j l x) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ m, ∑ j, ∑ l, Γ k v m x * (x j * x l * Γ m j l x) := Finset.sum_comm
      _ = ∑ m, Γ k v m x * ∑ j, ∑ l, x j * x l * Γ m j l x := by simp only [Finset.mul_sum]
      _ = 0 := by simp [hfx]
  have hT4 : ∑ j, ∑ l, x j * x l * ∑ m, Γ k j m x * Γ m v l x =
      ∑ m, rayConnF g gi k m x * rayConnF g gi m v x := by
    calc ∑ j, ∑ l, x j * x l * ∑ m, Γ k j m x * Γ m v l x
        = ∑ j, ∑ l, ∑ m, (Γ k m j x * x j) * (Γ m v l x * x l) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by rw [hsymΓ k j m]; ring
      _ = ∑ j, ∑ m, ∑ l, (Γ k m j x * x j) * (Γ m v l x * x l) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ m, ∑ j, ∑ l, (Γ k m j x * x j) * (Γ m v l x * x l) := Finset.sum_comm
      _ = ∑ m, rayConnF g gi k m x * rayConnF g gi m v x := by
          simp only [rayConnF, Finset.sum_mul_sum]
          rfl
  have hsplit : jacobiEnd g gi x k v =
      ∑ j, ∑ l, x j * x l * pd v (Γ k j l) x - ∑ j, ∑ l, x j * x l * pd j (Γ k v l) x +
        ∑ j, ∑ l, x j * x l * ∑ m, Γ k v m x * Γ m j l x -
        ∑ j, ∑ l, x j * x l * ∑ m, Γ k j m x * Γ m v l x := by
    simp only [jacobiEnd, riemann, Matrix.of_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rfl
  rw [hsplit, hT1, hT2, hT3, hT4]
  ring

/-- **The radial Jacobi curvature identity** (`Two-harmonic-functions.tex`, lines 240–243). For a
`C²` metric `g` in the radial gauge `g(x) x = x` near `x`, with `W = E g`,
`g R(·, X) X = -½ (W + E W) + ¼ W g⁻¹ W`: the connection along `X` is `Γ_X = C - I = ½ g⁻¹ W`,
`D_X X = X`, and `R(·, X) X = C - C² - E C`. -/
theorem radial_jacobi_identity {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hR : RadialGaugeNear g gi x) :
    g x * jacobiEnd g gi x =
      -(1 / 2 : ℝ) • (eulerMat g x + ∑ a, x a • dMat (eulerMat g) a x) +
        (1 / 4 : ℝ) • (eulerMat g x * gi x * eulerMat g x) := by
  have hN := hR.metricNear
  have hsymΓ : ∀ k i j, christoffel g gi k i j x = christoffel g gi k j i x :=
    fun k i j => chrAt_symm hN.dMat_symm k i j
  have hf0 : ∀ k, (fun y => ∑ j, ∑ l, y j * y l * christoffel g gi k j l y) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ) :=
    fun k => hR.rayConn_mulVec_eventually.mono fun y hy => by
      have := congrFun hy k
      simp only [Matrix.mulVec, dotProduct, rayConn, Matrix.of_apply, Pi.zero_apply,
        Finset.sum_mul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  -- the radial connection and its Euler derivative in terms of `W`
  have hCev : ∀ k v, rayConnF g gi k v =ᶠ[𝓝 x]
      fun y => (1 / 2) * ∑ m, gi y k m * eulerMat g y m v := fun k v =>
    hR.rayConn_eventually.mono fun y hy => by
      have := congrFun (congrFun hy k) v
      simpa [rayConn, rayConnF, Matrix.mul_apply] using this
  have hC : ∀ k v, rayConnF g gi k v x = (1 / 2) * ∑ m, gi x k m * eulerMat g x m v :=
    fun k v => (hCev k v).self_of_nhds
  have hEgi : ∀ k m, ∑ a, x a * pd a (fun y => gi y k m) x =
      (-(gi x * eulerMat g x * gi x)) k m := fun k m => by
    have h := congrFun (congrFun (show ∑ a, x a • dMat gi a x = -(gi x * eulerMat g x * gi x) by
      simp only [hN.dMat_inv, smul_neg, Finset.sum_neg_distrib, eulerMat, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]) k) m
    simpa [Matrix.sum_apply, dMat] using h
  have hEC : ∀ k v, ∑ a, x a * pd a (rayConnF g gi k v) x =
      (1 / 2) * (∑ m, (-(gi x * eulerMat g x * gi x)) k m * eulerMat g x m v +
        ∑ m, gi x k m * (∑ a, x a • dMat (eulerMat g) a x) m v) := fun k v => by
    have hpa : ∀ a, pd a (rayConnF g gi k v) x = (1 / 2) * ∑ m,
        (pd a (fun y => gi y k m) x * eulerMat g x m v +
          gi x k m * pd a (fun y => eulerMat g y m v) x) := fun a => by
      rw [pd_congr (hCev k v) a, pd_const_mul (DifferentiableAt.fun_sum fun m _ =>
        (hR.diffInv k m).fun_mul (hR.diff_eulerMat m v)),
        pd_sum (f := fun m y => gi y k m * eulerMat g y m v) _
          (fun m _ => (hR.diffInv k m).fun_mul (hR.diff_eulerMat m v))]
      congr 1
      exact Finset.sum_congr rfl fun m _ => pd_mul (hR.diffInv k m) (hR.diff_eulerMat m v) a
    simp only [hpa, ← hEgi]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dMat, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
  -- the Jacobi operator as a matrix
  have hJ : jacobiEnd g gi x = -((1 / 2 : ℝ) • (gi x * eulerMat g x)) -
      (1 / 2 : ℝ) • (-(gi x * eulerMat g x * gi x) * eulerMat g x +
        gi x * ∑ a, x a • dMat (eulerMat g) a x) -
      ((1 / 2 : ℝ) • (gi x * eulerMat g x)) * ((1 / 2 : ℝ) • (gi x * eulerMat g x)) := by
    ext k v
    rw [jacobiEnd_apply_eq hsymΓ hR.diff_christoffel hf0 k v, hEC]
    simp only [hC, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.add_apply]
  have hgg : g x * gi x = 1 := hN.inv.self_of_nhds
  rw [hJ]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.mul_assoc, hgg, Matrix.one_mul, smul_smul]
  module

end RadialJacobi

end StationaryEnds
