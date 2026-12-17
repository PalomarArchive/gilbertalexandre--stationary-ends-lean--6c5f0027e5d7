module

public import StationaryEnds.Normalization

/-!
# Radial gauge algebra

* Ernst hyperboloid reduction: on the hyperboloid `ZM² + ZJ² - χ² = -1/4`, the pulled-back
  Ernst metric in the variables `V = 1 / (2 (χ + ZM))`, `ω` is twice the ambient Minkowski metric
  (`ernst_hyperboloid_metric_pullback`), and a tangent vector with vanishing `ZM`, `ZJ`
  components vanishes (`ernst_third_component_vanishes`).
* Factored radial metric algebra: `W = |x|² A + z x xᵀ` annihilates `x` when `A x = -z x`
  (`factoredW_mulVec_self`), its quadratic form collapses (`factoredW_quad_eq`), and the
  radial constraint is preserved (`factored_constraint_preserved`).
* With vanishing Ricci term the Hansen sequence is the iterate of `C ∘ D`
  (`hansenSeq_zero_ricci`).
* Unique origin centering (`unique_origin_centering`).
-/

@[expose] public section

namespace StationaryEnds

/-! ### Ernst hyperboloid reduction -/

theorem ernst_hyperboloid_metric_pullback {ZM ZJ chi dZM dZJ dchi : ℝ}
    (h_hyp : ZM ^ 2 + ZJ ^ 2 - chi ^ 2 = -1 / 4)
    (h_tan : ZM * dZM + ZJ * dZJ - chi * dchi = 0)
    (hB : 2 * (chi + ZM) ≠ 0) :
    let B := 2 * (chi + ZM)
    let V := 1 / B
    let dB := 2 * (dchi + dZM)
    let dV := -dB / B ^ 2
    let domega := (2 * dZJ * B - 2 * ZJ * dB) / B ^ 2
    (dV ^ 2 + domega ^ 2) / (2 * V ^ 2) = 2 * (dZM ^ 2 + dZJ ^ 2 - dchi ^ 2) := by
  intro B V dB dV domega
  have hB' : B ≠ 0 := hB
  have e : (dV ^ 2 + domega ^ 2) / (2 * V ^ 2)
      = (dB ^ 2 + (2 * dZJ * B - 2 * ZJ * dB) ^ 2) / (2 * B ^ 2) := by
    simp only [dV, domega, V]
    field_simp
  rw [e, div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hB'))]
  simp only [B, dB]
  linear_combination (16 * (dchi + dZM) ^ 2) * h_hyp
    - (32 * (chi + ZM) * (dchi + dZM)) * h_tan

theorem ernst_third_component_vanishes {ZM ZJ chi LZM LZJ Lchi : ℝ}
    (h_orth : ZM * LZM + ZJ * LZJ - chi * Lchi = 0) (hchi : chi ≠ 0)
    (h1 : LZM = 0) (h2 : LZJ = 0) : Lchi = 0 := by
  have h : chi * Lchi = 0 := by
    linear_combination -h_orth + ZM * h1 + ZJ * h2
  exact (mul_eq_zero.mp h).resolve_left hchi

/-! ### Factored radial metric algebra -/

/-- The squared radius `|x|²`. -/
noncomputable def radS (x : Fin 3 → ℝ) : ℝ := dotProduct x x

/-- The radial projector numerator `x xᵀ`. -/
noncomputable def radXXT (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec x x

/-- The factored matrix `|x|² A + z x xᵀ`. -/
noncomputable def factoredW (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  radS x • A + z • radXXT x

theorem factoredW_mulVec_self (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) (x : Fin 3 → ℝ)
    (hA : A.mulVec x = (-z) • x) : (factoredW A z x).mulVec x = 0 := by
  ext i
  have hAi := congrFun hA i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at hAi
  simp only [factoredW, radS, radXXT, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.zero_apply]
  linear_combination (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * hAi

theorem factoredW_quad_eq (A gi : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) (x : Fin 3 → ℝ)
    (hA : A.mulVec x = (-z) • x) (hAsym : A.IsSymm) (hgi : gi.mulVec x = x)
    (hgisym : gi.IsSymm) :
    factoredW A z x * gi * factoredW A z x =
      (radS x ^ 2) • (A * gi * A) - (radS x * z ^ 2) • radXXT x := by
  have hgk : ∀ k : Fin 3, gi k 0 * x 0 + gi k 1 * x 1 + gi k 2 * x 2 = x k := by
    intro k
    have h := congrFun hgi k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
    linear_combination h
  have hAk : ∀ k : Fin 3, A k 0 * x 0 + A k 1 * x 1 + A k 2 * x 2 = -z * x k := by
    intro k
    have h := congrFun hA k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
  have F1 : A * (gi * radXXT x) = (-z) • radXXT x := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, radXXT,
      Matrix.vecMulVec_apply, Fin.sum_univ_three]
    linear_combination x j * A i 0 * hgk 0 + x j * A i 1 * hgk 1 + x j * A i 2 * hgk 2
      + x j * hAk i
  have hXT : (radXXT x).transpose = radXXT x := by
    ext i j
    simp only [radXXT, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    ring
  have F2 : radXXT x * (gi * A) = (-z) • radXXT x := by
    have h := congrArg Matrix.transpose F1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul, hXT, hAsym.eq,
      hgisym.eq, mul_assoc] at h
    exact h
  have F3 : radXXT x * (gi * radXXT x) = radS x • radXXT x := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, radXXT, radS, dotProduct,
      Matrix.vecMulVec_apply, Fin.sum_univ_three]
    linear_combination x i * x j * x 0 * hgk 0 + x i * x j * x 1 * hgk 1
      + x i * x j * x 2 * hgk 2
  simp only [factoredW, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [F1, F2, F3]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem factored_constraint_preserved (A g gi KH : Matrix (Fin 3) (Fin 3) ℝ) (P z : ℝ)
    (x : Fin 3 → ℝ) (hA : A.mulVec x = (-z) • x) (hg : g.mulVec x = x)
    (hgi : gi.mulVec x = x) (hKH : KH.mulVec x = 0) :
    ((-2 * P) • g - (4 : ℝ) • KH + (radS x / 2) • (A * gi * A)).mulVec x =
      (-(2 * P - (radS x / 2) * z ^ 2)) • x := by
  have hAgiA : (A * gi * A).mulVec x = (z ^ 2) • x := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_smul, hgi,
      Matrix.mulVec_smul, hA, smul_smul]
    congr 1
    ring
  ext i
  have e1 := congrFun hg i
  have e2 := congrFun hKH i
  have e3 := congrFun hAgiA i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at e1 e2 e3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  linear_combination (-2 * P) * e1 - 4 * e2 + (radS x / 2) * e3

/-! ### Hansen moments with vanishing Ricci term -/

theorem hansenSeq_zero_ricci {V : Type*} [AddCommGroup V] [Module ℚ V]
    (C D : V →ₗ[ℚ] V) (φ : V) (n : ℕ) :
    hansenSeq C D 0 φ n = (fun v => C (D v))^[n] φ := by
  have key : ∀ m : ℕ, hansenSeq C D 0 φ m = (fun v => C (D v))^[m] φ ∧
      hansenSeq C D 0 φ (m + 1) = (fun v => C (D v))^[m + 1] φ := by
    intro m
    induction m with
    | zero =>
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change C (D (hansenSeq C D 0 φ (k + 1)) - _ • (0 : V →ₗ[ℚ] V) (hansenSeq C D 0 φ k)) =
        (fun v => C (D v))^[k + 1 + 1] φ
      rw [LinearMap.zero_apply, smul_zero, sub_zero, ih.2,
        ← Function.iterate_succ_apply' (fun v => C (D v)) (k + 1) φ]
  exact (key n).1

/-! ### Unique origin centering -/

theorem unique_origin_centering {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] W) (a_coeff : ℝ) (ha : a_coeff ≠ 0) (P_next : W)
    (hL : Function.Injective L) :
    ∃! v : EuclideanSpace ℝ (Fin 3), ∀ u : EuclideanSpace ℝ (Fin 3),
      inner ℝ (L u) (P_next - a_coeff • L v) = 0 := by
  have : FiniteDimensional ℝ (LinearMap.range L) := inferInstance
  have : CompleteSpace (LinearMap.range L) := inferInstance
  have : (LinearMap.range L).HasOrthogonalProjection := inferInstance
  obtain ⟨y, hy, w, hw, hPw⟩ := (LinearMap.range L).exists_add_mem_mem_orthogonal P_next
  obtain ⟨v0, rfl⟩ := LinearMap.mem_range.mp hy
  have hw' : ∀ u, inner ℝ (L u) w = 0 := by
    intro u
    rw [Submodule.mem_orthogonal] at hw
    exact hw (L u) (LinearMap.mem_range_self L u)
  refine ⟨a_coeff⁻¹ • v0, ?_, ?_⟩
  · intro u
    have e : P_next - a_coeff • L (a_coeff⁻¹ • v0) = w := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, hPw]
      abel
    rw [e]
    exact hw' u
  · intro v' hv'
    have hd : ∀ u, inner ℝ (L u) (L (v0 - a_coeff • v')) = 0 := by
      intro u
      have h1 : inner ℝ (L u) (P_next - a_coeff • L v') = 0 := hv' u
      have e : L (v0 - a_coeff • v') = (P_next - a_coeff • L v') - w := by
        rw [map_sub, map_smul, hPw]
        abel
      rw [e, inner_sub_right, h1, hw' u, sub_zero]
    have h0 : L (v0 - a_coeff • v') = 0 := inner_self_eq_zero.mp (hd _)
    have h00 : v0 - a_coeff • v' = 0 := hL (by rw [h0, map_zero])
    rw [sub_eq_zero] at h00
    rw [h00, smul_smul, inv_mul_cancel₀ ha, one_smul]

end StationaryEnds
