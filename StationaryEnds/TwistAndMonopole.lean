module

public import StationaryEnds.DiffeoCurvature

/-!
# The exterior twist form `F = *_γ (V⁻² dω)`

For a metric field `γ` on `ℝ³` with inverse `γ⁻¹`, a norm `V` and a twist potential `ω`, the twist
two-form has components `F_{ij} = √det γ V⁻² ε_{ijk} γ^{kl} ∂_l ω` (`twistComp`, with the
Levi-Civita symbol `levi`). The four-dimensional metric `-V (dt + α)² + V⁻¹ γ` is built from a shift
one-form with `∂ᵢαⱼ - ∂ⱼαᵢ = F_{ij}`.

* `pd_det` (**Jacobi's formula** in coordinates): `∂ₐ det γ = det γ · tr(γ⁻¹ ∂ₐγ)`;
* `twistComp_normal`, `pd_twistComp_normal`: the value and the first derivatives of `F` at a point
  where `γ = I` and `V = 1`.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix

/-! ### Jacobi's formula -/

section Jacobi

variable {n : ℕ}

/-- The determinant of an array of entries. -/
noncomputable def detArr (M : Fin n → Fin n → ℝ) : ℝ := (Matrix.of M).det

theorem differentiable_detArr : Differentiable ℝ (detArr (n := n)) := by
  have h : (detArr (n := n)) = fun M => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i := by
    funext M
    simp only [detArr, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [h]; fun_prop

/-- `d/dt det(1 + tB)` at `0` is `tr B`. -/
theorem hasDerivAt_det_one_add_smul (B : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • B).det) B.trace 0 := by
  set p := (det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)).divX.divX
  have hl : HasDerivAt (fun t : ℝ => 1 + B.trace * t) B.trace 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul B.trace).const_add 1
  have hr : HasDerivAt (fun t : ℝ => p.eval t * t ^ 2) 0 0 := by
    simpa using (p.hasDerivAt 0).fun_mul (hasDerivAt_pow 2 (0 : ℝ))
  have h := hl.fun_add hr
  rw [add_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => det_one_add_smul t B)

/-- `d/dt det(g + tH)` at `0` is `det g · tr(g⁻¹ H)`. -/
theorem hasDerivAt_det_line {g : Matrix (Fin n) (Fin n) ℝ} (hg : IsUnit g.det)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (g + t • H).det) (g.det * (g⁻¹ * H).trace) 0 := by
  refine ((hasDerivAt_det_one_add_smul (g⁻¹ * H)).const_mul g.det).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  show (g + t • H).det = g.det * (1 + t • (g⁻¹ * H)).det
  rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ _ hg]

/-- **Jacobi's formula in coordinates**: `∂ₐ det γ = det γ · tr(γ⁻¹ ∂ₐγ)`. -/
theorem pd_det {γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hγ : ∀ p q, DifferentiableAt ℝ (fun y => γ y p q) x) (hdet : IsUnit (γ x).det) (a : Fin n) :
    pd a (fun y => (γ y).det) x = (γ x).det * ((γ x)⁻¹ * dMat γ a x).trace := by
  set E : (Fin n → ℝ) → Fin n → Fin n → ℝ := fun y p q => γ y p q with hE
  have hEd : DifferentiableAt ℝ E x :=
    differentiableAt_pi.2 fun p => differentiableAt_pi.2 fun q => hγ p q
  have hcomp : (fun y => (γ y).det) = fun y => detArr (E y) := rfl
  have hX : fderiv ℝ E x (Pi.single a 1) = fun p q => dMat γ a x p q := by
    funext p q
    have h1 : HasFDerivAt (fun y => E y p) ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => Fin n → ℝ) p).comp (fderiv ℝ E x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) p).hasFDerivAt.comp x
        hEd.hasFDerivAt
    have h2 : HasFDerivAt (fun y => E y p q) ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) q).comp ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => Fin n → ℝ) p).comp (fderiv ℝ E x))) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) q).hasFDerivAt.comp x h1
    simp only [dMat, Matrix.of_apply]
    rw [pd_of_hasFDerivAt h2]
    rfl
  have hD := (differentiable_detArr (E x)).hasFDerivAt
  rw [hcomp, pd, fderiv_fun_comp x (differentiable_detArr (E x)) hEd,
    ContinuousLinearMap.comp_apply, hX]
  set X : Matrix (Fin n) (Fin n) ℝ := dMat γ a x
  have hline : HasDerivAt (fun t : ℝ => E x + t • (fun p q => X p q)) (fun p q => X p q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun p q => X p q)).const_add (E x)
  have hD' : HasFDerivAt detArr (fderiv ℝ detArr (E x))
      ((fun t : ℝ => E x + t • (fun p q => X p q)) 0) := by simpa using hD
  have h2 := hD'.comp_hasDerivAt (0 : ℝ) hline
  have h3 := hasDerivAt_det_line hdet X
  exact h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl))

end Jacobi

/-! ### The Levi-Civita symbol and the twist form -/

section Twist

/-- The Levi-Civita symbol `ε_{ijk}` of `ℝ³`. -/
noncomputable def levi (i j k : Fin 3) : ℝ :=
  (((j : ℕ) : ℝ) - (i : ℕ)) * (((k : ℕ) : ℝ) - (i : ℕ)) * (((k : ℕ) : ℝ) - (j : ℕ)) / 2

theorem levi_swap (i j k : Fin 3) : levi j i k = -levi i j k := by
  simp only [levi]; ring

/-- **The twist two-form** `F_{ij} = √det γ V⁻² ε_{ijk} γ^{kl} ∂_l ω`, the Hodge dual of
`V⁻² dω` with respect to `γ`. -/
noncomputable def twistComp (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (V ω : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  √((γ y).det) * (V y ^ 2)⁻¹ * ∑ k, ∑ l, levi i j k * γi y k l * pd l ω y

theorem twistComp_antisymm (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (V ω : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    twistComp γ γi V ω y j i = -twistComp γ γi V ω y i j := by
  have e : ∀ k l, levi j i k * γi y k l * pd l ω y = -(levi i j k * γi y k l * pd l ω y) :=
    fun k l => by rw [levi_swap]; ring
  simp only [twistComp, e, Finset.sum_neg_distrib, mul_neg]

/-- The twist form at a normal point (`γ = I`, `V = 1`): `F_{ij} = ε_{ijk} ∂_k ω`. -/
theorem twistComp_normal {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {V ω : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ} (hγ : γ y = 1) (hγi : γi y = 1) (hV : V y = 1)
    (i j : Fin 3) : twistComp γ γi V ω y i j = ∑ k, levi i j k * pd k ω y := by
  simp only [twistComp, hγ, hγi, hV, det_one, Real.sqrt_one, one_pow, inv_one, one_mul,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The first derivatives of the twist form at a normal point** (`γ = I`, `V = 1`):
`∂ₘ F_{ij} = ε_{ijk} (½ tr(∂ₘγ) ∂_kω - 2 ∂ₘV ∂_kω + ∂ₘ∂_kω - Σₗ ∂ₘγ_{kl} ∂ₗω)`. -/
theorem pd_twistComp_normal {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {V ω : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ} (hN : MetricNear γ γi y) (hγ : γ y = 1)
    (hV : V y = 1) (hVd : DifferentiableAt ℝ V y) (hω : ContDiffAt ℝ 2 ω y) (m i j : Fin 3) :
    pd m (fun z => twistComp γ γi V ω z i j) y = ∑ k, levi i j k *
      ((1 / 2) * (dMat γ m y).trace * pd k ω y - 2 * pd m V y * pd k ω y +
        pd m (pd k ω) y - ∑ l, dMat γ m y k l * pd l ω y) := by
  have hγi : γi y = 1 := by
    have := hN.inv_mul; rw [hγ, Matrix.mul_one] at this; exact this
  have hdet1 : (γ y).det = 1 := by rw [hγ, det_one]
  have hdetd : DifferentiableAt ℝ (fun z => (γ z).det) y := by
    have hEd : DifferentiableAt ℝ (fun z p q => γ z p q) y :=
      differentiableAt_pi.2 fun p => differentiableAt_pi.2 fun q => hN.diff p q
    exact (differentiable_detArr _).comp y hEd
  have hpdet : pd m (fun z => (γ z).det) y = (dMat γ m y).trace := by
    rw [pd_det hN.diff (by rw [hdet1]; exact isUnit_one), hdet1, hγ, inv_one, Matrix.one_mul,
      one_mul]
  have hsq : DifferentiableAt ℝ (fun z => √((γ z).det)) y :=
    hdetd.sqrt (by rw [hdet1]; norm_num)
  have hpsq : pd m (fun z => √((γ z).det)) y = (1 / 2) * (dMat γ m y).trace := by
    have h := hdetd.hasFDerivAt.sqrt (by rw [hdet1]; norm_num : (γ y).det ≠ 0)
    rw [pd_of_hasFDerivAt h]
    simp only [_root_.smul_apply, smul_eq_mul, hdet1, Real.sqrt_one]
    rw [← pd, hpdet]; ring
  have hVsq : DifferentiableAt ℝ (fun z => V z ^ 2) y := hVd.pow 2
  have hVsq0 : V y ^ 2 ≠ 0 := by rw [hV]; norm_num
  have hV2 : DifferentiableAt ℝ (fun z => (V z ^ 2)⁻¹) y := hVsq.inv hVsq0
  have hpV2 : pd m (fun z => (V z ^ 2)⁻¹) y = -2 * pd m V y := by
    rw [pd_inv_fun hVsq hVsq0]
    have : pd m (fun z => V z ^ 2) y = 2 * V y * pd m V y := by
      rw [show (fun z => V z ^ 2) = fun z => V z * V z from funext fun z => sq (V z),
        pd_mul hVd hVd]; ring
    rw [this, hV]; ring
  have hdω : ∀ l, DifferentiableAt ℝ (pd l ω) y := fun l =>
    (contDiffAt_pd (m := 1) hω (by norm_num) l).differentiableAt (by norm_num)
  have hS : DifferentiableAt ℝ (fun z => ∑ k, ∑ l, levi i j k * γi z k l * pd l ω z) y :=
    DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ =>
      ((differentiableAt_const _).fun_mul (hN.diffInv k l)).fun_mul (hdω l)
  have hpS : pd m (fun z => ∑ k, ∑ l, levi i j k * γi z k l * pd l ω z) y =
      ∑ k, levi i j k * (pd m (pd k ω) y - ∑ l, dMat γ m y k l * pd l ω y) := by
    rw [pd_sum _ fun k _ => DifferentiableAt.fun_sum fun l _ =>
      ((differentiableAt_const _).fun_mul (hN.diffInv k l)).fun_mul (hdω l)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_sum _ fun l _ => ((differentiableAt_const _).fun_mul (hN.diffInv k l)).fun_mul (hdω l)]
    have hdgi : ∀ l, pd m (fun z => γi z k l) y = -dMat γ m y k l := fun l => by
      have := congrFun (congrFun (hN.dMat_inv m) k) l
      simp only [dMat, Matrix.of_apply] at this
      rw [this, hγi, Matrix.one_mul, Matrix.mul_one, Matrix.neg_apply]
      rfl
    simp only [pd_mul ((differentiableAt_const _).fun_mul (hN.diffInv k _)) (hdω _),
      pd_mul (differentiableAt_const _) (hN.diffInv k _), pd_eventually_const
        (Eventually.of_forall fun _ => rfl : (fun _ : Fin 3 → ℝ => levi i j k) =ᶠ[𝓝 y]
          fun _ => levi i j k), hdgi, hγi, Matrix.one_apply]
    simp only [zero_mul, zero_add, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  have e : (fun z => twistComp γ γi V ω z i j) = fun z => √((γ z).det) * (V z ^ 2)⁻¹ *
      ∑ k, ∑ l, levi i j k * γi z k l * pd l ω z := rfl
  rw [e, pd_mul (hsq.fun_mul hV2) hS, pd_mul hsq hV2, hpsq, hpV2, hpS, hdet1, Real.sqrt_one, hV]
  have hS0 : ∑ k, ∑ l, levi i j k * γi y k l * pd l ω y = ∑ k, levi i j k * pd k ω y := by
    simp only [hγi, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hS0]
  simp only [one_pow, inv_one, one_mul, mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end Twist

end StationaryEnds
