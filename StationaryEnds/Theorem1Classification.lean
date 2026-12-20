module

public import StationaryEnds.CoordinateHansen
public import StationaryEnds.EllipticRegularity.StationaryConverse

/-!
# Theorem 1: exact Geroch–Hansen moments and the marked classification

This module proves the Geroch–Hansen side of Theorem 1 of `Stationary-Ends.tex` on the
**undilated** compact data, where the prescribed moments hold exactly rather than up to the
dilation factors `ρⁿ⁺¹`, and for **every** real-analytic radial-gauge Einstein–Ernst solution.

* **Homothety calculus** (`pd_hom`, `dMat_hom`, `christoffel_hom`, `ricci_hom`, `eulerMat_hom`,
  `covLap_hom`): for `g̃(x) = g(c x)`, `Ric(g̃)(x) = c² Ric(g)(c x)`, `E g̃ (x) = E g (c x)` and
  `Δ_g̃ (a u(c ·))(x) = a c² Δ_g u(c x)`, with no regularity hypotheses.
* **Homothety invariance of the radial Einstein–Ernst system** (`isRadialEESolution_hom`): with
  `ũ(x) = c u(c x)` one has `Π̃ = c² Π`, `H̃ = c⁴ H` (`ernstPiF_hom`, `ernstHF_hom`),
  `𝒦_x(c⁴ H) = c² 𝒦_{cx}(H)`, so the metric equation is invariant and the Ernst equations scale
  by `c`; `IsRadialEESolution r g uM uJ` gives `IsRadialEESolution (r/c) g̃ ũM ũJ`.
* `taylorTensor_homPot`: `∂ⁿ ũ(0) = cⁿ⁺¹ ∂ⁿ u(0)`.
* `radialRicciData_undil`, `ghMoment_undil`: the undilated compact metric `g̃(x) = g(ρ⁻¹ x)` of the
  constructed solution `gEv U` satisfies the hypotheses of the geometric Lemma 9 on `B(0, ρ/4)`
  (`σ̃(x) = ρ⁻² σ(ρ⁻¹ x)`), so the covariant Geroch–Hansen moments of `ũ(x) = ρ⁻¹ u(ρ⁻¹ x)` are its
  STF Taylor tensors. Here `homMat ρ⁻¹ g` and `homPot ρ⁻¹ u` are definitionally the `undilMat ρ g`
  and `undilPot ρ u` of `UndilatedAndADM`, so with `prescribed_moments_4d_vacuum_exact` (whose
  `(ρ, U)` satisfy `‖U‖ ≤ δ₀`, `ρ > 0`) the undilated four-dimensional vacuum end has exact
  Geroch–Hansen moments `(Mₙ, Jₙ)`. The two module trees cannot yet be imported together
  (`StationaryEnds.pd_const_fun` is declared both in `UnrestrictedUniqueness` and in
  `CurvedSpacetimeLift`), so that one-line composition is not stated here.
* **`prescribed_compact_exact_gh_moments`**: for every STF pair of factorial class there are
  `ρ > 0` and an analytic radial-gauge Einstein–Ernst solution on `B(0, ρ/4)` whose STF Taylor
  tensors and covariant Geroch–Hansen moments are **exactly** `(Mₙ, Jₙ)`.
* **`radialRicciData_of_isRadialEESolution`**: **every** radial-gauge Einstein–Ernst solution
  satisfies the hypotheses of Lemma 9 (`Ric(x)(x, x)` is divisible by `s = |x|²`), by comparison
  with the undilated constructed solution carrying the same STF jets
  (`analytic_radial_solution_unique`); `ghMoment_eq_stf_taylor_of_isRadialEESolution`.
* **`theorem1_marked_classification`**: realization with exact Geroch–Hansen moments, the moments
  of every solution are of factorial class and equal its STF jets, uniqueness by the moments, and
  the flatness criterion.

Not formalized here: the `SO(3)` covariance of the moments, the origin centering by the mass
dipole, the projected (STF-at-every-step) recursion, and the ADM mass of the `t = const` slice.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Set XSpace CoordinateHansen

namespace Theorem1

/-! ### Analyticity of the matrix inverse -/

section MatrixInverse

theorem analyticAt_det3 {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hg : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x) : AnalyticAt ℝ (fun y => (g y).det) x := by
  have h00 := hg 0 0; have h01 := hg 0 1; have h02 := hg 0 2
  have h10 := hg 1 0; have h11 := hg 1 1; have h12 := hg 1 2
  have h20 := hg 2 0; have h21 := hg 2 1; have h22 := hg 2 2
  simp only [Matrix.det_fin_three]
  fun_prop

theorem analyticAt_adjugate3 {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hg : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x) (a b : Fin 3) :
    AnalyticAt ℝ (fun y => (g y).adjugate a b) x := by
  have h00 := hg 0 0; have h01 := hg 0 1; have h02 := hg 0 2
  have h10 := hg 1 0; have h11 := hg 1 1; have h12 := hg 1 2
  have h20 := hg 2 0; have h21 := hg 2 1; have h22 := hg 2 2
  simp only [Matrix.adjugate_fin_three]
  fin_cases a <;> fin_cases b <;> simp <;> fun_prop

/-- **Analyticity of the inverse metric**: if the entries of `g` are analytic at `x` and `g x` is
invertible, the entries of `(g y)⁻¹` are analytic at `x`. -/
theorem analyticAt_inv_entry {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hg : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x) (hx : IsUnit (g x)) (a b : Fin 3) :
    AnalyticAt ℝ (fun y => (g y)⁻¹ a b) x := by
  have hdet : (g x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hx).ne_zero
  have e : (fun y => (g y)⁻¹ a b) = fun y => ((g y).det)⁻¹ * (g y).adjugate a b := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact ((analyticAt_det3 hg).inv hdet).mul (analyticAt_adjugate3 hg a b)

end MatrixInverse

/-! ### Homothety calculus -/

section Homothety

variable {n : ℕ}

/-- The homothety `z ↦ c z` as a continuous linear equivalence. -/
noncomputable def homCLE (c : ℝ) (hc : c ≠ 0) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) c hc
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

theorem homCLE_apply {c : ℝ} (hc : c ≠ 0) (z : Fin n → ℝ) : homCLE c hc z = c • z := rfl

/-- `∂ₗ (f ∘ c)(z) = c (∂ₗ f)(c z)`, with no differentiability hypothesis. -/
theorem pd_hom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (Fin n → ℝ) → V}
    {c : ℝ} (hc : c ≠ 0) (z : Fin n → ℝ) (l : Fin n) :
    pd l (fun w => f (c • w)) z = c • pd l f (c • z) := by
  have h := (homCLE c hc).comp_right_fderiv (f := f) (x := z)
  have e : (fun w => f (c • w)) = f ∘ homCLE c hc := rfl
  rw [pd, e, h, pd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, homCLE_apply,
    map_smul]

/-- `∂ₗ (a f) = a ∂ₗ f`, with no differentiability hypothesis. -/
theorem pd_const_mul' {f : (Fin n → ℝ) → ℝ} (a : ℝ) (z : Fin n → ℝ) (l : Fin n) :
    pd l (fun w => a * f w) z = a * pd l f z := by
  have e : (fun w => a * f w) = a • f := rfl
  rw [pd, e, fderiv_const_smul_field, pd]
  rfl

theorem dMat_hom {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : c ≠ 0) (l : Fin n)
    (x : Fin n → ℝ) : dMat (fun y => g (c • y)) l x = c • dMat g l (c • x) := by
  ext a b
  simp only [dMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact pd_hom (f := fun y => g y a b) hc x l

theorem chrAt_smul_dg (h : Matrix (Fin n) (Fin n) ℝ) (dg : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (k i j : Fin n) : chrAt h (fun l => c • dg l) k i j = c * chrAt h dg k i j := by
  simp only [chrAt, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- `Γ(g ∘ c)(x) = c Γ(g)(c x)`. -/
theorem christoffel_hom {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : c ≠ 0)
    (k i j : Fin n) : christoffel (fun y => g (c • y)) (fun y => gi (c • y)) k i j =
      fun x => c * christoffel g gi k i j (c • x) := by
  funext x
  simp only [christoffel, dMat_hom hc]
  exact chrAt_smul_dg _ _ c k i j

theorem riemann_hom {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : c ≠ 0)
    (k l i j : Fin n) (x : Fin n → ℝ) :
    riemann (fun y => g (c • y)) (fun y => gi (c • y)) k l i j x =
      c ^ 2 * riemann g gi k l i j (c • x) := by
  have hS : ∀ f h : Fin n → ℝ, (∑ m, c * f m * (c * h m)) = c ^ 2 * ∑ m, f m * h m := by
    intro f h
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [riemann, christoffel_hom hc, pd_const_mul', pd_hom hc, smul_eq_mul, hS]
  ring

/-- **The Ricci tensor under a homothety**: `Ric(g ∘ c)(x) = c² Ric(g)(c x)`. -/
theorem ricci_hom {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : c ≠ 0)
    (x : Fin n → ℝ) (l j : Fin n) :
    ricci (fun y => g (c • y)) (fun y => gi (c • y)) l j x = c ^ 2 * ricci g gi l j (c • x) := by
  simp only [ricci, riemann_hom hc, Finset.mul_sum]

/-- **The Euler derivative commutes with homotheties**: `E(g ∘ c)(x) = (E g)(c x)`. -/
theorem eulerMat_hom {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : c ≠ 0)
    (x : Fin n → ℝ) : eulerMat (fun y => g (c • y)) x = eulerMat g (c • x) := by
  simp only [eulerMat, dMat_hom hc, smul_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]

theorem eulerMat_eulerMat_hom {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : c ≠ 0)
    (x : Fin n → ℝ) :
    eulerMat (eulerMat fun y => g (c • y)) x = eulerMat (eulerMat g) (c • x) := by
  have e : eulerMat (fun y => g (c • y)) = fun y => eulerMat g (c • y) :=
    funext (eulerMat_hom hc)
  rw [e]
  exact eulerMat_hom (g := eulerMat g) hc x

/-- **The covariant Laplacian under a homothety**: `Δ_{g∘c} (a u(c ·))(x) = a c² Δ_g u(c x)`. -/
theorem covLap_hom {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {Y : (Fin 3 → ℝ) → ℝ} {c : ℝ}
    (hc : c ≠ 0) (a : ℝ) (x : Fin 3 → ℝ) :
    covLap (fun y => g (c • y)) (fun y => gi (c • y)) (fun y => a * Y (c • y)) x =
      a * c ^ 2 * covLap g gi Y (c • x) := by
  have h1 : ∀ k, pd k (fun y => a * Y (c • y)) = fun z => a * (c * pd k Y (c • z)) :=
    fun k => funext fun z => by rw [pd_const_mul', pd_hom (f := Y) hc, smul_eq_mul]
  have h2 : ∀ i j, pd i (fun z => a * (c * pd j Y (c • z))) x =
      a * (c * (c * pd i (pd j Y) (c • x))) := fun i j => by
    rw [pd_const_mul', pd_const_mul', pd_hom (f := pd j Y) hc, smul_eq_mul]
  simp only [covLap, covLapAt, covHessAt, dMat_hom hc, h1, h2, chrAt_smul_dg, smul_eq_mul,
    Fin.sum_univ_three]
  ring

theorem sqR_hom (c : ℝ) (x : Fin 3 → ℝ) : sqR (c • x) = c ^ 2 * sqR x := by
  simp only [sqR, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

theorem sqR_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : sqR x ≠ 0 := by
  intro h
  apply hx
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h
  funext i
  exact (pow_eq_zero_iff two_ne_zero).mp (h' i (Finset.mem_univ i))

end Homothety

/-! ### Homothety invariance of the radial Einstein–Ernst system -/

section HomEE

/-- The homothetic potential `ũ(x) = c u(c x)` (`homPot ρ⁻¹ u = undilPot ρ u`). -/
noncomputable def homPot (c : ℝ) (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := c * u (c • x)

/-- The homothetic metric `g̃(x) = g(c x)` (`homMat ρ⁻¹ g = undilMat ρ g`). -/
noncomputable def homMat (c : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  g (c • x)

variable {c : ℝ} {uM uJ : (Fin 3 → ℝ) → ℝ}

theorem ernstPF_hom (c : ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    ernstPF (homPot c uM) (homPot c uJ) x = c ^ 2 * ernstPF uM uJ (c • x) := by
  simp only [ernstPF, homPot]
  ring

theorem ernstPF_hom_fun (c : ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) :
    ernstPF (homPot c uM) (homPot c uJ) = fun x => c ^ 2 * ernstPF uM uJ (c • x) :=
  funext (ernstPF_hom c uM uJ)

theorem pd_homPot (hc : c ≠ 0) (u : (Fin 3 → ℝ) → ℝ) (a : Fin 3) (x : Fin 3 → ℝ) :
    pd a (homPot c u) x = c ^ 2 * pd a u (c • x) := by
  show pd a (fun y => c * u (c • y)) x = _
  rw [pd_const_mul', pd_hom (f := u) hc, smul_eq_mul]
  ring

theorem pd_ernstPF_hom (hc : c ≠ 0) (a : Fin 3) (x : Fin 3 → ℝ) :
    pd a (ernstPF (homPot c uM) (homPot c uJ)) x = c ^ 3 * pd a (ernstPF uM uJ) (c • x) := by
  rw [ernstPF_hom_fun, pd_const_mul', pd_hom (f := ernstPF uM uJ) hc, smul_eq_mul]
  ring

/-- `Π̃(x) = c² Π(c x)`. -/
theorem ernstPiF_hom (hc : c ≠ 0) (x : Fin 3 → ℝ) :
    ernstPiF (homPot c uM) (homPot c uJ) x = c ^ 2 * ernstPiF uM uJ (c • x) := by
  simp only [ernstPiF, ernstPF_hom, pd_ernstPF_hom hc, sqR_hom, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- `H̃(x) = c⁴ H(c x)`. -/
theorem ernstHF_hom (hc : c ≠ 0) (x : Fin 3 → ℝ) :
    ernstHF (homPot c uM) (homPot c uJ) x = c ^ 4 • ernstHF uM uJ (c • x) := by
  ext i j
  simp only [ernstHF, pd_homPot hc, pd_ernstPF_hom hc, ernstPF_hom, sqR_hom, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

theorem radialKF_smul_D (x : Fin 3 → ℝ) (g D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    radialKF x g (a • D) = a • radialKF x g D := by
  ext i j
  simp only [radialKF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
    smul_eq_mul]
  ring

theorem radialKF_smul_x (c : ℝ) (x : Fin 3 → ℝ) (g D : Matrix (Fin 3) (Fin 3) ℝ) :
    radialKF (c • x) g D = c ^ 2 • radialKF x g D := by
  ext i j
  simp only [radialKF, sqR_hom, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, Fin.sum_univ_three, smul_eq_mul]
  ring

/-- **The radial metric equation is homothety invariant.** -/
theorem metricRHS_hom (hc : c ≠ 0) (G W : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    metricRHS (homPot c uM) (homPot c uJ) G W x = metricRHS uM uJ G W (c • x) := by
  have hK : radialKF x G (c ^ 4 • ernstHF uM uJ (c • x)) =
      c ^ 2 • radialKF (c • x) G (ernstHF uM uJ (c • x)) := by
    rw [radialKF_smul_D, radialKF_smul_x, smul_smul]
    ring_nf
  simp only [metricRHS, ernstPiF_hom hc, ernstHF_hom hc, hK, sqR_hom]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem smul_mem_ball {r : ℝ} (hc : 0 < c) {x : Fin 3 → ℝ}
    (hx : x ∈ Metric.ball (0 : Fin 3 → ℝ) (r / c)) : c • x ∈ Metric.ball (0 : Fin 3 → ℝ) r := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [lt_div_iff₀ hc] at hx
  linarith

theorem analyticAt_comp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 3 → ℝ) → V} {x : Fin 3 → ℝ} (hf : AnalyticAt ℝ f (c • x)) :
    AnalyticAt ℝ (fun y => f (c • y)) x :=
  hf.comp (by fun_prop)

/-- **Homothety invariance of radial-gauge Einstein–Ernst solutions**: if `(g, u_M, u_J)` solves
the system on `B(0, r)`, then `(g(c ·), c u_M(c ·), c u_J(c ·))` solves it on `B(0, r/c)`. -/
theorem isRadialEESolution_hom {r : ℝ} {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hc : 0 < c) (h : IsRadialEESolution r g uM uJ) :
    IsRadialEESolution (r / c) (homMat c g) (homPot c uM) (homPot c uJ) where
  analytic_uM x hx := analyticAt_const.mul (analyticAt_comp_smul (h.analytic_uM _ (smul_mem_ball hc hx)))
  analytic_uJ x hx := analyticAt_const.mul (analyticAt_comp_smul (h.analytic_uJ _ (smul_mem_ball hc hx)))
  analytic_g i j x hx := analyticAt_comp_smul (f := fun y => g y i j)
    (h.analytic_g i j _ (smul_mem_ball hc hx))
  g_zero := by
    show g (c • 0) = 1
    rw [smul_zero]
    exact h.g_zero
  dg_zero a i j := by
    show pd a (fun y => g (c • y) i j) 0 = 0
    rw [pd_hom (f := fun y => g y i j) hc.ne', smul_zero, h.dg_zero, smul_zero]
  symm x hx := h.symm _ (smul_mem_ball hc hx)
  isUnit x hx := h.isUnit _ (smul_mem_ball hc hx)
  gauge x hx := by
    have hg := h.gauge _ (smul_mem_ball hc hx)
    rw [Matrix.mulVec_smul] at hg
    exact smul_right_injective _ hc.ne' hg
  metric x hx := by
    have hm := h.metric _ (smul_mem_ball hc hx)
    have eg : homMat c g = fun y => g (c • y) := rfl
    rw [eg, eulerMat_eulerMat_hom hc.ne', eulerMat_hom hc.ne', metricRHS_hom hc.ne']
    exact hm
  ernst x hx u hu := by
    have hx' := smul_mem_ball hc hx
    have key : ∀ v ∈ [uM, uJ], sqR x * covLap (homMat c g) (fun y => (homMat c g y)⁻¹)
        (homPot c v) x = (4 * sqR x * (ernstPiF (homPot c uM) (homPot c uJ) x +
          sqR x * ((homMat c g x)⁻¹ * ernstHF (homPot c uM) (homPot c uJ) x).trace) -
          1 / 2 * ((homMat c g x)⁻¹ * eulerMat (homMat c g) x).trace) * homPot c v x := by
      intro v hv
      have E := h.ernst _ hx' v hv
      have hL : covLap (homMat c g) (fun y => (homMat c g y)⁻¹) (homPot c v) x =
          c * c ^ 2 * covLap g (fun y => (g y)⁻¹) v (c • x) :=
        covLap_hom (g := g) (gi := fun y => (g y)⁻¹) (Y := v) hc.ne' c x
      have eg : homMat c g = fun y => g (c • y) := rfl
      rw [eg] at hL ⊢
      rw [hL, ernstPiF_hom hc.ne', ernstHF_hom hc.ne', eulerMat_hom hc.ne', Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
      rw [sqR_hom] at E
      simp only [homPot]
      linear_combination c * E
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact key uM (by simp)
    · exact key uJ (by simp)

theorem isRadialEESolution_mono {r r' : ℝ} {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hr : r' ≤ r) (h : IsRadialEESolution r g uM uJ) : IsRadialEESolution r' g uM uJ :=
  have hs : Metric.ball (0 : Fin 3 → ℝ) r' ⊆ Metric.ball 0 r := Metric.ball_subset_ball hr
  { analytic_uM := h.analytic_uM.mono hs
    analytic_uJ := h.analytic_uJ.mono hs
    analytic_g := fun i j => (h.analytic_g i j).mono hs
    g_zero := h.g_zero
    dg_zero := h.dg_zero
    symm := fun x hx => h.symm x (hs hx)
    isUnit := fun x hx => h.isUnit x (hs hx)
    gauge := fun x hx => h.gauge x (hs hx)
    metric := fun x hx => h.metric x (hs hx)
    ernst := fun x hx => h.ernst x (hs hx) }

/-- **Taylor tensors of the homothetic potential**: `∂ⁿ ũ(0) = cⁿ⁺¹ ∂ⁿ u(0)`. -/
theorem taylorTensor_homPot (hc : c ≠ 0) {u : (Fin 3 → ℝ) → ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ n u 0) : taylorTensor n (homPot c u) = c ^ (n + 1) • taylorTensor n u := by
  set L := homCLE (n := 3) c hc
  have e : homPot c u = (c • u) ∘ L := by funext x; rfl
  have h1 := L.iteratedFDerivWithin_comp_right (c • u) uniqueDiffOn_univ (mem_univ (L 0)) n
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h1
  have h2 : iteratedFDeriv ℝ n (c • u) 0 = c • iteratedFDeriv ℝ n u 0 :=
    iteratedFDeriv_const_smul_apply hu
  have hL0 : L 0 = 0 := map_zero L
  ext i
  simp only [taylorTensor, PiLp.smul_apply, smul_eq_mul]
  rw [e, h1, hL0, h2]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    _root_.smul_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  have hm := (iteratedFDeriv ℝ n u 0).map_smul_univ (fun _ => c)
    (fun k => (Pi.single (i k) 1 : Fin 3 → ℝ))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hm
  have hLk : (fun k => L (Pi.single (i k) 1)) = fun k => c • (Pi.single (i k) 1 : Fin 3 → ℝ) :=
    rfl
  rw [hLk, hm, pow_succ]
  ring

end HomEE

/-! ### Lemma 9 on the undilated end -/

section Undilated

variable {U : Pot2} {ρ : ℝ}

theorem inv_smul_mem_openCube (hρ : 0 < ρ) {x : Fin 3 → ℝ}
    (hx : x ∈ Metric.ball (0 : Fin 3 → ℝ) (ρ / 4)) : ρ⁻¹ • x ∈ openCube := by
  rw [openCube_eq_ball]
  refine smul_mem_ball (inv_pos.2 hρ) ?_
  have e : (1 / 4 : ℝ) / ρ⁻¹ = ρ / 4 := by field_simp
  rwa [e]

/-- The radial Ricci quotient of the undilated metric: `σ̃(x) = ρ⁻² σ(ρ⁻¹ x)`. -/
noncomputable def undilSigma (ρ : ℝ) (U : Pot2) (x : Fin 3 → ℝ) : ℝ :=
  ρ⁻¹ ^ 2 * CoordinateHansen.sigmaEv U (ρ⁻¹ • x)

/-- **Lemma 9 hypotheses on the undilated end** `g̃(x) = g(ρ⁻¹ x)` on `B(0, ρ/4)`. -/
theorem radialRicciData_undil (hU : ‖U‖ ≤ delta0) (hρ : 0 < ρ) :
    RadialRicciData (ρ / 4) (homMat ρ⁻¹ (gEv U)) (fun y => (homMat ρ⁻¹ (gEv U) y)⁻¹)
      (undilSigma ρ U) where
  pos := by positivity
  analytic_g a b x hx := analyticAt_comp_smul (f := fun y => gEv U y a b)
    (analyticAt_gEv (inv_smul_mem_openCube hρ hx) a b)
  analytic_gi a b x hx := analyticAt_comp_smul (f := fun y => (gEv U y)⁻¹ a b)
    (analyticAt_gEv_inv hU (inv_smul_mem_openCube hρ hx) a b)
  inv x hx := (metricC3_gEv hU (inv_smul_mem_openCube hρ hx)).inv.self_of_nhds
  symm _ _ := gEv_transpose hU _
  gauge x hx := by
    have hb := inBox_of_mem_openCube (inv_smul_mem_openCube hρ hx)
    have hg := gEv_mulVec_self hU hb
    show gEv U (ρ⁻¹ • x) *ᵥ x = x
    rw [Matrix.mulVec_smul] at hg
    exact smul_right_injective _ (inv_ne_zero hρ.ne') hg
  analytic_σ := by
    refine analyticAt_const.mul ?_
    exact (CoordinateHansen.analyticAt_sigmaEv hU).comp_of_eq (by fun_prop) (by simp)
  ricci_radial x hx := by
    have hx' := inv_smul_mem_openCube hρ hx
    have hs : ρ⁻¹ ≠ 0 := inv_ne_zero hρ.ne'
    have key : ∀ a b, ricci (homMat ρ⁻¹ (gEv U)) (fun y => (homMat ρ⁻¹ (gEv U) y)⁻¹) a b x =
        ρ⁻¹ ^ 2 * ricci (gEv U) (fun y => (gEv U y)⁻¹) a b (ρ⁻¹ • x) := fun a b =>
      ricci_hom (g := gEv U) (gi := fun y => (gEv U y)⁻¹) hs x a b
    have hr := ricci_radial_gEv hU hx'
    simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, sqR_hom] at hr
    simp only [key, Fin.sum_univ_three, undilSigma]
    linear_combination hr

theorem analyticOnNhd_homPot_undil (hρ : 0 < ρ) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ openCube) :
    AnalyticOnNhd ℝ (homPot ρ⁻¹ φ) (Metric.ball 0 (ρ / 4)) := fun _ hx =>
  analyticAt_const.mul (analyticAt_comp_smul (hφ _ (inv_smul_mem_openCube hρ hx)))

/-- **Lemma 9 on the undilated end**: for every `U` with `‖U‖ ≤ δ₀`, every `ρ > 0` and every
potential `φ` analytic on the cube, the coordinate Geroch–Hansen moments of the undilated potential
`ρ⁻¹ φ(ρ⁻¹ ·)`, computed with the undilated metric `g(ρ⁻¹ ·)`, are its STF Taylor tensors. -/
theorem ghMoment_undil (hU : ‖U‖ ≤ delta0) (hρ : 0 < ρ) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ openCube) (n : ℕ) :
    ghMoment (homMat ρ⁻¹ (gEv U)) (fun y => (homMat ρ⁻¹ (gEv U) y)⁻¹) (homPot ρ⁻¹ φ) n =
      stfProj n (taylorTensor n (homPot ρ⁻¹ φ)) :=
  (radialRicciData_undil hU hρ).ghMoment_eq_stf_taylor (analyticOnNhd_homPot_undil hρ hφ) n

theorem contDiffAt_evalX_zero' {p : ℕ} (f : XSpace p) {n : ℕ} : ContDiffAt ℝ n (evalX f) 0 :=
  (analyticAt_evalX f (fun i => by simp)).contDiffAt

/-- **Exact undilated STF jets**: if `STF ∂ⁿ u(0) = ρⁿ⁺¹ Tₙ`, then `STF ∂ⁿ ũ(0) = Tₙ`. -/
theorem stfProj_taylorTensor_homPot_undil (hρ : 0 < ρ) {p : ℕ} {f : XSpace p}
    {T : (n : ℕ) → Tensor n} (hT : ∀ n, stfProj n (jetAtZero n f) = ρ ^ (n + 1) • T n) (n : ℕ) :
    stfProj n (taylorTensor n (homPot ρ⁻¹ (evalX f))) = T n := by
  rw [taylorTensor_homPot (inv_ne_zero hρ.ne') (contDiffAt_evalX_zero' f), map_smul,
    taylorTensor_evalX, hT n, smul_smul, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, one_smul]

/-- The constructed solution is a radial-gauge Einstein–Ernst solution on the open cube. -/
theorem isRadialEESolution_gEv {M J : (n : ℕ) → Tensor n} {ρ : ℝ} (hU : ‖U‖ ≤ delta0)
    (hjM : ∀ n, stfProj n (jetAtZero n U.1) = ρ ^ (n + 1) • M n)
    (hjJ : ∀ n, stfProj n (jetAtZero n U.2) = ρ ^ (n + 1) • J n)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x)
    (hanM : AnalyticOnNhd ℝ (evalX U.1) openCube) (hanJ : AnalyticOnNhd ℝ (evalX U.2) openCube) :
    IsRadialEESolution (1 / 4) (gEv U) (evalX U.1) (evalX U.2) := by
  have hE : IsPrescribedEndF M J ρ (gEv U) (evalX U.1) (evalX U.2) := by
    refine ⟨hanM, hanJ, fun i j => analyticOnNhd_evalX (gm (aFix U) i j), gEv_zero,
      fun a i j => ?_, fun n => by rw [taylorTensor_evalX]; exact hjM n,
      fun n => by rw [taylorTensor_evalX]; exact hjJ n, fun x hx => ?_⟩
    · have h := congrFun (congrFun (dMat_gEv_zero (U := U) a) i) j
      simpa [dMat] using h
    · have hb := inBox_of_mem_openCube hx
      exact ⟨gEv_transpose hU x, isUnit_gEv hU hb, gEv_mulVec_self hU hb,
        radial_metric_equation_eval hU hx, ernst_equation_eval hU hlap hx⟩
  exact hE.isRadialEESolution

/-- **Prescribed moments, exactly, on the undilated compact data.** For every STF pair of
factorial class there are `ρ > 0` and `U` with `‖U‖ ≤ δ₀` such that the undilated metric
`g̃ = g(ρ⁻¹ ·)` and potentials `ũ = ρ⁻¹ u(ρ⁻¹ ·)` form a real-analytic radial-gauge Einstein–Ernst
solution on `B(0, ρ/4)` satisfying the hypotheses of Lemma 9, whose STF Taylor tensors **and**
covariant Geroch–Hansen moments `STF P_n(0)` are exactly `(Mₙ, Jₙ)`. -/
theorem prescribed_compact_exact_gh_moments {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) :
    ∃ ρ > 0, ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      IsRadialEESolution (ρ / 4) (homMat ρ⁻¹ (gEv U)) (homPot ρ⁻¹ (evalX U.1))
        (homPot ρ⁻¹ (evalX U.2)) ∧
      RadialRicciData (ρ / 4) (homMat ρ⁻¹ (gEv U)) (fun y => (homMat ρ⁻¹ (gEv U) y)⁻¹)
        (undilSigma ρ U) ∧
      ∀ n, stfProj n (taylorTensor n (homPot ρ⁻¹ (evalX U.1))) = M n ∧
        stfProj n (taylorTensor n (homPot ρ⁻¹ (evalX U.2))) = J n ∧
        ghMoment (homMat ρ⁻¹ (gEv U)) (fun y => (homMat ρ⁻¹ (gEv U) y)⁻¹)
          (homPot ρ⁻¹ (evalX U.1)) n = M n ∧
        ghMoment (homMat ρ⁻¹ (gEv U)) (fun y => (homMat ρ⁻¹ (gEv U) y)⁻¹)
          (homPot ρ⁻¹ (evalX U.2)) n = J n := by
  obtain ⟨ρ, hρ, U, hU, -, -, hjM, hjJ, hlap, hanM, hanJ⟩ :=
    prescribed_moments_einsteinErnst hM hJ hFM hFJ
  have hsol := isRadialEESolution_hom (inv_pos.2 hρ)
    (isRadialEESolution_gEv hU hjM hjJ hlap hanM hanJ)
  have e : (1 / 4 : ℝ) / ρ⁻¹ = ρ / 4 := by field_simp
  rw [e] at hsol
  refine ⟨ρ, hρ, U, hU, hsol, radialRicciData_undil hU hρ, fun n => ?_⟩
  have h1 := stfProj_taylorTensor_homPot_undil hρ hjM n
  have h2 := stfProj_taylorTensor_homPot_undil hρ hjJ n
  exact ⟨h1, h2, (ghMoment_undil hU hρ hanM n).trans h1, (ghMoment_undil hU hρ hanJ n).trans h2⟩

end Undilated

/-! ### Lemma 9 for every radial Einstein–Ernst solution -/

section General

variable {n : ℕ}

theorem christoffel_eventuallyEq {g g' gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hg : g =ᶠ[𝓝 x] g') (hgi : gi =ᶠ[𝓝 x] gi') (k i j : Fin n) :
    christoffel g gi k i j =ᶠ[𝓝 x] christoffel g' gi' k i j := by
  filter_upwards [hg.eventuallyEq_nhds, hgi] with y hy hiy
  have hd : ∀ l, dMat g l y = dMat g' l y := fun l => by
    ext a b
    simp only [dMat, Matrix.of_apply]
    exact pd_congr (hy.fun_comp fun M => M a b) l
  simp only [christoffel, hd, hiy]

/-- The Ricci tensor at `x` depends only on the germs of `g` and `gi` at `x`. -/
theorem ricci_eq_of_eventuallyEq {g g' gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hg : g =ᶠ[𝓝 x] g') (hgi : gi =ᶠ[𝓝 x] gi') (l j : Fin n) :
    ricci g gi l j x = ricci g' gi' l j x := by
  have hc := christoffel_eventuallyEq hg hgi
  have hv : ∀ a b d, christoffel g gi a b d x = christoffel g' gi' a b d x := fun a b d =>
    (hc a b d).self_of_nhds
  simp only [ricci, riemann, hv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_congr (hc k j l) k, pd_congr (hc k k l) j]

/-- The radial Ricci quotient of a metric: `σ(x) = Ric(x)(x, x) / |x|²` away from the origin,
and `σ₀` at the origin. -/
noncomputable def radialQuot (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (σ₀ : ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  if x = 0 then σ₀ else
    (∑ a, ∑ b, ricci g (fun y => (g y)⁻¹) a b x * x a * x b) / sqR x

/-- **Lemma 9 holds for every radial Einstein–Ernst solution**: `Ric(x)(x, x)` is divisible by
`s = |x|²` with an analytic quotient. The proof compares with the undilated constructed solution
carrying the same STF jets (factorial class by analyticity), which agrees with the given one near
the origin by `analytic_radial_solution_unique`. -/
theorem radialRicciData_of_isRadialEESolution {r : ℝ} {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {uM uJ : (Fin 3 → ℝ) → ℝ} (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) :
    ∃ σ₀ : ℝ, RadialRicciData r g (fun y => (g y)⁻¹) (radialQuot g σ₀) := by
  -- the STF jets of the potentials are of factorial class
  set M : (n : ℕ) → Tensor n := fun n => stfProj n (taylorTensor n uM) with hMdef
  set J : (n : ℕ) → Tensor n := fun n => stfProj n (taylorTensor n uJ) with hJdef
  have hFM : FactorialClass M := Elliptic.factorialClass_of_analyticAt (h.analyticAt_uM hr) one_pos
    (fun n => by rw [one_pow, one_smul])
  have hFJ : FactorialClass J := Elliptic.factorialClass_of_analyticAt (h.analyticAt_uJ hr) one_pos
    (fun n => by rw [one_pow, one_smul])
  obtain ⟨ρ, hρ, U, hU, hsol, hRD, hjet⟩ :=
    prescribed_compact_exact_gh_moments (fun n => stfProj_mem _) (fun n => stfProj_mem _) hFM hFJ
  set r' := min r (ρ / 4) with hr'def
  have hr' : 0 < r' := lt_min hr (by positivity)
  have huniq := analytic_radial_solution_unique (isRadialEESolution_mono (min_le_left _ _) h)
    (isRadialEESolution_mono (min_le_right _ _) hsol) (fun n => (hjet n).1.symm)
    (fun n => (hjet n).2.1.symm)
  have hball : Metric.ball (0 : Fin 3 → ℝ) r' ⊆ Metric.ball 0 (ρ / 4) :=
    Metric.ball_subset_ball (min_le_right _ _)
  set gt := homMat ρ⁻¹ (gEv U)
  -- the radial quotient agrees with the analytic one near the origin
  have hloc : ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r',
      radialQuot g (undilSigma ρ U 0) x = undilSigma ρ U x := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [radialQuot, hx0]
    · have hn : Metric.ball (0 : Fin 3 → ℝ) r' ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
      have hg : g =ᶠ[𝓝 x] gt := Filter.eventually_of_mem hn fun y hy => (huniq y hy).1
      have hgi : (fun y => (g y)⁻¹) =ᶠ[𝓝 x] fun y => (gt y)⁻¹ :=
        Filter.eventually_of_mem hn fun y hy => by simp only [(huniq y hy).1]
      have hR : ∀ a b, ricci g (fun y => (g y)⁻¹) a b x = ricci gt (fun y => (gt y)⁻¹) a b x :=
        fun a b => ricci_eq_of_eventuallyEq hg hgi a b
      simp only [radialQuot, hx0, ↓reduceIte, hR]
      rw [hRD.ricci_radial x (hball hx)]
      field_simp [sqR_ne_zero hx0]
  refine ⟨undilSigma ρ U 0,
    { pos := hr
      analytic_g := h.analytic_g
      analytic_gi := fun a b x hx =>
        analyticAt_inv_entry (fun i j => h.analytic_g i j x hx) (h.isUnit x hx) a b
      inv := fun x hx => Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (h.isUnit x hx))
      symm := h.symm
      gauge := h.gauge
      analytic_σ := ?_
      ricci_radial := fun x _ => ?_ }⟩
  · refine hRD.analytic_σ.congr ?_
    exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr'))
      fun x hx => (hloc x hx).symm
  · by_cases hx0 : x = 0
    · simp [hx0, sqR]
    · simp only [radialQuot, hx0, ↓reduceIte]
      field_simp [sqR_ne_zero hx0]

/-- **Lemma 9 for every radial Einstein–Ernst solution**: the coordinate Geroch–Hansen moments of
any potential analytic on the ball are its STF Taylor tensors. -/
theorem ghMoment_eq_stf_taylor_of_isRadialEESolution {r : ℝ}
    {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {uM uJ : (Fin 3 → ℝ) → ℝ}
    (h : IsRadialEESolution r g uM uJ) (hr : 0 < r) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Metric.ball 0 r)) (n : ℕ) :
    ghMoment g (fun y => (g y)⁻¹) φ n = stfProj n (taylorTensor n φ) := by
  obtain ⟨σ₀, hRD⟩ := radialRicciData_of_isRadialEESolution h hr
  exact hRD.ghMoment_eq_stf_taylor hφ n

end General

/-! ### The marked classification -/

section Classification

/-- **Theorem 1, marked classification (Geroch–Hansen form).** Real-analytic radial-gauge
Einstein–Ernst solutions are classified by their covariant Geroch–Hansen moments `STF P_n(0)`:

1. **realization with exact moments**: every STF pair of factorial class is the moment pair of
   some solution (the undilated constructed solution);
2. **converse**: the moments of every solution are its STF Taylor jets, lie in `stf n`, and are of
   factorial class;
3. **uniqueness**: two solutions on the same ball with the same moments coincide there;
4. **flatness**: all moments vanish iff the solution is flat. -/
theorem theorem1_marked_classification :
    (∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
      FactorialClass M → FactorialClass J →
      ∃ r > 0, ∃ (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ),
        IsRadialEESolution r g uM uJ ∧
        ∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n) ∧
    (∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ), 0 < r →
      IsRadialEESolution r g uM uJ →
      (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = stfProj n (taylorTensor n uM) ∧
        ghMoment g (fun y => (g y)⁻¹) uJ n = stfProj n (taylorTensor n uJ) ∧
        ghMoment g (fun y => (g y)⁻¹) uM n ∈ stf n ∧
        ghMoment g (fun y => (g y)⁻¹) uJ n ∈ stf n) ∧
      FactorialClass (ghMoment g (fun y => (g y)⁻¹) uM) ∧
      FactorialClass (ghMoment g (fun y => (g y)⁻¹) uJ)) ∧
    (∀ (r : ℝ) (g₁ g₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM₁ uJ₁ uM₂ uJ₂ : (Fin 3 → ℝ) → ℝ),
      IsRadialEESolution r g₁ uM₁ uJ₁ → IsRadialEESolution r g₂ uM₂ uJ₂ →
      (∀ n, ghMoment g₁ (fun y => (g₁ y)⁻¹) uM₁ n = ghMoment g₂ (fun y => (g₂ y)⁻¹) uM₂ n) →
      (∀ n, ghMoment g₁ (fun y => (g₁ y)⁻¹) uJ₁ n = ghMoment g₂ (fun y => (g₂ y)⁻¹) uJ₂ n) →
      ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g₁ x = g₂ x ∧ uM₁ x = uM₂ x ∧ uJ₁ x = uJ₂ x) ∧
    (∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ), 0 < r →
      IsRadialEESolution r g uM uJ →
      ((∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = 0 ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = 0) ↔
        ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g x = 1 ∧ uM x = 0 ∧ uJ x = 0)) := by
  have hconv : ∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ),
      0 < r → IsRadialEESolution r g uM uJ → ∀ n,
        ghMoment g (fun y => (g y)⁻¹) uM n = stfProj n (taylorTensor n uM) ∧
        ghMoment g (fun y => (g y)⁻¹) uJ n = stfProj n (taylorTensor n uJ) :=
    fun r g uM uJ hr h n => ⟨ghMoment_eq_stf_taylor_of_isRadialEESolution h hr h.analytic_uM n,
      ghMoment_eq_stf_taylor_of_isRadialEESolution h hr h.analytic_uJ n⟩
  refine ⟨fun M J hM hJ hFM hFJ => ?_, fun r g uM uJ hr h => ?_,
    fun r g₁ g₂ uM₁ uJ₁ uM₂ uJ₂ h₁ h₂ hM hJ x hx => ?_, fun r g uM uJ hr h => ?_⟩
  · obtain ⟨ρ, hρ, U, -, hsol, -, hjet⟩ := prescribed_compact_exact_gh_moments hM hJ hFM hFJ
    exact ⟨ρ / 4, by positivity, _, _, _, hsol, fun n => ⟨(hjet n).2.2.1, (hjet n).2.2.2⟩⟩
  · have hc := hconv r g uM uJ hr h
    refine ⟨fun n => ⟨(hc n).1, (hc n).2, ?_, ?_⟩, ?_, ?_⟩
    · rw [(hc n).1]; exact stfProj_mem _
    · rw [(hc n).2]; exact stfProj_mem _
    · exact Elliptic.factorialClass_of_analyticAt (h.analyticAt_uM hr) one_pos
        (fun n => by rw [(hc n).1, one_pow, one_smul])
    · exact Elliptic.factorialClass_of_analyticAt (h.analyticAt_uJ hr) one_pos
        (fun n => by rw [(hc n).2, one_pow, one_smul])
  · have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx)
    have c₁ := hconv r g₁ uM₁ uJ₁ hr h₁
    have c₂ := hconv r g₂ uM₂ uJ₂ hr h₂
    exact analytic_radial_solution_unique h₁ h₂
      (fun n => (c₁ n).1.symm.trans ((hM n).trans (c₂ n).1))
      (fun n => (c₁ n).2.symm.trans ((hJ n).trans (c₂ n).2)) x hx
  · have hc := hconv r g uM uJ hr h
    rw [← zero_moments_iff_flat h hr]
    simp only [(hc _).1, (hc _).2]

end Classification

end Theorem1

end StationaryEnds
