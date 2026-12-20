module

public import StationaryEnds.EvaluatedEinsteinErnst
public import StationaryEnds.Theorem1Complete

/-!
# Theorem 1 at the level of functions on `ℝ³`

This module restates the analytic core of Theorem 1 of `Stationary-Ends.tex` without the weighted
`ℓ¹` series spaces `X_p`: every statement concerns genuine real functions on the open
quarter-cube, their Fréchet coordinate derivatives `pd` and iterated Fréchet derivatives.

* `taylorTensor_evalX`, `flatLap_evalX`: Taylor tensors and the flat Laplacian of evaluated series.
* `harmonic_potential_function`: factorial-class STF data are the full jets of a harmonic function.
* `laplace_right_inverse_function`: the flat Laplace right inverse `𝓛` of Lemma 5 on weighted
  coefficient families, with norm `3/4` (attained), `s`-divisible analytic output and zero STF jets.
* `unique_origin_centering_tensor`: unique centering stated with rank-one tensors.
* `prescribed_moments_function_level`: Proposition 11 with the evaluated metric `g`, the radial
  metric equation and the covariant Ernst equations (`IsPrescribedEndF`).
* `kerr_function_level_witness`, `dipole_function_level_witness`: Kerr (`M₀ = m > 0`) and zero-mass
  orthogonal-dipole data realized with nonzero potentials.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix XSpace

/-! ### Taylor tensors and the flat Laplacian of evaluated series -/

/-- The Taylor tensor `(∂ᵢ₁ ⋯ ∂ᵢₙ f)(0)` at the origin. -/
noncomputable def taylorTensor (n : ℕ) (f : (Fin 3 → ℝ) → ℝ) : Tensor n :=
  WithLp.toLp 2 fun i => iteratedFDeriv ℝ n f 0 fun k => Pi.single (i k) 1

theorem taylorTensor_evalX {p : ℕ} (n : ℕ) (g : XSpace p) : taylorTensor n (evalX g) = jetAtZero n g := by
  ext i
  exact iteratedFDeriv_evalX_basis g n i

theorem taylorTensor_zero_fun (n : ℕ) : taylorTensor n (0 : (Fin 3 → ℝ) → ℝ) = 0 := by
  ext i
  have h : (0 : (Fin 3 → ℝ) → ℝ) = fun _ => 0 := rfl
  simp [taylorTensor, h, iteratedFDeriv_fun_zero]

/-- A function whose rescaled STF jet is a nonzero tensor is nonzero. -/
theorem ne_zero_of_taylorTensor {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {T : Tensor n} (hT : T ≠ 0)
    {u : (Fin 3 → ℝ) → ℝ} (h : stfProj n (taylorTensor n u) = ρ ^ (n + 1) • T) : u ≠ 0 := by
  rintro rfl
  rw [taylorTensor_zero_fun, map_zero] at h
  exact hT ((smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hρ.ne'))

/-- `Δ (evalX g) = evalX (lapX g)` with Fréchet coordinate derivatives on the open cube. -/
theorem flatLap_evalX (g : XSpace 2) {x : Fin 3 → ℝ} (hx : x ∈ openCube) :
    flatLap (evalX g) x = evalX (lapX g) x := by
  rw [lapX_apply, evalX_sum _ _ (inBox_of_mem_openCube hx), flatLap]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact pd_eq_evalX (p := 0) _ hx (fun y hy => pd_evalX (p := 1) g hy a) a

/-! ### Harmonic potentials -/

/-- **Harmonic potentials with prescribed jets, function level.** -/
theorem harmonic_potential_function {M : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hF : FactorialClass M) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ u : (Fin 3 → ℝ) → ℝ, AnalyticOnNhd ℝ u openCube ∧
      (∀ x ∈ openCube, flatLap u x = 0) ∧ ∀ n, taylorTensor n u = ρ ^ n • M n := by
  obtain ⟨ρ, hρ, h⟩ := harmonicPotential_spec hM hF
  obtain ⟨-, hlap, -, hjet⟩ := h ρ hρ le_rfl
  refine ⟨ρ, hρ, evalX (harmonicPotential ρ M), analyticOnNhd_evalX _, fun x hx => ?_,
    fun n => by rw [taylorTensor_evalX, hjet]⟩
  rw [flatLap_evalX _ hx, hlap, evalX_zero_elem]

/-! ### Weighted coefficient families and the flat Laplace right inverse -/

/-- The representation monomial `x^α s^j` with `s = ∑ xᵢ²`. -/
noncomputable def monoS (x : Fin 3 → ℝ) (m : QIdx) : ℝ := (∏ i, x i ^ m.1 i) * sqR x ^ m.2

/-- The function `∑ₘ cₘ x^α s^j` represented by a coefficient family. -/
noncomputable def evalC (c : QIdx → ℝ) (x : Fin 3 → ℝ) : ℝ := ∑' m, c m * monoS x m

theorem evalX_eq_evalC {p : ℕ} (g : XSpace p) : evalX g = evalC (coeff g) := by
  funext x
  simp only [evalX, evalC, mono, monoS, radS_eq_sqR]

/-- The element of `X_p` with prescribed coefficients of finite weighted `ℓ¹` norm. -/
noncomputable def ofCoeff (p : ℕ) (c : QIdx → ℝ) (hc : Summable fun m => |c m| * idxWeight p m) :
    XSpace p :=
  ofLp p ⟨fun m => c m * idxWeight p m, (memℓp_gen_iff (by norm_num)).2 (by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (idxWeight_pos p _)] using hc)⟩

theorem coeff_ofCoeff {p : ℕ} (c : QIdx → ℝ) (hc : Summable fun m => |c m| * idxWeight p m) :
    coeff (ofCoeff p c hc) = c := by
  funext m
  show c m * idxWeight p m / idxWeight p m = c m
  rw [mul_div_cancel_right₀ _ (idxWeight_pos p m).ne']

/-- The Laplace right inverse on coefficient families (zero off the summable ones). -/
noncomputable def lapInvC (c : QIdx → ℝ) : QIdx → ℝ := by
  classical
  exact if h : Summable fun m => |c m| * idxWeight 0 m then coeff (lapInv (ofCoeff 0 c h)) else 0

theorem lapInvC_of (c : QIdx → ℝ) (h : Summable fun m => |c m| * idxWeight 0 m) :
    lapInvC c = coeff (lapInv (ofCoeff 0 c h)) := by
  simp [lapInvC, h]

theorem summable_add_weight {p : ℕ} {c d : QIdx → ℝ} (hc : Summable fun m => |c m| * idxWeight p m)
    (hd : Summable fun m => |d m| * idxWeight p m) :
    Summable fun m => |(c + d) m| * idxWeight p m :=
  Summable.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (idxWeight_pos p m).le)
    (fun m => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (idxWeight_pos p m).le) (hc.add hd)

theorem summable_smul_weight {p : ℕ} (r : ℝ) {c : QIdx → ℝ}
    (hc : Summable fun m => |c m| * idxWeight p m) :
    Summable fun m => |(r • c) m| * idxWeight p m := by
  simpa [abs_mul, mul_assoc] using hc.mul_left |r|

theorem ofCoeff_add {c d : QIdx → ℝ} (hc : Summable fun m => |c m| * idxWeight 0 m)
    (hd : Summable fun m => |d m| * idxWeight 0 m) :
    ofCoeff 0 (c + d) (summable_add_weight hc hd) = ofCoeff 0 c hc + ofCoeff 0 d hd :=
  XSpace.ext fun m => by simp [coeff_ofCoeff]

theorem ofCoeff_smul (r : ℝ) {c : QIdx → ℝ} (hc : Summable fun m => |c m| * idxWeight 0 m) :
    ofCoeff 0 (r • c) (summable_smul_weight r hc) = r • ofCoeff 0 c hc :=
  XSpace.ext fun m => by simp [coeff_ofCoeff]

theorem norm_lapInv_single : ‖lapInv (XSpace.single 0 0 1)‖ = 3 / 4 := by
  rw [lapInv_single, one_smul, liftPoly_zero, map_smul, toX_single, norm_smul, norm_single]
  simp [idxWeight, qWeight, qDeg]
  norm_num

/-- **The flat Laplace right inverse of Lemma 5 on coefficient families.** -/
theorem laplace_right_inverse_function :
    ∃ L : (QIdx → ℝ) → (QIdx → ℝ),
      (∀ c d, (Summable fun m => |c m| * idxWeight 0 m) →
        (Summable fun m => |d m| * idxWeight 0 m) →
        L (c + d) = L c + L d ∧ ∀ r : ℝ, L (r • c) = r • L c) ∧
      (∀ c, (Summable fun m => |c m| * idxWeight 0 m) →
        (Summable fun m => |L c m| * idxWeight 2 m) ∧
        ∑' m, |L c m| * idxWeight 2 m ≤ 3 / 4 * ∑' m, |c m| * idxWeight 0 m ∧
        (∀ m : QIdx, m.2 = 0 → L c m = 0) ∧ AnalyticOnNhd ℝ (evalC (L c)) openCube ∧
        (∀ x ∈ openCube, flatLap (evalC (L c)) x = evalC c x) ∧
        ∀ n, stfProj n (taylorTensor n (evalC (L c))) = 0) ∧
      ∑' m, |L (fun m => if m = 0 then 1 else 0) m| * idxWeight 2 m = 3 / 4 := by
  refine ⟨lapInvC, fun c d hc hd => ⟨?_, fun r => ?_⟩, fun c hc => ?_, ?_⟩
  · rw [lapInvC_of _ (summable_add_weight hc hd), lapInvC_of _ hc, lapInvC_of _ hd, ofCoeff_add hc hd,
      map_add]
    funext m; simp
  · rw [lapInvC_of _ (summable_smul_weight r hc), lapInvC_of _ hc, ofCoeff_smul r hc, map_smul]
    funext m; simp
  · rw [lapInvC_of _ hc]
    set f := ofCoeff 0 c hc
    have hfc : coeff f = c := coeff_ofCoeff c hc
    refine ⟨summable_coeff _, ?_, fun m hm => isSDivisible_lapInv f m hm, ?_, fun x hx => ?_,
      fun n => ?_⟩
    · rw [← norm_eq_tsum, ← hfc, ← norm_eq_tsum]
      exact norm_lapInv_apply_le f
    · rw [← evalX_eq_evalC]; exact analyticOnNhd_evalX _
    · have hx' : ∀ i, |x i| < 1 / 4 := hx
      rw [← evalX_eq_evalC, flatLap_evalX _ hx, ← laplacian_evalX _ hx',
        laplacian_evalX_lapInv f hx', evalX_eq_evalC, hfc]
    · rw [← evalX_eq_evalC, taylorTensor_evalX]
      exact stfProj_jetAtZero_of_isSDivisible (isSDivisible_lapInv f) n
  · have hs : Summable fun m => |(fun m : QIdx => if m = 0 then (1 : ℝ) else 0) m| * idxWeight 0 m :=
      summable_of_ne_finset_zero (s := {0}) fun m hm => by
        simp only [Finset.mem_singleton] at hm; simp [hm]
    have h1 : ofCoeff 0 _ hs = XSpace.single 0 0 1 :=
      XSpace.ext fun m => by rw [coeff_ofCoeff, coeff_single]
    rw [lapInvC_of _ hs, h1, ← norm_eq_tsum, norm_lapInv_single]

/-! ### The eikonal gauge (Lemma 6) on coefficient families -/

/-- `pdiff` agrees with the Fréchet coordinate derivative for differentiable functions. -/
theorem pdiff_eq_pd_of_differentiableAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (a : Fin 3) : pdiff f x a = pd a f x := by
  have hd : HasFDerivAt f (fderiv ℝ f x) (Function.update x a (x a)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  have h := hd.comp_hasDerivAt (x a) (hasDerivAt_update x a (x a))
  rw [pdiff]
  exact h.deriv

theorem coeff_one_X {p : ℕ} (m : QIdx) : coeff (1 : XSpace p) m = if m = 0 then 1 else 0 := by
  rw [one_def, coeff_single]

/-- **Lemma 6 on coefficient families.** For admissible analytic data `(Q, B, Ω, h)` and a small
differential `v` there is a real-analytic `κ`, `κ(0) = 0`, `dκ(0) = v`, such that `e^κ Ω` solves the
eikonal equation `|d(e^κ Ω)|²_{e^{2κ} h} = 4 e^κ Ω` wherever the completion identities hold. -/
theorem eikonal_gauge_function {Q Ω : QIdx → ℝ} {B : Fin 3 → QIdx → ℝ}
    {h : Fin 3 → Fin 3 → QIdx → ℝ} (hQ : Summable fun m => |Q m| * idxWeight 0 m)
    (hΩ : Summable fun m => |Ω m| * idxWeight 1 m)
    (hB : ∀ a, Summable fun m => |B a m| * idxWeight 0 m)
    (hh : ∀ a b, Summable fun m => |h a b m| * idxWeight 0 m)
    (hlow : ∀ m : QIdx, m.1 0 + m.1 1 + m.1 2 + 2 * m.2 < 2 →
      Q m = (if m = 0 then 1 else 0) ∧ (∀ a, B a m = 0) ∧ Ω m = 0)
    (hsmall : ∑' m, |(fun m : QIdx => (if m = 0 then (1 : ℝ) else 0) - Q m) m| * idxWeight 0 m ≤
        1 / 10000 ∧ (∀ a, ∑' m, |B a m| * idxWeight 0 m ≤ 1 / 10000) ∧
      ∑' m, |Ω m| * idxWeight 1 m ≤ 2 ∧ ∀ a b, ∑' m, |h a b m| * idxWeight 0 m ≤ 1)
    (v : Fin 3 → ℝ) (hv : ∑ a, |v a| ≤ 1 / 8000) :
    ∃ κ : QIdx → ℝ, (Summable fun m => |κ m| * idxWeight 1 m) ∧
      ∑' m, |κ m| * idxWeight 1 m ≤ 1 / 1000 ∧ κ 0 = 0 ∧ AnalyticOnNhd ℝ (evalC κ) openCube ∧
      (∀ a, pd a (evalC κ) 0 = v a) ∧ ∀ x ∈ openCube,
        4 * evalC Ω x * evalC Q x =
          ∑ a, ∑ b, evalC (h a b) x * (pd a (evalC Ω) x * pd b (evalC Ω) x) →
        (∀ a, 1 / 2 * ∑ b, evalC (h a b) x * pd b (evalC Ω) x = x a + evalC (B a) x) →
        (∀ a b, evalC (h a b) x = evalC (h b a) x) →
        ∑ a, ∑ b, (Real.exp (-(2 * evalC κ x)) * evalC (h a b) x) *
          (pd a (fun y => Real.exp (evalC κ y) * evalC Ω y) x *
            pd b (fun y => Real.exp (evalC κ y) * evalC Ω y) x) =
          4 * (Real.exp (evalC κ x) * evalC Ω x) := by
  let D : EikonalData := ⟨ofCoeff 0 Q hQ, fun a => ofCoeff 0 (B a) (hB a), ofCoeff 1 Ω hΩ,
    fun a b => ofCoeff 0 (h a b) (hh a b)⟩
  have eQ : evalX D.Q = evalC Q := by rw [evalX_eq_evalC]; exact congrArg evalC (coeff_ofCoeff Q hQ)
  have eΩ : evalX D.Ω = evalC Ω := by rw [evalX_eq_evalC]; exact congrArg evalC (coeff_ofCoeff Ω hΩ)
  have eB : ∀ a, evalX (D.B a) = evalC (B a) := fun a => by
    rw [evalX_eq_evalC]; exact congrArg evalC (coeff_ofCoeff (B a) (hB a))
  have eH : ∀ a b, evalX (D.hI a b) = evalC (h a b) := fun a b => by
    rw [evalX_eq_evalC]; exact congrArg evalC (coeff_ofCoeff (h a b) (hh a b))
  have c1Q : coeff (1 - D.Q) = fun m : QIdx => (if m = 0 then (1 : ℝ) else 0) - Q m := by
    funext m
    rw [coeff_sub, coeff_one_X]
    exact congrArg (fun c => (if m = 0 then (1 : ℝ) else 0) - c m) (coeff_ofCoeff Q hQ)
  have hD : D.Admissible :=
    { lowQ := fun m hm => by rw [c1Q]; simp [(hlow m hm).1]
      lowB := fun a m hm => by
        show coeff (ofCoeff 0 (B a) (hB a)) m = 0
        rw [coeff_ofCoeff]; exact (hlow m hm).2.1 a
      lowΩ := fun m hm => by
        show coeff (ofCoeff 1 Ω hΩ) m = 0
        rw [coeff_ofCoeff]; exact (hlow m hm).2.2
      smallQ := by rw [norm_eq_tsum, c1Q]; exact hsmall.1
      smallB := fun a => by
        show ‖ofCoeff 0 (B a) (hB a)‖ ≤ _
        rw [norm_eq_tsum, coeff_ofCoeff]; exact hsmall.2.1 a
      boundΩ := by
        show ‖ofCoeff 1 Ω hΩ‖ ≤ _
        rw [norm_eq_tsum, coeff_ofCoeff]; exact hsmall.2.2.1
      boundH := fun a b => by
        show ‖ofCoeff 0 (h a b) (hh a b)‖ ≤ _
        rw [norm_eq_tsum, coeff_ofCoeff]; exact hsmall.2.2.2 a b }
  obtain ⟨κ, ⟨hκ, hfix⟩, -⟩ := EikonalData.existsUnique_eikonal hD hv
  have eκ : evalX κ = evalC (coeff κ) := evalX_eq_evalC κ
  refine ⟨coeff κ, summable_coeff κ, by rw [← norm_eq_tsum]; exact hκ.2, hκ.1,
    eκ ▸ analyticOnNhd_evalX κ, fun a => ?_, fun x hx h1 h2 h3 => ?_⟩
  · rw [← eκ]
    show fderiv ℝ (evalX κ) 0 (Pi.single a 1) = v a
    rw [EikonalData.fderiv_fixed_zero hfix]
    simp [Pi.single_apply]
  · have hx' : ∀ i, |x i| < 1 / 4 := hx
    have hpdΩ : ∀ b, pdiff (evalC Ω) x b = pd b (evalC Ω) x := fun b => by
      rw [← eΩ, pdiff_eq_pd (p := 0) _ hx]
    have hdiff : DifferentiableAt ℝ (fun y => Real.exp (evalX κ y) * evalX D.Ω y) x :=
      ((analyticAt_evalX κ hx').differentiableAt.exp).mul (analyticAt_evalX D.Ω hx').differentiableAt
    have key := EikonalData.eikonal_pde hD hκ hfix hx'
      (by simpa only [eΩ, eQ, eH, hpdΩ] using h1)
      (fun a => by simpa only [eΩ, eB, eH, hpdΩ] using h2 a)
      (fun a b => by simpa only [eH] using h3 a b)
    have hdiff' : DifferentiableAt ℝ (fun y => Real.exp (evalC (coeff κ) y) * evalC Ω y) x := by
      rw [← eκ, ← eΩ]; exact hdiff
    simp only [eκ, eΩ, eH] at key
    simpa only [pdiff_eq_pd_of_differentiableAt hdiff'] using key

/-! ### Unique centering with rank-one tensors -/

/-- The vector of a rank-one tensor. -/
noncomputable def tensor1ToVec (T : Tensor 1) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a => T fun _ => a

theorem vecToTensor1_tensor1ToVec (T : Tensor 1) : vecToTensor1 (tensor1ToVec T) = T := by
  ext i
  have h : (fun _ : Fin 1 => i 0) = i := funext fun k => by rw [Subsingleton.elim k 0]
  simp [vecToTensor1, tensor1ToVec, h]

theorem inner_centeringMap {ℓ : ℕ} (M J : Tensor ℓ) (M' J' : Tensor (1 + ℓ)) (a : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (centeringMap M J u) (WithLp.toLp 2 (M', J') - a • centeringMap M J v) =
      inner ℝ (stfMul (vecToTensor1 u) M) (M' - a • stfMul (vecToTensor1 v) M) +
        inner ℝ (stfMul (vecToTensor1 u) J) (J' - a • stfMul (vecToTensor1 v) J) := by
  simp [centeringMap, vecMulL, WithLp.prod_inner_apply]

/-- **Unique origin centering, rank-one tensor form.** -/
theorem unique_origin_centering_tensor {ℓ : ℕ} {M J : Tensor ℓ} (hM : M ∈ stf ℓ)
    (hJ : J ∈ stf ℓ) (hMJ : M ≠ 0 ∨ J ≠ 0) (a : ℝ) (ha : a ≠ 0) (M' J' : Tensor (1 + ℓ)) :
    ∃! v : Tensor 1, ∀ u : Tensor 1,
      inner ℝ (stfMul u M) (M' - a • stfMul v M) + inner ℝ (stfMul u J) (J' - a • stfMul v J) =
        0 := by
  obtain ⟨v₀, hv₀, huniq⟩ :=
    unique_origin_centering_general_rank hM hJ hMJ a ha (WithLp.toLp 2 (M', J'))
  refine ⟨vecToTensor1 v₀, fun u => ?_, fun v hv => ?_⟩
  · have h := hv₀ (tensor1ToVec u)
    rwa [inner_centeringMap, vecToTensor1_tensor1ToVec] at h
  · have h : tensor1ToVec v = v₀ := huniq _ fun u => by
      rw [inner_centeringMap, vecToTensor1_tensor1ToVec]
      exact hv (vecToTensor1 u)
    rw [← h, vecToTensor1_tensor1ToVec]

/-! ### The prescribed-moment Einstein–Ernst solution as functions -/

/-- A real-analytic radial-gauge Einstein–Ernst solution on the open cube with rescaled jets. -/
def IsPrescribedEndF (M J : (n : ℕ) → Tensor n) (ρ : ℝ)
    (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) : Prop :=
  AnalyticOnNhd ℝ uM openCube ∧ AnalyticOnNhd ℝ uJ openCube ∧
  (∀ i j, AnalyticOnNhd ℝ (fun y => g y i j) openCube) ∧ g 0 = 1 ∧
  (∀ a i j, pd a (fun y => g y i j) 0 = 0) ∧
  (∀ n, stfProj n (taylorTensor n uM) = ρ ^ (n + 1) • M n) ∧
  (∀ n, stfProj n (taylorTensor n uJ) = ρ ^ (n + 1) • J n) ∧
  ∀ x ∈ openCube, (g x)ᵀ = g x ∧ IsUnit (g x) ∧ g x *ᵥ x = x ∧
    eulerMat (eulerMat g) x - eulerMat g x = metricRHS uM uJ (g x) (eulerMat g x) x ∧
    ∀ u ∈ [uM, uJ], sqR x * covLap g (fun y => (g y)⁻¹) u x =
      (4 * sqR x * (ernstPiF uM uJ x + sqR x * ((g x)⁻¹ * ernstHF uM uJ x).trace) -
        1 / 2 * ((g x)⁻¹ * eulerMat g x).trace) * u x

/-- **Proposition 11 / Theorem 1 at the level of functions.** For every STF pair of factorial
class there are a dilation `ρ > 0` and a real-analytic radial-gauge Einstein–Ernst solution with
rescaled jets `ρⁿ⁺¹ (Mₙ, Jₙ)`. -/
theorem prescribed_moments_function_level {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) :
    ∃ ρ > 0, ∃ g uM uJ, IsPrescribedEndF M J ρ g uM uJ := by
  obtain ⟨ρ, hρ, U, hU, -, -, hjM, hjJ, hlap, hanM, hanJ⟩ :=
    prescribed_moments_einsteinErnst hM hJ hFM hFJ
  refine ⟨ρ, hρ, gEv U, evalX U.1, evalX U.2, hanM, hanJ,
    fun i j => analyticOnNhd_evalX (gm (aFix U) i j), gEv_zero, fun a i j => ?_,
    fun n => by rw [taylorTensor_evalX]; exact hjM n,
    fun n => by rw [taylorTensor_evalX]; exact hjJ n, fun x hx => ?_⟩
  · have h := congrFun (congrFun (dMat_gEv_zero (U := U) a) i) j
    simpa [dMat] using h
  · have hb := inBox_of_mem_openCube hx
    exact ⟨gEv_transpose hU x, isUnit_gEv hU hb, gEv_mulVec_self hU hb,
      radial_metric_equation_eval hU hx, ernst_equation_eval hU hlap hx⟩

/-! ### Non-vacuity: Kerr and zero-mass orthogonal dipoles -/

theorem complex_I_pow (n : ℕ) : Complex.I ^ n = ⟨kerrRe n, kerrIm n⟩ := by
  induction n with
  | zero => apply Complex.ext <;> simp [kerrRe, kerrIm]
  | succ n ih =>
    rw [pow_succ, ih]
    have h1 : kerrRe (n + 1) = -kerrIm n := by
      unfold kerrRe kerrIm
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
        have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      all_goals rcases h4 with h4 | h4 | h4 | h4 <;> simp [Nat.add_mod, h4]
    have h2 : kerrIm (n + 1) = kerrRe n := by
      unfold kerrRe kerrIm
      have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases h4 with h4 | h4 | h4 | h4 <;> simp [Nat.add_mod, h4]
    apply Complex.ext <;> simp [h1, h2]

/-- Kerr moments `Mₙ + i Jₙ = m (2n - 1)!! (i a)ⁿ`. -/
noncomputable def kerrMJ (m a : ℝ) (n : ℕ) : ℂ :=
  m * ((2 * n - 1).doubleFactorial : ℂ) * (Complex.I * a) ^ n

theorem kerrMJ_re (m a : ℝ) (n : ℕ) : (kerrMJ m a n).re = m * kerrMs a n := by
  rw [kerrMJ, mul_pow, complex_I_pow, kerrMs]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.mul_re]
  ring

theorem kerrMJ_im (m a : ℝ) (n : ℕ) : (kerrMJ m a n).im = m * kerrJs a n := by
  rw [kerrMJ, mul_pow, complex_I_pow, kerrJs]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.mul_im]
  ring

/-- Kerr mass moments `Re(m (2n - 1)!! (i a)ⁿ) STF(e₂^{⊗n})`. -/
noncomputable def kerrMF (m a : ℝ) (n : ℕ) : Tensor n := (kerrMJ m a n).re • axialSTF n

/-- Kerr current moments `Im(m (2n - 1)!! (i a)ⁿ) STF(e₂^{⊗n})`. -/
noncomputable def kerrJF (m a : ℝ) (n : ℕ) : Tensor n := (kerrMJ m a n).im • axialSTF n

theorem kerrMF_eq (m a : ℝ) : kerrMF m a = kerrMm m a := by
  funext n; rw [kerrMF, kerrMJ_re, kerrMm, kerrM, smul_smul]

theorem kerrJF_eq (m a : ℝ) : kerrJF m a = kerrJm m a := by
  funext n; rw [kerrJF, kerrMJ_im, kerrJm, kerrJ, smul_smul]

/-- **Kerr non-vacuity at the level of functions** (`M₀ = m > 0`, `a ≠ 0`). -/
theorem kerr_function_level_witness {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0) :
    (∀ n, kerrMF m a n ∈ stf n ∧ kerrJF m a n ∈ stf n) ∧ FactorialClass (kerrMF m a) ∧
      FactorialClass (kerrJF m a) ∧ kerrMF m a 0 = WithLp.toLp 2 (fun _ => m) ∧
      kerrJF m a 0 = 0 ∧ kerrMF m a 1 = 0 ∧ kerrJF m a 1 ≠ 0 ∧
      ∃ ρ > 0, ∃ g uM uJ, IsPrescribedEndF (kerrMF m a) (kerrJF m a) ρ g uM uJ ∧ uM ≠ 0 ∧
        uJ ≠ 0 := by
  obtain ⟨hM, hJ, hFM, hFJ, hM0, hM0', hJ0, hM1, hJ1, -⟩ := kerr_stationary_end_witness hm ha
  rw [kerrMF_eq, kerrJF_eq]
  obtain ⟨ρ, hρ, g, uM, uJ, hE⟩ := prescribed_moments_function_level hM hJ hFM hFJ
  refine ⟨fun n => ⟨hM n, hJ n⟩, hFM, hFJ, ?_, hJ0, hM1, hJ1, ρ, hρ, g, uM, uJ, hE,
    ne_zero_of_taylorTensor hρ hM0' (hE.2.2.2.2.2.1 0),
    ne_zero_of_taylorTensor hρ hJ1 (hE.2.2.2.2.2.2.1 1)⟩
  rw [hM0]
  ext i
  simp [unitTensor0]

/-- The sequence with dipole `v` in rank `1` and zero in all other ranks. -/
def dipoleF (v : Fin 3 → ℝ) : (n : ℕ) → Tensor n
  | 1 => WithLp.toLp 2 fun i => v (i 0)
  | _ => 0

theorem dipoleF_eq (v : Fin 3 → ℝ) : dipoleF v = dipoleSeq (WithLp.toLp 2 v) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- **Zero-mass orthogonal-dipole non-vacuity at the level of functions.** -/
theorem dipole_function_level_witness {v w : Fin 3 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : v ⬝ᵥ w = 0) :
    (∀ n, dipoleF v n ∈ stf n ∧ dipoleF w n ∈ stf n) ∧ FactorialClass (dipoleF v) ∧
      FactorialClass (dipoleF w) ∧ dipoleF v 0 = 0 ∧ dipoleF w 0 = 0 ∧
      inner ℝ (dipoleF v 1) (dipoleF w 1) = 0 ∧ (∀ c : ℝ, dipoleF w 1 ≠ c • dipoleF v 1) ∧
      ∃ ρ > 0, ∃ g uM uJ, IsPrescribedEndF (dipoleF v) (dipoleF w) ρ g uM uJ ∧ uM ≠ 0 ∧
        uJ ≠ 0 := by
  have hM : ∀ n, dipoleF v n ∈ stf n := fun n => by rw [dipoleF_eq]; exact dipoleSeq_mem_stf _ n
  have hJ : ∀ n, dipoleF w n ∈ stf n := fun n => by rw [dipoleF_eq]; exact dipoleSeq_mem_stf _ n
  have hFM : FactorialClass (dipoleF v) := by rw [dipoleF_eq]; exact factorialClass_dipoleSeq _
  have hFJ : FactorialClass (dipoleF w) := by rw [dipoleF_eq]; exact factorialClass_dipoleSeq _
  have hne : ∀ u : Fin 3 → ℝ, u ≠ 0 → dipoleF u 1 ≠ 0 := fun u hu h => hu (funext fun a => by
    have := congrArg (fun T : Tensor 1 => T fun _ => a) h
    simpa [dipoleF] using this)
  have hinner : inner ℝ (dipoleF v 1) (dipoleF w 1) = v ⬝ᵥ w := by
    simp only [dipoleF, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)).symm (fun a => w a * v a)
      (fun i => w (i 0) * v (i 0)) (fun _ => rfl)]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hpar : ∀ c : ℝ, dipoleF w 1 ≠ c • dipoleF v 1 := fun c h => by
    have hwc : w = c • v := funext fun a => by
      have := congrArg (fun T : Tensor 1 => T fun _ => a) h
      simpa [dipoleF] using this
    have hvv : 0 < v ⬝ᵥ v := by
      obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      rw [dotProduct]
      exact lt_of_lt_of_le (mul_self_pos.mpr ha) (Finset.single_le_sum
        (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ a))
    rw [hwc, dotProduct_smul, smul_eq_mul] at hvw
    have hc : c = 0 := (mul_eq_zero.mp hvw).resolve_right hvv.ne'
    exact hw (by rw [hwc, hc, zero_smul])
  obtain ⟨ρ, hρ, g, uM, uJ, hE⟩ := prescribed_moments_function_level hM hJ hFM hFJ
  exact ⟨fun n => ⟨hM n, hJ n⟩, hFM, hFJ, rfl, rfl, hinner.trans hvw, hpar, ρ, hρ, g, uM, uJ, hE,
    ne_zero_of_taylorTensor hρ (hne v hv) (hE.2.2.2.2.2.1 1),
    ne_zero_of_taylorTensor hρ (hne w hw) (hE.2.2.2.2.2.2.1 1)⟩

end StationaryEnds
