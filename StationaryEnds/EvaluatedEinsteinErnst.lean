module

public import StationaryEnds.TaylorJets
public import StationaryEnds.CurvedConservation

/-!
# The prescribed-moment Einstein–Ernst solution as functions on `ℝ³`

Proposition 11 (`prescribed_moments_einsteinErnst`) produces a potential pair `U ∈ X₂ × X₂` and,
through the inner fixed point `a(U)` of Lemma 10, a factored metric `gm (a(U))` with entries in
`X₁`. This module evaluates everything on the open quarter-cube and restates the result with
genuine Fréchet coordinate derivatives `pd`:

* `pd_evalX`: `∂ₐ (evalX g) = evalX (∂ₐ g)`;
* `gEv`, `giEv`, `wEv`: the evaluated metric, its inverse and `W = s A + z x xᵀ`, with
  `giEv * gEv = 1`, symmetry, the radial gauge `g(y) y = y`, `g(0) = I`, `∂g(0) = 0`, and
  `E g = W` (`eulerMat_gEv`);
* the radial metric equation `(E - 1) E g = -2 (Π (s g - y yᵀ) + 2 s 𝒦_g(H)) + ½ (E g) g⁻¹ (E g)`
  with `Π`, `H`, `𝒦` built from the evaluated potentials (`radial_metric_equation_eval`);
* the covariant Ernst equations `s Δ_g u = (2 s τ - ½ tr(g⁻¹ E g)) u` for the Levi-Civita
  Laplace–Beltrami operator `covLap` of the evaluated metric (`ernst_equation_eval`);
* `prescribed_moments_evaluated`: the assembled statement with Taylor jets
  `STF ∂ⁿ u(0) = ρⁿ⁺¹ Mₙ` as iterated Fréchet derivatives.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix XSpace

variable {p : ℕ}

/-! ### Evaluated calculus on the open quarter-cube -/

section Calculus

/-- The open quarter-cube `max |xᵢ| < 1/4`. -/
def openCube : Set (Fin 3 → ℝ) := {x | ∀ i, |x i| < 1 / 4}

theorem isOpen_openCube : IsOpen openCube := by
  have e : openCube = ⋂ i, {x : Fin 3 → ℝ | |x i| < 1 / 4} := by ext; simp [openCube]
  rw [e]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const

theorem openCube_mem_nhds {x : Fin 3 → ℝ} (hx : x ∈ openCube) : openCube ∈ 𝓝 x :=
  isOpen_openCube.mem_nhds hx

theorem zero_mem_openCube : (0 : Fin 3 → ℝ) ∈ openCube := fun i => by norm_num

theorem inBox_of_mem_openCube {x : Fin 3 → ℝ} (hx : x ∈ openCube) : InBox x := inBox_of_open hx

/-- **`∂ₐ (evalX g) = evalX (∂ₐ g)`** for the Fréchet coordinate derivative. -/
theorem pd_evalX (g : XSpace (p + 1)) {x : Fin 3 → ℝ} (hx : x ∈ openCube) (a : Fin 3) :
    pd a (evalX g) x = evalX (pderivX p a g) x := by
  have hd : HasFDerivAt (evalX g) (fderiv ℝ (evalX g) x) (Function.update x a (x a)) := by
    rw [Function.update_eq_self]
    exact (analyticAt_evalX g hx).differentiableAt.hasFDerivAt
  exact (hd.comp_hasDerivAt (x a) (hasDerivAt_update x a (x a))).unique
    (hasDerivAt_evalX g (inBox_of_open hx) a (hx a))

/-- `pd` of a function agreeing with `evalX g` on the open cube. -/
theorem pd_eq_evalX {f : (Fin 3 → ℝ) → ℝ} (g : XSpace (p + 1)) {x : Fin 3 → ℝ}
    (hx : x ∈ openCube) (hf : ∀ y ∈ openCube, f y = evalX g y) (a : Fin 3) :
    pd a f x = evalX (pderivX p a g) x := by
  rw [pd_congr (Filter.eventually_of_mem (openCube_mem_nhds hx) hf) a, pd_evalX g hx a]

theorem pdiff_eq_pd (g : XSpace (p + 1)) {x : Fin 3 → ℝ} (hx : x ∈ openCube) (a : Fin 3) :
    pdiff (evalX g) x a = pd a (evalX g) x := by
  rw [pdiff_evalX g hx a, pd_evalX g hx a]

/-- Evaluation at a point of the box as an `ℝ`-algebra homomorphism. -/
noncomputable def evalAlg (p : ℕ) (y : Fin 3 → ℝ) (hy : InBox y) : XSpace p →ₐ[ℝ] ℝ :=
  { evalRingHom p y hy with
    commutes' := fun c => by
      show evalX (algebraMap ℝ (XSpace p) c) y = c
      rw [Algebra.algebraMap_eq_smul_one, evalX_smul _ _ hy, evalX_one, mul_one] }

@[simp] theorem evalAlg_apply {y : Fin 3 → ℝ} (hy : InBox y) (f : XSpace p) :
    evalAlg p y hy f = evalX f y := rfl

theorem evalX_matOne (i j : Fin 3) (y : Fin 3 → ℝ) :
    evalX ((1 : Mat) i j) y = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  by_cases h : i = j
  · subst h; simp [evalX_one]
  · simp [Matrix.one_apply_ne h]

end Calculus

/-! ### The evaluated metric -/

section Metric

variable (U : Pot2)

/-- The evaluated factored metric `g(y)`. -/
noncomputable def gEv (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => evalX (gm (aFix U) i j) y

/-- The evaluated Neumann inverse `g⁻¹(y)`. -/
noncomputable def giEv (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => evalX (gi (aFix U) i j) y

/-- The evaluated `W = s A + z x xᵀ`. -/
noncomputable def wEv (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => evalX (Wf (aFix U) i j) y

variable {U}

theorem map_evalAlg_eq {y : Fin 3 → ℝ} (hy : InBox y) (M : Mat) :
    M.map (evalAlg 1 y hy) = Matrix.of fun i j => evalX (M i j) y := by
  ext i j; rfl

theorem giEv_mul_gEv (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : InBox y) :
    giEv U y * gEv U y = 1 := by
  have h := congrArg (evalAlg 1 y hy).mapMatrix (gi_mul_gm_aFix hU)
  rw [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, map_evalAlg_eq,
    map_evalAlg_eq] at h
  exact h

theorem gEv_mul_giEv (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : InBox y) :
    gEv U y * giEv U y = 1 :=
  mul_eq_one_comm.mp (giEv_mul_gEv hU hy)

theorem inv_gEv (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : InBox y) :
    (gEv U y)⁻¹ = giEv U y :=
  Matrix.inv_eq_left_inv (giEv_mul_gEv hU hy)

theorem isUnit_gEv (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : InBox y) : IsUnit (gEv U y) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse (giEv_mul_gEv hU hy))

theorem gEv_transpose (hU : ‖U‖ ≤ delta0) (y : Fin 3 → ℝ) : (gEv U y)ᵀ = gEv U y := by
  have hs := gm_symm (aFix_spec delta0_pos le_rfl hU).1.2
  ext i j
  have := congrFun (congrFun hs i) j
  simp only [Matrix.transpose_apply] at this
  simp [gEv, this]

theorem gEv_mulVec_self (hU : ‖U‖ ≤ delta0) {y : Fin 3 → ℝ} (hy : InBox y) :
    gEv U y *ᵥ y = y :=
  gFix_radial_eval hU hy

/-- Entrywise form of the evaluated metric: `g = I + s Ã + z̃ y yᵀ`. -/
theorem gEv_apply {y : Fin 3 → ℝ} (hy : InBox y) (i j : Fin 3) :
    gEv U y i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      radS y * evalX (E2 ((aFix U).1 i j)) y + evalX (E2 (aFix U).2) y * (y i * y j) := by
  simp only [gEv, Matrix.of_apply, gm, gG, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, XX, vecMulVec_apply, xv]
  rw [evalX_add _ _ hy, evalX_add _ _ hy, evalX_mul _ _ hy, evalX_mul _ _ hy, evalX_mul _ _ hy,
    evalX_matOne, evalX_sElem, evalX_xcoord_one, evalX_xcoord_one, add_assoc]

theorem gEv_zero : gEv U 0 = 1 := by
  ext i j
  rw [gEv_apply inBox_zero]
  simp [radS]

theorem hasFDerivAt_radS_zero : HasFDerivAt radS (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
  have e : radS = fun y : Fin 3 → ℝ => ∑ i : Fin 3, y i ^ 2 := funext radS_eq_sum
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => ∑ i : Fin 3, y i ^ 2)
      (∑ i : Fin 3, ((2 : ℕ) • (0 : Fin 3 → ℝ) i ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) 0 :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i (0 : Fin 3 → ℝ)).pow 2
  rw [e]
  simpa using h

theorem hasFDerivAt_mul_coord_zero (i j : Fin 3) :
    HasFDerivAt (fun y : Fin 3 → ℝ => y i * y j) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin 3 → ℝ)).mul (hasFDerivAt_apply j 0)
  refine h.congr_fderiv ?_
  ext v; simp

/-- **`∂ g(0) = 0`**: the evaluated metric is the identity to second order at the origin. -/
theorem dMat_gEv_zero (a : Fin 3) : dMat (gEv U) a 0 = 0 := by
  ext i j
  set A := evalX (E2 ((aFix U).1 i j))
  set Z := evalX (E2 (aFix U).2)
  have hA : HasFDerivAt A (fderiv ℝ A 0) 0 :=
    (analyticAt_evalX _ zero_mem_openCube).differentiableAt.hasFDerivAt
  have hZ : HasFDerivAt Z (fderiv ℝ Z 0) 0 :=
    (analyticAt_evalX _ zero_mem_openCube).differentiableAt.hasFDerivAt
  have hf : HasFDerivAt (fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + radS y * A y +
      Z y * (y i * y j)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
    have h := ((hasFDerivAt_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) (0 : Fin 3 → ℝ)).add
      (hasFDerivAt_radS_zero.mul hA)).add (hZ.mul (hasFDerivAt_mul_coord_zero i j))
    refine h.congr_fderiv ?_
    ext v; simp [radS]
  have hev : (fun y => gEv U y i j) =ᶠ[𝓝 0] fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      radS y * A y + Z y * (y i * y j) :=
    Filter.eventually_of_mem (openCube_mem_nhds zero_mem_openCube) fun y hy =>
      gEv_apply (inBox_of_open hy) i j
  simp only [dMat, Matrix.of_apply, Matrix.zero_apply]
  rw [pd_congr hev, pd, hf.fderiv]
  rfl

/-- `∂ₐ g_{ij} = evalX (∂ₐ gm_{ij})` on the open cube. -/
theorem pd_gEv {y : Fin 3 → ℝ} (hy : y ∈ openCube) (a i j : Fin 3) :
    pd a (fun z => gEv U z i j) y = evalX (pderivX 0 a (gm (aFix U) i j)) y :=
  pd_evalX (p := 0) _ hy a

/-- The radial jet of the Euler derivative of the metric is the radial jet of `W`. -/
theorem evalX_eulerX_gm (A : Inn) (i j : Fin 3) {y : Fin 3 → ℝ} (hy : InBox y) :
    evalX (eulerX 0 (gm A i j)) y = evalX (Wf A i j) y := by
  refine (hasSum_radJet (eulerX 0 (gm A i j)) hy).unique ?_
  convert hasSum_radJet (Wf A i j) hy using 1
  funext n
  set φ := radJet 1 y
  have hs : φ sE = PowerSeries.C (radS y) * PowerSeries.X ^ 2 := radJet_sElem y
  have hg : φ (gm A i j) = φ ((1 : Mat) i j) +
      PowerSeries.C (radS y) * PowerSeries.X ^ 2 * φ (E2 (A.1 i j)) +
      PowerSeries.C (y i * y j) * PowerSeries.X ^ 2 * φ (E2 A.2) := by
    simp only [gm, gG, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, XX,
      vecMulVec_apply, map_add, map_mul, hs, xv, φ, radJet_xcoord]
    ring
  have hw : φ (Wf A i j) = PowerSeries.C (radS y) * PowerSeries.X ^ 2 * φ (A.1 i j) +
      PowerSeries.C (y i * y j) * PowerSeries.X ^ 2 * φ A.2 := by
    simp only [Wf, XX, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      map_add, map_mul, hs, xv, φ, radJet_xcoord]
    ring
  have h1 : φ ((1 : Mat) i j) = PowerSeries.C ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  rw [coeff_radJet_eulerX, hg, hw, h1, map_add, map_add, map_add, coeff_C_X2_mul, coeff_C_X2_mul,
    coeff_C_X2_mul, coeff_C_X2_mul, coeff_radJet_E2, coeff_radJet_E2, PowerSeries.coeff_C]
  rcases Nat.lt_or_ge n 2 with h | h
  · have h2 : ¬ 2 ≤ n := by omega
    simp only [h2, ite_false]
    rcases n with _ | n
    · simp
    · have : n = 0 := by omega
      subst this; simp
  · have hn : ((n - 2 : ℕ) : ℝ) + 2 = n := by
      rw [Nat.cast_sub h]; push_cast; ring
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    have hne : n ≠ 0 := by omega
    simp only [h, ite_true, hne, ite_false, hn]
    field_simp
    simp only [mul_zero, zero_add]
    rfl

/-- **`E g = W`**: the Euler derivative of the evaluated metric is the evaluated `W`. -/
theorem eulerMat_gEv {y : Fin 3 → ℝ} (hy : y ∈ openCube) : eulerMat (gEv U) y = wEv U y := by
  ext i j
  have h := evalX_eulerX (p := 0) (gm (aFix U) i j) (inBox_of_open hy)
  rw [evalX_eulerX_gm _ i j (inBox_of_open hy)] at h
  simp only [eulerMat_apply, wEv, Matrix.of_apply, pd_gEv hy]
  rw [h]

end Metric

/-! ### Function-level Ernst data -/

section ErnstData

/-- `s = ∑ᵢ xᵢ²`. -/
noncomputable def sqR (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, x i ^ 2

theorem radS_eq_sqR (x : Fin 3 → ℝ) : radS x = sqR x := radS_eq_sum x

/-- The radial operator `𝒦_g(D) = sD + (xᵀDx) g - x (Dx)ᵀ - (Dx) xᵀ - ½ tr(g⁻¹D)(s g - x xᵀ)`. -/
noncomputable def radialKF (x : Fin 3 → ℝ) (g D : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  sqR x • D + (x ⬝ᵥ (D *ᵥ x)) • g - vecMulVec x (D *ᵥ x) -
    vecMulVec (D *ᵥ x) x - (1 / 2 * (g⁻¹ * D).trace) • (sqR x • g - vecMulVec x x)

/-- The Ernst density `p = u_M² + u_J²`. -/
def ernstPF (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := uM x ^ 2 + uJ x ^ 2

/-- `Π = (p + E p) / (1 + 4 s p)`. -/
noncomputable def ernstPiF (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (ernstPF uM uJ x + ∑ a, x a * pd a (ernstPF uM uJ) x) / (1 + 4 * sqR x * ernstPF uM uJ x)

/-- `H = du_M du_Mᵀ + du_J du_Jᵀ - 4 s (1 + 4 s p)⁻¹ v vᵀ` with `v = ½ dp`. -/
noncomputable def ernstHF (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  vecMulVec (fun a => pd a uM x) (fun a => pd a uM x) +
    vecMulVec (fun a => pd a uJ x) (fun a => pd a uJ x) -
    (4 * sqR x / (1 + 4 * sqR x * ernstPF uM uJ x)) •
      vecMulVec (fun a => pd a (ernstPF uM uJ) x / 2) (fun a => pd a (ernstPF uM uJ) x / 2)

end ErnstData

/-! ### Evaluation of matrices and of the Ernst data -/

section Evaluation

variable {U : Pot2} {x : Fin 3 → ℝ}

/-- Entrywise evaluation of a matrix over `X₁` at a point of the closed cube. -/
noncomputable def evM (hb : InBox x) (A : Mat) : Matrix (Fin 3) (Fin 3) ℝ :=
  (evalRingHom 1 x hb).mapMatrix A

theorem evM_apply (hb : InBox x) (A : Mat) (i j : Fin 3) : evM hb A i j = evalX (A i j) x := rfl

theorem evM_add (hb : InBox x) (A B : Mat) : evM hb (A + B) = evM hb A + evM hb B :=
  map_add _ _ _

theorem evM_sub (hb : InBox x) (A B : Mat) : evM hb (A - B) = evM hb A - evM hb B :=
  map_sub _ _ _

theorem evM_neg (hb : InBox x) (A : Mat) : evM hb (-A) = -evM hb A := map_neg _ _

theorem evM_mul (hb : InBox x) (A B : Mat) : evM hb (A * B) = evM hb A * evM hb B :=
  map_mul _ _ _

theorem evM_smulR (hb : InBox x) (c : ℝ) (A : Mat) : evM hb (c • A) = c • evM hb A := by
  ext i j; simp [evM_apply, evalX_smul _ _ hb]

theorem evM_smulX (hb : InBox x) (c : XSpace 1) (A : Mat) :
    evM hb (c • A) = evalX c x • evM hb A := by
  ext i j; simp [evM_apply, evalX_mul _ _ hb]

theorem evM_vecMulVec (hb : InBox x) (u v : Fin 3 → XSpace 1) :
    evM hb (vecMulVec u v) = vecMulVec (fun i => evalX (u i) x) (fun i => evalX (v i) x) := by
  ext i j; simp [evM_apply, vecMulVec_apply, evalX_mul _ _ hb]

theorem evalX_trace (hb : InBox x) (A : Mat) : evalX A.trace x = (evM hb A).trace := by
  simp only [Matrix.trace, Matrix.diag, evalX_sum _ _ hb, evM_apply]

theorem evalX_mulVec (hb : InBox x) (A : Mat) (v : Fin 3 → XSpace 1) (i : Fin 3) :
    evalX ((A *ᵥ v) i) x = (evM hb A *ᵥ fun k => evalX (v k) x) i := by
  simp only [Matrix.mulVec, dotProduct, evalX_sum _ _ hb, evalX_mul _ _ hb, evM_apply]

theorem evalX_dotProduct (hb : InBox x) (u v : Fin 3 → XSpace 1) :
    evalX (u ⬝ᵥ v) x = (fun k => evalX (u k) x) ⬝ᵥ fun k => evalX (v k) x := by
  simp only [dotProduct, evalX_sum _ _ hb, evalX_mul _ _ hb]

theorem evalX_xv (k : Fin 3) : evalX (xv k) x = x k := evalX_xcoord_one x k

theorem evM_XX (hb : InBox x) : evM hb XX = vecMulVec x x := by
  rw [XX, evM_vecMulVec]; simp only [evalX_xv]

theorem evalX_sE : evalX sE x = sqR x := by rw [evalX_sElem, radS_eq_sqR]

theorem evM_gm (hb : InBox x) : evM hb (gm (aFix U)) = gEv U x := by ext i j; rfl

theorem evM_gi (hU : ‖U‖ ≤ delta0) (hb : InBox x) : evM hb (gi (aFix U)) = (gEv U x)⁻¹ := by
  rw [inv_gEv hU hb]; ext i j; rfl

theorem evM_Wf (hb : InBox x) : evM hb (Wf (aFix U)) = wEv U x := by ext i j; rfl

theorem evalX_pM (hb : InBox x) : evalX (pM U) x = ernstPF (evalX U.1) (evalX U.2) x := by
  rw [pM, evalX_add _ _ hb, evalX_mul _ _ hb, evalX_mul _ _ hb, ernstPF]; ring

theorem pd_ernstPF (hx : x ∈ openCube) (a : Fin 3) :
    pd a (ernstPF (evalX U.1) (evalX U.2)) x = evalX (pderivX 1 a (pM U)) x :=
  pd_eq_evalX (p := 1) (pM U) hx (fun _ hy => (evalX_pM (inBox_of_mem_openCube hy)).symm) a

theorem evalX_pI (hb : InBox x) : evalX (pI U) x = ernstPF (evalX U.1) (evalX U.2) x := by
  rw [pI, evalX_incl, evalX_pM hb]

theorem evalX_Ep (hx : x ∈ openCube) :
    evalX (Ep U) x = ∑ a, x a * pd a (ernstPF (evalX U.1) (evalX U.2)) x := by
  rw [Ep, evalX_eulerX (p := 1) _ (inBox_of_mem_openCube hx)]
  simp only [pd_ernstPF hx]

theorem norm_u_lt_one (hU : ‖U‖ ≤ delta0) : ‖(4 : ℝ) • (sE * pI U)‖ < 1 := by
  have h1 : ‖U.1‖ ≤ delta0 := (norm_fst_le U).trans hU
  have h2 : ‖U.2‖ ≤ delta0 := (norm_snd_le U).trans hU
  have hp : ‖pM U‖ ≤ 2 * delta0 ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    have e1 := (norm_mul_le U.1 U.1).trans (mul_le_mul h1 h1 (norm_nonneg _) delta0_pos.le)
    have e2 := (norm_mul_le U.2 U.2).trans (mul_le_mul h2 h2 (norm_nonneg _) delta0_pos.le)
    nlinarith
  have hI : ‖pI U‖ ≤ 2 * delta0 ^ 2 := (norm_incl_le _ _).trans hp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hs := norm_mul_le sE (pI U)
  rw [norm_sElem_one] at hs
  have hd : delta0 ^ 2 ≤ 1 / 100 := by unfold delta0; norm_num
  nlinarith [norm_nonneg (sE * pI U), norm_nonneg (pI U)]

theorem evalX_dinv (hU : ‖U‖ ≤ delta0) (hb : InBox x) :
    evalX (dinv U) x = (1 + 4 * sqR x * ernstPF (evalX U.1) (evalX U.2) x)⁻¹ := by
  have h := congrArg (fun f => evalX f x) (ninv_mul_one_add (norm_u_lt_one hU))
  simp only [evalX_mul _ _ hb, evalX_add _ _ hb, evalX_one, evalX_smul _ _ hb, evalX_sE,
    evalX_pI hb] at h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [dinv]
  linear_combination h

theorem evalX_PiU (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) :
    evalX (PiU U) x = ernstPiF (evalX U.1) (evalX U.2) x := by
  have hb := inBox_of_mem_openCube hx
  rw [PiU, evalX_mul _ _ hb, evalX_add _ _ hb, evalX_pI hb, evalX_Ep hx, evalX_dinv hU hb,
    ernstPiF, div_eq_mul_inv]

theorem evM_Hm (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) :
    evM (inBox_of_mem_openCube hx) (Hm U) = ernstHF (evalX U.1) (evalX U.2) x := by
  have hb := inBox_of_mem_openCube hx
  have hd : ∀ (f : XSpace 2) (a : Fin 3), evalX (dvec f a) x = pd a (evalX f) x :=
    fun f a => (pd_evalX (p := 1) f hx a).symm
  have hv : ∀ a, evalX (vv U a) x = pd a (ernstPF (evalX U.1) (evalX U.2)) x / 2 := fun a => by
    simp only [vv, dvec, Pi.smul_apply, evalX_smul _ _ hb, pd_ernstPF hx]; ring
  rw [Hm, evM_sub, evM_add, evM_vecMulVec, evM_vecMulVec, evM_smulX, evM_vecMulVec,
    evalX_smul _ _ hb, evalX_mul _ _ hb, evalX_sE, evalX_dinv hU hb, ernstHF]
  simp only [hd, hv]
  congr 2
  ring

theorem evM_Kop (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) :
    evM (inBox_of_mem_openCube hx) (Kop (gm (aFix U)) (gi (aFix U)) (Hm U)) =
      radialKF x (gEv U x) (ernstHF (evalX U.1) (evalX U.2) x) := by
  have hb := inBox_of_mem_openCube hx
  have hxv : (fun k => evalX (xv k) x) = x := funext fun k => evalX_xv k
  have hmv : (fun k => evalX ((Hm U *ᵥ xv) k) x) = ernstHF (evalX U.1) (evalX U.2) x *ᵥ x := by
    funext k; rw [evalX_mulVec hb, hxv, evM_Hm hU hx]
  simp only [Kop, evM_sub, evM_add, evM_smulX, evM_vecMulVec, evM_XX, evM_gm, evM_mul,
    evM_Hm hU hx, evM_gi hU hb, evalX_smul _ _ hb, evalX_trace hb, evalX_dotProduct hb, hxv, hmv,
    evalX_sE, radialKF]

/-- The function-level right-hand side of the radial metric equation. -/
noncomputable def metricRHS (uM uJ : (Fin 3 → ℝ) → ℝ) (g W : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(2 : ℝ) • (ernstPiF uM uJ x • (sqR x • g - vecMulVec x x) +
    (2 : ℝ) • (sqR x • radialKF x g (ernstHF uM uJ x))) + (1 / 2 : ℝ) • (W * g⁻¹ * W)

theorem evM_Qf (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) :
    evM (inBox_of_mem_openCube hx) (Qf U (aFix U)) =
      metricRHS (evalX U.1) (evalX U.2) (gEv U x) (wEv U x) x := by
  have hb := inBox_of_mem_openCube hx
  rw [Qf, evM_add, evM_smulR, evM_smulR, evM_add, evM_smulX, evM_smulR, evM_smulX, evM_sub,
    evM_smulX, evM_gm, evM_XX, evM_Kop hU hx, evalX_PiU hU hx, evalX_sE, evM_mul, evM_mul, evM_Wf,
    evM_gi hU hb, metricRHS]

end Evaluation

/-! ### The radial metric equation and the Ernst equations as PDEs -/

section Equations

variable {U : Pot2} {x : Fin 3 → ℝ}

theorem eulerMat_eventually (hx : x ∈ openCube) (i j : Fin 3) :
    (fun y => eulerMat (gEv U) y i j) =ᶠ[𝓝 x] fun y => evalX (Wf (aFix U) i j) y :=
  Filter.eventually_of_mem (openCube_mem_nhds hx) fun y hy => by
    show eulerMat (gEv U) y i j = _
    rw [eulerMat_gEv hy]
    rfl

/-- **The radial metric equation, function level:** on the open cube, for `W = E g`,
`(E - 1) W = -2 (Π (s g - x xᵀ) + 2 s 𝒦_g(H)) + ½ W g⁻¹ W`. -/
theorem radial_metric_equation_eval (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) :
    eulerMat (eulerMat (gEv U)) x - eulerMat (gEv U) x =
      metricRHS (evalX U.1) (evalX U.2) (gEv U x) (eulerMat (gEv U) x) x := by
  have hx' : ∀ k, |x k| < 1 / 4 := hx
  rw [eulerMat_gEv hx, ← evM_Qf hU hx]
  ext i j
  rw [Matrix.sub_apply, eulerMat_apply, evM_apply, ← radial_metric_eq_eval hU hx' i j]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pd_congr (eulerMat_eventually hx i j), pdiff_eq_pd (p := 0) _ hx]

/-- The derivative of a constant plus a function. -/
theorem pd_const_add {f : (Fin 3 → ℝ) → ℝ} (c : ℝ) (a : Fin 3) (y : Fin 3 → ℝ) :
    pd a (fun z => c + f z) y = pd a f y := by
  simp only [pd, fderiv_const_add]

theorem gG_aFix_symm (hU : ‖U‖ ≤ delta0) (i j : Fin 3) : gG (aFix U) i j = gG (aFix U) j i := by
  have h := congrFun (congrFun (gG_symm (aFix_spec delta0_pos le_rfl hU).1.2) j) i
  simpa only [Matrix.transpose_apply] using h

/-- `∂ᵢ g_{lj}(x) = evalX (∂ᵢ (g - I)_{jl})(x)`. -/
theorem dMat_gEv_eval (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) (i l j : Fin 3) :
    dMat (gEv U) i x l j = evalX (dX i (gG (aFix U) j l)) x := by
  have hev : (fun y => gEv U y l j) =ᶠ[𝓝 x]
      fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) l j + evalX (gG (aFix U) l j) y :=
    Filter.eventually_of_mem (openCube_mem_nhds hx) fun y hy => by
      simp only [gEv, Matrix.of_apply, gm, Matrix.add_apply]
      rw [evalX_add _ _ (inBox_of_mem_openCube hy), evalX_matOne]
  simp only [dMat, Matrix.of_apply]
  rw [pd_congr hev, pd_const_add, pd_evalX (p := 0) _ hx, gG_aFix_symm hU]

theorem christoffel_gEv (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) (k i j : Fin 3) :
    christoffel (gEv U) (fun y => (gEv U y)⁻¹) k i j x = evalX (Gam (aFix U) k i j) x := by
  have hb := inBox_of_mem_openCube hx
  rw [christoffel, chrAt, Gam, evalX_smul _ _ hb, evalX_sum _ _ hb]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [evalX_mul _ _ hb, evalX_incl, evalX_sub _ _ hb, evalX_add _ _ hb,
    dMat_gEv_eval hU hx, dMat_gEv_eval hU hx, dMat_gEv_eval hU hx, inv_gEv hU hb,
    gG_aFix_symm hU j i]
  rfl

/-- **The evaluated Laplace–Beltrami operator** of the factored metric is the Levi-Civita
Laplacian `Δ_g` of the evaluated metric. -/
theorem covLap_gEv (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) (f : XSpace 2) :
    covLap (gEv U) (fun y => (gEv U y)⁻¹) (evalX f) x = evalX (lapG (aFix U) f) x := by
  have hb := inBox_of_mem_openCube hx
  have hpd : ∀ k, pd k (evalX f) x = evalX (pderivX 1 k f) x := fun k => pd_evalX (p := 1) f hx k
  have hpd2 : ∀ i j, pd i (pd j (evalX f)) x = evalX (d2 i j f) x := fun i j =>
    pd_eq_evalX (p := 0) _ hx (fun y hy => pd_evalX (p := 1) f hy j) i
  rw [lapG, evalX_sum _ _ hb]
  simp only [covLap, covLapAt, covHessAt, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalX_sum _ _ hb]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hgi : evalX (gi (aFix U) i j) x = (gEv U x)⁻¹ i j := by rw [inv_gEv hU hb]; rfl
  rw [evalX_mul _ _ hb, evalX_incl, evalX_sub _ _ hb, evalX_sum _ _ hb, ← hpd2, hgi]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalX_mul _ _ hb, evalX_incl, ← hpd, ← christoffel_gEv hU hx]
  rfl

theorem inv_gEv_mulVec_self (hU : ‖U‖ ≤ delta0) (hb : InBox x) : (gEv U x)⁻¹ *ᵥ x = x := by
  calc (gEv U x)⁻¹ *ᵥ x = (gEv U x)⁻¹ *ᵥ (gEv U x *ᵥ x) := by rw [gEv_mulVec_self hU hb]
    _ = x := by rw [Matrix.mulVec_mulVec, inv_gEv hU hb, giEv_mul_gEv hU hb, Matrix.one_mulVec]

theorem trace_inv_mul_wEv (hU : ‖U‖ ≤ delta0) (hb : InBox x) :
    ((gEv U x)⁻¹ * wEv U x).trace =
      sqR x * ((gEv U x)⁻¹ * evM hb (aFix U).1).trace + evalX (aFix U).2 x * sqR x := by
  have hW : wEv U x = sqR x • evM hb (aFix U).1 + evalX (aFix U).2 x • vecMulVec x x := by
    rw [← evM_Wf hb, Wf, evM_add, evM_smulX, evM_smulX, evM_XX, evalX_sE]
  have hgx := inv_gEv_mulVec_self hU hb
  have htr : ((gEv U x)⁻¹ * vecMulVec x x).trace = sqR x := by
    rw [← radS_eq_sqR, radS, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrFun hgx i
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hW, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, htr, smul_eq_mul, smul_eq_mul]

/-- `s (2τ - Σ/(2s)) = 4 s (Π + s tr(g⁻¹H)) - ½ tr(g⁻¹ W)` after evaluation. -/
theorem sqR_mul_coefF (hU : ‖U‖ ≤ delta0) (hx : x ∈ openCube) :
    sqR x * evalX (coefF U (aFix U)) x =
      4 * sqR x * (ernstPiF (evalX U.1) (evalX U.2) x +
        sqR x * ((gEv U x)⁻¹ * ernstHF (evalX U.1) (evalX U.2) x).trace) -
        1 / 2 * ((gEv U x)⁻¹ * eulerMat (gEv U) x).trace := by
  have hb := inBox_of_mem_openCube hx
  rw [eulerMat_gEv hx, trace_inv_mul_wEv hU hb, coefF, evalX_incl, evalX_sub _ _ hb,
    evalX_smul _ _ hb, evalX_smul _ _ hb, tauU, sigS, evalX_smul _ _ hb, evalX_add _ _ hb,
    evalX_mul _ _ hb, evalX_add _ _ hb, evalX_trace hb, evalX_trace hb, evM_mul, evM_mul,
    evM_gi hU hb, evM_Hm hU hx, evalX_PiU hU hx, evalX_sE]
  ring

/-- **The covariant Ernst equations, function level:** on the open cube both evaluated potentials
satisfy `s Δ_g u = (4 s (Π + s tr(g⁻¹H)) - ½ tr(g⁻¹ E g)) u`. -/
theorem ernst_equation_eval (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hx : x ∈ openCube) :
    ∀ u ∈ [evalX U.1, evalX U.2], sqR x * covLap (gEv U) (fun y => (gEv U y)⁻¹) u x =
      (4 * sqR x * (ernstPiF (evalX U.1) (evalX U.2) x +
        sqR x * ((gEv U x)⁻¹ * ernstHF (evalX U.1) (evalX U.2) x).trace) -
        1 / 2 * ((gEv U x)⁻¹ * eulerMat (gEv U) x).trace) * u x := by
  have hb := inBox_of_mem_openCube hx
  have hx' : ∀ k, |x k| < 1 / 4 := hx
  have key : ∀ f : XSpace 2, evalX (lapX f) x =
      evalX (coefF U (aFix U)) x * evalX f x + (evalX (lapX f) x - evalX (lapG (aFix U) f) x) →
      sqR x * covLap (gEv U) (fun y => (gEv U y)⁻¹) (evalX f) x =
        (4 * sqR x * (ernstPiF (evalX U.1) (evalX U.2) x +
          sqR x * ((gEv U x)⁻¹ * ernstHF (evalX U.1) (evalX U.2) x).trace) -
          1 / 2 * ((gEv U x)⁻¹ * eulerMat (gEv U) x).trace) * evalX f x := fun f h => by
    rw [covLap_gEv hU hx, ← sqR_mul_coefF hU hx]
    have : evalX (lapG (aFix U) f) x = evalX (coefF U (aFix U)) x * evalX f x := by linarith
    rw [this]; ring
  have h := hlap x hx'
  rw [laplacian_evalX _ hx', laplacian_evalX _ hx', calF_eq] at h
  simp only [evalX_add _ _ hb, evalX_mul _ _ hb, evalX_incl, evalX_sub _ _ hb] at h
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact key _ h.1
  · exact key _ h.2

end Equations

end StationaryEnds
