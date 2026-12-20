module

public import Mathlib
public import StationaryEnds

/-!
# Proofs of the flagship statements of `StationaryEnds`

This module repeats the definitions of `Challenge.lean` verbatim and proves each statement from
the library `StationaryEnds`. Bridge lemmas (suffix `_eq_lib`, `_iff`) identify the Mathlib-only
vocabulary with the library definitions; the helpers `undil_end` and `nut_end` rerun the library
arguments for one fixed constructed potential pair, so that the compact chart, its moments and its
four-dimensional lift are the same object. Comparator checks every statement against
`Challenge.lean` and that only `propext`, `Quot.sound` and `Classical.choice` are used.
-/

@[expose] public section

namespace StationaryEnds.Challenge

open Finset Filter Topology Set
open scoped Matrix ENNReal
open XSpace

set_option maxSynthPendingDepth 6

/-! ## Symmetric trace-free tensors and the factorial class -/

/-- Real covariant rank-`n` tensors on `ℝ³` (`Fin n → Fin 3`) with the Frobenius `L²` norm. -/
abbrev Tensor (n : ℕ) := EuclideanSpace ℝ (Fin n → Fin 3)
/-- Tensor product `(a ⊗ b)_{IJ} = a_I b_J` (first `n` slots belong to `a`). -/
def tprod {n m : ℕ} (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  WithLp.toLp 2 (fun i => a (i ∘ Fin.castAdd m) * b (i ∘ Fin.natAdd n))
/-- Symmetry under every slot permutation. -/
def IsSymm {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n → Fin 3), T (i ∘ σ) = T i
/-- Vanishing Euclidean trace over every pair of distinct slots. -/
def IsTraceFree {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (i : Fin n → Fin 3) (p q : Fin n), p ≠ q →
    ∑ c : Fin 3, T (Function.update (Function.update i p c) q c) = 0
/-- Subspace of symmetric trace-free (STF) rank-`n` tensors. -/
def stf (n : ℕ) : Submodule ℝ (Tensor n) :=
  Submodule.span ℝ {T | IsSymm T ∧ IsTraceFree T}
/-- Orthogonal projection onto the rank-`n` STF subspace. -/
noncomputable def stfProj (n : ℕ) : Tensor n →L[ℝ] Tensor n := (stf n).starProjection
/-- STF product: tensor product followed by orthogonal STF projection. -/
noncomputable def stfMul {n m : ℕ} (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  stfProj (n + m) (tprod a b)
/-- Growth bound `|Tₙ| ≤ C Lⁿ n!` of eq. (1.6). -/
def FactorialBound (T : ℕ → ℝ) : Prop := ∃ C L : ℝ, ∀ n, |T n| ≤ C * L ^ n * n.factorial
/-- A tensor sequence whose Frobenius norms satisfy `FactorialBound` (the factorial class). -/
def FactorialClass (T : (n : ℕ) → Tensor n) : Prop := FactorialBound (fun n => ‖T n‖)
/-- `A ∈ Mat₃` acting on rank-`n` tensors, `(A·T)_I = ∑_J (∏ₖ A_{iₖ jₖ}) T_J`. -/
def rotT {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) : Tensor n :=
  WithLp.toLp 2 (fun i => ∑ j, (∏ k, A (i k) (j k)) * T j)

/-- Bridge: the Challenge STF subspace is the library STF subspace. -/
theorem stf_eq_lib (n : ℕ) : stf n = StationaryEnds.stf n :=
  Submodule.span_eq (StationaryEnds.stf n)

/-- Bridge: the Challenge STF projection is the library STF projection. -/
theorem stfProj_eq_lib (n : ℕ) : stfProj n = StationaryEnds.stfProj n := by
  have key : ∀ (K K' : Submodule ℝ (Tensor n)) [K.HasOrthogonalProjection]
      [K'.HasOrthogonalProjection], K = K' → K.starProjection = K'.starProjection := by
    intro K K' _ _ h
    subst h
    rfl
  exact key _ _ (stf_eq_lib n)

/-- Bridge: the Challenge STF product is the library STF product. -/
theorem stfMul_eq_lib {n m : ℕ} (a : Tensor n) (b : Tensor m) :
    stfMul a b = StationaryEnds.stfMul a b := by
  show stfProj (n + m) (tprod a b) = StationaryEnds.stfProj (n + m) (StationaryEnds.tprod a b)
  rw [stfProj_eq_lib]
  rfl

/-- Bridge: the tensor action is the library `rot`. -/
theorem rotT_eq_lib {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) :
    rotT A T = StationaryEnds.rot A T := rfl

/-! ## Coordinate calculus on `ℝⁿ`: derivatives, Taylor tensors and curvature -/

/-- Coordinate derivative `∂ᵢ f(x) = Df(x) eᵢ` on `ℝⁿ` (Fréchet derivative). -/
noncomputable def pd {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin n)
    (f : (Fin n → ℝ) → V) (x : Fin n → ℝ) : V := fderiv ℝ f x (Pi.single i 1)
/-- Taylor tensor `(∂ᵢ₁ ⋯ ∂ᵢₙ f)(0)` at the origin. -/
noncomputable def taylorTensor (n : ℕ) (f : (Fin 3 → ℝ) → ℝ) : Tensor n :=
  WithLp.toLp 2 fun i => iteratedFDeriv ℝ n f 0 fun k => Pi.single (i k) 1
/-- Christoffel symbols `Γᵏᵢⱼ = ½ γᵏˡ (∂ᵢ γₗⱼ + ∂ⱼ γₗᵢ - ∂ₗ γᵢⱼ)` of `γ` with inverse field `γi`. -/
noncomputable def christoffel {n : ℕ} (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (k i j : Fin n) (x : Fin n → ℝ) : ℝ := 1 / 2 * ∑ l, γi x k l *
  (pd i (fun y => γ y l j) x + pd j (fun y => γ y l i) x - pd l (fun y => γ y i j) x)
/-- Riemann tensor `Rᵏₗᵢⱼ = ∂ᵢ Γᵏⱼₗ - ∂ⱼ Γᵏᵢₗ + Γᵏᵢₘ Γᵐⱼₗ - Γᵏⱼₘ Γᵐᵢₗ`. -/
noncomputable def riemann {n : ℕ} (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (k l i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  pd i (christoffel g gi k j l) x - pd j (christoffel g gi k i l) x +
    ∑ m, christoffel g gi k i m x * christoffel g gi m j l x -
    ∑ m, christoffel g gi k j m x * christoffel g gi m i l x
/-- Ricci tensor `Ric_{lj} = Rᵏₗₖⱼ`. -/
noncomputable def ricci {n : ℕ} (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (l j : Fin n)
    (x : Fin n → ℝ) : ℝ := ∑ k, riemann g gi k l k j x
/-- Scalar curvature `R = gˡʲ Ric_{lj}`. -/
noncomputable def scalarCurv {n : ℕ} (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ := ∑ l, ∑ j, gi x l j * ricci g gi l j x
/-- Laplace–Beltrami operator `Δ_γ Y = γⁱʲ (∂ᵢ ∂ⱼ Y - Γᵏᵢⱼ ∂ₖ Y)` (`Y` scalar- or vector-valued). -/
noncomputable def covLap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Y : (Fin 3 → ℝ) → V) (x : Fin 3 → ℝ) : V :=
  ∑ i, ∑ j, γi x i j • (pd i (pd j Y) x - ∑ k, christoffel γ γi k i j x • pd k Y x)

/-! ## Radial-gauge charts and Einstein–Ernst solutions at the added point -/

/-- Squared radius `s = x₀² + x₁² + x₂²`. -/
def sqRadius (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, x i ^ 2
/-- Euler derivative `E g = ∑ₐ xₐ ∂ₐ g` of a matrix field. -/
noncomputable def eulerM (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := ∑ a, x a • Matrix.of fun i j => pd a (fun y => g y i j) x
/-- Radial operator `𝒦_g(D) = sD + (xᵀDx) g - x (Dx)ᵀ - (Dx) xᵀ - ½ tr(g⁻¹D) (s g - x xᵀ)`. -/
noncomputable def radialK (x : Fin 3 → ℝ) (g D : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  sqRadius x • D + (x ⬝ᵥ (D *ᵥ x)) • g - Matrix.vecMulVec x (D *ᵥ x) -
    Matrix.vecMulVec (D *ᵥ x) x -
      (1 / 2 * (g⁻¹ * D).trace) • (sqRadius x • g - Matrix.vecMulVec x x)
/-- Ernst density `p = u_M² + u_J²`. -/
def ernstP (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := uM x ^ 2 + uJ x ^ 2
/-- `Π = (p + E p) / (1 + 4 s p)` (the denominator is `≥ 1`). -/
noncomputable def ernstPi (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (ernstP uM uJ x + ∑ a, x a * pd a (ernstP uM uJ) x) / (1 + 4 * sqRadius x * ernstP uM uJ x)
/-- `H = du_M du_Mᵀ + du_J du_Jᵀ - 4 s (1 + 4 s p)⁻¹ v vᵀ` with `v = ½ dp`. -/
noncomputable def ernstH (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (fun a => pd a uM x) (fun a => pd a uM x) +
    Matrix.vecMulVec (fun a => pd a uJ x) (fun a => pd a uJ x) -
    (4 * sqRadius x / (1 + 4 * sqRadius x * ernstP uM uJ x)) •
      Matrix.vecMulVec (fun a => pd a (ernstP uM uJ) x / 2) (fun a => pd a (ernstP uM uJ) x / 2)

/-- **Analytic radial-gauge chart** on the open cube `B_r = Metric.ball 0 r = {max |xᵢ| < r}` of
`Fin 3 → ℝ` (sup norm): `u_M`, `u_J` and the entries of `g` are real-analytic on `B_r`;
`g(0) = I`, `∂g(0) = 0`; on `B_r`, `g(x)` is symmetric and invertible with `g(x) x = x`. -/
def IsRadialChart (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) :
    Prop :=
  AnalyticOnNhd ℝ uM (Metric.ball 0 r) ∧ AnalyticOnNhd ℝ uJ (Metric.ball 0 r) ∧
  (∀ i j, AnalyticOnNhd ℝ (fun y => g y i j) (Metric.ball 0 r)) ∧ g 0 = 1 ∧
  (∀ a i j, pd a (fun y => g y i j) 0 = 0) ∧
  ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, (g x)ᵀ = g x ∧ IsUnit (g x) ∧ g x *ᵥ x = x

/-- **Analytic radial-gauge Einstein–Ernst solution** on `B_r` (Proposition 11): an
`IsRadialChart` on which, with `W = E g`, the radial metric equation
`(E - 1) W = -2 (Π (s g - x xᵀ) + 2 s 𝒦_g(H)) + ½ W g⁻¹ W` and both Ernst equations
`s Δ_g u = (4 s (Π + s tr(g⁻¹ H)) - ½ tr(g⁻¹ W)) u` (`u = u_M, u_J`) hold. -/
def IsRadialSolution (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (uM uJ : (Fin 3 → ℝ) → ℝ) : Prop :=
  IsRadialChart r g uM uJ ∧ ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r,
    eulerM (eulerM g) x - eulerM g x =
      -(2 : ℝ) • (ernstPi uM uJ x • (sqRadius x • g x - Matrix.vecMulVec x x) +
        (2 : ℝ) • (sqRadius x • radialK x (g x) (ernstH uM uJ x))) +
      (1 / 2 : ℝ) • (eulerM g x * (g x)⁻¹ * eulerM g x) ∧
    ∀ u ∈ [uM, uJ], sqRadius x * covLap g (fun y => (g y)⁻¹) u x =
      (4 * sqRadius x * (ernstPi uM uJ x + sqRadius x * ((g x)⁻¹ * ernstH uM uJ x).trace) -
        1 / 2 * ((g x)⁻¹ * eulerM g x).trace) * u x

/-! ## The covariant Geroch–Hansen recursion (eq. (1.5)) -/

/-- Covariant rank-`m` tensor fields on `ℝ³`, by components `Q_{i₁…iₘ}(x)`. -/
abbrev TField (m : ℕ) := (Fin m → Fin 3) → (Fin 3 → ℝ) → ℝ
/-- Covariant derivative, new slot first: `(∇Q)_{a i₁…iₘ} = ∂ₐ Q_{i…} - ∑ₚ Γᵏ_{a iₚ} Q_{i…k…}`. -/
noncomputable def covDeriv (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {m : ℕ} (Q : TField m) :
    TField (m + 1) :=
  fun i x => pd (i 0) (Q (Fin.tail i)) x -
    ∑ p : Fin m, ∑ k, christoffel g gi k (i 0) (Fin.tail i p) x *
      Q (Function.update (Fin.tail i) p k) x
/-- Trace-free Ricci tensor `S = Ric - ⅓ R g`. -/
noncomputable def tfRicci (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3)
    (x : Fin 3 → ℝ) : ℝ := ricci g gi a b x - (1 / 3) * scalarCurv g gi x * g x a b
/-- `(S ⊗ Q)_{a b i₁…iₘ} = S_{ab} Q_{i₁…iₘ}`. -/
noncomputable def ricciMul (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {m : ℕ} (Q : TField m) :
    TField (m + 2) :=
  fun i x => tfRicci g gi (i 0) (i 1) x * Q (Fin.tail (Fin.tail i)) x
/-- Geroch–Hansen coefficient `aₙ = ½ n (2n - 1)`. -/
noncomputable def ghCoef (n : ℕ) : ℝ := n * (2 * n - 1) / 2
/-- Eq. (1.5): `P₀ = φ`, `P₁ = ∇P₀`, `P_{n+1} = ∇P_n - aₙ S ⊗ P_{n-1}` (unprojected). -/
noncomputable def ghTensor (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) : (n : ℕ) → TField n
  | 0 => fun _ => φ
  | 1 => covDeriv g gi (fun _ => φ)
  | n + 2 => fun i x => covDeriv g gi (ghTensor g gi φ (n + 1)) i x -
      ghCoef (n + 1) * ricciMul g gi (ghTensor g gi φ n) i x
/-- **Geroch–Hansen moment** `STF P_n(0)` of `φ` at the added point `i = 0`. -/
noncomputable def ghMoment (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (n : ℕ) : Tensor n :=
  stfProj n (WithLp.toLp 2 fun i => ghTensor g gi φ n i 0)

/-- Bridge: the recursion is the library recursion `CoordinateHansen.ghTensor`. -/
theorem ghTensor_eq_lib (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (φ : (Fin 3 → ℝ) → ℝ) :
    ∀ n, ghTensor g gi φ n = CoordinateHansen.ghTensor g gi φ n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [ghTensor, CoordinateHansen.ghTensor, ghTensor_eq_lib g gi φ (n + 1),
      ghTensor_eq_lib g gi φ n]
    rfl

/-- Bridge: the Geroch–Hansen moments are the library moments `CoordinateHansen.ghMoment`. -/
theorem ghMoment_eq_lib (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (n : ℕ) : ghMoment g gi φ n = CoordinateHansen.ghMoment g gi φ n := by
  rw [ghMoment, ghTensor_eq_lib, stfProj_eq_lib]
  rfl

/-- Bridge: `IsRadialSolution` is the library structure `IsRadialEESolution`. -/
theorem isRadialSolution_iff {r : ℝ} {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {uM uJ : (Fin 3 → ℝ) → ℝ} : IsRadialSolution r g uM uJ ↔ IsRadialEESolution r g uM uJ := by
  constructor
  · rintro ⟨⟨hM, hJ, hg, h0, hd, hx⟩, heq⟩
    exact
      { analytic_uM := hM
        analytic_uJ := hJ
        analytic_g := hg
        g_zero := h0
        dg_zero := hd
        symm := fun x h => (hx x h).1
        isUnit := fun x h => (hx x h).2.1
        gauge := fun x h => (hx x h).2.2
        metric := fun x h => (heq x h).1
        ernst := fun x h => (heq x h).2 }
  · intro h
    exact ⟨⟨h.analytic_uM, h.analytic_uJ, h.analytic_g, h.g_zero, h.dg_zero,
      fun x hx => ⟨h.symm x hx, h.isUnit x hx, h.gauge x hx⟩⟩,
      fun x hx => ⟨h.metric x hx, h.ernst x hx⟩⟩

/-! ## Kelvin inversion and the stationary four-dimensional lift -/

/-- Euclidean `ℝ³`, the physical exterior coordinates `y` with `‖y‖ = |y|`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Coordinate derivative `∂ᵢ f(x) = Df(x) eᵢ` on Euclidean `ℝ³`. -/
noncomputable def dd (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
/-- Euclidean radius `|y| = √(y ⬝ y)` on coordinate space `Fin 3 → ℝ`. -/
noncomputable def eucR (y : Fin 3 → ℝ) : ℝ := √(y ⬝ᵥ y)
/-- Spatial part `y` of a spacetime point `p = (t, y) ∈ ℝ⁴`. -/
def spat (p : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => p i.succ
/-- Kelvin inversion `x = y / |y|²` from the exterior to the compact side. -/
noncomputable def kelvin (y : Fin 3 → ℝ) : Fin 3 → ℝ := (y ⬝ᵥ y)⁻¹ • y
/-- Reflection `Σ = I - 2 y yᵀ / |y|²` (orthogonal part of the Jacobian of `kelvin`). -/
noncomputable def reflMat (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 * (y ⬝ᵥ y)⁻¹) • Matrix.vecMulVec y y
/-- Physical spatial metric `γ(y) = Σ g(x) Σ`, the pullback of `|x|⁻⁴ g(x)` by the inversion. -/
noncomputable def kelvinMetric (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := reflMat y * g (kelvin y) * reflMat y
/-- Physical Hansen potential `Z(y) = |x| u(x)` at `x = y / |y|²`, `|x| = √(∑ xᵢ²)`. -/
noncomputable def hansenZ (u : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  √(sqRadius (kelvin y)) * u (kelvin y)
/-- Norm of the Killing field `V = (2 (χ + Z_M))⁻¹`, `χ = √(¼ + Z_M² + Z_J²)` (`χ + Z_M > 0`). -/
noncomputable def lapse (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (2 * (√(1 / 4 + hansenZ uM y ^ 2 + hansenZ uJ y ^ 2) + hansenZ uM y))⁻¹
/-- Twist potential `ω = 2 V Z_J`. -/
noncomputable def twistPot (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  2 * lapse uM uJ y * hansenZ uJ y
/-- Stationary metric `-V (dt + α)² + V⁻¹ γ` in coordinates `(t, y)`. -/
noncomputable def stationaryMetric (V : ℝ) (α : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := -V • Matrix.vecMulVec (Matrix.vecCons 1 α) (Matrix.vecCons 1 α) +
  V⁻¹ • Matrix.of (Matrix.vecCons 0 fun i => Matrix.vecCons 0 (γ i))
/-- The lifted end `g₄(t, y) = -V (dt + α)² + V⁻¹ γ` built from the compact data `(g, u_M, u_J)` and
a shift one-form `α` on Euclidean `ℝ³` (components `αᵢ(y) = α(y) eᵢ`); independent of `t`. -/
noncomputable def endMetric (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ)
    (α : E3 → E3 →L[ℝ] ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  stationaryMetric (lapse uM uJ (spat p))
    (fun i => α (WithLp.toLp 2 (spat p)) (EuclideanSpace.single i 1)) (kelvinMetric g (spat p))
/-- Minkowski metric `η = diag(-1, 1, 1, 1)`. -/
def minkowski : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]
/-- Symmetric of signature `(-, +, +, +)`: a timelike vector and a positive-definite 3-subspace. -/
def IsLorentzian (g : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  gᵀ = g ∧ (∃ t : Fin 4 → ℝ, t ⬝ᵥ (g *ᵥ t) < 0) ∧
    ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), ∀ u, u ≠ 0 → 0 < L u ⬝ᵥ (g *ᵥ L u)
/-- Levi-Civita symbol `ε_{ijk} = (j - i)(k - i)(k - j)/2` on `{0, 1, 2}`. -/
noncomputable def levi (i j k : Fin 3) : ℝ :=
  (((j : ℕ) : ℝ) - (i : ℕ)) * (((k : ℕ) : ℝ) - (i : ℕ)) * (((k : ℕ) : ℝ) - (j : ℕ)) / 2
/-- Paper twist two-form `F = -V⁻² ⋆_γ dω`: `F_{ij} = -√(det γ) V⁻² ∑ₖₗ ε_{ijk} (γ⁻¹)ₖₗ ∂ₗ ω`. -/
noncomputable def twistComp (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  -(√((kelvinMetric g y).det) * (lapse uM uJ y ^ 2)⁻¹ *
    ∑ k, ∑ l, levi i j k * (kelvinMetric g y)⁻¹ k l * pd l (twistPot uM uJ) y)
/-- The twist two-form on Euclidean `ℝ³`: `F(y)(u, v) = ∑ᵢⱼ F_{ij}(y) uᵢ vⱼ`. -/
noncomputable def twistForm (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (uM uJ : (Fin 3 → ℝ) → ℝ) (y u v : E3) : ℝ :=
  ∑ i, ∑ j, twistComp g uM uJ (WithLp.ofLp y) i j * (u i * v j)
/-- Rest-space metric deviation `h_{ij} = V⁻¹ γ_{ij} - (1 + 2m/|y|) δ_{ij}`. -/
noncomputable def restDev (m : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (uM uJ : (Fin 3 → ℝ) → ℝ) (i j : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  (lapse uM uJ y)⁻¹ * kelvinMetric g y i j -
    (1 + 2 * m / eucR y) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
/-- Polar parametrization `σ(R, θ, φ)` of the sphere of radius `R`. -/
noncomputable def sph (R θ φ : ℝ) : E3 := WithLp.toLp 2
  ![R * (Real.sin θ * Real.cos φ), R * (Real.sin θ * Real.sin φ), R * Real.cos θ]
/-- `∂_θ σ`. -/
noncomputable def sphT (R θ φ : ℝ) : E3 := WithLp.toLp 2
  ![R * (Real.cos θ * Real.cos φ), R * (Real.cos θ * Real.sin φ), R * -Real.sin θ]
/-- `∂_φ σ`. -/
noncomputable def sphP (R θ φ : ℝ) : E3 := WithLp.toLp 2
  ![R * (Real.sin θ * -Real.sin φ), R * (Real.sin θ * Real.cos φ), 0]
/-- ADM flux `(16π)⁻¹ ∫_{|y|=R} ∑ᵢⱼ (∂ⱼ k_{ij} - ∂ᵢ k_{jj}) yᵢ/|y| dA`, `dA = R² sin θ dθ dφ`. -/
noncomputable def admFlux (k : Fin 3 → Fin 3 → E3 → ℝ) (R : ℝ) : ℝ :=
  1 / (16 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (∑ i, ∑ j, (dd j (k i j) (sph R θ φ) - dd i (k j j) (sph R θ φ)) *
      (sph R θ φ i / ‖sph R θ φ‖)) * (R ^ 2 * Real.sin θ)

/-- **The four-dimensional vacuum end** on `|y| > R_ext > 0` with mass `m`, constant `K ≥ 0` and a
`C³` shift `α`, `g₄ = endMetric g u_M u_J α`. At every `p = (t, y)`, `|y| > R_ext`: the entries of
`g₄` and of its literal inverse `g₄⁻¹` are `C³` near `p`; `Ric(g₄)(p) = 0` (computed with `g₄⁻¹`);
`g₄(p)` is Lorentzian with `det g₄(p) < 0`; `V(y) > 0`, `γ(y)` is positive definite; and
`|g₄(p)_{μν} - η_{μν}| ≤ K/|y|`. For `|y| > R_ext`: `dα = F` (paper sign), `α_y(y) = 0`,
`‖α_y‖ ≤ K/|y|²`. The mass monopole `|y| Z_M(y) → m`. The rest-space metric is
`k = V⁻¹ γ = (1 + 2m/|y|) I + h` with `h` of class `C¹`, `|h| ≤ K/|y|²`, `‖Dh‖ ≤ K/|y|³` on
`|y| > R_ext`, and the ADM flux of `k` through `|y| = R` tends to `m` as `R → ∞`. -/
def IsVacuumEnd (m : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ)
    (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ) : Prop :=
  0 < Rext ∧ 0 ≤ K ∧ ContDiffOn ℝ 3 α {y | Rext < ‖y‖} ∧
  (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
    (∀ μ ν, ContDiffAt ℝ 3 (fun q => endMetric g uM uJ α q μ ν) p ∧
      ContDiffAt ℝ 3 (fun q => (endMetric g uM uJ α q)⁻¹ μ ν) p) ∧
    (∀ μ ν, ricci (endMetric g uM uJ α) (fun q => (endMetric g uM uJ α q)⁻¹) μ ν p = 0) ∧
    IsLorentzian (endMetric g uM uJ α p) ∧ (endMetric g uM uJ α p).det < 0 ∧
    0 < lapse uM uJ (spat p) ∧ (kelvinMetric g (spat p)).PosDef ∧
    ∀ μ ν, |endMetric g uM uJ α p μ ν - minkowski μ ν| ≤ K / eucR (spat p)) ∧
  (∀ y : E3, Rext < ‖y‖ →
    (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = twistForm g uM uJ y u v) ∧ α y y = 0 ∧
      ‖α y‖ ≤ K / ‖y‖ ^ 2) ∧
  Tendsto (fun y => eucR y * hansenZ uM y) (comap eucR atTop) (𝓝 m) ∧
  (∀ y : Fin 3 → ℝ, Rext < eucR y → ∀ i j, ContDiffAt ℝ 1 (restDev m g uM uJ i j) y ∧
    |restDev m g uM uJ i j y| ≤ K / eucR y ^ 2 ∧
    ‖fderiv ℝ (restDev m g uM uJ i j) y‖ ≤ K / eucR y ^ 3) ∧
  Tendsto (admFlux fun i j y =>
    (lapse uM uJ (WithLp.ofLp y))⁻¹ * kelvinMetric g (WithLp.ofLp y) i j) atTop (𝓝 m)

/-! ## Kerr and zero-mass dipole moment lists -/

/-- Axial STF tensor `STF(e₂^{⊗n})`. -/
noncomputable def axialSTF (n : ℕ) : Tensor n :=
  stfProj n (WithLp.toLp 2 fun i => if i = fun _ => 2 then 1 else 0)
/-- Kerr moments `Mₙ + i Jₙ = m (2n - 1)!! (i a)ⁿ STF(e₂^{⊗n})` (with `(-1)!! = 1`). -/
noncomputable def kerrMJ (m a : ℝ) (n : ℕ) : ℂ :=
  m * ((2 * n - 1).doubleFactorial : ℂ) * (Complex.I * a) ^ n
/-- Kerr mass moments `Re(…) STF(e₂^{⊗n})`. -/
noncomputable def kerrM (m a : ℝ) (n : ℕ) : Tensor n := (kerrMJ m a n).re • axialSTF n
/-- Kerr current moments `Im(…) STF(e₂^{⊗n})`. -/
noncomputable def kerrJ (m a : ℝ) (n : ℕ) : Tensor n := (kerrMJ m a n).im • axialSTF n
/-- The list with the dipole `v` in rank `1` and zero in every other rank. -/
def dipole (v : Fin 3 → ℝ) : (n : ℕ) → Tensor n
  | 1 => WithLp.toLp 2 fun i => v (i 0)
  | _ => 0

/-! ### Bridges for the Kelvin lift -/

theorem radS_ne_zero_of_lt_norm {y : E3} {R : ℝ} (hR : 0 ≤ R) (hy : R < ‖y‖) :
    radS (WithLp.ofLp y) ≠ 0 :=
  radS_ne_zero_of_eucR_pos (by rw [← norm_eq_eucR_ofLp]; linarith)

/-- The literal inverse of `γ = Σ g(x) Σ` is the library inverse field `Σ g(x)⁻¹ Σ`. -/
theorem kelvinMetric_inv_eq (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {y : Fin 3 → ℝ}
    (hy : radS y ≠ 0) : (kelvinMetric g y)⁻¹ = kelvinInv (fun x => (g x)⁻¹) y := by
  have hSi : (StationaryEnds.reflMat y)⁻¹ = StationaryEnds.reflMat y :=
    Matrix.inv_eq_left_inv (reflMat_mul_self hy)
  show (StationaryEnds.reflMat y * g (StationaryEnds.kelvin y) * StationaryEnds.reflMat y)⁻¹ = _
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hSi, kelvinInv, Matrix.mul_assoc]

/-- Bridge: off the origin the paper-sign twist components are minus the library ones. -/
theorem twistComp_eq_lib (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (uM uJ : (Fin 3 → ℝ) → ℝ) {y : Fin 3 → ℝ} (hy : radS y ≠ 0) (i j : Fin 3) :
    twistComp g uM uJ y i j = -StationaryEnds.twistComp (StationaryEnds.kelvinMetric g)
      (kelvinInv fun x => (g x)⁻¹) (ernstVf (kelvinErnstY uM uJ))
      (ernstOmegaf (kelvinErnstY uM uJ)) y i j := by
  simp only [twistComp, kelvinMetric_inv_eq g hy]
  rfl

/-- The undilated twist components are `-ρ` times the dilated ones at `ρ y`. -/
theorem twistComp_undil {ρ : ℝ} (hρ : 0 < ρ) (U : Pot2) {z : Fin 3 → ℝ} (hz : radS z ≠ 0)
    (i j : Fin 3) :
    twistComp (undilMat ρ (gEv U)) (undilPot ρ (evalX U.1)) (undilPot ρ (evalX U.2)) z i j =
      -(ρ * twistMat U (ρ • z) i j) := by
  rw [twistComp_eq_lib _ _ _ hz]
  show -StationaryEnds.twistComp (undilGamma ρ U) (undilGammaInv ρ U) (undilV ρ U)
    (undilOmega ρ U) z i j = _
  simp only [StationaryEnds.twistComp, twistMat, Matrix.of_apply, undilGamma_eq U hρ,
    undilV_eq U hρ, undilGammaInv_eq U hρ, undilOmega_eq U hρ, pd_comp_smul hρ.ne']
  have e : ∀ (f : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ),
      ∑ k, ∑ l, f k l * (ρ * d l) = ρ * ∑ k, ∑ l, f k l * d l := fun f d => by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  ring

/-- The undilated twist form is `-ρ` times the dilated one at `ρ y`. -/
theorem twistForm_undil {ρ : ℝ} (hρ : 0 < ρ) (U : Pot2) {y : E3}
    (hy : radS (WithLp.ofLp y) ≠ 0) (u v : E3) :
    twistForm (undilMat ρ (gEv U)) (undilPot ρ (evalX U.1)) (undilPot ρ (evalX U.2)) y u v =
      -(ρ * twistFormE3 U (ρ • y) u v) := by
  rw [twistFormE3, matBil_apply, WithLp.ofLp_smul]
  simp only [twistForm, twistComp_undil hρ U hy, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum,
    mul_assoc]

/-- The library paper twist form of the undilated end, in the same normalization. -/
theorem undilTwistPaper_apply {ρ : ℝ} (hρ : 0 < ρ) (U : Pot2) (y u v : E3) :
    undilTwistPaper ρ U y u v = -(ρ * twistFormE3 U (ρ • y) u v) := by
  rw [undilTwistPaper_eq U hρ, twistFormPaper_eq_neg]
  simp only [_root_.smul_apply, _root_.neg_apply, smul_eq_mul, mul_neg]

/-- Bridge: the stationary metric is the library `stationaryMetric4D`. -/
theorem stationaryMetric_eq_lib (V : ℝ) (α : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    stationaryMetric V α γ = StationaryEnds.stationaryMetric4D V α γ := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [stationaryMetric, StationaryEnds.stationaryMetric4D] <;> ring

/-- Bridge: the lifted undilated end is the library metric `undilMetric4`. -/
theorem endMetric_undil (ρ : ℝ) (U : Pot2) (α : E3 → E3 →L[ℝ] ℝ) :
    endMetric (undilMat ρ (gEv U)) (undilPot ρ (evalX U.1)) (undilPot ρ (evalX U.2)) α =
      undilMetric4 ρ U α := by
  funext p
  simp only [endMetric, stationaryMetric_eq_lib]
  rfl

/-- Bridge: the Minkowski metric is the library `eta4`. -/
theorem minkowski_eq_lib : minkowski = eta4 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [minkowski, eta4, blk4]

/-- Bridge: `Z = |x| u(x)` is the library Kelvin potential. -/
theorem hansenZ_eq_lib (u : (Fin 3 → ℝ) → ℝ) : hansenZ u = kelvinPot u := by
  funext y
  simp only [hansenZ, kelvinPot]
  rw [show sqRadius (kelvin y) = sqR (StationaryEnds.kelvin y) from rfl, sqrt_sqR_kelvin]
  rfl

/-- Bridge: the ADM flux is the library one. -/
theorem admFlux_eq_lib (k : Fin 3 → Fin 3 → E3 → ℝ) : admFlux k = StationaryEnds.admFlux k := rfl

/-- The undilated chart of one constructed potential pair is an analytic radial-gauge chart. -/
theorem isRadialChart_undil {ρ : ℝ} (hρ : 0 < ρ) {U : Pot2} (hU : ‖U‖ ≤ delta0) :
    IsRadialChart (ρ / 4) (undilMat ρ (gEv U)) (undilPot ρ (evalX U.1))
      (undilPot ρ (evalX U.2)) := by
  have hRD := Theorem1.radialRicciData_undil hU hρ
  refine ⟨Theorem1.analyticOnNhd_homPot_undil hρ (analyticOnNhd_evalX U.1),
    Theorem1.analyticOnNhd_homPot_undil hρ (analyticOnNhd_evalX U.2),
    fun i j => hRD.analytic_g i j, hRD.g_zero_of_gauge, fun a i j => hRD.dg_zero_of_gauge a i j,
    fun x hx => ⟨hRD.symm x hx, ?_, hRD.gauge x hx⟩⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse (hRD.inv x hx))

set_option maxHeartbeats 4000000 in
/-- **Part (i) of Theorem 1 on the undilated end of one constructed potential pair**: the chart,
its moments and the four-dimensional vacuum end (with its ADM mass) are the same object. -/
theorem undil_end (M J : (n : ℕ) → Tensor n) (hM : ∀ n, M n ∈ stf n) (hJ : ∀ n, J n ∈ stf n)
    (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialChart r g uM uJ ∧
      (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n ∧
        stfProj n (taylorTensor n uM) = M n ∧ stfProj n (taylorTensor n uJ) = J n) ∧
      ∃ (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 1 < r * Rext ∧
        IsVacuumEnd (M 0 Fin.elim0) g uM uJ Rext K α := by
  set M₀ := M 0 Fin.elim0 with hM₀def
  have hM0 : M 0 = M₀ • unitTensor0 := tensor0_eq_smul_unit (M 0)
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, R₁, K, hR₁, hK, αt, hαt, hpt, hαp, -, -, -⟩ :=
    prescribed_moments_4d_vacuum_exact (fun n => stf_eq_lib n ▸ hM n)
      (fun n => stf_eq_lib n ▸ hJ n) hFM hFJ hJ0
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  have hD := compactData_U hU hr0 hr1 hnear
  have h0 : undilPot ρ (evalX U.1) 0 = M₀ := undilPot_zero_of_exact (by rw [hjM 0, hM0])
  have hm : evalX U.1 0 = ρ * M₀ := by
    have h0' := h0
    rw [undilPot, smul_zero] at h0'
    field_simp at h0'
    linarith
  set V := ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) with hVdef
  set γ := StationaryEnds.kelvinMetric (gEv U) with hγdef
  obtain ⟨C₁, hC₁, hd₁⟩ := undil_decay
    (f := fun y => V y - (1 - 2 * evalX U.1 0 / StationaryEnds.eucR y))
    hr0 hρ 2 (contDiffOn_vRemSc hD hr1) fun μ hμ z hq => rep_v hD hμ hq
  obtain ⟨C₂, hC₂, hd₂⟩ := undil_decay
    (f := fun y => (V y)⁻¹ - (1 + 2 * evalX U.1 0 / StationaryEnds.eucR y))
    hr0 hρ 2 (contDiffOn_qSc hD hr1) fun μ hμ z hq => rep_vinv hD hμ hq
  have hd₃ : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 2 / (ρ * r₀) < StationaryEnds.eucR y →
      ContDiffAt ℝ 1 (fun w => γ (ρ • w) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y ∧
      |γ (ρ • y) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C / StationaryEnds.eucR y ^ 2 ∧
      ‖fderiv ℝ (fun w => γ (ρ • w) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y‖ ≤
        C / StationaryEnds.eucR y ^ (2 + 1) := fun i j =>
    undil_decay (f := fun y => γ y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) hr0 hρ 2
      (contDiffOn_gamRemSc hD hr1 i j) fun μ hμ z hq => rep_gamma hD hr1 hμ hq i j
  have hd₄ : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 2 / (ρ * r₀) < StationaryEnds.eucR y →
      ContDiffAt ℝ 1 (fun w => (V (ρ • w))⁻¹ * γ (ρ • w) i j -
        (1 + 2 * evalX U.1 0 / StationaryEnds.eucR (ρ • w)) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y ∧
      |(V (ρ • y))⁻¹ * γ (ρ • y) i j -
        (1 + 2 * evalX U.1 0 / StationaryEnds.eucR (ρ • y)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤
          C / StationaryEnds.eucR y ^ 2 ∧
      ‖fderiv ℝ (fun w => (V (ρ • w))⁻¹ * γ (ρ • w) i j -
        (1 + 2 * evalX U.1 0 / StationaryEnds.eucR (ρ • w)) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y‖ ≤
          C / StationaryEnds.eucR y ^ (2 + 1) := fun i j =>
    undil_decay (f := fun y => (V y)⁻¹ * γ y i j -
        (1 + 2 * evalX U.1 0 / StationaryEnds.eucR y) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) hr0 hρ 2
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
  have hVeq : ∀ y, undilV ρ U y = V (ρ • y) := fun y => undilV_eq U hρ y
  have hγeq : ∀ y, undilGamma ρ U y = γ (ρ • y) := fun y => undilGamma_eq U hρ y
  have hmass : ∀ y : Fin 3 → ℝ,
      2 * evalX U.1 0 / StationaryEnds.eucR (ρ • y) = 2 * M₀ / StationaryEnds.eucR y := fun y => by
    rw [hm, two_mass_div_eucR_smul hρ]
  have hrest : ∀ i j, restRem ρ U M₀ i j = fun w => (V (ρ • w))⁻¹ * γ (ρ • w) i j -
      (1 + 2 * evalX U.1 0 / StationaryEnds.eucR (ρ • w)) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    funext w; simp only [restRem, hVeq, hγeq, hmass]
  -- the radius and the constant
  set R := max R₁ (max (2 / (ρ * r₀)) (max 1 (8 / ρ))) with hRdef
  have hRR₁ : R₁ ≤ R := le_max_left _ _
  have hR2 : 2 / (ρ * r₀) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR8 : 8 / ρ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set Cd := max (max C₁ C₂) (max C₃' C₄') with hCddef
  have hCd0 : 0 ≤ Cd := le_max_of_le_left (le_max_of_le_left hC₁)
  set C := Cd + Cd + 2 * |M₀| + (1 + 2 * |M₀| + Cd) * (K + K ^ 2) with hCdef
  have hCdC : Cd ≤ C := by
    have : 0 ≤ (1 + 2 * |M₀| + Cd) * (K + K ^ 2) := by positivity
    nlinarith [abs_nonneg M₀]
  set Kc := max C K with hKcdef
  have hCK : C ≤ Kc := le_max_left _ _
  have hKK : K ≤ Kc := le_max_right _ _
  have hKc0 : 0 ≤ Kc := hK.trans hKK
  -- the three-dimensional decay estimates
  have h3 : ∀ y : Fin 3 → ℝ, R < StationaryEnds.eucR y →
      |undilV ρ U y - (1 - 2 * M₀ / StationaryEnds.eucR y)| ≤ Cd / StationaryEnds.eucR y ^ 2 ∧
      ∀ i j, ContDiffAt ℝ 1 (restRem ρ U M₀ i j) y ∧
        |restRem ρ U M₀ i j y| ≤ Cd / StationaryEnds.eucR y ^ 2 ∧
        ‖fderiv ℝ (restRem ρ U M₀ i j) y‖ ≤ Cd / StationaryEnds.eucR y ^ 3 := by
    intro y hy
    have hy2 : 2 / (ρ * r₀) < StationaryEnds.eucR y := hR2.trans_lt hy
    have hy0 : 0 < StationaryEnds.eucR y := lt_of_le_of_lt (by positivity) hy2
    have hle2 : ∀ c, c ≤ Cd → c / StationaryEnds.eucR y ^ 2 ≤ Cd / StationaryEnds.eucR y ^ 2 :=
      fun c hc =>
      div_le_div_of_nonneg_right hc (by positivity)
    have hle3 : ∀ c, c ≤ Cd → c / StationaryEnds.eucR y ^ 3 ≤ Cd / StationaryEnds.eucR y ^ 3 :=
      fun c hc =>
      div_le_div_of_nonneg_right hc (by positivity)
    obtain ⟨-, h1, -⟩ := hd₁ y hy2
    simp only [hmass] at h1
    refine ⟨by rw [hVeq]; exact h1.trans (hle2 _ (le_max_of_le_left (le_max_left _ _))),
      fun i j => ⟨?_, ?_, ?_⟩⟩
    · rw [hrest]; exact (hd₄' i j y hy2).1
    · rw [hrest]
      exact (hd₄' i j y hy2).2.1.trans (hle2 _ ((hC₄le i j).trans
        (le_max_of_le_right (le_max_right _ _))))
    · rw [hrest]
      exact (hd₄' i j y hy2).2.2.trans (hle3 _ ((hC₄le i j).trans
        (le_max_of_le_right (le_max_right _ _))))
  have hRpos : 0 < R := by linarith
  refine ⟨ρ / 4, by positivity, undilMat ρ (gEv U), undilPot ρ (evalX U.1),
    undilPot ρ (evalX U.2), isRadialChart_undil hρ hU, fun n => ⟨?_, ?_, ?_, ?_⟩, R, Kc, αt, ?_,
    hRpos, hKc0, hαt.mono fun y hy => hRR₁.trans_lt hy, fun p hp => ?_, fun y hy => ?_, ?_,
    fun y hy i j => ?_, ?_⟩
  · rw [ghMoment_eq_lib, ← (Full4D.endMoment_undilPot hU hρ U.1 n).2,
      (Full4D.endMoment_undilPot hU hρ U.1 n).1, hjM n]
  · rw [ghMoment_eq_lib, ← (Full4D.endMoment_undilPot hU hρ U.2 n).2,
      (Full4D.endMoment_undilPot hU hρ U.2 n).1, hjJ n]
  · rw [stfProj_eq_lib]; exact hjM n
  · rw [stfProj_eq_lib]; exact hjJ n
  · have h8 : ρ / 4 * (8 / ρ) = 2 := by field_simp; norm_num
    nlinarith
  · -- the four-dimensional statements
    obtain ⟨hric, -, hL, hdet, -, hγp, -⟩ := hpt p (hRR₁.trans_lt hp)
    have hC3 := Full4D.metricC3_undilMetric4 hU hρ hαt (p := p)
      (max_lt (hRR₁.trans_lt hp) (lt_of_le_of_lt ((div_le_div_of_nonneg_right (by norm_num)
        hρ.le).trans hR8) hp))
    rw [endMetric_undil]
    refine ⟨fun μ ν => ⟨hC3.smooth μ ν, hC3.smoothInv μ ν⟩, hric, hL, hdet, ernstV_pos _ _, hγp,
      fun μ ν => ?_⟩
    have hr : 1 ≤ StationaryEnds.eucR (spat p) := hR1.trans hp.le
    have hr0' : 0 < StationaryEnds.eucR (spat p) := by linarith
    obtain ⟨hV1, hrest3⟩ := h3 (spat p) hp
    have ha : ∀ i, |shiftComp αt (spat p) i| ≤ K * (StationaryEnds.eucR (spat p))⁻¹ ^ 2 :=
        fun i => by
      have h := (hαp _ (toLp_mem_exterior (hRR₁.trans_lt hp))).2.2
      rw [norm_toLp_eq_eucR] at h
      rw [inv_pow, ← div_eq_mul_inv]
      exact (norm_shiftComp_le _ i).trans h
    have key := abs_stationaryMetric4D_sub_eta4_le (V := undilV ρ U (spat p)) (M₀ := M₀)
      (a := shiftComp αt (spat p)) (γ := undilGamma ρ U (spat p))
      (t := (StationaryEnds.eucR (spat p))⁻¹)
      (inv_pos.2 hr0') (inv_le_one_of_one_le₀ hr) hCd0 hCd0 hK
      (by simpa only [div_eq_mul_inv, inv_pow] using hV1)
      (fun i j => by simpa only [restRem, div_eq_mul_inv, inv_pow] using (hrest3 i j).2.1)
      ha μ ν
    rw [minkowski_eq_lib]
    calc |undilMetric4 ρ U αt p μ ν - eta4 μ ν|
        ≤ (Cd + Cd + 2 * |M₀| + (1 + 2 * |M₀| + Cd) * (K + K ^ 2)) *
            (StationaryEnds.eucR (spat p))⁻¹ := key
      _ = C / StationaryEnds.eucR (spat p) := by rw [hCdef, div_eq_mul_inv]
      _ ≤ Kc / StationaryEnds.eucR (spat p) := div_le_div_of_nonneg_right hCK hr0'.le
  · -- the shift
    obtain ⟨htw, hself, hbd⟩ := hαp y (hRR₁.trans_lt hy)
    have hy0 : 0 < ‖y‖ := hRpos.trans hy
    refine ⟨fun u v => ?_, hself, hbd.trans (div_le_div_of_nonneg_right hKK (by positivity))⟩
    rw [htw u v, undilTwistPaper_apply hρ,
      twistForm_undil hρ U (radS_ne_zero_of_lt_norm le_rfl hy0)]
  · -- the mass monopole
    rw [hansenZ_eq_lib, ← h0]
    exact tendsto_eucR_mul_kelvinPot (continuousAt_undilPot (continuousAt_evalX_zero U.1))
  · -- the rest-space metric deviation
    have hy0 : 0 < StationaryEnds.eucR y := hRpos.trans hy
    obtain ⟨-, h3'⟩ := h3 y hy
    obtain ⟨hc, hb, hdb⟩ := h3' i j
    exact ⟨hc, hb.trans (div_le_div_of_nonneg_right (hCdC.trans hCK) (by positivity)),
      hdb.trans (div_le_div_of_nonneg_right (hCdC.trans hCK) (by positivity))⟩
  · -- the ADM flux
    rw [admFlux_eq_lib]
    refine adm_flux_limit (h := fun i j y => restRem ρ U M₀ i j (WithLp.ofLp y)) (R₀ := R)
      (C := Cd) (by linarith) (fun i j y hy => ?_) (fun i j y hy => ?_) (fun i j y hy => ?_)
    · show (undilV ρ U (WithLp.ofLp y))⁻¹ * undilGamma ρ U (WithLp.ofLp y) i j = _
      simp only [restRem, norm_eq_eucR_ofLp, Matrix.one_apply]; ring
    · have hy' : R < StationaryEnds.eucR (WithLp.ofLp y) := by rw [← norm_eq_eucR_ofLp]; exact hy
      exact (e3_transfer ((h3 _ hy').2 i j).1).1.contDiffWithinAt
    · have hy' : R < StationaryEnds.eucR (WithLp.ofLp y) := by rw [← norm_eq_eucR_ofLp]; exact hy
      rw [norm_eq_eucR_ofLp]
      exact (e3_transfer ((h3 _ hy').2 i j).1).2.trans ((h3 _ hy').2 i j).2.2

/-- Bridge: the Kerr mass moments are the library ones. -/
theorem kerrM_eq_lib (m a : ℝ) : kerrM m a = StationaryEnds.kerrMF m a := by
  funext n
  simp only [kerrM, StationaryEnds.kerrMF, axialSTF, StationaryEnds.axialSTF, stfProj_eq_lib]
  rfl

/-- Bridge: the Kerr current moments are the library ones. -/
theorem kerrJ_eq_lib (m a : ℝ) : kerrJ m a = StationaryEnds.kerrJF m a := by
  funext n
  simp only [kerrJ, StationaryEnds.kerrJF, axialSTF, StationaryEnds.axialSTF, stfProj_eq_lib]
  rfl

/-- Bridge: the dipole lists are the library ones. -/
theorem dipole_eq_lib (v : Fin 3 → ℝ) : dipole v = StationaryEnds.dipoleF v := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- A potential with a nonzero STF Taylor tensor is nonzero. -/
theorem ne_zero_of_jet {u : (Fin 3 → ℝ) → ℝ} {n : ℕ} {T : Tensor n} (hT : T ≠ 0)
    (h : stfProj n (taylorTensor n u) = T) : u ≠ 0 :=
  ne_zero_of_exact_jet hT (by rw [← stfProj_eq_lib]; exact h)

/-- **Theorem 1 in four dimensions with exact moments (`thm:moments`, Prop. 11, Sections 5–6).**
(i) For every pair `(M, J)` of STF sequences of factorial class with `J₀ = 0` (any real `M₀`,
including `M₀ = 0`) there are `r > 0` and an analytic radial-gauge chart `(g, u_M, u_J)` on `B_r`
(`IsRadialChart`) whose Geroch–Hansen moments are exactly `ghMoment g g⁻¹ u_M n = Mₙ`,
`ghMoment g g⁻¹ u_J n = Jₙ` and equal the STF Taylor tensors `STF ∂ⁿ u(0)`, together with `R_ext`
with `1 < r R_ext` (so `x = y/|y|²` lies in `B_r`), `K` and a `C³` shift `α`, such that the Kelvin
lift is a four-dimensional vacuum end (`IsVacuumEnd`) with mass monopole and ADM mass `M₀`.
(ii) Kerr: for `m > 0`, `a ≠ 0` the Kerr lists are STF, of factorial class, with `M₀ = m`,
`J₀ = 0`, `M₁ = 0`, `J₁ ≠ 0`, and are realized as in (i) — a four-dimensional vacuum realization of
the Kerr multipole moment lists with ADM mass `m` — with `u_M ≠ 0`, `u_J ≠ 0`. (iii) Zero mass:
for nonzero orthogonal `v, w ∈ ℝ³` the lists `dipole v`, `dipole w` (no axis of symmetry,
`M₀ = J₀ = 0`) are STF, of factorial class, and are realized as in (i) with ADM mass `0`,
`u_M ≠ 0`, `u_J ≠ 0`. -/
theorem prescribed_moments_4d_vacuum :
    (∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) → FactorialClass M →
      FactorialClass J → J 0 = 0 →
      ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialChart r g uM uJ ∧
        (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n ∧
          stfProj n (taylorTensor n uM) = M n ∧ stfProj n (taylorTensor n uJ) = J n) ∧
        ∃ (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 1 < r * Rext ∧
          IsVacuumEnd (M 0 Fin.elim0) g uM uJ Rext K α) ∧
    (∀ m a : ℝ, 0 < m → a ≠ 0 →
      (∀ n, kerrM m a n ∈ stf n ∧ kerrJ m a n ∈ stf n) ∧ FactorialClass (kerrM m a) ∧
      FactorialClass (kerrJ m a) ∧ kerrM m a 0 = WithLp.toLp 2 (fun _ => m) ∧ kerrJ m a 0 = 0 ∧
      kerrM m a 1 = 0 ∧ kerrJ m a 1 ≠ 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialChart r g uM uJ ∧
        (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = kerrM m a n ∧
          ghMoment g (fun y => (g y)⁻¹) uJ n = kerrJ m a n) ∧ uM ≠ 0 ∧ uJ ≠ 0 ∧
        ∃ (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 1 < r * Rext ∧ IsVacuumEnd m g uM uJ Rext K α) ∧
    ∀ v w : Fin 3 → ℝ, v ≠ 0 → w ≠ 0 → v ⬝ᵥ w = 0 →
      (∀ n, dipole v n ∈ stf n ∧ dipole w n ∈ stf n) ∧ FactorialClass (dipole v) ∧
      FactorialClass (dipole w) ∧ dipole v 0 = 0 ∧ dipole w 0 = 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialChart r g uM uJ ∧
        (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = dipole v n ∧
          ghMoment g (fun y => (g y)⁻¹) uJ n = dipole w n) ∧ uM ≠ 0 ∧ uJ ≠ 0 ∧
        ∃ (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 1 < r * Rext ∧ IsVacuumEnd 0 g uM uJ Rext K α := by
  refine ⟨undil_end, fun m a hm ha => ?_, fun v w hv hw hvw => ?_⟩
  · obtain ⟨hMJ, hFM, hFJ, hM0, hJ0, hM1, hJ1, -⟩ := kerr_function_level_witness hm ha
    simp only [← kerrM_eq_lib, ← kerrJ_eq_lib, ← stf_eq_lib] at hMJ hFM hFJ hM0 hJ0 hM1 hJ1
    obtain ⟨r, hr, g, uM, uJ, hc, hmom, Rext, K, α, hRr, hV⟩ := undil_end (kerrM m a) (kerrJ m a)
      (fun n => (hMJ n).1) (fun n => (hMJ n).2) hFM hFJ hJ0
    have hm0 : kerrM m a 0 Fin.elim0 = m := by rw [hM0]
    have hM0ne : kerrM m a 0 ≠ 0 := by
      rw [hM0]
      intro h
      have := congrArg (fun T : Tensor 0 => T Fin.elim0) h
      simp at this
      exact hm.ne' this
    rw [hm0] at hV
    exact ⟨hMJ, hFM, hFJ, hM0, hJ0, hM1, hJ1, r, hr, g, uM, uJ, hc,
      fun n => ⟨(hmom n).1, (hmom n).2.1⟩, ne_zero_of_jet hM0ne (hmom 0).2.2.1,
      ne_zero_of_jet hJ1 (hmom 1).2.2.2, Rext, K, α, hRr, hV⟩
  · obtain ⟨hMJ, hFM, hFJ, hM0, hJ0, -⟩ := dipole_function_level_witness hv hw hvw
    simp only [← dipole_eq_lib, ← stf_eq_lib] at hMJ hFM hFJ hM0 hJ0
    obtain ⟨r, hr, g, uM, uJ, hc, hmom, Rext, K, α, hRr, hV⟩ := undil_end (dipole v) (dipole w)
      (fun n => (hMJ n).1) (fun n => (hMJ n).2) hFM hFJ hJ0
    have hne : ∀ u : Fin 3 → ℝ, u ≠ 0 → dipole u 1 ≠ 0 := fun u hu h => hu (funext fun a => by
      have := congrArg (fun T : Tensor 1 => T fun _ => a) h
      simpa [dipole] using this)
    have hm0 : dipole v 0 Fin.elim0 = 0 := by rw [hM0]; rfl
    rw [hm0] at hV
    exact ⟨hMJ, hFM, hFJ, hM0, hJ0, r, hr, g, uM, uJ, hc, fun n => ⟨(hmom n).1, (hmom n).2.1⟩,
      ne_zero_of_jet (hne v hv) (hmom 1).2.2.1, ne_zero_of_jet (hne w hw) (hmom 1).2.2.2,
      Rext, K, α, hRr, hV⟩

/-! ## The NUT obstruction for `J₀ ≠ 0` -/

/-- Triple product `⟨y, u × v⟩`; `c ⟨y, u × v⟩ / |y|³` is the Dirac monopole two-form of
charge `c`. -/
noncomputable def triple (y u v : E3) : ℝ :=
  y 0 * (u 1 * v 2 - u 2 * v 1) + y 1 * (u 2 * v 0 - u 0 * v 2) + y 2 * (u 0 * v 1 - u 1 * v 0)

/-- Bridge: the triple product is the library one. -/
theorem triple_eq_lib (y u v : E3) : triple y u v = StationaryEnds.triple y u v := rfl

/-- The flux obstruction for a two-form given as a plain function of `(y, u, v)`. -/
theorem flux_obstruction_plain (F : E3 → E3 → E3 → ℝ) (R₀ c K : ℝ) (hc : c ≠ 0) (hK : 0 ≤ K)
    (hF : ∀ y : E3, R₀ < ‖y‖ → ∀ u v,
      |F y u v - c / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) :
    ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α {y | R₀ < ‖y‖} ∧
      ∀ y : E3, R₀ < ‖y‖ → ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v := by
  rintro ⟨α, hα, hd⟩
  set F' : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun y => fderiv ℝ α y - (fderiv ℝ α y).flip with hF'
  have hF'v : ∀ y u v, F' y u v = fderiv ℝ α y u v - fderiv ℝ α y v u := fun y u v => by
    simp [hF']
  refine StationaryEnds.nut_flux_obstruction (F := F') (R₀ := R₀) hc hK (fun y hy u v => ?_)
    ⟨α, hα, fun y _ u v => (hF'v y u v).symm⟩
  rw [hF'v, hd y hy u v]
  exact hF y hy u v

set_option maxHeartbeats 1000000 in
/-- **Part (ii) of the NUT obstruction** on the undilated end of one constructed potential pair:
the chart, its moments and the twist form are the same object. -/
theorem nut_end (M J : (n : ℕ) → Tensor n) (hM : ∀ n, M n ∈ stf n) (hJ : ∀ n, J n ∈ stf n)
    (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialSolution r g uM uJ ∧
      (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n) ∧
      ∃ Rext K : ℝ, 1 < r * Rext ∧ 0 ≤ K ∧
      (∀ y : Fin 3 → ℝ, Rext < eucR y →
        0 < lapse uM uJ y ∧ (kelvinMetric g y).PosDef ∧
        (∀ i j, ContDiffAt ℝ 1 (fun z => twistComp g uM uJ z i j) y) ∧
        pd 0 (fun z => twistComp g uM uJ z 1 2) y + pd 1 (fun z => twistComp g uM uJ z 2 0) y +
          pd 2 (fun z => twistComp g uM uJ z 0 1) y = 0) ∧
      (∀ y : E3, Rext < ‖y‖ → ∀ u v, |twistForm g uM uJ y u v -
        2 * J 0 Fin.elim0 / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) ∧
      Tendsto (fun R => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        twistForm g uM uJ (sph R θ φ) (sphT R θ φ) (sphP R θ φ)) atTop
        (𝓝 (8 * Real.pi * J 0 Fin.elim0)) ∧
      ∀ R₀ : ℝ, Rext ≤ R₀ → ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α {y | R₀ < ‖y‖} ∧
        ∀ y : E3, R₀ < ‖y‖ → ∀ u v,
          fderiv ℝ α y u v - fderiv ℝ α y v u = twistForm g uM uJ y u v := by
  obtain ⟨ρ, hρ, U, hU, -, -, hjM, hjJ, hlap, hanM, hanJ⟩ :=
    prescribed_moments_einsteinErnst (fun n => stf_eq_lib n ▸ hM n) (fun n => stf_eq_lib n ▸ hJ n)
      hFM hFJ
  have hsol : IsRadialEESolution (ρ / 4) (undilMat ρ (gEv U)) (undilPot ρ (evalX U.1))
      (undilPot ρ (evalX U.2)) := by
    have h := Theorem1.isRadialEESolution_hom (inv_pos.2 hρ)
      (Theorem1.isRadialEESolution_gEv hU hjM hjJ hlap hanM hanJ)
    rw [show (1 / 4 : ℝ) / ρ⁻¹ = ρ / 4 by field_simp] at h
    exact h
  set J₀ := J 0 Fin.elim0 with hJ₀
  have hJ0e : J 0 = J₀ • unitTensor0 := tensor0_eq_smul_unit (J 0)
  have hJ0' : J₀ ≠ 0 := fun h => hJ0 (by rw [hJ0e, h, zero_smul])
  have hj : evalX U.2 0 • unitTensor0 = ρ • (J₀ • unitTensor0) := by
    have h := evalX_zero_of_rank_zero_jet (hjJ 0)
    rw [hJ0e] at h
    simpa using h
  obtain ⟨R₁, K, hR₁, hK, hmono⟩ := twistForm_monopole_of_J0_ne_zero hU hj
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  have hD := compactData_U hU hr0 hr1 hnear
  set Rd := max (R₁ + 1) r₀⁻¹ with hRd
  have hRd5 : 5 ≤ Rd := by linarith [le_max_left (R₁ + 1) r₀⁻¹]
  have hRdpos : 0 < Rd / ρ := div_pos (by linarith) hρ
  have hscale : ∀ t : ℝ, Rd / ρ < t → Rd < ρ * t := fun t ht => by
    rwa [div_lt_iff₀ hρ, mul_comm] at ht
  set g := undilMat ρ (gEv U) with hg
  set uM := undilPot ρ (evalX U.1) with huM
  set uJ := undilPot ρ (evalX U.2) with huJ
  -- the monopole bound with the paper sign
  have hmono' : ∀ y : E3, Rd / ρ < ‖y‖ → ∀ u v : E3,
      |twistForm g uM uJ y u v - 2 * J₀ / ‖y‖ ^ 3 * triple y u v| ≤
        K / ρ ^ 2 / ‖y‖ ^ 3 * (‖u‖ * ‖v‖) := by
    intro y hy u v
    have hy0 : 0 < ‖y‖ := hRdpos.trans hy
    have hy' : R₁ < ‖ρ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      linarith [hscale _ hy, le_max_left (R₁ + 1) r₀⁻¹]
    have h := hmono (ρ • y) hy' u v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, triple_smul] at h
    have e : twistForm g uM uJ y u v - 2 * J₀ / ‖y‖ ^ 3 * triple y u v =
        -ρ * (twistFormE3 U (ρ • y) u v -
          -2 * ρ * J₀ / (ρ * ‖y‖) ^ 3 * (ρ * StationaryEnds.triple y u v)) := by
      rw [twistForm_undil hρ U (radS_ne_zero_of_lt_norm le_rfl hy0), triple_eq_lib]
      field_simp
      ring
    rw [e, abs_mul, abs_neg, abs_of_pos hρ]
    calc ρ * |twistFormE3 U (ρ • y) u v -
          -2 * ρ * J₀ / (ρ * ‖y‖) ^ 3 * (ρ * StationaryEnds.triple y u v)|
        ≤ ρ * (K / (ρ * ‖y‖) ^ 3 * (‖u‖ * ‖v‖)) := by gcongr
      _ = K / ρ ^ 2 / ‖y‖ ^ 3 * (‖u‖ * ‖v‖) := by field_simp
  -- the flux, through the library paper twist form
  have hcont : ContinuousOn (undilTwistPaper ρ U) (exterior (Rd / ρ)) := by
    intro y hy
    have hy' : r₀⁻¹ < ‖ρ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      exact (le_max_right _ _).trans_lt (hscale _ hy)
    have hc := (contDiffAt_twistFormE3 hD hy').continuousAt
    have e : undilTwistPaper ρ U = fun w => ρ • -twistFormE3 U (ρ • w) := by
      funext w; rw [undilTwistPaper_eq U hρ, twistFormPaper_eq_neg]
    rw [e]
    exact ((ContinuousAt.comp_of_eq hc (continuous_const_smul ρ).continuousAt rfl).neg.const_smul
      ρ).continuousWithinAt
  have hmonoP : ∀ y : E3, Rd / ρ < ‖y‖ → ∀ u v : E3,
      |undilTwistPaper ρ U y u v - 2 * J₀ / ‖y‖ ^ 3 * StationaryEnds.triple y u v| ≤
        K / ρ ^ 2 / ‖y‖ ^ 3 * (‖u‖ * ‖v‖) := fun y hy u v => by
    have h := hmono' y hy u v
    rwa [twistForm_undil hρ U (radS_ne_zero_of_lt_norm hRdpos.le hy), ← undilTwistPaper_apply hρ,
      triple_eq_lib] at h
  have hflux := monopole_flux_tendsto (by positivity) hcont hmonoP
  rw [show 4 * Real.pi * (2 * J₀) = 8 * Real.pi * J₀ by ring] at hflux
  refine ⟨ρ / 4, by positivity, g, uM, uJ, isRadialSolution_iff.mpr hsol, fun n => ⟨?_, ?_⟩,
    Rd / ρ, K / ρ ^ 2, ?_, by positivity, fun y hy => ?_, hmono', ?_, fun R₀ hR₀ =>
      flux_obstruction_plain _ R₀ _ _ (mul_ne_zero two_ne_zero hJ0') (by positivity)
        fun y hy u v => hmono' y (hR₀.trans_lt hy) u v⟩
  · rw [ghMoment_eq_lib, ← (Full4D.endMoment_undilPot hU hρ U.1 n).2,
      (Full4D.endMoment_undilPot hU hρ U.1 n).1,
      stfProj_taylorTensor_undilPot hρ hjM n]
  · rw [ghMoment_eq_lib, ← (Full4D.endMoment_undilPot hU hρ U.2 n).2,
      (Full4D.endMoment_undilPot hU hρ U.2 n).1,
      stfProj_taylorTensor_undilPot hρ hjJ n]
  · rw [show ρ / 4 * (Rd / ρ) = Rd / 4 by field_simp]
    linarith
  · -- the pointwise exterior statements
    have hyd : Rd < StationaryEnds.eucR (ρ • y) := by
      rw [eucR_smul, abs_of_pos hρ]
      exact hscale _ hy
    have hy4 : 4 < StationaryEnds.eucR (ρ • y) := by linarith
    have hyr : r₀⁻¹ < StationaryEnds.eucR (ρ • y) := (le_max_right _ _).trans_lt hyd
    have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (hRdpos.trans hy)
    have hpos := kelvinMetric_posDef_of hU hr0 hnear hyr
    have hrc : Continuous radS := by
      unfold radS
      fun_prop
    have hev : ∀ i j, (fun z => twistComp g uM uJ z i j) =ᶠ[𝓝 y]
        fun z => -(ρ * twistMat U (ρ • z) i j) := fun i j => by
      filter_upwards [hrc.continuousAt.eventually_ne hy0] with z hz
      exact twistComp_undil hρ U hz i j
    have hT : ∀ i j, ContDiffAt ℝ 1 (fun z => twistMat U (ρ • z) i j) y := fun i j =>
      ((contDiffAt_twistMat hD hyr i j).of_le (by simp)).comp y (contDiff_const_smul ρ).contDiffAt
    have hpd : ∀ i j a, pd a (fun z => twistComp g uM uJ z i j) y =
        -(ρ * (ρ * StationaryEnds.pd a (fun x => twistMat U x i j) (ρ • y))) := fun i j a => by
      have hd : DifferentiableAt ℝ (fun z => twistMat U (ρ • z) i j) y :=
        (hT i j).differentiableAt (by simp)
      have h2 := pd_comp_smul (f := fun x => twistMat U x i j) hρ.ne' y a
      simp only [StationaryEnds.pd] at h2
      simp only [pd]
      rw [(hev i j).fderiv_eq, fderiv_fun_neg, fderiv_const_mul hd]
      simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul, h2]
      rfl
    refine ⟨ernstV_pos _ _, ?_, fun i j => ?_, ?_⟩
    · show (undilGamma ρ U y).PosDef
      rw [undilGamma_eq U hρ]
      exact hpos
    · exact (contDiffAt_const.mul (hT i j)).neg.congr_of_eventuallyEq (hev i j)
    · have hcl : StationaryEnds.pd 0 (fun x => twistMat U x 1 2) (ρ • y) +
          StationaryEnds.pd 1 (fun x => twistMat U x 2 0) (ρ • y) +
          StationaryEnds.pd 2 (fun x => twistMat U x 0 1) (ρ • y) = 0 :=
        exterior_twistForm_closed hU hlap hy4 hpos
      rw [hpd, hpd, hpd]
      linear_combination (-(ρ * ρ)) * hcl
  · -- the flux of the literal twist form
    refine hflux.congr' ?_
    filter_upwards [eventually_gt_atTop (Rd / ρ)] with R hR
    have hR0 : 0 < R := hRdpos.trans hR
    refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr
      fun φ _ => ?_
    have hn : ‖sph R θ φ‖ = R := StationaryEnds.norm_sph hR0 θ φ
    show undilTwistPaper ρ U (sph R θ φ) (sphT R θ φ) (sphP R θ φ) =
      twistForm g uM uJ (sph R θ φ) (sphT R θ φ) (sphP R θ φ)
    rw [undilTwistPaper_apply hρ, twistForm_undil hρ U (radS_ne_zero_of_lt_norm le_rfl
      (by rw [hn]; exact hR0))]

/-- **The NUT obstruction (Theorem 1, `J₀ = 0` is necessary; Section 6).** (i) If a function
`F(y)(u, v)` on `|y| > R₀` (`R₀ > 0`, `K ≥ 0`; `F` not assumed bilinear or closed) equals `c ≠ 0`
times the Dirac monopole up to `K |y|⁻³ ‖u‖ ‖v‖`, then no `C¹` one-form `α` on `|y| > R₀` has
`dα = F`. (ii) For every pair of STF sequences of factorial class with `J₀ ≠ 0` there are `r > 0`
and an analytic radial-gauge Einstein–Ernst solution on `B_r` (`IsRadialSolution`) with
Geroch–Hansen moments exactly `(Mₙ, Jₙ)`, and `R_ext` with `1 < r R_ext`, `K ≥ 0`, such that on
`|y| > R_ext`: `V > 0`, `γ` is positive definite, the paper twist components `F_{ij}` are `C¹` and
`F` is closed (`∂₀F₁₂ + ∂₁F₂₀ + ∂₂F₀₁ = 0`); `F` is `2J₀` times the monopole up to
`K |y|⁻³ ‖u‖ ‖v‖`; the outward flux `∫₀^π ∫₀^{2π} F_σ(σ_θ, σ_φ) dφ dθ` through `|y| = R` tends to
`8πJ₀ ≠ 0`; and on no exterior region `|y| > R₀`, `R₀ ≥ R_ext`, is there a `C¹` shift one-form
with `dα = F`. -/
theorem prescribed_moments_nut_obstruction :
    (∀ (F : E3 → E3 → E3 → ℝ) (R₀ c K : ℝ), 0 < R₀ → c ≠ 0 → 0 ≤ K →
      (∀ y : E3, R₀ < ‖y‖ → ∀ u v,
        |F y u v - c / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) →
      ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α {y | R₀ < ‖y‖} ∧
        ∀ y : E3, R₀ < ‖y‖ → ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) ∧
    ∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) → FactorialClass M →
      FactorialClass J → J 0 ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialSolution r g uM uJ ∧
        (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n) ∧
        ∃ Rext K : ℝ, 1 < r * Rext ∧ 0 ≤ K ∧
        (∀ y : Fin 3 → ℝ, Rext < eucR y →
          0 < lapse uM uJ y ∧ (kelvinMetric g y).PosDef ∧
          (∀ i j, ContDiffAt ℝ 1 (fun z => twistComp g uM uJ z i j) y) ∧
          pd 0 (fun z => twistComp g uM uJ z 1 2) y + pd 1 (fun z => twistComp g uM uJ z 2 0) y +
            pd 2 (fun z => twistComp g uM uJ z 0 1) y = 0) ∧
        (∀ y : E3, Rext < ‖y‖ → ∀ u v, |twistForm g uM uJ y u v -
          2 * J 0 Fin.elim0 / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) ∧
        Tendsto (fun R => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          twistForm g uM uJ (sph R θ φ) (sphT R θ φ) (sphP R θ φ)) atTop
          (𝓝 (8 * Real.pi * J 0 Fin.elim0)) ∧
        ∀ R₀ : ℝ, Rext ≤ R₀ → ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α {y | R₀ < ‖y‖} ∧
          ∀ y : E3, R₀ < ‖y‖ → ∀ u v,
            fderiv ℝ α y u v - fderiv ℝ α y v u = twistForm g uM uJ y u v :=
  ⟨fun F R₀ c K _ hc hK hF => flux_obstruction_plain F R₀ c K hc hK hF, nut_end⟩

/-! ## The moment problem at the added point -/

/-- **Theorem 1, marked classification (Proposition 11 and its converse).** (i) For STF sequences
`M`, `J` (any `M₀`, `J₀`): `(M, J)` is of factorial class iff for some `r > 0` it is the moment pair
`ghMoment g g⁻¹ u` of an analytic radial-gauge Einstein–Ernst solution on `B_r`. (ii) For every
such solution (`r > 0`) the moments are the STF Taylor tensors `STF ∂ⁿ u(0)`. (iii) Unrestricted
uniqueness: two solutions on the same `B_r` with equal moments coincide on `B_r` (no smallness).
(iv) Shifts: two `C¹` one-forms on `|y| > R₀` (`R₀ > 0`, `K ≥ 0`) with equal exterior derivatives,
`‖α₁ - α₂‖ ≤ K/|y|²` and `‖Dα₁ - Dα₂‖ ≤ K/|y|³` differ by `df` with `|f(y)| ≤ K/|y|`. (v) All
moments of a solution vanish iff `g = I`, `u_M = u_J = 0` on `B_r` (the flat germ). -/
theorem factorial_class_iff_analytic_radial_solution :
    (∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
      ((FactorialClass M ∧ FactorialClass J) ↔ ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ,
        IsRadialSolution r g uM uJ ∧
        ∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n)) ∧
    (∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ), 0 < r →
      IsRadialSolution r g uM uJ → ∀ n,
        ghMoment g (fun y => (g y)⁻¹) uM n = stfProj n (taylorTensor n uM) ∧
        ghMoment g (fun y => (g y)⁻¹) uJ n = stfProj n (taylorTensor n uJ)) ∧
    (∀ (r : ℝ) (g₁ g₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM₁ uJ₁ uM₂ uJ₂ : (Fin 3 → ℝ) → ℝ),
      IsRadialSolution r g₁ uM₁ uJ₁ → IsRadialSolution r g₂ uM₂ uJ₂ →
      (∀ n, ghMoment g₁ (fun y => (g₁ y)⁻¹) uM₁ n = ghMoment g₂ (fun y => (g₂ y)⁻¹) uM₂ n) →
      (∀ n, ghMoment g₁ (fun y => (g₁ y)⁻¹) uJ₁ n = ghMoment g₂ (fun y => (g₂ y)⁻¹) uJ₂ n) →
      ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g₁ x = g₂ x ∧ uM₁ x = uM₂ x ∧ uJ₁ x = uJ₂ x) ∧
    (∀ (α₁ α₂ : E3 → E3 →L[ℝ] ℝ) (R₀ K : ℝ), 0 < R₀ → 0 ≤ K →
      ContDiffOn ℝ 1 α₁ {y | R₀ < ‖y‖} → ContDiffOn ℝ 1 α₂ {y | R₀ < ‖y‖} →
      (∀ y : E3, R₀ < ‖y‖ → ∀ u v,
        fderiv ℝ α₁ y u v - fderiv ℝ α₁ y v u = fderiv ℝ α₂ y u v - fderiv ℝ α₂ y v u) →
      (∀ y : E3, R₀ < ‖y‖ → ‖α₁ y - α₂ y‖ ≤ K / ‖y‖ ^ 2) →
      (∀ y : E3, R₀ < ‖y‖ → ‖fderiv ℝ α₁ y - fderiv ℝ α₂ y‖ ≤ K / ‖y‖ ^ 3) →
      ∃ f : E3 → ℝ, ∀ y : E3, R₀ < ‖y‖ → HasFDerivAt f (α₁ y - α₂ y) y ∧ |f y| ≤ K / ‖y‖) ∧
    ∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ), 0 < r →
      IsRadialSolution r g uM uJ →
      ((∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = 0 ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = 0) ↔
        ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g x = 1 ∧ uM x = 0 ∧ uJ x = 0) := by
  obtain ⟨hreal, hconv, huniq, hflat⟩ := Theorem1.theorem1_marked_classification
  refine ⟨fun M J hM hJ => ⟨fun hF => ?_, fun hex => ?_⟩, fun r g uM uJ hr h n => ?_,
    fun r g₁ g₂ uM₁ uJ₁ uM₂ uJ₂ h₁ h₂ hM hJ => ?_,
    fun α₁ α₂ R₀ K hR₀ hK h₁ h₂ hd hdec hdec' =>
      shift_unique_up_to_exact hR₀ hK h₁ h₂ hd hdec hdec',
    fun r g uM uJ hr h => ?_⟩
  · obtain ⟨r, hr, g, uM, uJ, hsol, hmom⟩ := hreal M J (fun n => stf_eq_lib n ▸ hM n)
      (fun n => stf_eq_lib n ▸ hJ n) hF.1 hF.2
    exact ⟨r, hr, g, uM, uJ, isRadialSolution_iff.2 hsol, fun n => by
      simp only [ghMoment_eq_lib]; exact hmom n⟩
  · obtain ⟨r, hr, g, uM, uJ, hsol, hmom⟩ := hex
    obtain ⟨-, hFM, hFJ⟩ := hconv r g uM uJ hr (isRadialSolution_iff.1 hsol)
    have eM : CoordinateHansen.ghMoment g (fun y => (g y)⁻¹) uM = M := funext fun n => by
      rw [← ghMoment_eq_lib]; exact (hmom n).1
    have eJ : CoordinateHansen.ghMoment g (fun y => (g y)⁻¹) uJ = J := funext fun n => by
      rw [← ghMoment_eq_lib]; exact (hmom n).2
    rw [eM] at hFM
    rw [eJ] at hFJ
    exact ⟨hFM, hFJ⟩
  · obtain ⟨hc, -, -⟩ := hconv r g uM uJ hr (isRadialSolution_iff.1 h)
    simp only [ghMoment_eq_lib, stfProj_eq_lib]
    exact ⟨(hc n).1, (hc n).2.1⟩
  · exact huniq r g₁ g₂ uM₁ uJ₁ uM₂ uJ₂ (isRadialSolution_iff.1 h₁) (isRadialSolution_iff.1 h₂)
      (fun n => by simpa only [ghMoment_eq_lib] using hM n)
      (fun n => by simpa only [ghMoment_eq_lib] using hJ n)
  · simp only [ghMoment_eq_lib]
    exact hflat r g uM uJ hr (isRadialSolution_iff.1 h)

/-! ## Elliptic regularity: quasilinear analyticity and Müller zum Hagen -/

/-- Flat Laplacian `∑ᵢ ∂ᵢ ∂ᵢ f`. -/
noncomputable def lapl (f : E3 → ℝ) (x : E3) : ℝ := ∑ i, dd i (dd i f) x
/-- Non-divergence operator `∑ᵢⱼ aᵢⱼ ∂ᵢ ∂ⱼ f`. -/
noncomputable def opA (a : Fin 3 → Fin 3 → E3 → ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ∑ j, a i j x * dd i (dd j f) x
/-- Kronecker delta. -/
def kd (i j : Fin 3) : ℝ := if i = j then 1 else 0
/-- Pointwise closeness of the coefficients to the identity: `∑ᵢⱼ (aᵢⱼ - δᵢⱼ)² ≤ ε²`. -/
def CloseToId (a : Fin 3 → Fin 3 → E3 → ℝ) (ε : ℝ) (x : E3) : Prop :=
  ∑ i, ∑ j, (a i j x - kd i j) ^ 2 ≤ ε ^ 2
/-- Coefficients `aⁱʲ(x, u(x))` given by polynomials in `(x, u)`. -/
noncomputable def xcoef {J : Type*} (A : Fin 3 → Fin 3 → MvPolynomial (Fin 3 ⊕ J) ℝ)
    (u : E3 → J → ℝ) : Fin 3 → Fin 3 → E3 → ℝ :=
  fun i j x => MvPolynomial.eval (Sum.elim (fun k => x k) (u x)) (A i j)
/-- Forcing `F_α(x, u(x), ∂u(x))` given by polynomials in `(x, u, ∂u)`. -/
noncomputable def xforce {J : Type*} (F : J → MvPolynomial (Fin 3 ⊕ J ⊕ J × Fin 3) ℝ)
    (u : E3 → J → ℝ) (α : J) : E3 → ℝ :=
  fun x => MvPolynomial.eval
    (Sum.elim (fun k => x k) (Sum.elim (u x) fun p => dd p.2 (fun y => u y p.1) x)) (F α)
/-- Radial-gauge Schwarzschild mass potential `u = m / (1 - m² |x|²)`. -/
noncomputable def schwPot (m : ℝ) (x : E3) : ℝ := m / (1 - m ^ 2 * ‖x‖ ^ 2)

/-- **Real-analyticity of smooth solutions of quasilinear elliptic systems (Friedman–Morrey 1958;
Müller zum Hagen 1970).** (i) Let `U ⊆ ℝ³` be open, `J` a finite index set, `0 < ε < 1`, and
`u : ℝ³ → ℝ^J` of class `C^∞` on `U`, solving on `U` the diagonal quasilinear system
`∑ᵢⱼ aⁱʲ(x, u) ∂ᵢ∂ⱼ u_α = F_α(x, u, ∂u)` (the same principal part for every component) whose
coefficients `aⁱʲ` are polynomials in `(x, u)` with `∑ᵢⱼ (aⁱʲ - δⁱʲ)² ≤ ε²` along `u` on `U`, and
whose forcings `F_α` are polynomials in `(x, u, ∂u)`. Then `u` is real-analytic on `U`.
(ii) Witness: for every `m ∈ ℝ` the radial-gauge Schwarzschild potential `u = m / (1 - m²|x|²)` is
`C^∞` on the ball `|x| < 1/(|m| + 1)`, solves the nonlinear equation `Δu = 8u³ - 2mu²` there, is
real-analytic there, and its STF Taylor tensors at `0` are of factorial class with monopole `m`. -/
theorem quasilinear_elliptic_real_analyticity :
    (∀ (J : Type) [Fintype J] (ε : ℝ) (A : Fin 3 → Fin 3 → MvPolynomial (Fin 3 ⊕ J) ℝ)
      (F : J → MvPolynomial (Fin 3 ⊕ J ⊕ J × Fin 3) ℝ) (U : Set E3) (u : E3 → J → ℝ),
      0 < ε → ε < 1 → IsOpen U → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u U →
      (∀ x ∈ U, ∀ a, opA (xcoef A u) (fun y => u y a) x = xforce F u a x) →
      (∀ x ∈ U, CloseToId (xcoef A u) ε x) → AnalyticOnNhd ℝ u U) ∧
    ∀ m : ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (schwPot m) (Metric.ball 0 (1 / (|m| + 1))) ∧
      (∀ x ∈ Metric.ball (0 : E3) (1 / (|m| + 1)),
        lapl (schwPot m) x = 8 * schwPot m x ^ 3 - 2 * m * schwPot m x ^ 2) ∧
      AnalyticOnNhd ℝ (schwPot m) (Metric.ball 0 (1 / (|m| + 1))) ∧
      ∃ Mo : (n : ℕ) → Tensor n,
        (∀ n, stfProj n (taylorTensor n (fun x => schwPot m (WithLp.toLp 2 x))) = Mo n) ∧
        Mo 0 Fin.elim0 = m ∧ FactorialClass Mo := by
  refine ⟨fun J _ ε A F U u hε hε1 hU hu heq hcl =>
    Elliptic.analyticOnNhd_of_quasilinear_elliptic hε hε1 A F hU hu heq hcl, fun m => ?_⟩
  obtain ⟨h1, h2, h3, Mo, hMo, hMo0, hF⟩ := Elliptic.schwarzschild_potential_witness m
  refine ⟨h1, h2, h3, Mo, fun n => ?_, hMo0, hF⟩
  have h := hMo n
  rw [one_pow, one_smul, ← stfProj_eq_lib] at h
  exact h

/-- `⟨a, b⟩_{2,1} = a₀b₀ + a₁b₁ - a₂b₂` on the Ernst target `ℝ^{2,1}`. -/
def mink21 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 - a 2 * b 2
/-- Ernst stress `T_{ij} = 2 ⟨∂ᵢY, ∂ⱼY⟩_{2,1}` of `Y = (Z_M, Z_J, χ)`. -/
noncomputable def stressY (Y : (Fin 3 → ℝ) → Fin 3 → ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  2 * mink21 (pd i Y x) (pd j Y x)

/-- **Literal stationary vacuum system in harmonic coordinates** on `U`: `U` open; `g`, its inverse
field `gi` and `Y = (Z_M, Z_J, χ)` are `C^∞` on `U`; on `U`, `g gi = I`, `g` is symmetric, the
coordinates are harmonic (`gⁱʲ Γᶜᵢⱼ = 0`), the coordinate Ricci tensor is `Ric(g) = T(Y)`, the Ernst
equation `Δ_g Y = 2 λ Y` holds with `λ = gⁱʲ Tᵢⱼ`, and `⟨Y, Y⟩_{2,1} = -¼`. -/
def IsLiteralEinsteinErnst (U : Set (Fin 3 → ℝ)) (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Y : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  IsOpen U ∧ (∀ a b, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => g y a b) U) ∧
  (∀ a b, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => gi y a b) U) ∧
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y U ∧ ∀ y ∈ U, g y * gi y = 1 ∧ (g y)ᵀ = g y ∧
    (∀ c, ∑ a, ∑ b, gi y a b * christoffel g gi c a b y = 0) ∧
    (∀ i j, ricci g gi i j y = stressY Y i j y) ∧
    covLap g gi Y y = (2 * ∑ a, ∑ b, gi y a b * stressY Y a b y) • Y y ∧
    mink21 (Y y) (Y y) = -1 / 4
/-- Euclidean radius `R = √(∑ yᵢ²)` on coordinate space. -/
noncomputable def radC (y : Fin 3 → ℝ) : ℝ := √(sqRadius y)
/-- Harmonic-coordinate Schwarzschild orbit metric `γ = (1 - m²/R²) δ + m² y yᵀ / R⁴`. -/
noncomputable def schwG (m : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (1 - m ^ 2 / radC y ^ 2) * kd a b + m ^ 2 / radC y ^ 4 * (y a * y b)
/-- Its inverse `R²/(R² - m²) δ - m² y yᵀ / (R² (R² - m²))` (on `R > m`). -/
noncomputable def schwGi (m : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => radC y ^ 2 / (radC y ^ 2 - m ^ 2) * kd a b +
    -m ^ 2 / (radC y ^ 2 * (radC y ^ 2 - m ^ 2)) * (y a * y b)
/-- Ernst map `(Z_M, Z_J, χ) = (-mR/(R² - m²), 0, (R² + m²)/(2(R² - m²)))`. -/
noncomputable def schwY (m : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-m * radC y / (radC y ^ 2 - m ^ 2), 0, (radC y ^ 2 + m ^ 2) / (2 * (radC y ^ 2 - m ^ 2))]

/-- Bridge: the Ernst stress is the library stress `stressT minkowski21L`. -/
theorem stressY_eq_lib (Y : (Fin 3 → ℝ) → Fin 3 → ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) :
    stressY Y i j x = stressT minkowski21L Y i j x := rfl

/-- Bridge: `IsLiteralEinsteinErnst` is the library structure `LiteralEinsteinErnst`. -/
theorem isLiteral_iff {U : Set (Fin 3 → ℝ)} {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {Y : (Fin 3 → ℝ) → Fin 3 → ℝ} :
    IsLiteralEinsteinErnst U g gi Y ↔ HarmonicRicci.LiteralEinsteinErnst U g gi Y := by
  constructor
  · rintro ⟨hU, hg, hgi, hY, h⟩
    exact
      { isOpen := hU
        smooth_g := hg
        smooth_gi := hgi
        smooth_Y := hY
        inv := fun y hy => (h y hy).1
        symm := fun y hy => (h y hy).2.1
        harmonic := fun y hy c => (h y hy).2.2.1 c
        ricci_eq := fun y hy i j => (h y hy).2.2.2.1 i j
        ernst := fun y hy => (h y hy).2.2.2.2.1
        hyperboloid := fun y hy => (h y hy).2.2.2.2.2 }
  · intro h
    exact ⟨h.isOpen, h.smooth_g, h.smooth_gi, h.smooth_Y, fun y hy =>
      ⟨h.inv y hy, h.symm y hy, h.harmonic y hy, h.ricci_eq y hy, h.ernst y hy,
        h.hyperboloid y hy⟩⟩

theorem radC_eq_lib : radC = HarmonicRicci.rad := rfl

theorem schwG_eq_lib (m : ℝ) : schwG m = HarmonicRicci.schwG m := rfl

theorem schwGi_eq_lib (m : ℝ) : schwGi m = HarmonicRicci.schwGi m := rfl

theorem schwY_eq_lib (m : ℝ) : schwY m = HarmonicRicci.schwY m := rfl

/-- **Müller zum Hagen with the literal Ricci tensor; smooth ends have factorial moments.**
(i) For every open `U`, every smooth solution `(g, gi, Y)` of the literal stationary vacuum system
in harmonic coordinates on `U` (`IsLiteralEinsteinErnst`, no free lower-order polynomial) with `g`
positive definite on `U`: the entries of `g`, `gi` and `Y` are real-analytic on `U`; and if `0 ∈ U`
and the STF Taylor tensors at `0` of `Z_M = Y₀`, `Z_J = Y₁` are `ρⁿ⁺¹ Mₙ`, `ρⁿ⁺¹ Jₙ` with
`ρ > 0`, then `M` and `J` are of factorial class. (ii) Flat witness: `γ = gi = I`,
`Y = (0, 0, ½)` (Minkowski space) solves the system on `ℝ³`. (iii) Non-flat witness: for `m > 0`,
the harmonic-coordinate Schwarzschild data solve it on `R = |y| > m` with `γ` positive definite
there, and `Ric₀₀(γ) ≠ 0` at `y = (2m, 0, 0)`. -/
theorem smooth_einstein_ernst_moments_factorial :
    (∀ (U : Set (Fin 3 → ℝ)) (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
      (Y : (Fin 3 → ℝ) → Fin 3 → ℝ), IsLiteralEinsteinErnst U g gi Y → (∀ y ∈ U, (g y).PosDef) →
      (∀ a b, AnalyticOnNhd ℝ (fun y => g y a b) U) ∧
      (∀ a b, AnalyticOnNhd ℝ (fun y => gi y a b) U) ∧ AnalyticOnNhd ℝ Y U ∧
      ((0 : Fin 3 → ℝ) ∈ U → ∀ (ρ : ℝ) (M J : (n : ℕ) → Tensor n), 0 < ρ →
        (∀ n, stfProj n (taylorTensor n fun y => Y y 0) = ρ ^ (n + 1) • M n) →
        (∀ n, stfProj n (taylorTensor n fun y => Y y 1) = ρ ^ (n + 1) • J n) →
        FactorialClass M ∧ FactorialClass J)) ∧
    IsLiteralEinsteinErnst Set.univ (fun _ => 1) (fun _ => 1) (fun _ => ![0, 0, 1 / 2]) ∧
    ∀ m : ℝ, 0 < m → IsLiteralEinsteinErnst {y | m < radC y} (schwG m) (schwGi m) (schwY m) ∧
      (∀ y, m < radC y → (schwG m y).PosDef) ∧
      ricci (schwG m) (schwGi m) 0 0 ![2 * m, 0, 0] ≠ 0 := by
  refine ⟨fun U g gi Y hL hpd => ?_, isLiteral_iff.2 HarmonicRicci.literal_minkowski_witness,
    fun m hm => ?_⟩
  · have hL' := isLiteral_iff.1 hL
    obtain ⟨h1, h2, h3⟩ := HarmonicRicci.muller_zum_hagen_exact hL' hpd
    refine ⟨h1, h2, h3, fun h0 ρ M J hρ hM hJ => ?_⟩
    exact HarmonicRicci.factorialClass_of_literal hL' hpd h0 hρ
      (fun n => by rw [← stfProj_eq_lib]; exact hM n)
      (fun n => by rw [← stfProj_eq_lib]; exact hJ n)
  · obtain ⟨hL, -, hric, -, -⟩ := HarmonicRicci.exact_einstein_ernst_schwarzschild_witness hm
    refine ⟨isLiteral_iff.2 hL, fun y hy => HarmonicRicci.schwG_posDef hm hy, ?_⟩
    exact hric

/-! ## The canonical origin, `O(3) × {±1}` covariance and the asymptotic chart -/

/-- The centering condition (1.7) for a shift `v`: `(M' - a v⋆M, J' - a v⋆J) ⟂ (u⋆M, u⋆J)` for all
`u` (`⋆` the STF product). -/
def IsCenteredBy {ℓ : ℕ} (M J : Tensor ℓ) (M' J' : Tensor (1 + ℓ)) (a : ℝ) (v : Tensor 1) : Prop :=
  ∀ u : Tensor 1,
    inner ℝ (stfMul u M) (M' - a • stfMul v M) + inner ℝ (stfMul u J) (J' - a • stfMul v J) = 0

/-- The centering expression is invariant under `u ↦ O·u` applied to every argument. -/
theorem centering_expr_rot {O : Matrix (Fin 3) (Fin 3) ℝ} (hOt : (Oᵀ)ᵀ * Oᵀ = 1) {σ : ℝ}
    (hσ2 : σ * σ = 1) {ℓ : ℕ} (M J : Tensor ℓ) (M' J' : Tensor (1 + ℓ)) (a : ℝ) (v u : Tensor 1) :
    inner ℝ (StationaryEnds.stfMul (rot Oᵀ u) (rot Oᵀ M))
        (rot Oᵀ M' - a • StationaryEnds.stfMul (rot Oᵀ v) (rot Oᵀ M)) +
      inner ℝ (StationaryEnds.stfMul (rot Oᵀ u) (σ • rot Oᵀ J))
        (σ • rot Oᵀ J' - a • StationaryEnds.stfMul (rot Oᵀ v) (σ • rot Oᵀ J)) =
    inner ℝ (StationaryEnds.stfMul u M) (M' - a • StationaryEnds.stfMul v M) +
      inner ℝ (StationaryEnds.stfMul u J) (J' - a • StationaryEnds.stfMul v J) := by
  have key : ∀ X Y Z : Tensor (1 + ℓ),
      inner ℝ (rot Oᵀ X) (rot Oᵀ Y - a • rot Oᵀ Z) = inner ℝ X (Y - a • Z) := fun X Y Z => by
    rw [← Full4D.rot_smul, ← Full4D.rot_sub, rot_inner Oᵀ hOt]
  simp only [stfMul_smul_right, ← rot_stfMul Oᵀ hOt]
  rw [key, smul_comm a σ, ← smul_sub, real_inner_smul_left, real_inner_smul_right, key,
    ← mul_assoc, hσ2, one_mul]

/-- **Canonical origin, `O(3) × {±1}` covariance, Ricci covariance and chart rigidity (Theorem 1,
eq. (1.7); Lemma 8).** (i) For STF `(M, J) ≠ (0, 0)` of rank `ℓ`: the shift map
`v ↦ (v⋆M, v⋆J)` is injective, and for `a ≠ 0` and any rank-`(ℓ + 1)` `M'`, `J'` exactly one
`v` satisfies `IsCenteredBy M J M' J' a v` (valid at every mass, including zero). (ii) For `O`
with `OᵀO = I` and `ε = ±1`, `Mₙ ↦ O·Mₙ := rotT Oᵀ Mₙ`, `Jₙ ↦ ε (det O) O·Jₙ` preserves the STF
property, the factorial class (both directions), `J₀ = 0`, and the centering condition
(`v ↦ O·v`). (iii) For a field `G` of `4 × 4` matrices whose entries and those of `G⁻¹` are `C³` at
`A p`, symmetric with `det G ≠ 0` near `A p`, and invertible `A` (e.g. `(t, y) ↦ (εt, Oy)`), the
pullback `Aᵀ G(A ·) A` has `Ric_{bd}(p) = ∑ₗⱼ A_{lb} A_{jd} Ric_{lj}(A p)` (literal inverses), and
is Lorentzian at `p` when `G(A p)` is. (iv) Let `R₀ > 0`, `c₀ > 0`, and let `F` and `DF` be
differentiable on `|y| ≥ R₀` with `‖D²F‖ ≤ C|y|⁻³`, `|F(y)| ≥ c₀|y|` and
`DF(y)ᵀ γ'(F(y)) DF(y) = γ(y)`, where `‖γ(y) - I‖, ‖γ'(y) - I‖ ≤ C|y|⁻²`. Then `DF = O + O(|y|⁻²)`,
`F = O y + c + O(|y|⁻¹)` on `|y| ≥ 4R₀` for an orthogonal `O` (a matrix with `MᵀM = I`); if along a
unit ray `n` `‖D²F(Rn)(n, n)‖ ≤ C₂ (‖F - (O· + c)‖ R⁻⁴ + ‖DF n - O n‖ R⁻³)` on `R ≥ 4R₀`, then
`F(Rn) = O(Rn) + c` for `R ≥ T` whenever `T ≥ 4R₀` and `T² > C₂ ≥ 0`. -/
theorem origin_centering_and_chart_rigidity :
    (∀ (ℓ : ℕ) (M J : Tensor ℓ), M ∈ stf ℓ → J ∈ stf ℓ → (M ≠ 0 ∨ J ≠ 0) →
      (∀ v w : Tensor 1, stfMul v M = stfMul w M → stfMul v J = stfMul w J → v = w) ∧
      ∀ a : ℝ, a ≠ 0 → ∀ M' J' : Tensor (1 + ℓ), ∃! v : Tensor 1, IsCenteredBy M J M' J' a v) ∧
    (∀ (O : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ), Oᵀ * O = 1 → (ε = 1 ∨ ε = -1) →
      ∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
        (∀ n, rotT Oᵀ (M n) ∈ stf n ∧ (ε * O.det) • rotT Oᵀ (J n) ∈ stf n) ∧
        (FactorialClass (fun n => rotT Oᵀ (M n)) ↔ FactorialClass M) ∧
        (FactorialClass (fun n => (ε * O.det) • rotT Oᵀ (J n)) ↔ FactorialClass J) ∧
        ((ε * O.det) • rotT Oᵀ (J 0) = 0 ↔ J 0 = 0) ∧
        ∀ (ℓ : ℕ) (a : ℝ) (v : Tensor 1) (M' J' : Tensor (1 + ℓ)),
          IsCenteredBy (rotT Oᵀ (M ℓ)) ((ε * O.det) • rotT Oᵀ (J ℓ)) (rotT Oᵀ M')
            ((ε * O.det) • rotT Oᵀ J') a (rotT Oᵀ v) ↔ IsCenteredBy (M ℓ) (J ℓ) M' J' a v) ∧
    (∀ (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ),
      IsUnit A.det → (∀ μ ν, ContDiffAt ℝ 3 (fun q => G q μ ν) (A *ᵥ p) ∧
        ContDiffAt ℝ 3 (fun q => (G q)⁻¹ μ ν) (A *ᵥ p)) →
      (∀ᶠ q in 𝓝 (A *ᵥ p), (G q).det ≠ 0 ∧ (G q)ᵀ = G q) →
      (∀ b d, ricci (fun q => Aᵀ * G (A *ᵥ q) * A) (fun q => (Aᵀ * G (A *ᵥ q) * A)⁻¹) b d p =
        ∑ l, ∑ j, A l b * A j d * ricci G (fun q => (G q)⁻¹) l j (A *ᵥ p)) ∧
      (IsLorentzian (G (A *ᵥ p)) → IsLorentzian (Aᵀ * G (A *ᵥ p) * A))) ∧
    ∀ (F : E3 → E3) (γ γ' : E3 → (E3 →L[ℝ] E3)) (R₀ C c₀ : ℝ), 0 < R₀ → 0 < c₀ →
      (∀ y, R₀ ≤ ‖y‖ → DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ (fderiv ℝ F) y ∧
        ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ C / ‖y‖ ^ 3 ∧ ‖γ y - 1‖ ≤ C / ‖y‖ ^ 2 ∧
        ‖γ' y - 1‖ ≤ C / ‖y‖ ^ 2 ∧ c₀ * ‖y‖ ≤ ‖F y‖ ∧
        (fderiv ℝ F y).adjoint ∘L (γ' (F y) ∘L fderiv ℝ F y) = γ y) →
      ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧
        (∃ Mo : Matrix (Fin 3) (Fin 3) ℝ, Mo.transpose * Mo = 1 ∧
          Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) Mo = O) ∧ ∃ c : E3, ∃ K : ℝ,
        (∀ y, 4 * R₀ ≤ ‖y‖ → ‖fderiv ℝ F y - O‖ ≤ K / ‖y‖ ^ 2 ∧ ‖F y - (O y + c)‖ ≤ K / ‖y‖) ∧
        ∀ n : E3, ‖n‖ = 1 → ∀ C₂ T : ℝ, 0 ≤ C₂ → 4 * R₀ ≤ T → C₂ < T ^ 2 →
          (∀ R, 4 * R₀ ≤ R → ‖fderiv ℝ (fderiv ℝ F) (R • n) n n‖ ≤
            C₂ * (‖F (R • n) - (O (R • n) + c)‖ / R ^ 4 + ‖fderiv ℝ F (R • n) n - O n‖ / R ^ 3)) →
          ∀ R, T ≤ R → F (R • n) = O (R • n) + c := by
  refine ⟨fun ℓ M J hM hJ hMJ => ?_, fun O ε hO hε M J hM hJ => ?_,
    fun G A p hA hC hev => ?_, fun F γ γ' R₀ C c₀ hR₀ hc₀ h => ?_⟩
  · have hU : ∀ a : ℝ, a ≠ 0 → ∀ M' J' : Tensor (1 + ℓ), ∃! v : Tensor 1,
        IsCenteredBy M J M' J' a v := fun a ha M' J' => by
      have := StationaryEnds.unique_origin_centering_tensor (stf_eq_lib ℓ ▸ hM)
        (stf_eq_lib ℓ ▸ hJ) hMJ a ha M' J'
      simpa only [IsCenteredBy, stfMul_eq_lib] using this
    refine ⟨fun v w hvM hvJ => ?_, hU⟩
    obtain ⟨v₀, -, huniq⟩ := hU 1 one_ne_zero (stfMul v M) (stfMul v J)
    have hv : IsCenteredBy M J (stfMul v M) (stfMul v J) 1 v := fun u => by simp
    have hw : IsCenteredBy M J (stfMul v M) (stfMul v J) 1 w := fun u => by simp [hvM, hvJ]
    exact (huniq v hv).trans (huniq w hw).symm
  · have hOt : (Oᵀ)ᵀ * Oᵀ = 1 := by
      rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hO
    have hσ1 : |ε * O.det| = 1 := Full4D.abs_sign_det hO hε
    have hσ2 : (ε * O.det) * (ε * O.det) = 1 := by
      have h := sq_abs (ε * O.det)
      rw [hσ1, one_pow] at h
      nlinarith [h]
    have hnM : ∀ n (T : Tensor n), ‖rotT Oᵀ T‖ = ‖T‖ := fun n T => norm_rot Oᵀ hOt T
    have hnJ : ∀ n (T : Tensor n), ‖(ε * O.det) • rotT Oᵀ T‖ = ‖T‖ := fun n T => by
      rw [norm_smul, Real.norm_eq_abs, hσ1, one_mul, hnM]
    refine ⟨fun n => ⟨?_, ?_⟩, ?_, ?_, ?_, fun ℓ a v M' J' => ?_⟩
    · rw [stf_eq_lib]; exact rot_mem_stf Oᵀ hOt (stf_eq_lib n ▸ hM n)
    · rw [stf_eq_lib]; exact Submodule.smul_mem _ _ (rot_mem_stf Oᵀ hOt (stf_eq_lib n ▸ hJ n))
    · show FactorialBound (fun n => ‖rotT Oᵀ (M n)‖) ↔ FactorialBound (fun n => ‖M n‖)
      simp only [hnM]
    · show FactorialBound (fun n => ‖(ε * O.det) • rotT Oᵀ (J n)‖) ↔ FactorialBound (fun n => ‖J n‖)
      simp only [hnJ]
    · rw [← norm_eq_zero, hnJ, norm_eq_zero]
    · have hsurj : ∀ u : Tensor 1, rotT Oᵀ (rotT O u) = u := fun u => by
        rw [rotT_eq_lib, rotT_eq_lib, Full4D.rot_mul, hO, Full4D.rot_one]
      simp only [IsCenteredBy, stfMul_eq_lib, rotT_eq_lib]
      constructor
      · intro h u
        rw [← centering_expr_rot hOt hσ2]
        exact h _
      · intro h u
        have := h (rotT O u)
        rw [← centering_expr_rot hOt hσ2] at this
        rwa [← rotT_eq_lib, hsurj] at this
  · have hC3 : MetricC3 G (fun q => (G q)⁻¹) (A *ᵥ p) :=
      { smooth := fun a b => (hC a b).1
        smoothInv := fun a b => (hC a b).2
        inv := hev.mono fun q hq => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hq.1)
        symm := hev.mono fun q hq => hq.2 }
    have hinv : (fun q => (Aᵀ * G (A *ᵥ q) * A)⁻¹) = fun q => A⁻¹ * (G (A *ᵥ q))⁻¹ * A⁻¹ᵀ := by
      funext q
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
    refine ⟨fun b d => ?_, fun hL => Full4D.isLorentzian_congr hA hL⟩
    rw [hinv]
    exact ricci_linear_pull hA hC3 b d
  · exact StationaryEnds.chart_uniqueness_chain hR₀ hc₀ (fun y hy => (h y hy).1)
      (fun y hy => (h y hy).2.1) (fun y hy => (h y hy).2.2.1) (fun y hy => (h y hy).2.2.2.1)
      (fun y hy => (h y hy).2.2.2.2.1) (fun y hy => (h y hy).2.2.2.2.2.1)
      (fun y hy => (h y hy).2.2.2.2.2.2)

/-! ## The completion machinery: straightening, Lemma 14, Schauder and nested balls -/

set_option maxSynthPendingDepth 3 in
/-- **Asymptotically flat Levi-Civita data** on `|y| ≥ ρ₀ > 0`: `γ` is symmetric, and on `|y| ≥ ρ₀`
differentiable with `|γ(y)(u, v) - ⟨u, v⟩| ≤ Cγ |y|^{-3/2} |u| |v|`; `Γ` is its Levi-Civita
connection (Koszul: `γ(Γ(u, v), w) = ½ (∂_u γ(w, v) + ∂_v γ(w, u) - ∂_w γ(u, v))`), differentiable
with `‖Γ‖ ≤ C |y|^{-5/2}`, `‖DΓ‖ ≤ C |y|^{-7/2}`, `C ≥ 0`. -/
def IsAFConnection (γ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3)
    (C Cγ ρ₀ : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ Cγ ∧ 0 < ρ₀ ∧ (∀ y u v, γ y u v = γ y v u) ∧ ∀ y : E3, ρ₀ ≤ ‖y‖ →
    DifferentiableAt ℝ γ y ∧ DifferentiableAt ℝ Γ y ∧
    (∀ u v w, γ y (Γ y u v) w =
      (1 / 2) * (fderiv ℝ γ y u w v + fderiv ℝ γ y v w u - fderiv ℝ γ y w u v)) ∧
    (∀ u v, |γ y u v - inner ℝ u v| ≤ Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖) ∧
    ‖Γ y‖ ≤ C * ‖y‖ ^ (-(5 / 2 : ℝ)) ∧ ‖fderiv ℝ Γ y‖ ≤ C * ‖y‖ ^ (-(7 / 2 : ℝ))
/-- The punctured ball `0 < |x| < r`. -/
noncomputable def punct (r : ℝ) : Set E3 := Metric.ball 0 r \ {0}
/-- Iterated coordinate derivative `∂_{l₁} ⋯ ∂_{lₖ} f`. -/
noncomputable def ddl : List (Fin 3) → (E3 → ℝ) → E3 → ℝ
  | [], f => f
  | i :: l, f => dd i (ddl l f)
/-- Real Hölder bound `|u(x) - u(y)| ≤ K |x - y|^μ` on `S`. -/
def HolderOn (μ K : ℝ) (S : Set E3) (u : E3 → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ K * dist x y ^ μ
/-- `C^{0,μ}(S)` norm `sup_S |u| + sup_{x ≠ y} |u x - u y| / |x - y|^μ` (extended real). -/
noncomputable def c0N (μ : ℝ) (S : Set E3) (u : E3 → ℝ) : ℝ≥0∞ :=
  (⨆ x ∈ S, ENNReal.ofReal |u x|) +
    ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y), ENNReal.ofReal (|u x - u y| / dist x y ^ μ)
/-- `C^{j,μ}(S)` norm `max_{|l| ≤ j} ‖∂_l u‖_{C^{0,μ}(S)}`. -/
noncomputable def cjNorm (μ : ℝ) (j : ℕ) (S : Set E3) (u : E3 → ℝ) : ℝ≥0∞ :=
  ⨆ (l : List (Fin 3)) (_ : l.length ≤ j), c0N μ S (ddl l u)
/-- Morrey–Nirenberg norm `‖v‖_{j,D} = sup_{½ ≤ ρ < 1, n} (n+1)²(1-ρ)ⁿ/(Dⁿ n!) M_{n,j}(v, ρ)`,
`M_{n,j}(v, ρ) = max_{|l| = n} ‖∂_l v‖_{C^{j,μ}(B̄_ρ)}`. -/
noncomputable def xNorm (μ : ℝ) (j : ℕ) (D : ℝ) (v : E3 → ℝ) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ) (_ : ρ ∈ Ico (1 / 2 : ℝ) 1) (n : ℕ),
    ENNReal.ofReal ((n + 1) ^ 2 * (1 - ρ) ^ n / (D ^ n * n.factorial)) *
      ⨆ (l : List (Fin 3)) (_ : l.length = n), cjNorm μ j (Metric.closedBall 0 ρ) (ddl l v)
/-- Radial average `(E + c)⁻¹ v (x) = ∫₀¹ t^{c-1} v(t x) dt` (`c ≥ 1`). -/
noncomputable def radAvg (c : ℕ) (v : E3 → ℝ) (x : E3) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (c - 1) * v (t • x)

/-- **Dirichlet solver hypothesis on `B₁`** (the only PDE input not derived): a linear solver
`P(f, b)` of `Δv = f` on `B₁` with boundary datum `b` (norm `‖b‖`, `‖0‖ = 0`), smooth for smooth
`f`, linear in `f` at `b = 0`, with the `n = 0` boundary Schauder estimate
`‖P(f, b)‖_{C^{2,μ}(B₁)} ≤ C₀ (‖b‖ + ‖f‖_{C^{0,μ}(B₁)})`, `C₀ ≥ 1`. -/
structure DirichletSchauderB1 (μ : ℝ) where
  /-- The solution `P(f, b)`. -/
  sol : (E3 → ℝ) → (E3 → ℝ) → E3 → ℝ
  /-- The boundary norm `‖b‖`. -/
  bnorm : (E3 → ℝ) → ℝ≥0∞
  /-- The global Schauder constant. -/
  C₀ : ℝ
  one_le_C₀ : 1 ≤ C₀
  smooth : ∀ f b, ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball 0 1) →
    ContDiffOn ℝ (⊤ : ℕ∞) (sol f b) (Metric.ball 0 1)
  lapl_sol : ∀ f b, ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball 0 1) →
    EqOn (lapl (sol f b)) f (Metric.ball 0 1)
  schauder : ∀ f b, ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball 0 1) →
    cjNorm μ 2 (Metric.ball 0 1) (sol f b) ≤
      ENNReal.ofReal C₀ * (bnorm b + cjNorm μ 0 (Metric.ball 0 1) f)
  sol_sub : ∀ f₁ f₂ b, ContDiffOn ℝ (⊤ : ℕ∞) f₁ (Metric.ball 0 1) →
    ContDiffOn ℝ (⊤ : ℕ∞) f₂ (Metric.ball 0 1) → EqOn (fun x => sol f₁ b x - sol f₂ b x)
      (sol (fun x => f₁ x - f₂ x) (fun _ => 0)) (Metric.ball 0 1)
  bnorm_zero : bnorm (fun _ => 0) = 0

/-- Bridge: the iterated coordinate derivatives are the library ones. -/
theorem ddl_eq_lib : ∀ (l : List (Fin 3)) (f : E3 → ℝ), ddl l f = Elliptic.ddl l f
  | [], _ => rfl
  | i :: l, f => by rw [ddl, Elliptic.ddl, ddl_eq_lib l f]; rfl

/-- Bridge: the Hölder norms are the library ones. -/
theorem cjNorm_eq_lib (μ : ℝ) (j : ℕ) (S : Set E3) (u : E3 → ℝ) :
    cjNorm μ j S u = Completion.cjNorm μ j S u := by
  simp only [cjNorm, ddl_eq_lib]
  rfl

/-- Bridge: the Morrey–Nirenberg norms are the library ones. -/
theorem xNorm_eq_lib (μ : ℝ) (j : ℕ) (D : ℝ) (v : E3 → ℝ) :
    xNorm μ j D v = Completion.xNorm μ j D v := by
  simp only [xNorm, cjNorm_eq_lib, ddl_eq_lib]
  rfl

/-- The Dirichlet solver hypothesis as the library structure. -/
noncomputable def toLibSolver {μ : ℝ} (S : DirichletSchauderB1 μ) :
    Completion.DirichletSchauderB1 μ where
  sol := S.sol
  bnorm := S.bnorm
  C₀ := S.C₀
  one_le_C₀ := S.one_le_C₀
  smooth := S.smooth
  lapl_sol := S.lapl_sol
  schauder := fun f b hf => by
    rw [← cjNorm_eq_lib, ← cjNorm_eq_lib]
    exact S.schauder f b hf
  sol_sub := S.sol_sub
  bnorm_zero := S.bnorm_zero

/-- **The analytic machinery of Theorem 2 (Sections 7–8, `thm:completion`).**
(i) Geodesic straightening (eq. (35)): for `IsAFConnection γ Γ C Cγ ρ₀`, a unit `n` and
`R₀ ≥ max(1, 2ρ₀, 128C, (384C)²)`, there is `w ∈ C²(R₀, ∞)` with `‖w‖ ≤ 64C R^{-1/2}`,
`‖w'‖ ≤ 64C R^{-3/2}`, `Y(R) = Rn + w(R)` a `γ`-geodesic of unit speed `γ(Y)(Y', Y') = 1`; every
continuous solution `(w₁, v₁)` of eq. (35) in that weighted ball equals `(w, w')` on `[R₀, ∞)`;
Gauss lemma: a variation field `Q` (`Q' = T`) whose speed variation vanishes and with
`γ(Y)(Y', Q) → 0` has `γ(Y)(Y', Q) ≡ 0`; radial gauge: if `γ_y(An, An) = 1` and
`γ_y(An, At) = 0` for `t ⟂ n`, then `γ_y(An, Az) = ⟨n, z⟩`. Witness: `γ = (1 + |y|⁻²) I` with the
Christoffel field `Γ(u, v) = -(|y|⁴ + |y|²)⁻¹ (⟨y, u⟩v + ⟨y, v⟩u - ⟨u, v⟩y)`, `Γ(y)(y, y) ≠ 0`,
satisfies the hypotheses with `C = 15`, `Cγ = ρ₀ = 1`.
(ii) Lemma 14 on the punctured ball `0 < |x| < r`: (a) a differentiable `W` with
`DW(x)x - W(x) = F_W(x)`, `F_W` continuous, `|F_W| ≤ C|x|²`, `W = o(|x|)` has `|W| ≤ C|x|²`;
(b) `Dg(x)x = W(x)` with `W` continuous, `|W| ≤ C|x|²`, `g → g₀` gives `|g - g₀| ≤ ½C|x|²`;
(c) `U ∈ C²`, `|U| ≤ M`, `ΔU = f` bounded measurable give `∫ U Δψ = ∫ fψ` for `ψ ∈ C²_c(B_r)`;
(d) `|Df| ≤ L` gives an `L`-Lipschitz extension of `f` to `B_r`, unique among continuous ones;
(e) two factored pairs `(Wᵢ, gᵢ)` with `(E - 1)Wᵢ = Φ(gᵢ, Wᵢ)`, `gᵢ = g₀ + ∫₀¹ t⁻¹ Wᵢ(tx) dt`,
`|Wᵢ| ≤ Cᵢ|x|²` and `|Φ(g₁, W₁) - Φ(g₂, W₂)| ≤ κ(|g₁ - g₂| + |W₁ - W₂|)`, `0 ≤ κ ≤ ⅓`, coincide.
(iii) Section 8 for `0 < μ < 1`: interior Schauder: if `w ∈ C^∞(B(x₀, h))`, `[∂ᵢw]_μ ≤ A`,
`[Δw]_μ ≤ B` there, then on `B(x₀, h/2)`, `[∂ᵢ∂ⱼw]_μ ≤ C(A/h + B)` and
`|∂ᵢ∂ⱼw| ≤ C h^μ (A/h + B)`; in `X_j(D)`, `D > 0`: `‖uv‖_{j,D} ≤ 8·2ʲ a b` when
`‖u‖_{j,D} ≤ a`, `‖v‖_{j,D} ≤ b`, and `‖(E + c)⁻¹ v‖_{j,D} ≤ ‖v‖_{j,D}` (`c ≥ 1`). For every
`DirichletSchauderB1 μ` there are `D₀ ≥ 1`, `C₂ > 0` such that for `D ≥ D₀`, every `F` preserving
`C^∞(B₁)` with `‖F(U)‖_{0,D} ≤ Kδ³`, `‖F(U) - F(V)‖_{0,D} ≤ Kδ² ‖U - V‖_{2,D}` on the `δ`-ball
of `X₂(D)`, and every `b` with `‖b‖ ≤ β`, `C₂(β + Kδ³) ≤ δ`, `C₂Kδ² ≤ ½`, the map
`U ↦ P(F(U), b)` has a fixed point `U_*` in that ball, unique there, real-analytic on `B_{1/2}`.
Witness: `F(U) = (E + 1)⁻¹(U³)` with `K = 192` admits such `δ, β > 0` for every solver. -/
theorem completion_straightening_and_nested_ball_analyticity :
    ((∀ (γ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (C Cγ ρ₀ : ℝ) (n : E3)
        (R₀ : ℝ), IsAFConnection γ Γ C Cγ ρ₀ → ‖n‖ = 1 →
        max (max 1 (2 * ρ₀)) (max (128 * C) ((384 * C) ^ 2)) ≤ R₀ →
        ∃ w : ℝ → E3, ContDiffOn ℝ 2 w (Ioi R₀) ∧ (∀ R, R₀ < R →
          ‖w R‖ ≤ 64 * C * R ^ (-(1 / 2 : ℝ)) ∧ ‖deriv w R‖ ≤ 64 * C * R ^ (-(3 / 2 : ℝ)) ∧
          deriv (deriv w) R + Γ (R • n + w R) (n + deriv w R) (n + deriv w R) = 0 ∧
          γ (R • n + w R) (n + deriv w R) (n + deriv w R) = 1) ∧
        (∀ w₁ v₁ : ℝ → E3, ContinuousOn w₁ (Ici R₀) → ContinuousOn v₁ (Ici R₀) →
          (∀ R, R₀ ≤ R → ‖w₁ R‖ ≤ 64 * C * R ^ (-(1 / 2 : ℝ)) ∧
            ‖v₁ R‖ ≤ 64 * C * R ^ (-(3 / 2 : ℝ))) →
          (∀ R, R₀ ≤ R → w₁ R = -∫ s in Ioi R, (s - R) • Γ (s • n + w₁ s) (n + v₁ s) (n + v₁ s)) →
          (∀ R, R₀ ≤ R → v₁ R = ∫ s in Ioi R, Γ (s • n + w₁ s) (n + v₁ s) (n + v₁ s)) →
          ∀ R, R₀ ≤ R → w₁ R = w R ∧ (R₀ < R → v₁ R = deriv w R)) ∧
        ∀ Q T : ℝ → E3, (∀ R, R₀ < R → HasDerivAt Q (T R) R) →
          (∀ R, R₀ < R → fderiv ℝ γ (R • n + w R) (Q R) (n + deriv w R) (n + deriv w R) +
            2 * γ (R • n + w R) (T R) (n + deriv w R) = 0) →
          Tendsto (fun R => γ (R • n + w R) (n + deriv w R) (Q R)) atTop (𝓝 0) →
          ∀ R, R₀ < R → γ (R • n + w R) (n + deriv w R) (Q R) = 0) ∧
      (∀ (γy : E3 →L[ℝ] E3 →L[ℝ] ℝ) (A : E3 →L[ℝ] E3) (n : E3), ‖n‖ = 1 → γy (A n) (A n) = 1 →
        (∀ t, inner ℝ n t = 0 → γy (A n) (A t) = 0) → ∀ z, γy (A n) (A z) = inner ℝ n z) ∧
      ∃ Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3, (∀ y u v, Γ y u v = (-1 / (‖y‖ ^ 4 + ‖y‖ ^ 2)) •
          (inner ℝ y u • v + inner ℝ y v • u - inner ℝ u v • y)) ∧
        IsAFConnection
          (fun y => (1 + 1 / ‖y‖ ^ 2) • (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)) Γ 15 1 1 ∧
        ∀ y : E3, y ≠ 0 → Γ y y y ≠ 0) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (r C : ℝ),
      (∀ (W F : E3 → V) (W' : E3 → E3 →L[ℝ] V), (∀ y ∈ punct r, HasFDerivAt W (W' y) y) →
        (∀ y ∈ punct r, W' y y - W y = F y) → ContinuousOn F (punct r) →
        (∀ y ∈ punct r, ‖F y‖ ≤ C * ‖y‖ ^ 2) →
        Tendsto (fun y : E3 => ‖y‖⁻¹ * ‖W y‖) (𝓝[≠] 0) (𝓝 0) →
        ∀ x ∈ punct r, ‖W x‖ ≤ C * ‖x‖ ^ 2) ∧
      (∀ (g W : E3 → V) (g' : E3 → E3 →L[ℝ] V) (g₀ : V),
        (∀ y ∈ punct r, HasFDerivAt g (g' y) y) → (∀ y ∈ punct r, g' y y = W y) →
        ContinuousOn W (punct r) → (∀ y ∈ punct r, ‖W y‖ ≤ C * ‖y‖ ^ 2) →
        Tendsto g (𝓝[≠] 0) (𝓝 g₀) → ∀ x ∈ punct r, ‖g x - g₀‖ ≤ C / 2 * ‖x‖ ^ 2) ∧
      (∀ (M Mf : ℝ) (U f : E3 → V) (ψ : E3 → ℝ), ContDiffOn ℝ 2 U (punct r) →
        (∀ x ∈ punct r, ‖U x‖ ≤ M) → (∀ x ∈ punct r, Laplacian.laplacian U x = f x) →
        MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
        (∀ x ∈ punct r, ‖f x‖ ≤ Mf) → ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball 0 r →
        ∫ x, Laplacian.laplacian ψ x • U x = ∫ x, ψ x • f x) ∧
      (∀ (f : E3 → V) (f' : E3 → E3 →L[ℝ] V) (L : NNReal), 0 < r →
        (∀ y ∈ punct r, HasFDerivAt f (f' y) y) → (∀ y ∈ punct r, ‖f' y‖ ≤ L) →
        ∃ f₀ : V, Tendsto f (𝓝[punct r] 0) (𝓝 f₀) ∧
          LipschitzOnWith L (Function.update f 0 f₀) (Metric.ball 0 r) ∧
          ∀ g : E3 → V, ContinuousOn g (Metric.ball 0 r) → EqOn g f (punct r) →
            EqOn g (Function.update f 0 f₀) (Metric.ball 0 r)) ∧
      ∀ (W₁ W₂ g₁ g₂ : E3 → V) (W₁' W₂' : E3 → E3 →L[ℝ] V) (g₀ : V) (Φ : E3 → V → V → V)
        (κ C₁ C₂ : ℝ), (∀ y ∈ punct r, HasFDerivAt W₁ (W₁' y) y ∧ HasFDerivAt W₂ (W₂' y) y) →
        (∀ y ∈ punct r, W₁' y y - W₁ y = Φ y (g₁ y) (W₁ y) ∧ W₂' y y - W₂ y = Φ y (g₂ y) (W₂ y)) →
        ContinuousOn (fun y => Φ y (g₁ y) (W₁ y)) (punct r) →
        ContinuousOn (fun y => Φ y (g₂ y) (W₂ y)) (punct r) →
        (∀ y ∈ punct r, ‖W₁ y‖ ≤ C₁ * ‖y‖ ^ 2 ∧ ‖W₂ y‖ ≤ C₂ * ‖y‖ ^ 2) →
        (∀ x ∈ punct r, g₁ x = g₀ + ∫ t in (0 : ℝ)..1, t⁻¹ • W₁ (t • x)) →
        (∀ x ∈ punct r, g₂ x = g₀ + ∫ t in (0 : ℝ)..1, t⁻¹ • W₂ (t • x)) →
        (∀ y ∈ punct r, ‖Φ y (g₁ y) (W₁ y) - Φ y (g₂ y) (W₂ y)‖ ≤
          κ * (‖g₁ y - g₂ y‖ + ‖W₁ y - W₂ y‖)) → 0 ≤ κ → κ ≤ 1 / 3 →
        ∀ x ∈ punct r, W₁ x = W₂ x ∧ g₁ x = g₂ x) ∧
    ∀ μ : ℝ, 0 < μ → μ < 1 →
      (∃ C : ℝ, 0 < C ∧ ∀ (w : E3 → ℝ) (x₀ : E3) (h A B : ℝ), 0 < h → 0 ≤ A → 0 ≤ B →
        ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball x₀ h) →
        (∀ i, HolderOn μ A (Metric.ball x₀ h) (dd i w)) →
        HolderOn μ B (Metric.ball x₀ h) (lapl w) → ∀ i j,
          HolderOn μ (C * (A / h + B)) (Metric.ball x₀ (h / 2)) (dd i (dd j w)) ∧
          ∀ x ∈ Metric.ball x₀ (h / 2), |dd i (dd j w) x| ≤ C * h ^ μ * (A / h + B)) ∧
      (∀ (D a b : ℝ) (j c : ℕ) (u v : E3 → ℝ), 0 < D → 0 ≤ a → 0 ≤ b → 1 ≤ c →
        ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) v (Metric.ball 0 1) →
        (xNorm μ j D u ≤ ENNReal.ofReal a → xNorm μ j D v ≤ ENNReal.ofReal b →
          xNorm μ j D (fun x => u x * v x) ≤ ENNReal.ofReal (8 * 2 ^ j * a * b)) ∧
        xNorm μ j D (radAvg c v) ≤ xNorm μ j D v) ∧
      ∀ S : DirichletSchauderB1 μ,
        (∃ D₀ C₂ : ℝ, 1 ≤ D₀ ∧ 0 < C₂ ∧ ∀ D, D₀ ≤ D →
          ∀ (F : (E3 → ℝ) → E3 → ℝ) (b : E3 → ℝ) (K δ β : ℝ), 0 < δ → 0 ≤ K → 0 ≤ β →
            (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (Metric.ball 0 1) →
              ContDiffOn ℝ (⊤ : ℕ∞) (F U) (Metric.ball 0 1)) →
            (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (Metric.ball 0 1) → xNorm μ 2 D U ≤ ENNReal.ofReal δ →
              xNorm μ 0 D (F U) ≤ ENNReal.ofReal (K * δ ^ 3)) →
            (∀ U V, ContDiffOn ℝ (⊤ : ℕ∞) U (Metric.ball 0 1) →
              ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball 0 1) →
              xNorm μ 2 D U ≤ ENNReal.ofReal δ → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
              xNorm μ 0 D (fun x => F U x - F V x) ≤
                ENNReal.ofReal (K * δ ^ 2) * xNorm μ 2 D (fun x => U x - V x)) →
            S.bnorm b ≤ ENNReal.ofReal β → C₂ * (β + K * δ ^ 3) ≤ δ → C₂ * (K * δ ^ 2) ≤ 1 / 2 →
            ∃ Us : E3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Us (Metric.ball 0 1) ∧
              xNorm μ 2 D Us ≤ ENNReal.ofReal δ ∧ EqOn (S.sol (F Us) b) Us (Metric.ball 0 1) ∧
              (∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball 0 1) → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
                EqOn (S.sol (F V) b) V (Metric.ball 0 1) → EqOn V Us (Metric.ball 0 1)) ∧
              AnalyticOnNhd ℝ Us (Metric.ball 0 (1 / 2))) ∧
        ∃ D₀ δ β : ℝ, 1 ≤ D₀ ∧ 0 < δ ∧ 0 < β ∧ ∀ D, D₀ ≤ D → ∀ b : E3 → ℝ,
          S.bnorm b ≤ ENNReal.ofReal β → ∃ Us : E3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Us (Metric.ball 0 1) ∧
            xNorm μ 2 D Us ≤ ENNReal.ofReal δ ∧
            EqOn (S.sol (radAvg 1 fun x => Us x * (Us x * Us x)) b) Us (Metric.ball 0 1) ∧
            AnalyticOnNhd ℝ Us (Metric.ball 0 (1 / 2)) := by
  refine ⟨⟨fun γ Γ C Cγ ρ₀ n R₀ hAF hn hR₀ => ?_, fun γy A n hn h1 h2 z => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨hC, hCγ, hρ, hsym, hy⟩ := hAF
    have hΓ : Completion.ChristoffelDecay Γ C ρ₀ := ⟨hC, hρ, fun y h => (hy y h).2.1,
      fun y h => (hy y h).2.2.2.2.1, fun y h => (hy y h).2.2.2.2.2⟩
    have hLC : Completion.LeviCivita γ Γ ρ₀ :=
      ⟨hsym, fun y h => (hy y h).1, fun y h => (hy y h).2.2.1⟩
    have hR := Completion.radii_of_threshold hR₀
    obtain ⟨w, v, hS, -, hC2, hgeo, huniq⟩ := Completion.geodesic_straightening hΓ hR hn
    have hunit := Completion.straightened_unit_speed hΓ hR hn hCγ hLC
      (fun y h => (hy y h).2.2.2.1) hS
    obtain ⟨hb, -, -, hdw, hdv⟩ := hS
    have hder : ∀ R, R₀ < R → deriv w R = v R := fun R h => (hdw R h).deriv
    refine ⟨w, hC2, fun R hR' => ?_, fun w₁ v₁ hw₁ hv₁ hb₁ hW₁ hV₁ R hR' => ?_,
      fun Q T hQ hspeed hlim => ?_⟩
    · obtain ⟨b1, b2⟩ := hb R hR'.le
      refine ⟨b1, ?_, hgeo R hR', ?_⟩
      · rw [hder R hR']; exact b2
      · rw [hder R hR']; exact hunit R hR'
    · obtain ⟨e1, e2⟩ := huniq w₁ v₁ hw₁ hv₁ hb₁ hW₁ hV₁
      exact ⟨e1 hR', fun hlt => (e2 hR').trans (hder R hlt).symm⟩
    · have hρY : ∀ R, R₀ < R → ρ₀ ≤ ‖R • n + w R‖ := fun R hR' => by
        have hR1 : 1 ≤ R := hR.one_le.trans hR'.le
        have hw := (hb R hR'.le).1
        have hp : R ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
        have hw' : ‖w R‖ ≤ 64 * C := by
          calc ‖w R‖ ≤ 64 * C * R ^ (-(1 / 2 : ℝ)) := hw
            _ ≤ 64 * C * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
            _ = 64 * C := mul_one _
        have hn' : ‖R • n‖ = R := by
          rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have htri : ‖R • n‖ ≤ ‖R • n + w R‖ + ‖w R‖ := by
          simpa using norm_sub_le (R • n + w R) (w R)
        have h1 := hR.delta_le
        have h2 := hR.rho_le
        linarith
      have hY : ∀ R, R₀ < R → HasDerivAt (fun R => R • n + w R) (n + deriv w R) R := fun R h =>
        (((hasDerivAt_id R).smul_const n).add (hdw R h)).congr_deriv (by
          rw [one_smul, hder R h])
      have hP : ∀ R, R₀ < R → HasDerivAt (fun R => n + deriv w R)
          (-Γ (R • n + w R) (n + deriv w R) (n + deriv w R)) R := fun R h => by
        have hev : deriv w =ᶠ[𝓝 R] v :=
          Filter.eventually_of_mem (Ioi_mem_nhds h) fun s hs => hder s hs
        rw [hder R h]
        exact ((hdv R h).congr_of_eventuallyEq hev).const_add n
      exact Completion.gauss_orthogonality hLC (Y := fun R => R • n + w R)
        (P := fun R => n + deriv w R) hρY hY hP hQ hspeed hlim
  · have := Completion.pulledBackMetric_radial_gauge hn h1 h2 z
    rwa [ContinuousLinearMap.bilinearComp_apply] at this
  · refine ⟨Completion.confGamma 1, fun y u v => ?_, ?_,
      fun y hy => Completion.confGamma_ne_zero one_pos hy⟩
    · rw [Completion.confGamma_apply]
      congr 1
      simp only [Completion.psiC]
      ring
    · obtain ⟨hΓ, hLC, hγ, -, -⟩ := Completion.straightening_schwarzschild_witness (E := E3)
      exact ⟨by norm_num, by norm_num, one_pos, hLC.symm, fun y hy => ⟨hLC.diff y hy,
        hΓ.diff y hy, hLC.koszul y hy, hγ y hy, hΓ.bound y hy, hΓ.dbound y hy⟩⟩
  · intro V _ _ _ r C
    refine ⟨fun W F W' hW hE hF hFb hWo x hx => Completion.radial_ode_quad_gain hW hE hF hFb hWo hx,
      fun g W g' g₀ hg hE hWc hWb hg₀ x hx => Completion.euler_quad_gain hg hE hWc hWb hg₀ hx,
      fun M Mf U f ψ hU hUb hΔ hfm hfb hψ hψc hψR =>
        Completion.distributional_laplacian_across_puncture (by simp) hU hUb hΔ hfm hfb hψ hψc hψR,
      fun f f' L hr hf hb => by
        have hp : punct r = Completion.punct r := rfl
        rw [hp] at hf hb ⊢
        convert Completion.lipschitz_extension_punctured_ball
          (by simp : 2 ≤ Module.finrank ℝ E3) hr hf hb,
      fun W₁ W₂ g₁ g₂ W₁' W₂' g₀ Φ κ C₁ C₂ hW hE hc₁ hc₂ hq hg₁ hg₂ hΦ hκ hκ3 =>
        Completion.factored_metric_unique_on_ball (fun y hy => (hW y hy).1)
          (fun y hy => (hW y hy).2)
          (fun y hy => (hE y hy).1) (fun y hy => (hE y hy).2) hc₁ hc₂ (fun y hy => (hq y hy).1)
          (fun y hy => (hq y hy).2) hg₁ hg₂ hΦ hκ hκ3⟩
  · intro μ hμ0 hμ1
    refine ⟨Completion.interior_schauder hμ0 hμ1, fun D a b j c u v hD ha hb hc hu hv => ?_,
      fun S => ?_⟩
    · simp only [xNorm_eq_lib]
      exact ⟨fun hua hvb => Completion.xNorm_mul_le hD ha hb hu hv hua hvb,
        Completion.xNorm_radAvg_le hμ0.le hc hv⟩
    · obtain ⟨D₀, C₂, hD₀, hC₂, hcore⟩ := Completion.nested_ball_fixed_point hμ0 hμ1 (toLibSolver S)
      obtain ⟨D₁, δ, β, h1, h2, h3, h4⟩ :=
        Completion.cubeRad_fixed_point_analytic hμ0 hμ1 (toLibSolver S)
      refine ⟨⟨D₀, C₂, hD₀, hC₂, ?_⟩, D₁, δ, β, h1, h2, h3, ?_⟩
      · simp only [xNorm_eq_lib]
        exact hcore
      · simp only [xNorm_eq_lib]
        exact h4

end StationaryEnds.Challenge
