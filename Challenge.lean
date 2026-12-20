module

public import Mathlib

/-!
# Stationary vacuum ends and their multipole moments: flagship statements

**The problem.** Geroch (1970) and Hansen (1974) attach to a stationary vacuum spacetime two lists
of symmetric trace-free (STF) tensors on `ℝ³`, the mass and current multipole moments `(Mₙ, Jₙ)`,
computed by a covariant recursion at the point `i` added at spatial infinity by a conformal
completion. Which lists occur? Beig–Simon (1981) and Kundu (1981) proved analyticity of the
completion for `M₀ ≠ 0`, Bäckdahl–Herberthson (2006) proved necessity of a convergence condition,
and sufficiency was known for axisymmetric (Bäckdahl 2007) and static (Herberthson 2009) data.
The manuscript *Stationary vacuum ends and their multipole moments* proves (Theorem 1) that the
lists of analytically completable ends are exactly the pairs with `J₀ = 0` and
`|Mₙ| + |Jₙ| ≤ C Lⁿ n!`, with no symmetry and any sign of `M₀`, including `M₀ = 0`. It works at
`i` in radial geodesic gauge: in the inverted coordinates `x = y/|y|²` the compact metric `g`
satisfies `g(0) = I`, `∂g(0) = 0`, `g(x) x = x`, and the compactified Hansen potentials `u_M`,
`u_J` (`Z = |x| u(x)`) are real-analytic.

**The selected statements** (all over the Mathlib-only definitions below):
1. `prescribed_moments_4d_vacuum`: every factorial-class STF pair with `J₀ = 0` is, exactly, the
   list of covariant Geroch–Hansen moments of an analytic radial-gauge chart whose Kelvin lift
   `-V (dt + α)² + V⁻¹ γ` is Ricci-flat, Lorentzian and asymptotically flat, with the paper twist
   sign and ADM mass `M₀`; with a Kerr-moment and a zero-mass orthogonal-dipole realization.
2. `prescribed_moments_nut_obstruction`: for `J₀ ≠ 0` the realized twist form is closed, is `2J₀`
   times the Dirac monopole up to `O(|y|⁻³)`, has flux `→ 8πJ₀`, and has no `C¹` primitive.
3. `factorial_class_iff_analytic_radial_solution`: factorial class ⟺ moments of an analytic
   radial-gauge Einstein–Ernst solution; moments are STF jets; uniqueness with no smallness;
   shift uniqueness up to `df`; vanishing moments ⟺ flat.
4. `quasilinear_elliptic_real_analyticity`: Friedman–Morrey analyticity for diagonal polynomial
   quasilinear elliptic systems on open subsets of `ℝ³`.
5. `smooth_einstein_ernst_moments_factorial`: Müller zum Hagen with the literal coordinate Ricci
   tensor in harmonic coordinates (plus factorial bounds on interior rescaled Taylor jets); flat
   Minkowski and non-flat negative-mass Schwarzschild witnesses.
6. `origin_centering_and_chart_rigidity`: unique origin centering (eq. (1.7)) in every rank,
   `O(3) × {±1}` covariance, linear covariance of the four-dimensional Ricci tensor, chart rigidity.
7. `completion_straightening_and_nested_ball_analyticity`: the Section 7–8 machinery of Theorem 2:
   outgoing geodesic straightening (`eq:straighten`), Lemma 14, interior Schauder estimates and the
   nested-ball contraction (conditional on an abstract parameterized Poisson solution operator with
   the `n = 0` `C^{2,μ}` estimate, `DirichletSchauderB1`, whose boundary trace is not encoded).

**Scope.** The moments are the covariant recursion of eq. (1.5) with the STF projection taken
once, at `i` (`ghMoment`); the library proves that projecting at every step gives the same tensors
(`README.md`). Theorem 2 of the manuscript is not assembled; Theorem 3, Proposition 18 and
Appendix A are documented in `README.md`.
-/

@[expose] public section

namespace StationaryEnds.Challenge

open Finset Filter Topology Set
open scoped Matrix ENNReal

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
  sorry

/-! ## The NUT obstruction for `J₀ ≠ 0` -/

/-- Triple product `⟨y, u × v⟩`; `c ⟨y, u × v⟩ / |y|³` is the Dirac monopole two-form of
charge `c`. -/
noncomputable def triple (y u v : E3) : ℝ :=
  y 0 * (u 1 * v 2 - u 2 * v 1) + y 1 * (u 2 * v 0 - u 0 * v 2) + y 2 * (u 0 * v 1 - u 1 * v 0)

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
            fderiv ℝ α y u v - fderiv ℝ α y v u = twistForm g uM uJ y u v := by
  sorry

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
  sorry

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
  sorry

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

/-- **Müller zum Hagen with the literal Ricci tensor in harmonic coordinates.**
(i) For every open `U`, every smooth solution `(g, gi, Y)` of the literal stationary vacuum system
in harmonic coordinates on `U` (`IsLiteralEinsteinErnst`, no free lower-order polynomial) with `g`
positive definite on `U`: the entries of `g`, `gi` and `Y` are real-analytic on `U`; and if `0 ∈ U`
and the STF Taylor tensors at the interior point `0` of `Y₀`, `Y₁` equal `ρⁿ⁺¹ Mₙ`, `ρⁿ⁺¹ Jₙ` with
`ρ > 0`, then `M` and `J` are of factorial class (interior Cauchy estimates on rescaled physical
potential jets, not Geroch–Hansen moments at spatial infinity `i`). (ii) Flat witness: `γ = gi = I`,
`Y = (0, 0, ½)` (Minkowski space) solves the system on `ℝ³`. (iii) Non-flat witness: for `m > 0`,
the harmonic-coordinate negative-mass Schwarzschild branch (`Z_M = -mR/(R² - m²)`, valid by
`Z_M`-reflection invariance) solves it on `R = |y| > m` with `γ` positive definite there, and
`Ric₀₀(γ) ≠ 0` at `y = (2m, 0, 0)`. -/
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
  sorry

/-! ## The canonical origin, `O(3) × {±1}` covariance and the asymptotic chart -/

/-- The centering condition (1.7) for a shift `v`: `(M' - a v⋆M, J' - a v⋆J) ⟂ (u⋆M, u⋆J)` for all
`u` (`⋆` the STF product). -/
def IsCenteredBy {ℓ : ℕ} (M J : Tensor ℓ) (M' J' : Tensor (1 + ℓ)) (a : ℝ) (v : Tensor 1) : Prop :=
  ∀ u : Tensor 1,
    inner ℝ (stfMul u M) (M' - a • stfMul v M) + inner ℝ (stfMul u J) (J' - a • stfMul v J) = 0

/-- **Canonical origin, `O(3) × {±1}` covariance, Ricci covariance and asymptotic-chart rigidity
(Theorem 1, eq. (1.7); Section 6).** (i) For STF `(M, J) ≠ (0, 0)` of rank `ℓ`: the shift map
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
  sorry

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

/-- **Parameterized Poisson solver hypothesis on `B₁`** (abstract PDE interface, no inhabitant
constructed in Lean): a parameterized solution operator `P(f, b)` of `Δv = f` on `B₁` indexed by a
parameter `b` with functional `bnorm b` (`bnorm 0 = 0`), smooth for smooth `f`, linear in `f` at
`b = 0`, with the `n = 0` `C^{2,μ}` estimate `‖P(f, b)‖_{C^{2,μ}(B₁)} ≤ C₀ (bnorm b + ‖f‖_{C^{0,μ}})`,
`C₀ ≥ 1`. No boundary trace condition `P(f, b)|_{∂B₁} = b` is encoded in this interface, so the
nested-ball theorem yields an interior fixed point solving `ΔU = F(U)` on `B₁`. -/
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

/-- **The analytic machinery of Theorem 2 (Sections 7–8, `thm:completion`).**
(i) Geodesic straightening (`eq:straighten`): for `IsAFConnection γ Γ C Cγ ρ₀`, a unit `n` and
`R₀ ≥ max(1, 2ρ₀, 128C, (384C)²)`, there is `w ∈ C²(R₀, ∞)` with `‖w‖ ≤ 64C R^{-1/2}`,
`‖w'‖ ≤ 64C R^{-3/2}`, `Y(R) = Rn + w(R)` a `γ`-geodesic of unit speed `γ(Y)(Y', Y') = 1`; every
continuous solution `(w₁, v₁)` of `eq:straighten` in that weighted ball equals `(w, w')` on `[R₀, ∞)`;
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
(e) two factored pairs `(Wᵢ, gᵢ)` with `(E - 1)Wᵢ = Φ(gᵢ, Wᵢ)`, both `y ↦ Φ(y, gᵢ y, Wᵢ y)`
continuous on `punct r`, `gᵢ = g₀ + ∫₀¹ t⁻¹ Wᵢ(tx) dt`, `|Wᵢ| ≤ Cᵢ|x|²` and
`|Φ(g₁, W₁) - Φ(g₂, W₂)| ≤ κ(|g₁ - g₂| + |W₁ - W₂|)`, `0 ≤ κ ≤ ⅓`, coincide on `punct r`.
(iii) Section 8 for `0 < μ < 1`: interior Schauder: if `w ∈ C^∞(B(x₀, h))`, `[∂ᵢw]_μ ≤ A`,
`[Δw]_μ ≤ B` there, then on `B(x₀, h/2)`, `[∂ᵢ∂ⱼw]_μ ≤ C(A/h + B)` and
`|∂ᵢ∂ⱼw| ≤ C h^μ (A/h + B)`; in `X_j(D)`, `D > 0`: `‖uv‖_{j,D} ≤ 8·2ʲ a b` when
`‖u‖_{j,D} ≤ a`, `‖v‖_{j,D} ≤ b`, and `‖(E + c)⁻¹ v‖_{j,D} ≤ ‖v‖_{j,D}` (`c ≥ 1`). For every
abstract Poisson operator `DirichletSchauderB1 μ` (parameterized by `b`, without encoding a boundary
trace) there are `D₀ ≥ 1`, `C₂ > 0` such that for `D ≥ D₀`, every `F` preserving `C^∞(B₁)` with
`‖F(U)‖_{0,D} ≤ Kδ³`, `‖F(U) - F(V)‖_{0,D} ≤ Kδ² ‖U - V‖_{2,D}` on the `δ`-ball of `X₂(D)`, and
every `b` with `bnorm b ≤ β`, `C₂(β + Kδ³) ≤ δ`, `C₂Kδ² ≤ ½`, the map `U ↦ P(F(U), b)` has a unique
interior fixed point `U_*` in that ball, solving `ΔU_* = F(U_*)` on `B₁` and real-analytic on
`B_{1/2}`. Witness: `F(U) = (E + 1)⁻¹(U³)` with `K = 192` admits such `δ, β > 0` for every solver. -/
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
  sorry

end StationaryEnds.Challenge
