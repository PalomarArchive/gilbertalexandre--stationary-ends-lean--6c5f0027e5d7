module

public import Mathlib
/-!
# Stationary vacuum ends and their multipole moments

With origin and orthonormal frame marked, analytic compact vacuum ends are classified
by their Geroch–Hansen mass and current tensors. Their image consists of the factorially
bounded STF pairs with vanishing current monopole. The construction includes the
zero-mass case, ADM fluxes on the time slice and examples without axial symmetry.
Without marks, centering at the first occupied rank leaves a rotation of the tensors
when orientation and time orientation are preserved. A bare spacetime isometry is
not assumed to preserve the stationary Killing field.

Theorem 2 starts with physical stationary vacuum data in the exterior. Either of its
decay conditions gives an analytic completion in a smooth cofinal chart. The seven
statements below also isolate the obstruction, elliptic estimates and covariance laws.
-/

@[expose] public section

namespace StationaryEnds.Challenge
open Finset Filter Topology Set
open scoped Matrix ENNReal
set_option maxSynthPendingDepth 6
/-! ## Symmetric trace-free tensors and the factorial class -/
/-- Real covariant rank-`n` tensors on `ℝ³` (`Fin n → Fin 3`) with the Frobenius `L²` norm. -/ abbrev Tensor (n : ℕ) := EuclideanSpace ℝ (Fin n → Fin 3)
/-- Tensor product `(a ⊗ b)_{IJ} = a_I b_J` (first `n` slots belong to `a`). -/ def tprod {n m : ℕ} (a : Tensor n) (b : Tensor m) : Tensor (n + m) :=
  WithLp.toLp 2 (fun i => a (i ∘ Fin.castAdd m) * b (i ∘ Fin.natAdd n))
/-- Symmetry under every slot permutation. -/ def IsSymm {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n → Fin 3), T (i ∘ σ) = T i
/-- Vanishing Euclidean trace over every pair of distinct slots. -/ def IsTraceFree {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (i : Fin n → Fin 3) (p q : Fin n), p ≠ q → ∑ c : Fin 3, T (Function.update (Function.update i p c) q c) = 0
/-- Subspace of symmetric trace-free (STF) rank-`n` tensors. -/ def stf (n : ℕ) : Submodule ℝ (Tensor n) :=
  Submodule.span ℝ {T | IsSymm T ∧ IsTraceFree T}
/-- Orthogonal projection onto the rank-`n` STF subspace. -/ noncomputable def stfProj (n : ℕ) : Tensor n →L[ℝ] Tensor n := (stf n).starProjection
/-- STF product: tensor product followed by orthogonal STF projection. -/
noncomputable def stfMul {n m : ℕ} (a : Tensor n) (b : Tensor m) : Tensor (n + m) := stfProj (n + m) (tprod a b)
/-- Growth bound `|Tₙ| ≤ C Lⁿ n!` of eq. (1.6). -/ def FactorialBound (T : ℕ → ℝ) : Prop := ∃ C L : ℝ, ∀ n, |T n| ≤ C * L ^ n * n.factorial
/-- A tensor sequence whose Frobenius norms satisfy `FactorialBound` (the factorial class). -/
def FactorialClass (T : (n : ℕ) → Tensor n) : Prop := FactorialBound (fun n => ‖T n‖)
/-- `A ∈ Mat₃` acting on rank-`n` tensors, `(A·T)_I = ∑_J (∏ₖ A_{iₖ jₖ}) T_J`. -/
def rotT {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (T : Tensor n) : Tensor n := WithLp.toLp 2 (fun i => ∑ j, (∏ k, A (i k) (j k)) * T j)
/-! ## Coordinate calculus on `ℝⁿ`: derivatives, Taylor tensors and curvature -/
/-- Coordinate derivative `∂ᵢ f(x) = Df(x) eᵢ` on `ℝⁿ` (Fréchet derivative). -/
noncomputable def pd {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin n)
    (f : (Fin n → ℝ) → V) (x : Fin n → ℝ) : V := fderiv ℝ f x (Pi.single i 1)
/-- Taylor tensor `(∂ᵢ₁ ⋯ ∂ᵢₙ f)(0)` at the origin. -/ noncomputable def taylorTensor (n : ℕ) (f : (Fin 3 → ℝ) → ℝ) : Tensor n :=
  WithLp.toLp 2 fun i => iteratedFDeriv ℝ n f 0 fun k => Pi.single (i k) 1
/-- Christoffel symbols `Γᵏᵢⱼ = ½ γᵏˡ (∂ᵢ γₗⱼ + ∂ⱼ γₗᵢ - ∂ₗ γᵢⱼ)` of `γ` with inverse field `γi`. -/
noncomputable def christoffel {n : ℕ} (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (k i j : Fin n) (x : Fin n → ℝ) : ℝ := 1 / 2 * ∑ l, γi x k l *
  (pd i (fun y => γ y l j) x + pd j (fun y => γ y l i) x - pd l (fun y => γ y i j) x)
/-- Riemann tensor `Rᵏₗᵢⱼ = ∂ᵢ Γᵏⱼₗ - ∂ⱼ Γᵏᵢₗ + Γᵏᵢₘ Γᵐⱼₗ - Γᵏⱼₘ Γᵐᵢₗ`. -/
noncomputable def riemann {n : ℕ} (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k l i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  pd i (christoffel g gi k j l) x - pd j (christoffel g gi k i l) x + ∑ m, christoffel g gi k i m x * christoffel g gi m j l x -
    ∑ m, christoffel g gi k j m x * christoffel g gi m i l x
/-- Ricci tensor `Ric_{lj} = Rᵏₗₖⱼ`. -/ noncomputable def ricci {n : ℕ} (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (l j : Fin n)
    (x : Fin n → ℝ) : ℝ := ∑ k, riemann g gi k l k j x
/-- Scalar curvature `R = gˡʲ Ric_{lj}`. -/ noncomputable def scalarCurv {n : ℕ} (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ := ∑ l, ∑ j, gi x l j * ricci g gi l j x
/-- Laplace–Beltrami operator `Δ_γ Y = γⁱʲ (∂ᵢ ∂ⱼ Y - Γᵏᵢⱼ ∂ₖ Y)` (`Y` scalar- or vector-valued). -/
noncomputable def covLap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Y : (Fin 3 → ℝ) → V) (x : Fin 3 → ℝ) : V :=
  ∑ i, ∑ j, γi x i j • (pd i (pd j Y) x - ∑ k, christoffel γ γi k i j x • pd k Y x)
/-! ## Radial-gauge charts and Einstein–Ernst solutions at the added point -/
/-- Squared radius `s = x₀² + x₁² + x₂²`. -/ def sqRadius (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, x i ^ 2
/-- Representation costs of a germ in the weighted algebra of Lemma 5. -/ def germCosts (p : ℕ) (f : (Fin 3 → ℝ) → ℝ) : Set ℝ :=
  {c | ∃ a : (Fin 3 → ℕ) × ℕ → ℝ, HasSum (fun i => let n : ℕ := i.1 0 + i.1 1 + i.1 2 + 2 * i.2
                     |a i| * (((n+1:ℝ)^p) / (n.choose i.2 : ℝ))) c ∧
    ∀ᶠ x in 𝓝 0, HasSum (fun i => a i * ((∏ j, x j ^ i.1 j) * sqRadius x ^ i.2)) (f x)}
/-- Solve the flat Laplacian with vanishing harmonic parts in every degree. -/ def traceInverse (f g : (Fin 3 → ℝ) → ℝ) : Prop :=
  (germCosts 0 f).Nonempty ∧ (germCosts 2 g).Nonempty ∧ (∀ᶠ x in 𝓝 0, ∑ i, pd i (pd i g) x = f x) ∧ ∀ n, stfProj n (taylorTensor n g) = 0
/-- Sharp quotient estimate, attained for the constant unit. -/ def SharpInverse : Prop :=
  (∀ f, (germCosts 0 f).Nonempty → ∃ g, traceInverse f g ∧ ∀ h, traceInverse f h → h =ᶠ[𝓝 0] g) ∧
  (∀ f g, traceInverse f g → sInf (germCosts 2 g) ≤ 3/4 * sInf (germCosts 0 f)) ∧
  (∃ g, traceInverse 1 g ∧ sInf (germCosts 0 1) = 1 ∧ sInf (germCosts 2 g) = 3/4)

/-- Euler derivative `E g = ∑ₐ xₐ ∂ₐ g` of a matrix field. -/ noncomputable def eulerM (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := ∑ a, x a • Matrix.of fun i j => pd a (fun y => g y i j) x
/-- Radial operator `𝒦_g(D) = sD + (xᵀDx) g - x (Dx)ᵀ - (Dx) xᵀ - ½ tr(g⁻¹D) (s g - x xᵀ)`. -/
noncomputable def radialK (x : Fin 3 → ℝ) (g D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  sqRadius x • D + (x ⬝ᵥ (D *ᵥ x)) • g - Matrix.vecMulVec x (D *ᵥ x) - Matrix.vecMulVec (D *ᵥ x) x -
      (1 / 2 * (g⁻¹ * D).trace) • (sqRadius x • g - Matrix.vecMulVec x x)
/-- Ernst density `p = u_M² + u_J²`. -/ def ernstP (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := uM x ^ 2 + uJ x ^ 2
/-- `Π = (p + E p) / (1 + 4 s p)` (the denominator is `≥ 1`). -/ noncomputable def ernstPi (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (ernstP uM uJ x + ∑ a, x a * pd a (ernstP uM uJ) x) / (1 + 4 * sqRadius x * ernstP uM uJ x)
/-- `H = du_M du_Mᵀ + du_J du_Jᵀ - 4 s (1 + 4 s p)⁻¹ v vᵀ` with `v = ½ dp`. -/
noncomputable def ernstH (uM uJ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (fun a => pd a uM x) (fun a => pd a uM x) + Matrix.vecMulVec (fun a => pd a uJ x) (fun a => pd a uJ x) -
    (4 * sqRadius x / (1 + 4 * sqRadius x * ernstP uM uJ x)) •
      Matrix.vecMulVec (fun a => pd a (ernstP uM uJ) x / 2) (fun a => pd a (ernstP uM uJ) x / 2)
/-- **Analytic radial-gauge chart** on the open cube `B_r = Metric.ball 0 r = {max |xᵢ| < r}` of
`Fin 3 → ℝ` (sup norm): `u_M`, `u_J` and the entries of `g` are real-analytic on `B_r`;
`g(0) = I`, `∂g(0) = 0`; on `B_r`, `g(x)` is symmetric and invertible with `g(x) x = x`. -/
def IsRadialChart (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) : Prop :=
  AnalyticOnNhd ℝ uM (Metric.ball 0 r) ∧ AnalyticOnNhd ℝ uJ (Metric.ball 0 r) ∧
  (∀ i j, AnalyticOnNhd ℝ (fun y => g y i j) (Metric.ball 0 r)) ∧ g 0 = 1 ∧ (∀ a i j, pd a (fun y => g y i j) 0 = 0) ∧
  ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, (g x)ᵀ = g x ∧ IsUnit (g x) ∧ g x *ᵥ x = x
/-- **Analytic radial-gauge Einstein–Ernst solution** on `B_r` (Proposition 11): an `IsRadialChart` on which, with `W = E
g`, the radial metric equation `(E - 1) W = -2 (Π (s g - x xᵀ) + 2 s 𝒦_g(H)) + ½ W g⁻¹ W` and both Ernst equations `s Δ_g
u = (4 s (Π + s tr(g⁻¹ H)) - ½ tr(g⁻¹ W)) u` (`u = u_M, u_J`) hold. -/
def IsRadialSolution (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) : Prop :=
  IsRadialChart r g uM uJ ∧ ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, eulerM (eulerM g) x - eulerM g x =
      -(2 : ℝ) • (ernstPi uM uJ x • (sqRadius x • g x - Matrix.vecMulVec x x) + (2 : ℝ) • (sqRadius x • radialK x (g x) (ernstH uM uJ x))) +
      (1 / 2 : ℝ) • (eulerM g x * (g x)⁻¹ * eulerM g x) ∧
    ∀ u ∈ [uM, uJ], sqRadius x * covLap g (fun y => (g y)⁻¹) u x =
      (4 * sqRadius x * (ernstPi uM uJ x + sqRadius x * ((g x)⁻¹ * ernstH uM uJ x).trace) - 1 / 2 * ((g x)⁻¹ * eulerM g x).trace) * u x
/-! ## The covariant Geroch–Hansen recursion (eq. (1.5)) -/
/-- Covariant rank-`m` tensor fields on `ℝ³`, by components `Q_{i₁…iₘ}(x)`. -/ abbrev TField (m : ℕ) := (Fin m → Fin 3) → (Fin 3 → ℝ) → ℝ
/-- Covariant derivative, new slot first: `(∇Q)_{a i₁…iₘ} = ∂ₐ Q_{i…} - ∑ₚ Γᵏ_{a iₚ} Q_{i…k…}`. -/
noncomputable def covDeriv (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {m : ℕ} (Q : TField m) : TField (m + 1) :=
  fun i x => pd (i 0) (Q (Fin.tail i)) x - ∑ p : Fin m, ∑ k, christoffel g gi k (i 0) (Fin.tail i p) x * Q (Function.update (Fin.tail i) p k) x
/-- Trace-free Ricci tensor `S = Ric - ⅓ R g`. -/ noncomputable def tfRicci (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3)
    (x : Fin 3 → ℝ) : ℝ := ricci g gi a b x - (1 / 3) * scalarCurv g gi x * g x a b
/-- `(S ⊗ Q)_{a b i₁…iₘ} = S_{ab} Q_{i₁…iₘ}`. -/ noncomputable def ricciMul (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) {m : ℕ} (Q : TField m) :
    TField (m + 2) :=
  fun i x => tfRicci g gi (i 0) (i 1) x * Q (Fin.tail (Fin.tail i)) x
/-- Geroch–Hansen coefficient `aₙ = ½ n (2n - 1)`. -/ noncomputable def ghCoef (n : ℕ) : ℝ := n * (2 * n - 1) / 2
/-- Eq. (1.5): `P₀ = φ`, `P₁ = ∇P₀`, `P_{n+1} = ∇P_n - aₙ S ⊗ P_{n-1}` (unprojected). -/
noncomputable def ghTensor (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (φ : (Fin 3 → ℝ) → ℝ) : (n : ℕ) → TField n
  | 0 => fun _ => φ
  | 1 => covDeriv g gi (fun _ => φ)
  | n + 2 => fun i x => covDeriv g gi (ghTensor g gi φ (n + 1)) i x - ghCoef (n + 1) * ricciMul g gi (ghTensor g gi φ n) i x
/-- **Geroch–Hansen moment** `STF P_n(0)` of `φ` at the added point `i = 0`. -/
noncomputable def ghMoment (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (φ : (Fin 3 → ℝ) → ℝ) (n : ℕ) : Tensor n :=
  stfProj n (WithLp.toLp 2 fun i => ghTensor g gi φ n i 0)
/-! ## Kelvin inversion and the stationary four-dimensional lift -/
/-- Euclidean `ℝ³`, the physical exterior coordinates `y` with `‖y‖ = |y|`. -/ abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Coordinate derivative `∂ᵢ f(x) = Df(x) eᵢ` on Euclidean `ℝ³`. -/ noncomputable def dd (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
/-- Euclidean radius `|y| = √(y ⬝ y)` on coordinate space `Fin 3 → ℝ`. -/ noncomputable def eucR (y : Fin 3 → ℝ) : ℝ := √(y ⬝ᵥ y)
/-- Spatial part `y` of a spacetime point `p = (t, y) ∈ ℝ⁴`. -/ def spat (p : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => p i.succ
/-- Kelvin inversion `x = y / |y|²` from the exterior to the compact side. -/ noncomputable def kelvin (y : Fin 3 → ℝ) : Fin 3 → ℝ := (y ⬝ᵥ y)⁻¹ • y
/-- Reflection `Σ = I - 2 y yᵀ / |y|²` (orthogonal part of the Jacobian of `kelvin`). -/
noncomputable def reflMat (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 - (2 * (y ⬝ᵥ y)⁻¹) • Matrix.vecMulVec y y
/-- Physical spatial metric `γ(y) = Σ g(x) Σ`, the pullback of `|x|⁻⁴ g(x)` by the inversion. -/
noncomputable def kelvinMetric (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := reflMat y * g (kelvin y) * reflMat y
/-- Physical Hansen potential `Z(y) = |x| u(x)` at `x = y / |y|²`, `|x| = √(∑ xᵢ²)`. -/
noncomputable def hansenZ (u : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ := √(sqRadius (kelvin y)) * u (kelvin y)
/-- Norm of the Killing field `V = (2 (χ + Z_M))⁻¹`, `χ = √(¼ + Z_M² + Z_J²)` (`χ + Z_M > 0`). -/
noncomputable def lapse (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ := (2 * (√(1 / 4 + hansenZ uM y ^ 2 + hansenZ uJ y ^ 2) + hansenZ uM y))⁻¹
/-- Twist potential `ω = 2 V Z_J`. -/ noncomputable def twistPot (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  2 * lapse uM uJ y * hansenZ uJ y
/-- Stationary metric `-V (dt + α)² + V⁻¹ γ` in coordinates `(t, y)`. -/
noncomputable def stationaryMetric (V : ℝ) (α : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := -V • Matrix.vecMulVec (Matrix.vecCons 1 α) (Matrix.vecCons 1 α) +
  V⁻¹ • Matrix.of (Matrix.vecCons 0 fun i => Matrix.vecCons 0 (γ i))
/-- The lifted end `g₄(t, y) = -V (dt + α)² + V⁻¹ γ` built from the compact data `(g, u_M, u_J)` and
a shift one-form `α` on Euclidean `ℝ³` (components `αᵢ(y) = α(y) eᵢ`); independent of `t`. -/
noncomputable def endMetric (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ)
    (α : E3 → E3 →L[ℝ] ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  stationaryMetric (lapse uM uJ (spat p)) (fun i => α (WithLp.toLp 2 (spat p)) (EuclideanSpace.single i 1)) (kelvinMetric g (spat p))
/-- Minkowski metric `η = diag(-1, 1, 1, 1)`. -/ def minkowski : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]
/-- Symmetric of signature `(-, +, +, +)`: a timelike vector and a positive-definite 3-subspace. -/
def IsLorentzian (g : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  gᵀ = g ∧ (∃ t : Fin 4 → ℝ, t ⬝ᵥ (g *ᵥ t) < 0) ∧ ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), ∀ u, u ≠ 0 → 0 < L u ⬝ᵥ (g *ᵥ L u)
/-- Levi-Civita symbol `ε_{ijk} = (j - i)(k - i)(k - j)/2` on `{0, 1, 2}`. -/ noncomputable def levi (i j k : Fin 3) : ℝ :=
  (((j : ℕ) : ℝ) - (i : ℕ)) * (((k : ℕ) : ℝ) - (i : ℕ)) * (((k : ℕ) : ℝ) - (j : ℕ)) / 2
/-- Paper twist two-form `F = -V⁻² ⋆_γ dω`: `F_{ij} = -√(det γ) V⁻² ∑ₖₗ ε_{ijk} (γ⁻¹)ₖₗ ∂ₗ ω`. -/
noncomputable def twistComp (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  -(√((kelvinMetric g y).det) * (lapse uM uJ y ^ 2)⁻¹ * ∑ k, ∑ l, levi i j k * (kelvinMetric g y)⁻¹ k l * pd l (twistPot uM uJ) y)
/-- The twist two-form on Euclidean `ℝ³`: `F(y)(u, v) = ∑ᵢⱼ F_{ij}(y) uᵢ vⱼ`. -/
noncomputable def twistForm (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) (y u v : E3) : ℝ :=
  ∑ i, ∑ j, twistComp g uM uJ (WithLp.ofLp y) i j * (u i * v j)
/-- Rest-space metric deviation `h_{ij} = V⁻¹ γ_{ij} - (1 + 2m/|y|) δ_{ij}`. -/
noncomputable def restDev (m : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) (i j : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  (lapse uM uJ y)⁻¹ * kelvinMetric g y i j - (1 + 2 * m / eucR y) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
/-- Polar parametrization `σ(R, θ, φ)` of the sphere of radius `R`. -/ noncomputable def sph (R θ φ : ℝ) : E3 := WithLp.toLp 2
  ![R * (Real.sin θ * Real.cos φ), R * (Real.sin θ * Real.sin φ), R * Real.cos θ]
/-- `∂_θ σ`. -/ noncomputable def sphT (R θ φ : ℝ) : E3 := WithLp.toLp 2
  ![R * (Real.cos θ * Real.cos φ), R * (Real.cos θ * Real.sin φ), R * -Real.sin θ]
/-- `∂_φ σ`. -/ noncomputable def sphP (R θ φ : ℝ) : E3 := WithLp.toLp 2
  ![R * (Real.sin θ * -Real.sin φ), R * (Real.sin θ * Real.cos φ), 0]
def SphereIntegrable (u : E3 → ℝ) (R : ℝ) : Prop :=
  (∀ θ, IntervalIntegrable (fun φ => u (sph R θ φ) * (R ^ 2 * Real.sin θ))
    MeasureTheory.volume 0 (2 * Real.pi)) ∧
  IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), u (sph R θ φ) * (R ^ 2 * Real.sin θ)) MeasureTheory.volume 0 Real.pi
noncomputable def admDensity (k : Fin 3 → Fin 3 → E3 → ℝ) (y : E3) : ℝ := ∑ i, ∑ j, (dd j (k i j) y - dd i (k j j) y) * (y i / ‖y‖)
/-- ADM flux `(16π)⁻¹ ∫_{|y|=R} ∑ᵢⱼ (∂ⱼ k_{ij} - ∂ᵢ k_{jj}) yᵢ/|y| dA`, `dA = R² sin θ dθ dφ`. -/
noncomputable def admFlux (k : Fin 3 → Fin 3 → E3 → ℝ) (R : ℝ) : ℝ :=
  1 / (16 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), admDensity k (sph R θ φ) * (R ^ 2 * Real.sin θ)
open scoped ContDiff in
/-- Uniform decay at every Cartesian derivative order on the exterior. -/
def Falloff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℕ) (f : E3 → F) : Prop :=
  (∀ᶠ y in comap (fun z : E3 => ‖z‖) atTop, ContDiffAt ℝ ∞ f y) ∧
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in comap (fun z : E3 => ‖z‖) atTop, ‖iteratedFDeriv ℝ n f y‖ ≤ C / ‖y‖ ^ (p + n)
/-- Intrinsic length distance on a closed exterior, using C¹ paths. -/
noncomputable def exteriorDistance (q : E3 → Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ) (x y : E3) : ℝ≥0∞ :=
  ⨅ c : ℝ → E3, ⨅ _ : ContDiff ℝ 1 c ∧ c 0 = x ∧ c 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, R ≤ ‖c s‖, ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal
      √(WithLp.ofLp (deriv c s) ⬝ᵥ (q (c s) *ᵥ WithLp.ofLp (deriv c s)))
/-- Finite intrinsic distance diverges along every escape to infinity. -/ def CompleteTowardInfinity (q : E3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : E3, R ≤ ‖x‖ → (∀ y : E3, R ≤ ‖y‖ → exteriorDistance q R x y < ⊤) ∧
    Tendsto (exteriorDistance q R x) (comap (fun z : E3 => ‖z‖) atTop) (𝓝 ⊤)
abbrev SpaceTime := (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
noncomputable def event (t : ℝ) (y : E3) : Fin 4 → ℝ := Fin.cons t (WithLp.ofLp y)
/-- The induced metric on the actual constant-time section. -/ noncomputable def slice (g : SpaceTime) (t : ℝ) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (g (event t y)).submatrix Fin.succ Fin.succ
/-- Second fundamental form using the future unit normal covector −dt/√(−g⁰⁰). -/
noncomputable def second (g : SpaceTime) (t : ℝ) (i j : Fin 3) (y : E3) : ℝ :=
  -christoffel g (fun p => (g p)⁻¹) 0 i.succ j.succ (event t y) / √(-(g (event t y))⁻¹ 0 0)
noncomputable def traceReversed (g : SpaceTime) (t : ℝ) (i j : Fin 3) (y : E3) : ℝ :=
  second g t i j y - (∑ a, ∑ b, (slice g t y)⁻¹ a b * second g t a b y) * slice g t y i j
noncomputable def momentumDensity (g : SpaceTime) (t : ℝ) (i : Fin 3) (y : E3) : ℝ := ∑ j, traceReversed g t i j y * (y j / ‖y‖)
/-- Cartesian components of the ADM momentum flux on the coordinate sphere. -/
noncomputable def momentum (g : SpaceTime) (t : ℝ) (i : Fin 3) (R : ℝ) : ℝ :=
  1 / (8 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), momentumDensity g t i (sph R θ φ) * (R ^ 2 * Real.sin θ)
/-- Each time slice is eventually spacelike, complete toward infinity, with momentum (m, 0, 0, 0). -/ def SliceCharges (m : ℝ) (g : SpaceTime) : Prop :=
  (∀ t, (∀ᶠ y in comap (fun z : E3 => ‖z‖) atTop, (slice g t y).PosDef ∧ (g (event t y))⁻¹ 0 0 < 0) ∧
    CompleteTowardInfinity (slice g t) ∧ (∀ i j, Falloff 2 (fun y => slice g t y i j -
      (1 + 2 * m / ‖y‖) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ∧ Falloff 3 (second g t i j)) ∧
    Tendsto (admFlux fun i j y => slice g t y i j) atTop (𝓝 m) ∧ ∀ i, Tendsto (momentum g t i) atTop (𝓝 0)) ∧
  ∀ t, (∀ᶠ R in atTop, SphereIntegrable (admDensity fun i j y => slice g t y i j) R) ∧ ∀ i, ∀ᶠ R in atTop, SphereIntegrable (momentumDensity g t i) R
/-- The metric and inverse have C³ components and the Ricci tensor vanishes. The stationary fields give the monopole m and
a shift of order |y|⁻². Both the rest metric and the induced slices are complete toward infinity. The two ADM energy fluxes
tend to m, the slice momentum tends to zero and the second fundamental form is O(|y|⁻³), with derivative bounds. -/
def IsVacuumEnd (m : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ) (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ) : Prop :=
  0 < Rext ∧ 0 ≤ K ∧ ContDiffOn ℝ 3 α {y | Rext < ‖y‖} ∧ (∀ p : Fin 4 → ℝ, Rext < eucR (spat p) →
    (∀ μ ν, ContDiffAt ℝ 3 (fun q => endMetric g uM uJ α q μ ν) p ∧ ContDiffAt ℝ 3 (fun q => (endMetric g uM uJ α q)⁻¹ μ ν) p) ∧
    (∀ μ ν, ricci (endMetric g uM uJ α) (fun q => (endMetric g uM uJ α q)⁻¹) μ ν p = 0) ∧
    IsLorentzian (endMetric g uM uJ α p) ∧ (endMetric g uM uJ α p).det < 0 ∧ 0 < lapse uM uJ (spat p) ∧ (kelvinMetric g (spat p)).PosDef ∧
    ∀ μ ν, |endMetric g uM uJ α p μ ν - minkowski μ ν| ≤ K / eucR (spat p)) ∧
  (∀ y : E3, Rext < ‖y‖ → (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = twistForm g uM uJ y u v) ∧ α y y = 0 ∧ ‖α y‖ ≤ K / ‖y‖ ^ 2) ∧
  Tendsto (fun y => eucR y * hansenZ uM y) (comap eucR atTop) (𝓝 m) ∧
  (∀ y : Fin 3 → ℝ, Rext < eucR y → ∀ i j, ContDiffAt ℝ 1 (restDev m g uM uJ i j) y ∧
    |restDev m g uM uJ i j y| ≤ K / eucR y ^ 2 ∧ ‖fderiv ℝ (restDev m g uM uJ i j) y‖ ≤ K / eucR y ^ 3) ∧
  Tendsto (admFlux fun i j y => (lapse uM uJ (WithLp.ofLp y))⁻¹ * kelvinMetric g (WithLp.ofLp y) i j) atTop (𝓝 m) ∧
  Falloff 2 α ∧ CompleteTowardInfinity (fun y => Matrix.of fun i j => (lapse uM uJ (WithLp.ofLp y))⁻¹ * kelvinMetric g (WithLp.ofLp y) i j) ∧
  (∀ᶠ R in atTop, SphereIntegrable (admDensity fun i j y => (lapse uM uJ (WithLp.ofLp y))⁻¹ * kelvinMetric g (WithLp.ofLp y) i j) R) ∧
  SliceCharges m (endMetric g uM uJ α) ∧ (∀ᶠ y in comap eucR atTop, kelvinMetric g y *ᵥ ((eucR y)⁻¹ • y) = (eucR y)⁻¹ • y) ∧
  (∀ i j, Falloff 2 (fun y => kelvinMetric g (WithLp.ofLp y) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) ∧
  Falloff 2 (fun y => lapse uM uJ (WithLp.ofLp y) - (1 - 2 * m / ‖y‖)) ∧
  Falloff 3 (fun y => twistPot uM uJ (WithLp.ofLp y) - 2 * fderiv ℝ uJ 0 (WithLp.ofLp y) / ‖y‖ ^ 3) ∧
  Falloff 1 (fun y => hansenZ uM (WithLp.ofLp y)) ∧ Falloff 2 (fun y => hansenZ uJ (WithLp.ofLp y)) ∧
  Tendsto (lapse uM uJ) (comap eucR atTop) (𝓝 1) ∧ Tendsto (twistPot uM uJ) (comap eucR atTop) (𝓝 0)
/-! ## Kerr and zero-mass dipole moment lists -/
/-- Axial STF tensor `STF(e₂^{⊗n})`. -/ noncomputable def axialSTF (n : ℕ) : Tensor n :=
  stfProj n (WithLp.toLp 2 fun i => if i = fun _ => 2 then 1 else 0)
/-- Kerr moments `Mₙ + i Jₙ = m (2n - 1)!! (i a)ⁿ STF(e₂^{⊗n})` (with `(-1)!! = 1`). -/ noncomputable def kerrMJ (m a : ℝ) (n : ℕ) : ℂ :=
  m * ((2 * n - 1).doubleFactorial : ℂ) * (Complex.I * a) ^ n
/-- Kerr mass moments `Re(…) STF(e₂^{⊗n})`. -/ noncomputable def kerrM (m a : ℝ) (n : ℕ) : Tensor n := (kerrMJ m a n).re • axialSTF n
/-- Kerr current moments `Im(…) STF(e₂^{⊗n})`. -/ noncomputable def kerrJ (m a : ℝ) (n : ℕ) : Tensor n := (kerrMJ m a n).im • axialSTF n
/-- The list with the dipole `v` in rank `1` and zero in every other rank. -/ def dipole (v : Fin 3 → ℝ) : (n : ℕ) → Tensor n
  | 1 => WithLp.toLp 2 fun i => v (i 0)
  | _ => 0
/-! ## Marked product isometries in physical and compact coordinates -/
open scoped ContDiff
abbrev X₃ := Fin 3 → ℝ
abbrev X₄ := Fin 4 → ℝ
noncomputable def outer := comap (fun p : X₄ => eucR (spat p)) atTop
noncomputable def innerEnd := comap spat (𝓝[≠] (0 : X₃))
structure ProductMap (T U : Filter X₄) (g h : X₄ → Matrix (Fin 4) (Fin 4) ℝ)
    (Φ Ψ : X₄ → X₄) : Prop where
  sends : Tendsto Φ T U
  returns : Tendsto Ψ U T
  left : Ψ ∘ Φ =ᶠ[T] id
  right : Φ ∘ Ψ =ᶠ[U] id
  smooth : ∀ᶠ p in T, ContDiffAt ℝ ∞ Φ p
  inv : ∀ᶠ p in U, ContDiffAt ℝ ∞ Ψ p
  time : ∀ᶠ p in T, fderiv ℝ Φ p (Pi.single 0 1) = Pi.single 0 1
  metric : ∀ᶠ p in T, let D := Matrix.of fun i a => pd a (fun z => Φ z i) p
                      Dᵀ * h (Φ p) * D = g p

structure MarkedEnd where
  r : ℝ
  hr : 0 < r
  g : X₃ → Matrix (Fin 3) (Fin 3) ℝ
  M : X₃ → ℝ
  J : X₃ → ℝ
  sol : IsRadialSolution r g M J
  R : ℝ
  hR : 0 < R
  α : E3 → E3 →L[ℝ] ℝ
  smooth : ContDiffOn ℝ ∞ α {y | R < ‖y‖}
  curl : ∀ y : E3, R < ‖y‖ → ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = twistForm g M J y u v
noncomputable def MarkedEnd.metric (A : MarkedEnd) := endMetric A.g A.M A.J A.α
noncomputable def MarkedEnd.moments (A : MarkedEnd) := (ghMoment A.g (fun x => (A.g x)⁻¹) A.M, ghMoment A.g (fun x => (A.g x)⁻¹) A.J)
def MarkedEnd.Equivalent (A B : MarkedEnd) : Prop :=
  ∃ Φ Ψ, ProductMap outer outer A.metric B.metric Φ Ψ ∧
    let σ := fun x : E3 => (‖x‖ ^ 2)⁻¹ • x; let F := fun x : E3 => WithLp.toLp 2 (spat (Φ (Fin.cons 0 (WithLp.ofLp x))))
    (∃ κ : X₃ → ℝ, κ 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) κ 0 0 ∧
      ∀ᶠ x in comap (fun y : E3 => ‖y‖) atTop, (‖F x‖ ^ 2)⁻¹ = Real.exp (κ (kelvin (WithLp.ofLp x))) * (‖x‖ ^ 2)⁻¹) ∧
    HasFDerivAt (fun x => if x = 0 then 0 else σ (F (σ x))) (ContinuousLinearMap.id ℝ E3) 0
/-- Independent spacetime fields, analytic completion, and an oriented orthonormal frame. -/
structure CompletedEnd where
  V : X₃ → ℝ
  W : X₃ → ℝ
  γ : X₃ → Matrix (Fin 3) (Fin 3) ℝ
  α : X₃ → X₃
  Ω : X₃ → ℝ
  g : X₃ → Matrix (Fin 3) (Fin 3) ℝ
  M : X₃ → ℝ
  J : X₃ → ℝ
  axes : Matrix (Fin 3) (Fin 3) ℝ
noncomputable def CompletedEnd.metric (A : CompletedEnd) (p : X₄) := stationaryMetric (A.V (spat p)) (A.α (spat p)) (A.γ (spat p))
/-- Contract the coordinate tensor with the chosen frame before Euclidean STF projection. -/
noncomputable def CompletedEnd.moments (A : CompletedEnd) :=
  let list := fun (φ : X₃ → ℝ) (n : ℕ) => stfProj n (rotT A.axesᵀ
    (WithLp.toLp 2 fun i => ghTensor A.g (fun x => (A.g x)⁻¹) φ n i 0))
  (list A.M, list A.J)
def CompletedEnd.Valid (A : CompletedEnd) : Prop :=
  (∀ i j, AnalyticAt ℝ (fun x => A.g x i j) 0) ∧ (∀ᶠ x in 𝓝 (0 : X₃), (A.g x)ᵀ = A.g x) ∧
  (A.g 0).PosDef ∧ A.axesᵀ * A.g 0 * A.axes = 1 ∧ 0 < A.axes.det ∧ AnalyticAt ℝ A.Ω 0 ∧ A.Ω 0 = 0 ∧ (∀ i, pd i A.Ω 0 = 0) ∧
  (∀ i j, pd i (pd j A.Ω) 0 = 2 * A.g 0 i j) ∧ AnalyticAt ℝ A.M 0 ∧ AnalyticAt ℝ A.J 0 ∧
  ∀ᶠ x in 𝓝[≠] (0 : X₃), 0 < A.Ω x ∧ 0 < A.V x ∧ A.g x = A.Ω x ^ 2 • A.γ x ∧
    √(A.Ω x) * A.M x = (1 - A.V x ^ 2 - A.W x ^ 2) / (4 * A.V x) ∧ √(A.Ω x) * A.J x = A.W x / (2 * A.V x) ∧ ContDiffAt ℝ ∞ A.α x ∧
    (∀ i j, pd i (fun y => A.α y j) x - pd j (fun y => A.α y i) x = √((A.γ x).det) * (A.V x ^ 2)⁻¹ * ∑ k, ∑ l, levi i j k * (A.γ x)⁻¹ k l * pd l A.W x) ∧
    ∀ i j, ricci A.metric (fun p => (A.metric p)⁻¹) i j (Fin.cons 0 x) = 0
def CompletedEnd.Equivalent (A B : CompletedEnd) : Prop :=
  ∃ Φ Ψ, ProductMap innerEnd innerEnd A.metric B.metric Φ Ψ ∧
    let F := Function.update (fun x => spat (Φ (Fin.cons 0 x))) 0 0
    DifferentiableAt ℝ F 0 ∧ (Matrix.of fun i j => pd j (fun y => F y i) 0) * A.axes = B.axes ∧
    ∃ κ : X₃ → ℝ, κ 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) κ 0 0 ∧ ∀ᶠ x in 𝓝[≠] 0, B.Ω (F x) = Real.exp (κ x) * A.Ω x
def RegularTail (T : Filter X₄) (G : SpaceTime) : Prop :=
  ∀ᶠ p in T, ∀ i j, ContDiffAt ℝ 3 (fun z => G z i j) p ∧ ContDiffAt ℝ 3 (fun z => (G z)⁻¹ i j) p
def MarkedClassification : Prop :=
  (∀ A : MarkedEnd, RegularTail outer A.metric) ∧
  (∀ A : CompletedEnd, A.Valid → RegularTail innerEnd A.metric) ∧ (∀ A : MarkedEnd, (∀ᶠ p in outer, ∀ i j k l,
    riemann A.metric (fun z => (A.metric z)⁻¹) i j k l p = 0) ↔ A.moments = 0) ∧
  (∀ A : MarkedEnd, ∃ S > 0, ∀ p, S < eucR (spat p) → (∀ i j, ricci A.metric (fun q => (A.metric q)⁻¹) i j p = 0) ∧
    IsLorentzian (A.metric p) ∧ (A.metric p).det < 0 ∧ A.metric p 0 0 < 0 ∧ (kelvinMetric A.g (spat p)).PosDef) ∧
  (∀ A B : MarkedEnd, A.Equivalent B ↔ A.moments = B.moments) ∧ (∀ M J : (n : ℕ) → Tensor n, (∃ A : MarkedEnd, A.moments = (M,J)) ↔
    (∀ n, M n ∈ stf n) ∧ (∀ n, J n ∈ stf n) ∧ FactorialClass M ∧ FactorialClass J ∧ J 0 = 0) ∧
  (∀ A : CompletedEnd, A.Valid → Tendsto A.V (𝓝[≠] 0) (𝓝 1) ∧ Tendsto A.W (𝓝[≠] 0) (𝓝 0) ∧
    (∀ᶠ p in innerEnd, IsLorentzian (A.metric p) ∧ (A.metric p).det < 0) ∧
    ((∀ᶠ p in innerEnd, ∀ i j k l, riemann A.metric (fun z => (A.metric z)⁻¹) i j k l p = 0) ↔ A.moments = 0)) ∧
  (∀ A : CompletedEnd, A.Valid → ∃ B : MarkedEnd, B.moments = A.moments ∧ ∃ Φ Ψ, ProductMap innerEnd outer A.metric B.metric Φ Ψ) ∧
  (∀ A B : CompletedEnd, A.Valid → B.Valid → (A.Equivalent B ↔ A.moments = B.moments)) ∧
  ∀ M J : (n : ℕ) → Tensor n, (∃ A : CompletedEnd, A.Valid ∧ A.moments = (M,J)) ↔
    (∀ n, M n ∈ stf n) ∧ (∀ n, J n ∈ stf n) ∧ FactorialClass M ∧ FactorialClass J ∧ J 0 = 0
/-- The first occupied rank of the two sequences. -/ def CompletedEnd.First (A : CompletedEnd) (n : ℕ) : Prop :=
  let (M,J) := A.moments
  (M n ≠ 0 ∨ J n ≠ 0) ∧ ∀ k < n, M k = 0 ∧ J k = 0
def CompletedEnd.Centered (A : CompletedEnd) : Prop :=
  let (M,J) := A.moments
  ∀ n, A.First n → ∀ a, ∑ I : Fin n → Fin 3, (M n I * M (n+1) (Fin.cons a I) + J n I * J (n+1) (Fin.cons a I)) = 0
def CompletedEnd.Isometry (A B : CompletedEnd) (Φ Ψ : X₄ → X₄) : Prop :=
  Tendsto Φ innerEnd innerEnd ∧ Tendsto Ψ innerEnd innerEnd ∧
  Ψ ∘ Φ =ᶠ[innerEnd] id ∧ Φ ∘ Ψ =ᶠ[innerEnd] id ∧ (∀ᶠ p in innerEnd, ContDiffAt ℝ ∞ Φ p) ∧ (∀ᶠ p in innerEnd, ContDiffAt ℝ ∞ Ψ p) ∧
  ∀ᶠ p in innerEnd, let D := Matrix.of fun i a => pd a (fun z => Φ z i) p
                    Dᵀ * B.metric (Φ p) * D = A.metric p
def CompletedEnd.Unmarked (A B : CompletedEnd) : Prop :=
  ∃ Φ Ψ, A.Isometry B Φ Ψ ∧ (∀ᶠ p in innerEnd, 0 < (Matrix.of fun i a => pd a (fun z => Φ z i) p).det) ∧
    ∀ᶠ p in innerEnd, let K : X₄ := Pi.single 0 1
                      fderiv ℝ Φ p K ⬝ᵥ (B.metric (Φ p) *ᵥ K) < 0
def CompletedEnd.Center (A : CompletedEnd) (v : X₃) : Prop :=
  ∃ B : CompletedEnd, B.Valid ∧ B.Centered ∧ ∃ Φ Ψ, A.Isometry B Φ Ψ ∧ ∃ σ : X₃ → ℝ, σ 0 = 0 ∧ DifferentiableAt ℝ σ 0 ∧ (∀ i, pd i σ 0 = v i) ∧
      ∀ᶠ x in 𝓝[≠] 0, B.Ω (spat (Φ (Fin.cons 0 x))) = Real.exp (σ x) * A.Ω x
def CenteredClassification : Prop :=
  (∀ A : CompletedEnd, A.Valid → A.moments ≠ 0 → ∃! v, A.Center v) ∧
  (∀ A B : CompletedEnd, A.Valid → B.Valid → ∀ Φ Ψ, A.Isometry B Φ Ψ → ∀ n, A.First n ↔ B.First n) ∧
  (∀ A : CompletedEnd, A.Valid → ∃ B : CompletedEnd, B.Valid ∧ A.Unmarked B ∧ B.Centered) ∧
  ∀ A B : CompletedEnd, A.Valid → B.Valid → A.Centered → B.Centered → (A.Unmarked B ↔ ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 ∧ O.det = 1 ∧
      ∀ n, A.moments.1 n = rotT Oᵀ (B.moments.1 n) ∧ A.moments.2 n = rotT Oᵀ (B.moments.2 n)) ∧
    ((∃ Φ Ψ, A.Isometry B Φ Ψ) ↔ ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ),
      Oᵀ * O = 1 ∧ (ε = 1 ∨ ε = -1) ∧ ∀ n, A.moments.1 n = rotT Oᵀ (B.moments.1 n) ∧ A.moments.2 n = (ε * O.det) • rotT Oᵀ (B.moments.2 n))
/-- Canonical spin and trace-free Ricci derivatives in the nonzero-mass gauge. -/
noncomputable def repeated (g : X₃ → Matrix (Fin 3) (Fin 3) ℝ) {k : ℕ} (Q : TField k) : (n : ℕ) → TField (k+n)
  | 0 => Q
  | n+1 => covDeriv g (fun x => (g x)⁻¹) (repeated g Q n)
/-- Translation of the actual conformal moments in an orthonormal frame.
The linear law at the next rank holds for every first occupied rank. -/
def MomentTranslation : Prop :=
  ∀ (g : X₃ → Matrix (Fin 3) (Fin 3) ℝ) (κ φ : X₃ → ℝ),
    let c := fun (t : ℝ) x => Real.exp (2 * (t * κ x)); let v : Tensor 1 := WithLp.toLp 2 (fun i => pd (i 0) κ 0)
    let P := fun n (t : ℝ) => ghMoment (fun x => c t x • g x)
      (fun x => (c t x)⁻¹ • (g x)⁻¹) (fun x => Real.exp (-(t * κ x)/2) * φ x) n
    let M := ghMoment g (fun x => (g x)⁻¹) φ
    (∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) → (∀ᶠ x in 𝓝 0, (g x)ᵀ = g x) → g 0 = 1 →
    AnalyticAt ℝ κ 0 → κ 0 = 0 → AnalyticAt ℝ φ 0 → (∀ t, HasDerivAt (P 0) 0 t ∧ P 0 t = M 0) ∧
    (∀ n t, HasDerivAt (P (n+1)) (-ghCoef (n+1) • stfMul (P n t) v) t) ∧
    ((∀ i, pd i κ 0 = 0) → ∀ n t, P n t = M n) ∧ (∀ t, (∀ n, P n t = 0) ↔ (∀ n, M n = 0)) ∧
    ∀ n, (∀ k < n, M k = 0) → (∀ t, P n t = M n) ∧ P (n+1) 1 = M (n+1) - ghCoef (n+1) • stfMul (M n) v
/-- Highest harmonics from the radial metric equation alone. -/ def HighestHarmonics : Prop :=
  ∀ (g : X₃ → Matrix (Fin 3) (Fin 3) ℝ) (u v : X₃ → ℝ),
    let gi := fun x => (g x)⁻¹; let W := eulerM g; let S : TField 2 := fun i => tfRicci g gi (i 0) (i 1)
    (∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) → AnalyticAt ℝ u 0 → AnalyticAt ℝ v 0 →
    (∀ i j, Asymptotics.IsBigO (𝓝 (0 : X₃)) (fun x => g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) (fun x => ‖x‖ ^ 2)) →
    (∀ᶠ z in 𝓝 (0 : X₃), eulerM W z - W z = -(2 : ℝ) • (ernstPi u v z • (sqRadius z • g z - Matrix.vecMulVec z z) +
          (2 : ℝ) • (sqRadius z • radialK z (g z) (ernstH u v z))) +
        (1/2 : ℝ) • (W z * gi z * W z)) →
    (∃ f : X₃ → ℝ, AnalyticAt ℝ f 0 ∧ ∀ᶠ z in 𝓝 (0 : X₃), (gi z * W z).trace = sqRadius z * f z) ∧
    (∀ j, stfProj (2+j) (WithLp.toLp 2 fun i => repeated g S j i 0) = 0) ∧
    ∀ n, ghMoment g gi u n = stfProj n (taylorTensor n u) ∧ ghMoment g gi v n = stfProj n (taylorTensor n v)
noncomputable def MarkedEnd.nullData (A : MarkedEnd) (m : ℝ) :=
  let u := fun x => A.M x ^ 2 + A.J x ^ 2; let q := fun x => 2*u x/(m^2*(1+√(1+4*sqRadius x*u x))); let h := fun x => Real.exp (2*Real.log (q x)) • A.g x
  let L := fun {k : ℕ} (Q : TField k) (n : ℕ) =>
    stfProj (k+n) (WithLp.toLp 2 fun i => repeated h Q n i 0)
  (L (k:=0) (fun _ x => A.J x / √(q x)),L (k:=2) (fun i => tfRicci h (fun x => (h x)⁻¹) (i 0) (i 1)))
def NullClassification : Prop := ∀ m : ℝ, m ≠ 0 →
  let centered := fun A : MarkedEnd => A.M 0 = m ∧ A.J 0 = 0 ∧ A.moments.1 1 = 0
  (∀ A B, centered A → centered B → (A.Equivalent B ↔ A.nullData m = B.nullData m)) ∧
  ∀ ψ Ψ, (∃ A, centered A ∧ A.nullData m = (ψ,Ψ)) ↔ ψ 0 = 0 ∧ (∀ n, ψ n ∈ stf (0+n) ∧ Ψ n ∈ stf (2+n)) ∧
    FactorialBound (fun n => ‖ψ n‖) ∧ FactorialBound (fun n => ‖Ψ n‖)
/-- Nonparallel pure dipoles have only time translations as oriented, time-oriented symmetries. Neither orientation is
imposed when ruling out a constant rotation of static potentials. -/
def DipoleRigidity : Prop :=
  ∀ v w : X₃, v ⨯₃ w ≠ 0 → ∃ A : CompletedEnd, A.Valid ∧ A.axes = 1 ∧ A.moments = (dipole v, dipole w) ∧ A.Centered ∧
    (∀ Φ Ψ, A.Isometry A Φ Ψ → (∀ᶠ p in innerEnd, 0 < (Matrix.of fun i a => pd a (fun z => Φ z i) p).det) → (∀ᶠ p in innerEnd,
        let K : X₄ := Pi.single 0 1
        fderiv ℝ Φ p K ⬝ᵥ (A.metric (Φ p) *ᵥ K) < 0) →
      ∃ c : ℝ, ∀ᶠ p in innerEnd, Φ p = p + c • Pi.single 0 1) ∧
    ∀ B : CompletedEnd, B.Valid → ∀ Φ Ψ, A.Isometry B Φ Ψ → ∀ (θ : ℝ) (F : X₃ → ℝ), ¬ ∀ᶠ x in 𝓝[≠] (0 : X₃),
        √(B.Ω x) * B.M x = Real.cos θ * F x ∧ √(B.Ω x) * B.J x = Real.sin θ * F x

/-- Quantitative growth of the canonical null tensors. The mass factor
is retained to allow either sign, and gives the stated constants at unit mass. -/
def NullEstimate : Prop :=
  ∀ (A : MarkedEnd) (m C L : ℝ), m ≠ 0 → A.M 0 = m → A.J 0 = 0 → A.moments.1 1 = 0 →
    0 < L → (∀ n, ‖A.moments.1 n‖ + ‖A.moments.2 n‖ ≤ C * L ^ n * n.factorial) →
    ∀ j, ‖(A.nullData m).1 j‖ + ‖(A.nullData m).2 j‖ ≤ (|m| + 100 * (C/|m|)^2 * L^2) * (32 * (C/|m|) * L)^j * j.factorial


open PowerSeries in
/-- Parameter equations, the canonical null map and the reverse
initial-value problem on the complete real graded tensor algebra. -/
def NullEquations : Prop :=
  ∃ (B : Type) (_ : NormedCommRing B) (_ : NormedAlgebra ℝ B) (_ : NormOneClass B) (_ : CompleteSpace B)
      (K : ∀ n, Tensor n →ₗ[ℝ] B) (D : ∀ n, B →L[ℝ] Tensor n),
    (∀ x n, D n x ∈ stf n) ∧ (∀ x, Summable (fun n => ‖D n x‖) ∧ ‖x‖ = ∑' n, ‖D n x‖) ∧ (∀ x, HasSum (fun n => K n (D n x)) x) ∧
    (∀ T : (n : ℕ) → Tensor n, (∀ n, T n ∈ stf n) → Summable (fun n => ‖T n‖) → ∃ x, ∀ n, D n x = T n) ∧
    (∀ n T, D n (K n T) = stfProj n T) ∧ (∀ n T k, k ≠ n → D k (K n T) = 0) ∧
    K 0 (WithLp.toLp 2 (fun _ => 1)) = 1 ∧ (∀ i j S T, K i S * K j T = K (i+j) (stfMul S T)) ∧
    ∀ (E : MarkedEnd) (m : ℝ), m ≠ 0 → E.M 0 = m → E.J 0 = 0 → E.moments.1 1 = 0 →
      let M : PowerSeries B := PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • K n (E.moments.1 n)
      let J : PowerSeries B := PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • K n (E.moments.2 n)
      let φ : PowerSeries B := PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • K (0+n) ((E.nullData m).1 n)
      let R : PowerSeries B := PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • K (2+n) ((E.nullData m).2 n); let F := (m⁻¹ • M)^2 + (m⁻¹ • J)^2
      ∃ s T w A U V : PowerSeries B, constantCoeff s = 0 ∧ derivative (R := B) s = F^2 ∧ coeff 0 T = 1 ∧ T^2 = F ∧ T * subst s φ = J ∧
        F^6 * subst s R = 2 * derivative (R := B) F ^ 2 - F * derivative (R := B) (derivative (R := B) F) ∧
        constantCoeff w = 0 ∧ subst w s = X ∧ subst s w = X ∧ A = subst w F ∧ coeff 0 A = 1 ∧ coeff 1 A = 0 ∧
        derivative (R := B) (derivative (R := B) A) = -(R * A) ∧
        A^2 * derivative (R := B) w = 1 ∧ coeff 0 U = 1 ∧ U^2 = A ∧ coeff 0 V = algebraMap ℝ B m ∧
        V^2 + φ^2 = (m^2 : ℝ) • (1 : PowerSeries B) ∧ U * V = subst w M ∧ U * φ = subst w J


/-- **Theorem 1, marked and unmarked spacetime germs.** A bare isometry preserves the first occupied rank. Nonflat data
determine a unique center. Centered data agree up to a rotation for oriented, time-oriented isometry, or under the signed
orthogonal action when both signs are free. For arbitrary analytic compact representatives, equivalence on spacetime tails
preserving the Killing field, frame and origin holds iff all moments agree. The image consists of factorial STF pairs with
zero current monopole. In radial representatives, vanishing moments are equivalent to eventual flatness. Every admissible
pair is realized with the prescribed covariant moments and STF Taylor tensors, complete rest space, signed ADM energy and
zero momentum on the time slice. Kerr realizes its full moment sequence, and the canonical null data classify centered ends
of fixed nonzero mass. -/
theorem prescribed_moments_4d_vacuum :
    MarkedClassification ∧ CenteredClassification ∧ NullClassification ∧ NullEstimate ∧ NullEquations ∧ DipoleRigidity ∧ MomentTranslation ∧ HighestHarmonics ∧
    (∀ m a : ℝ, ∃ A : CompletedEnd, A.Valid ∧ A.axes = 1 ∧ A.moments = (kerrM m a,kerrJ m a) ∧ ∀ᶠ x in 𝓝[≠] (0 : X₃),
      let s := sqRadius x; let b := (m^2-a^2)/4*s; let p := 1+b+m*√s
      let D := (1-b)^2-a^2*((x 0)^2+(x 1)^2); let T := p^2+a^2*(x 2)^2; let L : X₃ := ![-x 1,x 0,0]
      A.Ω x = s/D ∧ A.V x = D/T ∧ A.W x = 2*m*a*√s*x 2/T ∧ A.α x = (2*m*a*p/(√s*D)) • L ∧
      ∀ i j, A.γ x i j = (D*(1 : Matrix (Fin 3) (Fin 3) ℝ) i j+a^2*L i*L j)/s^2) ∧
    (∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) → FactorialClass M →
      FactorialClass J → J 0 = 0 → ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialChart r g uM uJ ∧
        (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n ∧
          stfProj n (taylorTensor n uM) = M n ∧ stfProj n (taylorTensor n uJ) = J n) ∧
        ∃ (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 1 < r * Rext ∧ IsVacuumEnd (M 0 Fin.elim0) g uM uJ Rext K α) ∧
    (∀ m a : ℝ, 0 < m → a ≠ 0 → (∀ n, kerrM m a n ∈ stf n ∧ kerrJ m a n ∈ stf n) ∧ FactorialClass (kerrM m a) ∧
      FactorialClass (kerrJ m a) ∧ kerrM m a 0 = WithLp.toLp 2 (fun _ => m) ∧ kerrJ m a 0 = 0 ∧
      kerrM m a 1 = 0 ∧ kerrJ m a 1 ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialChart r g uM uJ ∧
        (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = kerrM m a n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = kerrJ m a n) ∧ uM ≠ 0 ∧ uJ ≠ 0 ∧
        ∃ (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 1 < r * Rext ∧ IsVacuumEnd m g uM uJ Rext K α) ∧
    ∀ v w : Fin 3 → ℝ, v ≠ 0 → w ≠ 0 → (∀ n, dipole v n ∈ stf n ∧ dipole w n ∈ stf n) ∧ FactorialClass (dipole v) ∧
      FactorialClass (dipole w) ∧ dipole v 0 = 0 ∧ dipole w 0 = 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialChart r g uM uJ ∧ (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = dipole v n ∧
          ghMoment g (fun y => (g y)⁻¹) uJ n = dipole w n) ∧ uM ≠ 0 ∧ uJ ≠ 0 ∧
        ∃ (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 1 < r * Rext ∧ IsVacuumEnd 0 g uM uJ Rext K α := by
  sorry
/-! ## The NUT obstruction for `J₀ ≠ 0` -/
/-- Triple product `⟨y, u × v⟩`; `c ⟨y, u × v⟩ / |y|³` is the Dirac monopole two-form of charge `c`. -/
noncomputable def triple (y u v : E3) : ℝ := y 0 * (u 1 * v 2 - u 2 * v 1) + y 1 * (u 2 * v 0 - u 0 * v 2) + y 2 * (u 0 * v 1 - u 1 * v 0)
/-- Theorem 1, NUT obstruction. A nonzero monopole with an O(|y|⁻³) error admits no global C¹ potential on any exterior
region. For prescribed STF data of factorial class with J₀ ≠ 0, an analytic local solution gives a closed twist two-form
whose flux tends to 8πJ₀, obstructing a global time section. -/
theorem prescribed_moments_nut_obstruction : (∀ (F : E3 → E3 → E3 → ℝ) (R₀ c K : ℝ), 0 < R₀ → c ≠ 0 → 0 ≤ K →
      (∀ y : E3, R₀ < ‖y‖ → ∀ u v, |F y u v - c / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) →
      ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α {y | R₀ < ‖y‖} ∧ ∀ y : E3, R₀ < ‖y‖ → ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) ∧
    ∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) → FactorialClass M →
      FactorialClass J → J 0 ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialSolution r g uM uJ ∧
        (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n) ∧
        ∃ Rext K : ℝ, 1 < r * Rext ∧ 0 ≤ K ∧ (∀ y : Fin 3 → ℝ, Rext < eucR y →
          0 < lapse uM uJ y ∧ (kelvinMetric g y).PosDef ∧ (∀ i j, ContDiffAt ℝ 1 (fun z => twistComp g uM uJ z i j) y) ∧
          pd 0 (fun z => twistComp g uM uJ z 1 2) y + pd 1 (fun z => twistComp g uM uJ z 2 0) y +
            pd 2 (fun z => twistComp g uM uJ z 0 1) y = 0) ∧
        (∀ y : E3, Rext < ‖y‖ → ∀ u v, |twistForm g uM uJ y u v - 2 * J 0 Fin.elim0 / ‖y‖ ^ 3 * triple y u v| ≤ K / ‖y‖ ^ 3 * (‖u‖ * ‖v‖)) ∧
        Tendsto (fun R => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), twistForm g uM uJ (sph R θ φ) (sphT R θ φ) (sphP R θ φ)) atTop
          (𝓝 (8 * Real.pi * J 0 Fin.elim0)) ∧
        ∀ R₀ : ℝ, Rext ≤ R₀ → ¬ ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ 1 α {y | R₀ < ‖y‖} ∧
          ∀ y : E3, R₀ < ‖y‖ → ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = twistForm g uM uJ y u v := by
  sorry
/-! ## The moment problem at the added point -/
/-- Convergence of the Taylor expansion centered at the added point. -/ def OriginSeries (f : X₃ → ℝ) (x : X₃) : Prop :=
  HasSum (fun n => (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n f 0 (fun _ => x)) (f x)

/-- Proposition 11 has one radius constant for every growth envelope and every STF pair. -/ def UniversalRadius : Prop :=
  ∃ K > (0:ℝ), ∀ C L : ℝ, 0 < C → 0 < L → ∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
    (∀ n, ‖M n‖ + ‖J n‖ ≤ C * L ^ n * n.factorial) →
    let R := 1 / (K*(C+L))
    ∃ g u v, IsRadialSolution R g u v ∧ (∀ x ∈ Metric.ball (0:X₃) R, (g x).PosDef ∧ OriginSeries u x ∧ OriginSeries v x ∧
        ∀ i j, OriginSeries (fun y => g y i j) x) ∧
      ∀ n, ghMoment g (fun y => (g y)⁻¹) u n = M n ∧ ghMoment g (fun y => (g y)⁻¹) v n = J n


/-- Proposition 11 and converse. Factorial STF pairs are exactly the moments of analytic radial solutions. The moments are
the STF Taylor tensors and determine the solution uniquely on a common ball. Decaying shifts with the same twist differ by
an exact form, and zero moments characterize flat data. -/
theorem factorial_class_iff_analytic_radial_solution : UniversalRadius ∧ (∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
      ((FactorialClass M ∧ FactorialClass J) ↔ ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialSolution r g uM uJ ∧
        ∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = M n ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = J n)) ∧
    (∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ), 0 < r →
      IsRadialSolution r g uM uJ → ∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = stfProj n (taylorTensor n uM) ∧
        ghMoment g (fun y => (g y)⁻¹) uJ n = stfProj n (taylorTensor n uJ)) ∧
    (∀ (r : ℝ) (g₁ g₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM₁ uJ₁ uM₂ uJ₂ : (Fin 3 → ℝ) → ℝ),
      IsRadialSolution r g₁ uM₁ uJ₁ → IsRadialSolution r g₂ uM₂ uJ₂ →
      (∀ n, ghMoment g₁ (fun y => (g₁ y)⁻¹) uM₁ n = ghMoment g₂ (fun y => (g₂ y)⁻¹) uM₂ n) →
      (∀ n, ghMoment g₁ (fun y => (g₁ y)⁻¹) uJ₁ n = ghMoment g₂ (fun y => (g₂ y)⁻¹) uJ₂ n) →
      ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g₁ x = g₂ x ∧ uM₁ x = uM₂ x ∧ uJ₁ x = uJ₂ x) ∧
    (∀ (α₁ α₂ : E3 → E3 →L[ℝ] ℝ) (R₀ K : ℝ), 0 < R₀ → 0 ≤ K → ContDiffOn ℝ 1 α₁ {y | R₀ < ‖y‖} → ContDiffOn ℝ 1 α₂ {y | R₀ < ‖y‖} →
      (∀ y : E3, R₀ < ‖y‖ → ∀ u v, fderiv ℝ α₁ y u v - fderiv ℝ α₁ y v u = fderiv ℝ α₂ y u v - fderiv ℝ α₂ y v u) →
      (∀ y : E3, R₀ < ‖y‖ → ‖α₁ y - α₂ y‖ ≤ K / ‖y‖ ^ 2) → (∀ y : E3, R₀ < ‖y‖ → ‖fderiv ℝ α₁ y - fderiv ℝ α₂ y‖ ≤ K / ‖y‖ ^ 3) →
      ∃ f : E3 → ℝ, ∀ y : E3, R₀ < ‖y‖ → HasFDerivAt f (α₁ y - α₂ y) y ∧ |f y| ≤ K / ‖y‖) ∧
    ∀ (r : ℝ) (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (uM uJ : (Fin 3 → ℝ) → ℝ), 0 < r → IsRadialSolution r g uM uJ →
      ((∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = 0 ∧ ghMoment g (fun y => (g y)⁻¹) uJ n = 0) ↔
        ∀ x ∈ Metric.ball (0 : Fin 3 → ℝ) r, g x = 1 ∧ uM x = 0 ∧ uJ x = 0) := by
  sorry
/-! ## Elliptic regularity: quasilinear analyticity and Müller zum Hagen -/
/-- Flat Laplacian `∑ᵢ ∂ᵢ ∂ᵢ f`. -/ noncomputable def lapl (f : E3 → ℝ) (x : E3) : ℝ := ∑ i, dd i (dd i f) x
/-- Non-divergence operator `∑ᵢⱼ aᵢⱼ ∂ᵢ ∂ⱼ f`. -/ noncomputable def opA (a : Fin 3 → Fin 3 → E3 → ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ∑ j, a i j x * dd i (dd j f) x
/-- Kronecker delta. -/ def kd (i j : Fin 3) : ℝ := if i = j then 1 else 0
/-- Pointwise closeness of the coefficients to the identity: `∑ᵢⱼ (aᵢⱼ - δᵢⱼ)² ≤ ε²`. -/
def CloseToId (a : Fin 3 → Fin 3 → E3 → ℝ) (ε : ℝ) (x : E3) : Prop := ∑ i, ∑ j, (a i j x - kd i j) ^ 2 ≤ ε ^ 2
/-- Coefficients `aⁱʲ(x, u(x))` given by polynomials in `(x, u)`. -/
noncomputable def xcoef {J : Type*} (A : Fin 3 → Fin 3 → MvPolynomial (Fin 3 ⊕ J) ℝ) (u : E3 → J → ℝ) : Fin 3 → Fin 3 → E3 → ℝ :=
  fun i j x => MvPolynomial.eval (Sum.elim (fun k => x k) (u x)) (A i j)
/-- Forcing `F_α(x, u(x), ∂u(x))` given by polynomials in `(x, u, ∂u)`. -/
noncomputable def xforce {J : Type*} (F : J → MvPolynomial (Fin 3 ⊕ J ⊕ J × Fin 3) ℝ) (u : E3 → J → ℝ) (α : J) : E3 → ℝ :=
  fun x => MvPolynomial.eval
    (Sum.elim (fun k => x k) (Sum.elim (u x) fun p => dd p.2 (fun y => u y p.1) x)) (F α)
/-- Radial-gauge Schwarzschild mass potential `u = m / (1 - m² |x|²)`. -/ noncomputable def schwPot (m : ℝ) (x : E3) : ℝ := m / (1 - m ^ 2 * ‖x‖ ^ 2)
/-- Analyticity for smooth solutions of polynomial quasilinear elliptic systems with a common principal part close to the
identity. The radial Schwarzschild potential solves Δu = 8u³ - 2mu². Only the monopole can be nonzero. -/
theorem quasilinear_elliptic_real_analyticity : (∀ (J : Type) [Fintype J] (ε : ℝ) (A : Fin 3 → Fin 3 → MvPolynomial (Fin 3 ⊕ J) ℝ)
      (F : J → MvPolynomial (Fin 3 ⊕ J ⊕ J × Fin 3) ℝ) (U : Set E3) (u : E3 → J → ℝ),
      0 < ε → ε < 1 → IsOpen U → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u U →
      (∀ x ∈ U, ∀ a, opA (xcoef A u) (fun y => u y a) x = xforce F u a x) → (∀ x ∈ U, CloseToId (xcoef A u) ε x) → AnalyticOnNhd ℝ u U) ∧
    ∀ m : ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (schwPot m) (Metric.ball 0 (1 / (|m| + 1))) ∧
      (∀ x ∈ Metric.ball (0 : E3) (1 / (|m| + 1)), lapl (schwPot m) x = 8 * schwPot m x ^ 3 - 2 * m * schwPot m x ^ 2) ∧
      AnalyticOnNhd ℝ (schwPot m) (Metric.ball 0 (1 / (|m| + 1))) ∧ ∃ Mo : (n : ℕ) → Tensor n,
        (∀ n, stfProj n (taylorTensor n (fun x => schwPot m (WithLp.toLp 2 x))) = Mo n) ∧
        Mo 0 Fin.elim0 = m ∧ (∀ n, 0 < n → Mo n = 0) ∧ FactorialClass Mo := by
  sorry
/-- `⟨a, b⟩_{2,1} = a₀b₀ + a₁b₁ - a₂b₂` on the Ernst target `ℝ^{2,1}`. -/ def mink21 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 - a 2 * b 2
/-- Ernst stress `T_{ij} = 2 ⟨∂ᵢY, ∂ⱼY⟩_{2,1}` of `Y = (Z_M, Z_J, χ)`. -/
noncomputable def stressY (Y : (Fin 3 → ℝ) → Fin 3 → ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ := 2 * mink21 (pd i Y x) (pd j Y x)
/-- **Literal stationary vacuum system in harmonic coordinates** on `U`: `U` open; `g`, its inverse
field `gi` and `Y = (Z_M, Z_J, χ)` are `C^∞` on `U`; on `U`, `g gi = I`, `g` is symmetric, the
coordinates are harmonic (`gⁱʲ Γᶜᵢⱼ = 0`), the coordinate Ricci tensor is `Ric(g) = T(Y)`, the Ernst
equation `Δ_g Y = 2 λ Y` holds with `λ = gⁱʲ Tᵢⱼ`, and `⟨Y, Y⟩_{2,1} = -¼`. -/
def IsLiteralEinsteinErnst (U : Set (Fin 3 → ℝ)) (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (Y : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  IsOpen U ∧ (∀ a b, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => g y a b) U) ∧ (∀ a b, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => gi y a b) U) ∧
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Y U ∧ ∀ y ∈ U, g y * gi y = 1 ∧ (g y)ᵀ = g y ∧
    (∀ c, ∑ a, ∑ b, gi y a b * christoffel g gi c a b y = 0) ∧ (∀ i j, ricci g gi i j y = stressY Y i j y) ∧
    covLap g gi Y y = (2 * ∑ a, ∑ b, gi y a b * stressY Y a b y) • Y y ∧ mink21 (Y y) (Y y) = -1 / 4
/-- Euclidean radius `R = √(∑ yᵢ²)` on coordinate space. -/ noncomputable def radC (y : Fin 3 → ℝ) : ℝ := √(sqRadius y)
/-- Harmonic-coordinate Schwarzschild orbit metric `γ = (1 - m²/R²) δ + m² y yᵀ / R⁴`. -/
noncomputable def schwG (m : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (1 - m ^ 2 / radC y ^ 2) * kd a b + m ^ 2 / radC y ^ 4 * (y a * y b)
/-- Its inverse `R²/(R² - m²) δ - m² y yᵀ / (R² (R² - m²))` (on `R > m`). -/
noncomputable def schwGi (m : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => radC y ^ 2 / (radC y ^ 2 - m ^ 2) * kd a b + -m ^ 2 / (radC y ^ 2 * (radC y ^ 2 - m ^ 2)) * (y a * y b)
/-- Ernst map `(Z_M, Z_J, χ) = (-mR/(R² - m²), 0, (R² + m²)/(2(R² - m²)))`. -/ noncomputable def schwY (m : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-m * radC y / (radC y ^ 2 - m ^ 2), 0, (radC y ^ 2 + m ^ 2) / (2 * (radC y ^ 2 - m ^ 2))]
/-- Müller zum Hagen in harmonic coordinates. A smooth positive orbit metric solving the literal Einstein–Ernst system has
analytic entries and potentials. The factorial bounds here concern rescaled Taylor tensors at an interior point. For m > 0
the Schwarzschild maps schwY m and schwY (-m) have mass -m and m respectively. -/
theorem harmonic_ernst_analyticity_and_jet_bounds : (∀ (U : Set (Fin 3 → ℝ)) (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
      (Y : (Fin 3 → ℝ) → Fin 3 → ℝ), IsLiteralEinsteinErnst U g gi Y → (∀ y ∈ U, (g y).PosDef) →
      (∀ a b, AnalyticOnNhd ℝ (fun y => g y a b) U) ∧ (∀ a b, AnalyticOnNhd ℝ (fun y => gi y a b) U) ∧ AnalyticOnNhd ℝ Y U ∧
      ((0 : Fin 3 → ℝ) ∈ U → ∀ (ρ : ℝ) (M J : (n : ℕ) → Tensor n), 0 < ρ → (∀ n, stfProj n (taylorTensor n fun y => Y y 0) = ρ ^ (n + 1) • M n) →
        (∀ n, stfProj n (taylorTensor n fun y => Y y 1) = ρ ^ (n + 1) • J n) → FactorialClass M ∧ FactorialClass J)) ∧
    IsLiteralEinsteinErnst Set.univ (fun _ => 1) (fun _ => 1) (fun _ => ![0, 0, 1 / 2]) ∧
    ∀ m : ℝ, 0 < m → IsLiteralEinsteinErnst {y | m < radC y} (schwG m) (schwGi m) (schwY m) ∧
      IsLiteralEinsteinErnst {y | m < radC y} (schwG m) (schwGi m) (schwY (-m)) ∧ (∀ y, m < radC y → (schwG m y).PosDef) ∧
      ricci (schwG m) (schwGi m) 0 0 ![2 * m, 0, 0] ≠ 0 := by
  sorry
/-! ## Lemma 6. Intrinsic distance in an analytic conformal completion -/
abbrev ChartPoint := Fin 3 → ℝ
abbrev ChartMetric := ChartPoint → Matrix (Fin 3) (Fin 3) ℝ
/-- Smooth extension of a punctured orbit isometry, including its inverse,
for smooth compact metrics and C² defining functions (Lemma 12). -/
def SmoothComparison : Prop :=
  let N := 𝓝[≠] (0 : ChartPoint); let D := fun (F : ChartPoint → ChartPoint) x => Matrix.of fun i a => pd a (fun y => F y i) x
  let compact := fun (q : ChartMetric) (Ω : ChartPoint → ℝ) =>
    (∀ᶠ x in 𝓝 0, ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x) ∧ (∀ᶠ x in 𝓝 0, (q x).PosDef) ∧
    ContDiffAt ℝ 2 Ω 0 ∧ (∀ᶠ x in N, 0 < Ω x) ∧ Ω 0 = 0 ∧ (∀ i, pd i Ω 0 = 0) ∧ ∀ i j, pd i (pd j Ω) 0 = 2 * q 0 i j
  let extend := fun (q : ChartMetric) (Ω : ChartPoint → ℝ) (q' : ChartMetric) (Ω' : ChartPoint → ℝ)
      (F : ChartPoint → ChartPoint) => ∃ κ : ChartPoint → ℝ,
    (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ κ x) ∧
    κ 0 = 0 ∧ (D F 0)ᵀ * q' 0 * D F 0 = q 0 ∧ (∀ᶠ x in 𝓝 0, Ω' (F x) = Real.exp (κ x) * Ω x) ∧
    ∀ᶠ x in 𝓝 0, (D F x)ᵀ * q' (F x) * D F x = Real.exp (2 * κ x) • q x
  ∀ q Ω q' Ω' (F G : ChartPoint → ChartPoint), compact q Ω → compact q' Ω' →
    F 0 = 0 → G 0 = 0 → Tendsto F N N → Tendsto G N N → G ∘ F =ᶠ[N] id → F ∘ G =ᶠ[N] id →
    (∀ᶠ x in N, ContDiffAt ℝ 4 F x) → (∀ᶠ x in N, ContDiffAt ℝ 4 G x) →
    (∀ᶠ x in N, (D F x)ᵀ * (((Ω' (F x))^2)⁻¹ • q' (F x)) * D F x = (Ω x ^ 2)⁻¹ • q x) →
    extend q Ω q' Ω' F ∧ extend q' Ω' q Ω G ∧ G ∘ F =ᶠ[𝓝 0] id ∧ F ∘ G =ᶠ[𝓝 0] id
/-- Theorem 2. Recover the normalized twist from a vacuum end and compactify it. -/ def PhysicalCompletion : Prop :=
  let I := comap (fun x : E3 => ‖x‖) atTop; let P := 𝓝[≠] (0 : ChartPoint); let T := comap eucR atTop; let X : ChartPoint → E3 := WithLp.toLp 2
  let decay := fun (m : ℕ) (p : ℝ) (f : E3 → ℝ) => (∀ᶠ x in I, ContDiffAt ℝ m f x) ∧
    ∀ j ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in I, ‖iteratedFDeriv ℝ j f x‖ ≤ C * ‖x‖ ^ (p - j)
  ∀ (Q : E3 → Matrix (Fin 3) (Fin 3) ℝ) (v : E3 → ℝ) (α : ChartPoint → ChartPoint) (n : ℕ),
    let G : SpaceTime := fun p => stationaryMetric (v (X (spat p))) (α (spat p)) (Q (X (spat p)))
    let A := fun i j (x : E3) => pd i (fun y => α y j) x.ofLp - pd j (fun y => α y i) x.ofLp
    (n = 7 ∧ (∀ᶠ x in I, ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x) ∨ n = 5 ∧ ∀ᶠ x in I, Q x *ᵥ x.ofLp = x.ofLp) →
    (∀ i j, decay n (-(3/2)) (fun x => Q x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) →
    decay n (-1) (fun x => v x - 1) → (∀ i j, decay (n-1) (-2) (A i j)) →
    (∀ᶠ x in I, (Q x).PosDef ∧ 0 < v x ∧ ContDiffAt ℝ 3 α x.ofLp ∧ ∀ i j, ricci G (fun p => (G p)⁻¹) i j (event 0 x) = 0) →
    ∃ w : E3 → ℝ, decay n (-1) w ∧ (∀ᶠ x in I, ∀ i j, A i j x =
      -(√((Q x).det) * (v x ^ 2)⁻¹ * ∑ k, ∑ l, levi i j k * (Q x)⁻¹ k l * pd l (w ∘ X) x.ofLp)) ∧
    let Z : Fin 2 → E3 → ℝ := ![fun x => (1 - v x ^ 2 - w x ^ 2)/(4*v x), fun x => w x/(2*v x)]
    ∃ (r : ℝ) (g : ChartMetric) (U : Fin 2 → ChartPoint → ℝ) (F H : ChartPoint → ChartPoint),
      0 < r ∧ IsRadialSolution r g (U 0) (U 1) ∧ (n = 5 → F = kelvin) ∧ Tendsto F P T ∧ Tendsto H T P ∧ H ∘ F =ᶠ[P] id ∧ F ∘ H =ᶠ[T] id ∧
      (∀ᶠ z in P, ContDiffAt ℝ ∞ F z) ∧ (∀ᶠ y in T, ContDiffAt ℝ ∞ H y) ∧
      let D := fun z => Matrix.of fun i a => pd a (fun u => F u i) z
      let B : CompletedEnd := ⟨v ∘ X ∘ F,w ∘ X ∘ F,fun z => ((z ⬝ᵥ z)^2)⁻¹ • g z,
        fun z => (D z)ᵀ *ᵥ α (F z),fun z => z ⬝ᵥ z,g,U 0,U 1,1⟩
      (∀ᶠ z in P, (D z).det < 0 ∧ g z = (z ⬝ᵥ z)^2 • ((D z)ᵀ * Q (X (F z)) * D z) ∧ ∀ k, U k z = Z k (X (F z)) / eucR z) ∧
      ((∀ᶠ x in I, ContDiffAt ℝ ∞ α x.ofLp) → B.Valid) ∧
      let Φ := fun p : Fin 4 → ℝ => Fin.cons (p 0) (F (spat p))
      ∀ᶠ p in comap spat P, let A := Matrix.of fun i a => pd a (fun u => Φ u i) p
                            Aᵀ * G (Φ p) * A = B.metric p
/-- Length of a finite concatenation of C¹ arcs in a closed chart ball. -/
inductive HasPathLength (g : ChartMetric) (r : ℝ) : ChartPoint → ChartPoint → ℝ → Prop where
  | nil {x : ChartPoint} (hx : x ∈ Metric.closedBall 0 r) : HasPathLength g r x x 0
  | cons {x y z : ChartPoint} {l a b : ℝ} (γ v : ℝ → ChartPoint) (hab : a ≤ b)
      (ha : γ a = x) (hb : γ b = y) (hm : MapsTo γ (Icc a b) (Metric.closedBall 0 r))
      (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
      (hc : ContinuousOn v (Icc a b)) (q : HasPathLength g r y z l) :
      HasPathLength g r x z ((∫ t in a..b, √(v t ⬝ᵥ g (γ t) *ᵥ v t)) + l)
def IsRadius (g : ChartMetric) (Ω : ChartPoint → ℝ) (v : ChartPoint) (κ : ChartPoint → ℝ) : Prop :=
  AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧ (∀ y, fderiv ℝ κ 0 y = ∑ i, v i * y i) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 (0 : ChartPoint), Real.exp (κ x) * Ω x =
      sInf {l | HasPathLength (fun y => Real.exp (2 * κ y) • g y) r x 0 l} ^ 2
/-! ## The canonical origin, `O(3) × {±1}` covariance and the asymptotic chart -/
/-- The centering condition (1.7) for a shift `v`: `(M' - a v⋆M, J' - a v⋆J) ⟂ (u⋆M, u⋆J)` for all
`u` (`⋆` the STF product). -/
def IsCenteredBy {ℓ : ℕ} (M J : Tensor ℓ) (M' J' : Tensor (1 + ℓ)) (a : ℝ) (v : Tensor 1) : Prop :=
  ∀ u : Tensor 1, inner ℝ (stfMul u M) (M' - a • stfMul v M) + inner ℝ (stfMul u J) (J' - a • stfMul v J) = 0
/-- Lemmas 6 and 7. The prescribed first differential determines the analytic distance gauge. Centering works at the first
nonzero rank for any mass. The O(3) × {±1} action preserves admissibility and centering. The remaining clauses give Ricci
covariance and the asymptotic rigid motion of an orbit isometry, with exact agreement along rays under the stated second
derivative bound. -/
theorem origin_centering_and_chart_rigidity : (∀ (g : ChartMetric) (Ω M J : ChartPoint → ℝ) (_hg : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
      (_hs : ∀ᶠ x in 𝓝 (0 : ChartPoint), (g x)ᵀ = g x) (_h0 : (g 0).PosDef)
      (_hΩ : AnalyticAt ℝ Ω 0) (_hp : ∀ᶠ x in 𝓝[≠] (0 : ChartPoint), 0 < Ω x)
      (_hz : Ω 0 = 0) (_hd : ∀ i, pd i Ω 0 = 0)
      (_h2 : ∀ i j, pd i (pd j Ω) 0 = 2 * g 0 i j)
      (_hM : AnalyticAt ℝ M 0) (_hJ : AnalyticAt ℝ J 0)
      (_hR : ∀ᶠ x in 𝓝[≠] (0 : ChartPoint), ∀ i j, ricci (fun y => (Ω y ^ 2)⁻¹ • g y) (fun y => ((Ω y ^ 2)⁻¹ • g y)⁻¹) i j x =
        stressY (fun y => ![√(Ω y) * M y, √(Ω y) * J y, √(1 / 4 + Ω y * (M y ^ 2 + J y ^ 2))]) i j x)
      (v : ChartPoint),
      ∃ κ, IsRadius g Ω v κ ∧ (∀ᶠ x in 𝓝 (0 : ChartPoint), ∑ i, ∑ j, (Real.exp (-(2 * κ x)) * (g x)⁻¹ i j) *
          (pd i (fun y => Real.exp (κ y) * Ω y) x * pd j (fun y => Real.exp (κ y) * Ω y) x) =
          4 * (Real.exp (κ x) * Ω x)) ∧
        ∀ w, IsRadius g Ω v w → w =ᶠ[𝓝 0] κ) ∧
    (∀ (ℓ : ℕ) (M J : Tensor ℓ), M ∈ stf ℓ → J ∈ stf ℓ → (M ≠ 0 ∨ J ≠ 0) → (∀ v w : Tensor 1, stfMul v M = stfMul w M → stfMul v J = stfMul w J → v = w) ∧
      ∀ a : ℝ, a ≠ 0 → ∀ M' J' : Tensor (1 + ℓ), ∃! v : Tensor 1, IsCenteredBy M J M' J' a v) ∧
    (∀ (O : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ), Oᵀ * O = 1 → (ε = 1 ∨ ε = -1) → ∀ M J : (n : ℕ) → Tensor n, (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
        (∀ n, rotT Oᵀ (M n) ∈ stf n ∧ (ε * O.det) • rotT Oᵀ (J n) ∈ stf n) ∧ (FactorialClass (fun n => rotT Oᵀ (M n)) ↔ FactorialClass M) ∧
        (FactorialClass (fun n => (ε * O.det) • rotT Oᵀ (J n)) ↔ FactorialClass J) ∧
        ((ε * O.det) • rotT Oᵀ (J 0) = 0 ↔ J 0 = 0) ∧ ∀ (ℓ : ℕ) (a : ℝ) (v : Tensor 1) (M' J' : Tensor (1 + ℓ)),
          IsCenteredBy (rotT Oᵀ (M ℓ)) ((ε * O.det) • rotT Oᵀ (J ℓ)) (rotT Oᵀ M')
            ((ε * O.det) • rotT Oᵀ J') a (rotT Oᵀ v) ↔ IsCenteredBy (M ℓ) (J ℓ) M' J' a v) ∧
    (∀ (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ),
      IsUnit A.det → (∀ μ ν, ContDiffAt ℝ 3 (fun q => G q μ ν) (A *ᵥ p) ∧ ContDiffAt ℝ 3 (fun q => (G q)⁻¹ μ ν) (A *ᵥ p)) →
      (∀ᶠ q in 𝓝 (A *ᵥ p), (G q).det ≠ 0 ∧ (G q)ᵀ = G q) → (∀ b d, ricci (fun q => Aᵀ * G (A *ᵥ q) * A) (fun q => (Aᵀ * G (A *ᵥ q) * A)⁻¹) b d p =
        ∑ l, ∑ j, A l b * A j d * ricci G (fun q => (G q)⁻¹) l j (A *ᵥ p)) ∧
      (IsLorentzian (G (A *ᵥ p)) → IsLorentzian (Aᵀ * G (A *ᵥ p) * A))) ∧
    ∀ (F : E3 → E3) (γ γ' : E3 → (E3 →L[ℝ] E3)) (R₀ C c₀ : ℝ), 0 < R₀ → 0 < c₀ →
      (∀ y, R₀ ≤ ‖y‖ → DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ (fderiv ℝ F) y ∧ ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ C / ‖y‖ ^ 3 ∧ ‖γ y - 1‖ ≤ C / ‖y‖ ^ 2 ∧
        ‖γ' y - 1‖ ≤ C / ‖y‖ ^ 2 ∧ c₀ * ‖y‖ ≤ ‖F y‖ ∧ (fderiv ℝ F y).adjoint ∘L (γ' (F y) ∘L fderiv ℝ F y) = γ y) →
      ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ (∃ Mo : Matrix (Fin 3) (Fin 3) ℝ, Mo.transpose * Mo = 1 ∧
          Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) Mo = O) ∧ ∃ c : E3, ∃ K : ℝ,
        (∀ y, 4 * R₀ ≤ ‖y‖ → ‖fderiv ℝ F y - O‖ ≤ K / ‖y‖ ^ 2 ∧ ‖F y - (O y + c)‖ ≤ K / ‖y‖) ∧
        ∀ n : E3, ‖n‖ = 1 → ∀ C₂ T : ℝ, 0 ≤ C₂ → 4 * R₀ ≤ T → C₂ < T ^ 2 → (∀ R, 4 * R₀ ≤ R → ‖fderiv ℝ (fderiv ℝ F) (R • n) n n‖ ≤
            C₂ * (‖F (R • n) - (O (R • n) + c)‖ / R ^ 4 + ‖fderiv ℝ F (R • n) n - O n‖ / R ^ 3)) →
          ∀ R, T ≤ R → F (R • n) = O (R • n) + c := by
  sorry
/-! ## The completion machinery: straightening, Lemma 14, Schauder and nested balls -/
/-- **Asymptotically flat Levi-Civita data** on `|y| ≥ ρ₀ > 0`: `γ` is symmetric, and on `|y| ≥ ρ₀` differentiable with
`|γ(y)(u, v) - ⟨u, v⟩| ≤ Cγ |y|^{-3/2} |u| |v|`; `Γ` is its Levi-Civita connection (Koszul: `γ(Γ(u, v), w) = ½ (∂_u γ(w, v)
+ ∂_v γ(w, u) - ∂_w γ(u, v))`), differentiable with `‖Γ‖ ≤ C |y|^{-5/2}`, `‖DΓ‖ ≤ C |y|^{-7/2}`, `C ≥ 0`. -/
def IsAFConnection (γ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (C Cγ ρ₀ : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ Cγ ∧ 0 < ρ₀ ∧ (∀ y u v, γ y u v = γ y v u) ∧ ∀ y : E3, ρ₀ ≤ ‖y‖ →
    DifferentiableAt ℝ γ y ∧ DifferentiableAt ℝ Γ y ∧ (∀ u v w, γ y (Γ y u v) w =
      (1 / 2) * (fderiv ℝ γ y u w v + fderiv ℝ γ y v w u - fderiv ℝ γ y w u v)) ∧
    (∀ u v, |γ y u v - inner ℝ u v| ≤ Cγ * ‖y‖ ^ (-(3 / 2 : ℝ)) * ‖u‖ * ‖v‖) ∧
    ‖Γ y‖ ≤ C * ‖y‖ ^ (-(5 / 2 : ℝ)) ∧ ‖fderiv ℝ Γ y‖ ≤ C * ‖y‖ ^ (-(7 / 2 : ℝ))
/-- The punctured ball `0 < |x| < r`. -/ noncomputable def punct (r : ℝ) : Set E3 := Metric.ball 0 r \ {0}
/-- Iterated coordinate derivative `∂_{l₁} ⋯ ∂_{lₖ} f`. -/ noncomputable def ddl : List (Fin 3) → (E3 → ℝ) → E3 → ℝ
  | [], f => f
  | i :: l, f => dd i (ddl l f)
/-- Real Hölder bound `|u(x) - u(y)| ≤ K |x - y|^μ` on `S`. -/ def HolderOn (μ K : ℝ) (S : Set E3) (u : E3 → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ K * dist x y ^ μ
/-- `C^{0,μ}(S)` norm `sup_S |u| + sup_{x ≠ y} |u x - u y| / |x - y|^μ` (extended real). -/
noncomputable def c0N (μ : ℝ) (S : Set E3) (u : E3 → ℝ) : ℝ≥0∞ :=
  (⨆ x ∈ S, ENNReal.ofReal |u x|) + ⨆ x ∈ S, ⨆ y ∈ S, ⨆ (_ : x ≠ y), ENNReal.ofReal (|u x - u y| / dist x y ^ μ)
/-- `C^{j,μ}(S)` norm `max_{|l| ≤ j} ‖∂_l u‖_{C^{0,μ}(S)}`. -/ noncomputable def cjNorm (μ : ℝ) (j : ℕ) (S : Set E3) (u : E3 → ℝ) : ℝ≥0∞ :=
  ⨆ (l : List (Fin 3)) (_ : l.length ≤ j), c0N μ S (ddl l u)
/-- Morrey–Nirenberg norm `‖v‖_{j,D} = sup_{½ ≤ ρ < 1, n} (n+1)²(1-ρ)ⁿ/(Dⁿ n!) M_{n,j}(v, ρ)`,
`M_{n,j}(v, ρ) = max_{|l| = n} ‖∂_l v‖_{C^{j,μ}(B̄_ρ)}`. -/
noncomputable def xNorm (μ : ℝ) (j : ℕ) (D : ℝ) (v : E3 → ℝ) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ) (_ : ρ ∈ Ico (1 / 2 : ℝ) 1) (n : ℕ), ENNReal.ofReal ((n + 1) ^ 2 * (1 - ρ) ^ n / (D ^ n * n.factorial)) *
      ⨆ (l : List (Fin 3)) (_ : l.length = n), cjNorm μ j (Metric.closedBall 0 ρ) (ddl l v)
/-- Radial average `(E + c)⁻¹ v (x) = ∫₀¹ t^{c-1} v(t x) dt` (`c ≥ 1`). -/ noncomputable def radAvg (c : ℕ) (v : E3 → ℝ) (x : E3) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (c - 1) * v (t • x)
/-- The trace norm is the infimum of the norms of extensions with the given boundary values. -/
noncomputable def traceNorm (μ : ℝ) (b : E3 → ℝ) : ℝ≥0∞ :=
  ⨅ v : {v : E3 → ℝ // ContDiffOn ℝ 2 v (Metric.ball 0 1) ∧ ContinuousOn v (Metric.closedBall 0 1) ∧
    EqOn v b (Metric.sphere 0 1)}, cjNorm μ 2 (Metric.ball 0 1) v.1
/-- Classical Dirichlet solution. Continuity on the closed ball links the prescribed
boundary values to the interior equation, ruling out assignments only on the sphere. -/
structure SolvesDirichlet (u f b : E3 → ℝ) : Prop where
  regular : ContDiffOn ℝ 2 u (Metric.ball 0 1)
  continuous : ContinuousOn u (Metric.closedBall 0 1)
  lapl_eq : EqOn (lapl u) f (Metric.ball 0 1)
  trace : EqOn u b (Metric.sphere 0 1)
/-- A Dirichlet operator on the unit ball for finite Hölder forcing and boundary trace norms. Every such problem has a
classical solution continuous on the closed ball, and smooth forcing gives interior smoothness. -/
structure DirichletSchauderB1 (μ : ℝ) where
  sol : (E3 → ℝ) → (E3 → ℝ) → E3 → ℝ
  C₀ : ℝ
  one_le_C₀ : 1 ≤ C₀
  solves : ∀ f b, cjNorm μ 0 (Metric.ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ → SolvesDirichlet (sol f b) f b
  smooth : ∀ f b, cjNorm μ 0 (Metric.ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
    ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) (sol f b) (Metric.ball 0 1)
  schauder : ∀ f b, cjNorm μ 0 (Metric.ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
    cjNorm μ 2 (Metric.ball 0 1) (sol f b) ≤ ENNReal.ofReal C₀ * (traceNorm μ b + cjNorm μ 0 (Metric.ball 0 1) f)
/-- Theorem 3(a) in arbitrary product charts. A finite escaping unit-speed curve tests failure
of completeness. The boundary has smooth local extensions. Both finite affine ends are tested. -/
def AtlasCompleteness : Prop :=
  ∀ (I X : Type) [TopologicalSpace X] [T2Space X] [PreconnectedSpace X] [LocallyCompactSpace X]
    [Nonempty X] (e : I → OpenPartialHomeomorph E3 X) (K : Set X)
    (g : I → E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (V : X → ℝ) (α : I → ChartPoint → ChartPoint),
    let F := fun i j => (e j).symm ∘ e i; let A := fun i (y u : E3) => α i y.ofLp ⬝ᵥ u.ofLp
    let B : I → SpaceTime := fun i p => let y := WithLp.toLp 2 (spat p)
      stationaryMetric (V (e i y)) (α i (spat p))
        (Matrix.of fun j k => g i y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))
    IsCompact K → (∀ x, x ∉ K ↔ ∃ i, x ∈ (e i).target) →
    (∀ i j, ∀ y ∈ (e i).source, e i y ∈ (e j).target → let D := fderiv ℝ (F i j) y
      ContDiffAt ℝ ∞ (F i j) y ∧ (∀ u w, g i y u w = g j (F i j y) (D u) (D w)) ∧ ∀ u, A i y u = A j (F i j y) (D u)) →
    (∀ i, ∀ y ∈ (e i).source, ContDiffAt ℝ ∞ (g i) y ∧ (∀ u w, g i y u w = g i y w u) ∧
      (∀ u, u ≠ 0 → 0 < g i y u u) ∧ 0 < V (e i y) ∧ ContDiffAt ℝ ∞ (V ∘ e i) y ∧
      ContDiffAt ℝ ∞ (α i) y.ofLp ∧ ∀ j k, ricci (B i) (fun p => (B i p)⁻¹) j k (event 0 y) = 0) →
    (∀ x ∈ K, ∃ U ∈ 𝓝 x, IsOpen U ∧ ∃ φ : X → E3, ContinuousOn φ U ∧ InjOn φ U ∧
      ∃ (H : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (N : E3 → ℝ) (a : E3 → E3 →L[ℝ] ℝ), (∀ᶠ y in 𝓝 (φ x), ContDiffAt ℝ ∞ H y ∧ (∀ u w, H y u w = H y w u) ∧
        (∀ u, u ≠ 0 → 0 < H y u u) ∧ ContDiffAt ℝ ∞ N y ∧ 0 < N y ∧ ContDiffAt ℝ ∞ a y) ∧
      (∀ z ∈ U, z ∉ K → V z = N (φ z)) ∧ ∀ i, ∀ y ∈ (e i).source, e i y ∈ U →
        let D := fderiv ℝ (φ ∘ e i) y
        ContDiffAt ℝ ∞ (φ ∘ e i) y ∧ D.IsInvertible ∧ (∀ u w, g i y u w = H (φ (e i y)) (D u) (D w)) ∧ ∀ u, A i y u = a (φ (e i y)) (D u)) →
    let complete := fun p : ℝ => ∀ b : ℝ, 0 < b → ∀ d : ℝ → X, Tendsto d (𝓝[>] 0) (cocompact X) →
      (∀ t ∈ Ioo (0:ℝ) b, ∃ i, ∀ᶠ s in 𝓝 t, d s ∈ (e i).target ∧ let q := (e i).symm ∘ d
        ContDiffAt ℝ ∞ q s ∧ V (d s) ^ (-p) * g i (q s) (deriv q s) (deriv q s) = 1) → False
    let geo := fun (c : ℝ → ℝ × X) (t : ℝ) => ∃ i, ∀ᶠ s in 𝓝 t, (c s).2 ∈ (e i).target ∧
      let q := fun r => ((c r).1,(e i).symm (c r).2); let P := fun (x u w : ℝ × E3) => event u.1 u.2 ⬝ᵥ B i (event x.1 x.2) *ᵥ event w.1 w.2
      HasDerivAt q (deriv q s) s ∧ DifferentiableAt ℝ (deriv q) s ∧ ∀ w,
        HasDerivAt (fun r => P (q r) (deriv q r) w) (fderiv ℝ (fun y => P y (deriv q s) (deriv q s)) (q s) w / 2) s
    let arrives := fun c : ℝ → ℝ × X => ∃ z, Tendsto c (𝓝[>] (0:ℝ)) (𝓝 z) ∧ (z.2 ∈ K ∨ ∃ d : ℝ → ℝ × X, d 0 = z ∧ geo d 0 ∧ d =ᶠ[𝓝[>] (0:ℝ)] c)
    (¬ complete 0 → ∃ (b : ℝ) (c : ℝ → X), 0 < b ∧ Tendsto c (𝓝[>] 0) (cocompact X) ∧ (∀ t ∈ Ioo 0 b, c t ∉ K ∧ ∀ i, c t ∈ (e i).target →
        let q := (e i).symm ∘ c
        ContDiffAt ℝ ∞ q t ∧ g i (q t) (deriv q t) (deriv q t) = 1 ∧
          ∀ w, HasDerivAt (fun s => g i (q s) (deriv q s) w) (fderiv ℝ (g i) (q t) w (deriv q t) (deriv q t) / 2) t) ∧
      ∀ a d : ℝ, 0 < a → a ≤ d → d ≤ b/2 → |Real.log (V (c d))/2 - Real.log (V (c a))/2| ≤ Real.log (d/a)/2 + 3) ∧
    ((∀ a b : ℝ, a < b → ∀ c, (∀ t ∈ Ioo a b, geo c t) → arrives (fun t => c (a+t)) ∧ arrives (fun t => c (b-t))) ↔ complete 0) ∧
    (∀ p : ℝ, |p| < 2 → (complete p ↔ complete 0)) ∧ (complete 0 → ∀ p : ℝ, |p| ≤ 2 → complete p)

/-- Radial equivalence on a punctured ball. The left side uses the physical metric and the right side includes both the
Euler equation and reconstruction by an integrable kernel. -/
def RadialEquivalence : Prop :=
  ∀ (R : ℝ) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (U : Fin 2 → E3 → ℝ),
    let weighted := fun (p : ℝ) (f : E3 → ℝ) => ∀ l : List (Fin 3), l.length ≤ 5 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[≠] (0:E3), |ddl l f x| ≤ C * ‖x‖ ^ (p - l.length)
    let g : ChartMetric := fun z => G (WithLp.toLp 2 z); let u := fun k (z : ChartPoint) => U k (WithLp.toLp 2 z)
    let c := fun z => (sqRadius z ^ 2)⁻¹; let q := fun z => c z • g z
    let qi := fun z => (c z)⁻¹ • (g z)⁻¹; let Z := fun k z => Real.sqrt (sqRadius z) * u k z
    let Y := fun z => ![Z 0 z, Z 1 z, Real.sqrt (1 + 4 * sqRadius z * ernstP (u 0) (u 1) z) / 2]
    0 < R → (∀ x ∈ punct R, ∀ i j, ContDiffAt ℝ 5 (fun y => G y i j) x) → (∀ x ∈ punct R, ∀ k, ContDiffAt ℝ 5 (U k) x) →
    (∀ i j, weighted (3/2) (fun x => G x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) →
    (∀ k, weighted 0 (U k)) → (∀ x ∈ punct R, (G x).PosDef) → (∀ x ∈ punct R, G x *ᵥ WithLp.ofLp x = WithLp.ofLp x) → ((∀ x ∈ punct R,
      let z := WithLp.ofLp x
      (∀ i j, ricci q qi i j z = stressY Y i j z) ∧ ∀ k, covLap q qi (Z k) z = 2 * (∑ i, ∑ j, qi z i j * stressY Y i j z) * Z k z) ↔
    ∀ x ∈ punct R,
      let z := WithLp.ofLp x; let W := eulerM g; let P := ernstPi (u 0) (u 1) z; let H := ernstH (u 0) (u 1) z
      eulerM W z - W z = -(2 : ℝ) • (P • (sqRadius z • g z - Matrix.vecMulVec z z) +
          (2 : ℝ) • (sqRadius z • radialK z (g z) H)) + (1/2:ℝ) • (W z * (g z)⁻¹ * W z) ∧
      (∀ i j, IntervalIntegrable (fun t : ℝ => W (t • z) i j / t) MeasureTheory.volume 0 1 ∧
        g z i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + ∫ t in (0:ℝ)..1, W (t • z) i j / t) ∧
      ∀ k, sqRadius z * covLap g (fun y => (g y)⁻¹) (u k) z = (4 * sqRadius z * (P + sqRadius z * ((g z)⁻¹ * H).trace) -
          1/2 * ((g z)⁻¹ * W z).trace) * u k z)

/-- Exterior fields have no regularity or positivity requirements on the discarded interior. -/
structure Exterior where
  Q : E3 → Matrix (Fin 3) (Fin 3) ℝ
  v : E3 → ℝ
  α : X₃ → X₃
noncomputable def Exterior.metric (E : Exterior) (p : X₄) :=
  let x := WithLp.toLp 2 (spat p)
  stationaryMetric (E.v x) (E.α (spat p)) (E.Q x)
def Exterior.Valid (E : Exterior) : Prop :=
  (CompleteTowardInfinity E.Q ∨ CompleteTowardInfinity (fun x => (E.v x)⁻¹ • E.Q x)) ∧
  ∀ᶠ x in comap (fun x : E3 => ‖x‖) atTop, (E.Q x).PosDef ∧ 0 < E.v x ∧
    (∀ i j, ContDiffAt ℝ ∞ (fun y => E.Q y i j) x) ∧ ContDiffAt ℝ ∞ E.v x ∧ ContDiffAt ℝ ∞ E.α (WithLp.ofLp x) ∧
    ∀ i j, ricci E.metric (fun y => (E.metric y)⁻¹) i j (Fin.cons 0 (WithLp.ofLp x)) = 0
def Pullback (l r : Filter X₄) (g h : SpaceTime) (Φ Ψ : X₄ → X₄) : Prop :=
  Tendsto Φ l r ∧ Tendsto Ψ r l ∧ Ψ ∘ Φ =ᶠ[l] id ∧ Φ ∘ Ψ =ᶠ[r] id ∧ (∀ᶠ p in l, ContDiffAt ℝ ∞ Φ p) ∧ (∀ᶠ p in r, ContDiffAt ℝ ∞ Ψ p) ∧
  ∀ᶠ p in l, let D := Matrix.of fun i a => pd a (fun z => Φ z i) p
    Dᵀ * h (Φ p) * D = g p
def OrientedIso (g h : SpaceTime) : Prop :=
  ∃ Φ Ψ, Pullback outer outer g h Φ Ψ ∧ (∀ᶠ p in outer, 0 < (Matrix.of fun i a => pd a (fun z => Φ z i) p).det) ∧
    ∀ᶠ p in outer, let K : X₄ := Pi.single 0 1
      fderiv ℝ Φ p K ⬝ᵥ (h (Φ p) *ᵥ K) < 0
def Exterior.Represents (E : Exterior) (A : CompletedEnd) : Prop :=
  A.Valid ∧ A.Centered ∧ ∃ Φ Ψ, Pullback innerEnd outer A.metric E.metric Φ Ψ ∧
    (∃ a : ℝ, 0 < a ∧ Tendsto (fun x => a * Real.sqrt (E.v x)) (comap (fun x => ‖x‖) atTop) (𝓝 1) ∧
      ∀ᶠ p in innerEnd, fderiv ℝ Φ p (Pi.single 0 1) = a • Pi.single 0 1) ∧
    ∀ᶠ p in innerEnd, (Matrix.of fun i j => pd j (fun z => Φ z i) p).det < 0
/-- Corollary 4 on the unfilled exterior with either intrinsic completeness condition. -/ def FullClassification : Prop :=
  (∀ E : Exterior, E.Valid → ∃ A, E.Represents A) ∧ (∀ A : CompletedEnd, A.Valid → A.Centered →
    ∃ (E : Exterior) (B : CompletedEnd), E.Valid ∧ E.Represents B ∧ B.moments = A.moments) ∧
  (∀ E F : Exterior, E.Valid → F.Valid → ∀ A B, E.Represents A → F.Represents B →
    (OrientedIso E.metric F.metric ↔ ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 ∧ O.det = 1 ∧
      ∀ n, A.moments.1 n = rotT Oᵀ (B.moments.1 n) ∧ A.moments.2 n = rotT Oᵀ (B.moments.2 n))) ∧
  ∀ E : Exterior, E.Valid → ∀ A, E.Represents A → (OrientedIso E.metric (fun _ => minkowski) ↔ A.moments = 0)
/-- Theorem 3 on a stationary exterior with a smooth filling. Orbit completeness gives positive cubic volume growth and an
analytic vacuum completion with the normalized clock. Completeness toward infinity is measured by the actual exterior
distance. Affine geodesics of the filled spacetime satisfy the Euler–Lagrange equations. -/
def PhysicalCompleteness : Prop :=
  ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (v : E3 → ℝ) (α : ChartPoint → ChartPoint),
    let Q := fun x => Matrix.of fun i j => g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let G : SpaceTime := fun p => stationaryMetric (v (WithLp.toLp 2 (spat p))) (α (spat p))
      (Q (WithLp.toLp 2 (spat p)))
    let B := fun (x u w : ℝ × E3) => event u.1 u.2 ⬝ᵥ G (event x.1 x.2) *ᵥ event w.1 w.2
    ContDiff ℝ ∞ g → (∀ x a b, g x a b = g x b a) → (∀ x a, a ≠ 0 → 0 < g x a a) → ContDiff ℝ ∞ v → (∀ x, 0 < v x) → ContDiff ℝ ∞ α →
    (∀ᶠ x in comap (fun z : E3 => ‖z‖) atTop, ∀ i j, ricci G (fun p => (G p)⁻¹) i j (event 0 x) = 0) → (CompleteTowardInfinity Q →
      let V := fun R => ∫⁻ x in {x | exteriorDistance Q 0 x 0 < ENNReal.ofReal R}, ENNReal.ofReal √(Q x).det
      (∀ R, V R < ⊤) ∧ (∃ b, 0 < b ∧ Tendsto (fun R => (V R).toReal / R^3) atTop (𝓝 b)) ∧ ∃ (A : CompletedEnd) (a : ℝ) (Φ Ψ : X₄ → X₄),
      A.Valid ∧ 0 < a ∧ Tendsto (fun x => a * √(v x)) (comap (fun x => ‖x‖) atTop) (𝓝 1) ∧
      Tendsto Φ innerEnd outer ∧ Tendsto Ψ outer innerEnd ∧ Ψ ∘ Φ =ᶠ[innerEnd] id ∧ Φ ∘ Ψ =ᶠ[outer] id ∧
      (∀ᶠ p in innerEnd, ContDiffAt ℝ ∞ Φ p) ∧ (∀ᶠ p in outer, ContDiffAt ℝ ∞ Ψ p) ∧
      (∀ᶠ p in innerEnd, fderiv ℝ Φ p (Pi.single 0 1) = a • Pi.single 0 1) ∧
      ∀ᶠ p in innerEnd, let D := Matrix.of fun i j => pd j (fun z => Φ z i) p
        D.det < 0 ∧ Dᵀ * G (Φ p) * D = A.metric p) ∧
    (CompleteTowardInfinity (fun x => (v x)⁻¹ • Q x) ↔ CompleteTowardInfinity Q) ∧
    (∀ p : ℝ, |p| < 2 → (CompleteTowardInfinity (fun x => (v x)^(-p) • Q x) ↔ CompleteTowardInfinity Q)) ∧
    (CompleteTowardInfinity Q → ∀ p : ℝ, |p| ≤ 2 → CompleteTowardInfinity (fun x => (v x)^(-p) • Q x)) ∧
    ((∀ x u : ℝ × E3, ∃ X U : ℝ → ℝ × E3, X 0 = x ∧ U 0 = u ∧
      ∀ t, HasDerivAt X (U t) t ∧ DifferentiableAt ℝ U t ∧ ∀ w, HasDerivAt (fun s => B (X s) (U s) w)
          (fderiv ℝ (fun y => B y (U t) (U t)) (X t) w / 2) t) ↔ CompleteTowardInfinity Q)
/-- Bounds on every covariant derivative of the curvature of g, in the g norm, for the indicated distance to the center. -/
def ExteriorCurvatureDecay (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (d : E3 → ℝ) (r : ℝ) : Prop :=
  ∀ (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (D : ∀ k : ℕ, E3 → ContinuousMultilinearMap ℝ (fun _ : Fin (k+3) => E3) E3),
    ContDiff ℝ ∞ Γ → (∀ x u v, Γ x u v = Γ x v u) → (∀ x u v w, fderiv ℝ g x u v w = g x (Γ x u v) w + g x v (Γ x u w)) → (∀ k, ContDiff ℝ ∞ (D k)) →
    (∀ x a b c, D 0 x ![a,b,c] = fderiv ℝ Γ x a b c - fderiv ℝ Γ x b a c + Γ x a (Γ x b c) - Γ x b (Γ x a c)) →
    (∀ k x u (V : Fin (k+3) → E3), D (k+1) x (Fin.cons u V) = fderiv ℝ (D k) x u V + Γ x u (D k x V) -
        ∑ i, D k x (Function.update V i (Γ x u (V i)))) →
    ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x, r < d x → ∀ V, √(g x (D k x V) (D k x V)) ≤ M / d x ^ (k+2) * ∏ i, √(g x (V i) (V i))

/-- Appendix A. Curvature decay and exterior Ricci positivity give a positive cubic limit. The stationary harmonic
equations alone imply the sharp Euclidean limit uniformly in the center and a smooth exterior chart with decay at every
derivative order. -/
def CubicGrowth : Prop :=
  ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ),
    let Q := fun x => Matrix.of fun i j => g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let q : ChartMetric := fun z => Q (WithLp.toLp 2 z); let qi := fun z => (q z)⁻¹
    let V := fun o R => ∫⁻ x in {x | exteriorDistance Q 0 x o < ENNReal.ofReal R}, ENNReal.ofReal √(Q x).det
    let exterior := comap (fun x : E3 => ‖x‖) atTop; let flat : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
    ContDiff ℝ ∞ g → (∀ x a b, g x a b = g x b a) → (∀ x a, a ≠ 0 → 0 < g x a a) →
    CompleteTowardInfinity Q → (∀ o R, V o R < ⊤) ∧ (∀ (o : E3) (r : ℝ), 0 ≤ r →
      let d := fun x => (exteriorDistance Q 0 x o).toReal
      (∀ x, r < d x → ∀ u : E3, 0 ≤ ∑ i, ∑ j, u i * (u j * ricci q qi j i (WithLp.ofLp x))) → ExteriorCurvatureDecay g d r →
      let A := fun R => ((V o R).toReal - (V o r).toReal) / (R-r)^3
      AntitoneOn A (Ioi r) ∧ ∃ b, 0 < b ∧ Tendsto A atTop (𝓝 b) ∧ Tendsto (fun R => (V o R).toReal / R^3) atTop (𝓝 b)) ∧
    ∀ v w : E3 → ℝ,
      let a := fun z : ChartPoint => v (WithLp.toLp 2 z); let b := fun z : ChartPoint => w (WithLp.toLp 2 z)
      (∀ᶠ x in exterior,
        let z := WithLp.ofLp x; let P := fun f h : ChartPoint → ℝ => ∑ i, ∑ j, qi z i j * (pd i f z * pd j h z)
        0 < v x ∧ ContDiffAt ℝ ∞ v x ∧ ContDiffAt ℝ ∞ w x ∧ (∀ i j, ricci q qi i j z = (pd i a z * pd j a z + pd i b z * pd j b z) / (2 * a z ^ 2)) ∧
        covLap q qi a z = (a z)⁻¹ * (P a a - P b b) ∧ covLap q qi b z = 2 * (a z)⁻¹ * P a b) →
      TendstoUniformly (fun R o => (V o R).toReal / R^3) (fun _ => Real.pi * 4 / 3) atTop ∧
      (∀ η, η < Real.pi*4/3 * (1/20)^3 → ∀ᶠ S : ℝ in atTop, ∀ x, η*S^3 ≤ (V x (S/20)).toReal) ∧ (∀ o : E3,
        let d := fun x => (exteriorDistance Q 0 x o).toReal; let K := {z : E3 | ‖z‖ ∈ Icc (1/8 : ℝ) 16}
        (∀ S : ℝ, 0 ≤ S → ∃ x, d x = S) ∧ ∃ e : OpenPartialHomeomorph E3 E3,
        (∀ x ∈ e.source, ContDiffAt ℝ ∞ e x) ∧ (∀ x ∈ e.target, ContDiffAt ℝ ∞ e.symm x) ∧
        (∀ᶠ S : ℝ in atTop, (∀ u ∈ K, S • u ∈ e.target) ∧ ∀ x, 1/4 ≤ d x/S → d x/S ≤ 4 → x ∈ e.source ∧ S⁻¹ • e x ∈ K) ∧
        TendstoUniformlyOn (fun S u => d (e.symm (S • u))/S) (fun u => ‖u‖) atTop K ∧ ∀ m : ℕ, TendstoUniformlyOn (fun S : ℝ =>
          let F : E3 → E3 := fun z => e.symm (S • z)
          iteratedFDeriv ℝ m (fun u => (S^2)⁻¹ • (g (F u)).bilinearComp (fderiv ℝ F u) (fderiv ℝ F u) - flat))
          (fun _ => 0) atTop K) ∧
      ∃ e : OpenPartialHomeomorph E3 E3, (∀ᶠ x in exterior, x ∈ e.source) ∧ (∀ᶠ x in exterior, x ∈ e.target) ∧ Tendsto e exterior exterior ∧
        Tendsto e.symm exterior exterior ∧ (∀ᶠ x in exterior, ContDiffAt ℝ ∞ e x) ∧
        (∀ᶠ x in exterior, ContDiffAt ℝ ∞ e.symm x) ∧ ∀ m : ℕ, Tendsto (fun x => ‖x‖ ^ m * ‖iteratedFDeriv ℝ m (fun y =>
          (g (e.symm y)).bilinearComp (fderiv ℝ e.symm y) (fderiv ℝ e.symm y) - flat) x‖)
          exterior (𝓝 0)

/-- For each excluded exponent the rescaled metric can be complete
at infinity on a vacuum tail with an incomplete orbit metric. -/
def PhysicalSharpness : Prop :=
  ∀ p : ℝ, 2 ≤ |p| → ∃ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (v : E3 → ℝ),
    let Q := fun x => Matrix.of fun i j => g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let G : SpaceTime := fun p => stationaryMetric (v (WithLp.toLp 2 (spat p))) 0
      (Q (WithLp.toLp 2 (spat p)))
    ContDiff ℝ ∞ g ∧ (∀ x a b, g x a b = g x b a) ∧ (∀ x a, a ≠ 0 → 0 < g x a a) ∧
    ContDiff ℝ ∞ v ∧ (∀ x, 0 < v x) ∧ (∀ᶠ x in comap (fun z : E3 => ‖z‖) atTop, ∀ i j, ricci G (fun p => (G p)⁻¹) i j (event 0 x) = 0) ∧
    ¬ CompleteTowardInfinity Q ∧ CompleteTowardInfinity (fun x => (v x)^(-p) • Q x)
/-- Theorems 2 and 3. Completeness and the limiting conformal powers are treated in arbitrary product charts. An arbitrary
ball exterior with either intrinsic completeness condition admits a normalized analytic chart. Centered data classify the
original exterior up to oriented isometry. Either decay condition of Theorem 2 also gives analytic radial fields and the
spacetime pullback. A punctured orbit isometry of smooth completions with C² defining functions extends smoothly and
conformally with multiplier one. The estimates below include uniqueness for outgoing geodesics in a weighted ball, the
Gauss identity, a curved test metric, the removable-singularity argument of Lemma 14, interior Schauder bounds and the
nested-ball product and radial-average estimates. The Dirichlet operator exists with the stated boundary trace and norm
bound. The analytic fixed point agrees with a finite C²,μ solution of the same trace under the stated difference estimate.
The radial average of the cubic supplies a nonlinear example. -/
theorem completion_straightening_and_nested_ball_analyticity :
    PhysicalCompletion ∧ SmoothComparison ∧ AtlasCompleteness ∧ PhysicalCompleteness ∧ PhysicalSharpness ∧
    FullClassification ∧ SharpInverse ∧ RadialEquivalence ∧ CubicGrowth ∧
    ((∀ (γ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (C Cγ ρ₀ : ℝ) (n : E3)
        (R₀ : ℝ), IsAFConnection γ Γ C Cγ ρ₀ → ‖n‖ = 1 → max (max 1 (2 * ρ₀)) (max (128 * C) ((384 * C) ^ 2)) ≤ R₀ →
        ∃ w : ℝ → E3, ContDiffOn ℝ 2 w (Ioi R₀) ∧ (∀ R, R₀ < R → ‖w R‖ ≤ 64 * C * R ^ (-(1 / 2 : ℝ)) ∧ ‖deriv w R‖ ≤ 64 * C * R ^ (-(3 / 2 : ℝ)) ∧
          deriv (deriv w) R + Γ (R • n + w R) (n + deriv w R) (n + deriv w R) = 0 ∧
          γ (R • n + w R) (n + deriv w R) (n + deriv w R) = 1) ∧
        (∀ w₁ v₁ : ℝ → E3, ContinuousOn w₁ (Ici R₀) → ContinuousOn v₁ (Ici R₀) →
          (∀ R, R₀ ≤ R → ‖w₁ R‖ ≤ 64 * C * R ^ (-(1 / 2 : ℝ)) ∧ ‖v₁ R‖ ≤ 64 * C * R ^ (-(3 / 2 : ℝ))) →
          (∀ R, R₀ ≤ R → w₁ R = -∫ s in Ioi R, (s - R) • Γ (s • n + w₁ s) (n + v₁ s) (n + v₁ s)) →
          (∀ R, R₀ ≤ R → v₁ R = ∫ s in Ioi R, Γ (s • n + w₁ s) (n + v₁ s) (n + v₁ s)) → ∀ R, R₀ ≤ R → w₁ R = w R ∧ (R₀ < R → v₁ R = deriv w R)) ∧
        ∀ Q T : ℝ → E3, (∀ R, R₀ < R → HasDerivAt Q (T R) R) → (∀ R, R₀ < R → fderiv ℝ γ (R • n + w R) (Q R) (n + deriv w R) (n + deriv w R) +
            2 * γ (R • n + w R) (T R) (n + deriv w R) = 0) →
          Tendsto (fun R => γ (R • n + w R) (n + deriv w R) (Q R)) atTop (𝓝 0) → ∀ R, R₀ < R → γ (R • n + w R) (n + deriv w R) (Q R) = 0) ∧
      (∀ (γy : E3 →L[ℝ] E3 →L[ℝ] ℝ) (A : E3 →L[ℝ] E3) (n : E3), ‖n‖ = 1 → γy (A n) (A n) = 1 →
        (∀ t, inner ℝ n t = 0 → γy (A n) (A t) = 0) → ∀ z, γy (A n) (A z) = inner ℝ n z) ∧
      ∃ Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3, (∀ y u v, Γ y u v = (-1 / (‖y‖ ^ 4 + ‖y‖ ^ 2)) •
          (inner ℝ y u • v + inner ℝ y v • u - inner ℝ u v • y)) ∧
        IsAFConnection
          (fun y => (1 + 1 / ‖y‖ ^ 2) • (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)) Γ 15 1 1 ∧
        ∀ y : E3, y ≠ 0 → Γ y y y ≠ 0) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (r C : ℝ),
      (∀ (W F : E3 → V) (W' : E3 → E3 →L[ℝ] V), (∀ y ∈ punct r, HasFDerivAt W (W' y) y) →
        (∀ y ∈ punct r, W' y y - W y = F y) → ContinuousOn F (punct r) → (∀ y ∈ punct r, ‖F y‖ ≤ C * ‖y‖ ^ 2) →
        Tendsto (fun y : E3 => ‖y‖⁻¹ * ‖W y‖) (𝓝[≠] 0) (𝓝 0) → ∀ x ∈ punct r, ‖W x‖ ≤ C * ‖x‖ ^ 2) ∧
      (∀ (g W : E3 → V) (g' : E3 → E3 →L[ℝ] V) (g₀ : V), (∀ y ∈ punct r, HasFDerivAt g (g' y) y) → (∀ y ∈ punct r, g' y y = W y) →
        ContinuousOn W (punct r) → (∀ y ∈ punct r, ‖W y‖ ≤ C * ‖y‖ ^ 2) → Tendsto g (𝓝[≠] 0) (𝓝 g₀) → ∀ x ∈ punct r, ‖g x - g₀‖ ≤ C / 2 * ‖x‖ ^ 2) ∧
      (∀ (M Mf : ℝ) (U f : E3 → V) (ψ : E3 → ℝ), ContDiffOn ℝ 2 U (punct r) →
        (∀ x ∈ punct r, ‖U x‖ ≤ M) → (∀ x ∈ punct r, Laplacian.laplacian U x = f x) →
        MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume → (∀ x ∈ punct r, ‖f x‖ ≤ Mf) → ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball 0 r → ∫ x, Laplacian.laplacian ψ x • U x = ∫ x, ψ x • f x) ∧
      (∀ (f : E3 → V) (f' : E3 → E3 →L[ℝ] V) (L : NNReal), 0 < r → (∀ y ∈ punct r, HasFDerivAt f (f' y) y) → (∀ y ∈ punct r, ‖f' y‖ ≤ L) →
        ∃ f₀ : V, Tendsto f (𝓝[punct r] 0) (𝓝 f₀) ∧ LipschitzOnWith L (Function.update f 0 f₀) (Metric.ball 0 r) ∧
          ∀ g : E3 → V, ContinuousOn g (Metric.ball 0 r) → EqOn g f (punct r) → EqOn g (Function.update f 0 f₀) (Metric.ball 0 r)) ∧
      ∀ (W₁ W₂ g₁ g₂ : E3 → V) (W₁' W₂' : E3 → E3 →L[ℝ] V) (g₀ : V) (Φ : E3 → V → V → V)
        (κ C₁ C₂ : ℝ), (∀ y ∈ punct r, HasFDerivAt W₁ (W₁' y) y ∧ HasFDerivAt W₂ (W₂' y) y) →
        (∀ y ∈ punct r, W₁' y y - W₁ y = Φ y (g₁ y) (W₁ y) ∧ W₂' y y - W₂ y = Φ y (g₂ y) (W₂ y)) →
        ContinuousOn (fun y => Φ y (g₁ y) (W₁ y)) (punct r) → ContinuousOn (fun y => Φ y (g₂ y) (W₂ y)) (punct r) →
        (∀ y ∈ punct r, ‖W₁ y‖ ≤ C₁ * ‖y‖ ^ 2 ∧ ‖W₂ y‖ ≤ C₂ * ‖y‖ ^ 2) → (∀ x ∈ punct r, g₁ x = g₀ + ∫ t in (0 : ℝ)..1, t⁻¹ • W₁ (t • x)) →
        (∀ x ∈ punct r, g₂ x = g₀ + ∫ t in (0 : ℝ)..1, t⁻¹ • W₂ (t • x)) → (∀ y ∈ punct r, ‖Φ y (g₁ y) (W₁ y) - Φ y (g₂ y) (W₂ y)‖ ≤
          κ * (‖g₁ y - g₂ y‖ + ‖W₁ y - W₂ y‖)) → 0 ≤ κ → κ ≤ 1 / 3 →
        ∀ x ∈ punct r, W₁ x = W₂ x ∧ g₁ x = g₂ x) ∧
    ∀ μ : ℝ, 0 < μ → μ < 1 → (∃ C : ℝ, 0 < C ∧ ∀ (w : E3 → ℝ) (x₀ : E3) (h A B : ℝ), 0 < h → 0 ≤ A → 0 ≤ B →
        ContDiffOn ℝ (⊤ : ℕ∞) w (Metric.ball x₀ h) → (∀ i, HolderOn μ A (Metric.ball x₀ h) (dd i w)) →
        HolderOn μ B (Metric.ball x₀ h) (lapl w) → ∀ i j, HolderOn μ (C * (A / h + B)) (Metric.ball x₀ (h / 2)) (dd i (dd j w)) ∧
          ∀ x ∈ Metric.ball x₀ (h / 2), |dd i (dd j w) x| ≤ C * h ^ μ * (A / h + B)) ∧
      (∀ (D a b : ℝ) (j c : ℕ) (u v : E3 → ℝ), 0 < D → 0 ≤ a → 0 ≤ b → 1 ≤ c →
        ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) v (Metric.ball 0 1) →
        (xNorm μ j D u ≤ ENNReal.ofReal a → xNorm μ j D v ≤ ENNReal.ofReal b → xNorm μ j D (fun x => u x * v x) ≤ ENNReal.ofReal (8 * 2 ^ j * a * b)) ∧
        xNorm μ j D (radAvg c v) ≤ xNorm μ j D v) ∧
      (∃ S : DirichletSchauderB1 μ, EqOn (S.sol (fun _ => -6) (fun _ => 0)) (fun x => 1 - ‖x‖ ^ 2) (Metric.closedBall 0 1)) ∧
      ∀ S : DirichletSchauderB1 μ, (∃ D₀ C₂ : ℝ, 1 ≤ D₀ ∧ 0 < C₂ ∧ ∀ D, D₀ ≤ D →
          ∀ (F : (E3 → ℝ) → E3 → ℝ) (b : E3 → ℝ) (K δ β : ℝ), 0 < δ → 0 ≤ K → 0 ≤ β →
            (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (Metric.ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) (F U) (Metric.ball 0 1)) →
            (∀ U, ContDiffOn ℝ (⊤ : ℕ∞) U (Metric.ball 0 1) → xNorm μ 2 D U ≤ ENNReal.ofReal δ → xNorm μ 0 D (F U) ≤ ENNReal.ofReal (K * δ ^ 3)) →
            (∀ U V, ContDiffOn ℝ (⊤ : ℕ∞) U (Metric.ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball 0 1) →
              xNorm μ 2 D U ≤ ENNReal.ofReal δ → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
              xNorm μ 0 D (fun x => F U x - F V x) ≤ ENNReal.ofReal (K * δ ^ 2) * xNorm μ 2 D (fun x => U x - V x)) →
            traceNorm μ b ≤ ENNReal.ofReal β → C₂ * (β + K * δ ^ 3) ≤ δ → C₂ * (K * δ ^ 2) ≤ 1 / 2 →
            ∃ Us : E3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Us (Metric.ball 0 1) ∧ xNorm μ 2 D Us ≤ ENNReal.ofReal δ ∧ EqOn (S.sol (F Us) b) Us (Metric.ball 0 1) ∧
              (∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball 0 1) → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
                EqOn (S.sol (F V) b) V (Metric.ball 0 1) → EqOn V Us (Metric.ball 0 1)) ∧
              AnalyticOnNhd ℝ Us (Metric.ball 0 (1 / 2)) ∧
              SolvesDirichlet (S.sol (F Us) b) (F Us) b ∧
              ∀ U : E3 → ℝ, SolvesDirichlet U (F U) b → cjNorm μ 2 (Metric.ball 0 1) U ≠ ⊤ →
                ∀ L : ℝ, 0 ≤ L → S.C₀ * L ≤ 1 / 2 → cjNorm μ 0 (Metric.ball 0 1) (fun x => F U x - F Us x) ≤
                  ENNReal.ofReal L * cjNorm μ 2 (Metric.ball 0 1) (fun x => U x - Us x) →
                EqOn U Us (Metric.ball 0 1) ∧ AnalyticOnNhd ℝ U (Metric.ball 0 (1 / 2))) ∧
        ∃ D₀ δ β : ℝ, 1 ≤ D₀ ∧ 0 < δ ∧ 0 < β ∧ ∀ D, D₀ ≤ D → ∀ b : E3 → ℝ,
          traceNorm μ b ≤ ENNReal.ofReal β → ∃ Us : E3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Us (Metric.ball 0 1) ∧
            xNorm μ 2 D Us ≤ ENNReal.ofReal δ ∧ EqOn (S.sol (radAvg 1 fun x => Us x * (Us x * Us x)) b) Us (Metric.ball 0 1) ∧
            AnalyticOnNhd ℝ Us (Metric.ball 0 (1 / 2)) := by
  sorry

end StationaryEnds.Challenge
