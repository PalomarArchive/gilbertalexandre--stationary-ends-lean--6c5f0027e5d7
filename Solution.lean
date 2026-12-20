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
/-- Representation costs of a germ in the weighted algebra of Lemma 5. -/
def germCosts (p : ℕ) (f : (Fin 3 → ℝ) → ℝ) : Set ℝ :=
  {c | ∃ a : (Fin 3 → ℕ) × ℕ → ℝ,
    HasSum (fun i => let n : ℕ := i.1 0 + i.1 1 + i.1 2 + 2 * i.2
                     |a i| * (((n+1:ℝ)^p) / (n.choose i.2 : ℝ))) c ∧
    ∀ᶠ x in 𝓝 0, HasSum (fun i => a i * ((∏ j, x j ^ i.1 j) * sqRadius x ^ i.2)) (f x)}
/-- Solve the flat Laplacian with vanishing harmonic parts in every degree. -/
def traceInverse (f g : (Fin 3 → ℝ) → ℝ) : Prop :=
  (germCosts 0 f).Nonempty ∧ (germCosts 2 g).Nonempty ∧
  (∀ᶠ x in 𝓝 0, ∑ i, pd i (pd i g) x = f x) ∧ ∀ n, stfProj n (taylorTensor n g) = 0
/-- Sharp quotient estimate, attained for the constant unit. -/
def SharpInverse : Prop :=
  (∀ f, (germCosts 0 f).Nonempty → ∃ g, traceInverse f g ∧
    ∀ h, traceInverse f h → h =ᶠ[𝓝 0] g) ∧
  (∀ f g, traceInverse f g → sInf (germCosts 2 g) ≤ 3/4 * sInf (germCosts 0 f)) ∧
  (∃ g, traceInverse 1 g ∧ sInf (germCosts 0 1) = 1 ∧ sInf (germCosts 2 g) = 3/4)

theorem sharp_inverse : SharpInverse := by
  unfold SharpInverse traceInverse
  simp_rw [stfProj_eq_lib]
  exact GermQuotient.sharp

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
def SphereIntegrable (u : E3 → ℝ) (R : ℝ) : Prop :=
  (∀ θ, IntervalIntegrable (fun φ => u (sph R θ φ) * (R ^ 2 * Real.sin θ))
    MeasureTheory.volume 0 (2 * Real.pi)) ∧
  IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
    u (sph R θ φ) * (R ^ 2 * Real.sin θ)) MeasureTheory.volume 0 Real.pi
noncomputable def admDensity (k : Fin 3 → Fin 3 → E3 → ℝ) (y : E3) : ℝ :=
  ∑ i, ∑ j, (dd j (k i j) y - dd i (k j j) y) * (y i / ‖y‖)
/-- ADM flux `(16π)⁻¹ ∫_{|y|=R} ∑ᵢⱼ (∂ⱼ k_{ij} - ∂ᵢ k_{jj}) yᵢ/|y| dA`, `dA = R² sin θ dθ dφ`. -/
noncomputable def admFlux (k : Fin 3 → Fin 3 → E3 → ℝ) (R : ℝ) : ℝ :=
  1 / (16 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    admDensity k (sph R θ φ) * (R ^ 2 * Real.sin θ)

open scoped ContDiff in
/-- Uniform decay at every Cartesian derivative order on the exterior. -/
def Falloff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℕ) (f : E3 → F) : Prop :=
  (∀ᶠ y in comap (fun z : E3 => ‖z‖) atTop, ContDiffAt ℝ ∞ f y) ∧
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in comap (fun z : E3 => ‖z‖) atTop,
    ‖iteratedFDeriv ℝ n f y‖ ≤ C / ‖y‖ ^ (p + n)
/-- Intrinsic length distance on a closed exterior, using C¹ paths. -/
noncomputable def exteriorDistance (q : E3 → Matrix (Fin 3) (Fin 3) ℝ) (R : ℝ) (x y : E3) : ℝ≥0∞ :=
  ⨅ c : ℝ → E3, ⨅ _ : ContDiff ℝ 1 c ∧ c 0 = x ∧ c 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, R ≤ ‖c s‖,
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal
      √(WithLp.ofLp (deriv c s) ⬝ᵥ (q (c s) *ᵥ WithLp.ofLp (deriv c s)))
/-- Finite intrinsic distance diverges along every escape to infinity. -/
def CompleteTowardInfinity (q : E3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : E3, R ≤ ‖x‖ →
    (∀ y : E3, R ≤ ‖y‖ → exteriorDistance q R x y < ⊤) ∧
    Tendsto (exteriorDistance q R x) (comap (fun z : E3 => ‖z‖) atTop) (𝓝 ⊤)

abbrev SpaceTime := (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
noncomputable def event (t : ℝ) (y : E3) : Fin 4 → ℝ := Fin.cons t (WithLp.ofLp y)
/-- The induced metric on the actual constant-time section. -/
noncomputable def slice (g : SpaceTime) (t : ℝ) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (g (event t y)).submatrix Fin.succ Fin.succ
/-- Second fundamental form using the future unit normal covector −dt/√(−g⁰⁰). -/
noncomputable def second (g : SpaceTime) (t : ℝ) (i j : Fin 3) (y : E3) : ℝ :=
  -christoffel g (fun p => (g p)⁻¹) 0 i.succ j.succ (event t y) / √(-(g (event t y))⁻¹ 0 0)
noncomputable def traceReversed (g : SpaceTime) (t : ℝ) (i j : Fin 3) (y : E3) : ℝ :=
  second g t i j y - (∑ a, ∑ b, (slice g t y)⁻¹ a b * second g t a b y) * slice g t y i j
noncomputable def momentumDensity (g : SpaceTime) (t : ℝ) (i : Fin 3) (y : E3) : ℝ :=
  ∑ j, traceReversed g t i j y * (y j / ‖y‖)
/-- Cartesian components of the ADM momentum flux on the coordinate sphere. -/
noncomputable def momentum (g : SpaceTime) (t : ℝ) (i : Fin 3) (R : ℝ) : ℝ :=
  1 / (8 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    momentumDensity g t i (sph R θ φ) * (R ^ 2 * Real.sin θ)
/-- Each time slice is eventually spacelike, complete toward infinity, with momentum (m, 0, 0, 0). -/
def SliceCharges (m : ℝ) (g : SpaceTime) : Prop :=
  (∀ t, (∀ᶠ y in comap (fun z : E3 => ‖z‖) atTop, (slice g t y).PosDef ∧ (g (event t y))⁻¹ 0 0 < 0) ∧
    CompleteTowardInfinity (slice g t) ∧
    (∀ i j, Falloff 2 (fun y => slice g t y i j -
      (1 + 2 * m / ‖y‖) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ∧ Falloff 3 (second g t i j)) ∧
    Tendsto (admFlux fun i j y => slice g t y i j) atTop (𝓝 m) ∧
    ∀ i, Tendsto (momentum g t i) atTop (𝓝 0)) ∧
  ∀ t, (∀ᶠ R in atTop, SphereIntegrable (admDensity fun i j y => slice g t y i j) R) ∧
    ∀ i, ∀ᶠ R in atTop, SphereIntegrable (momentumDensity g t i) R

/-- The metric and inverse have C³ components and the Ricci tensor vanishes.
The stationary fields give the monopole m and a shift of order |y|⁻².
Both the rest metric and the induced slices are complete toward infinity.
The two ADM energy fluxes tend to m, the slice momentum tends to zero and
the second fundamental form is O(|y|⁻³), with derivative bounds. -/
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
    (lapse uM uJ (WithLp.ofLp y))⁻¹ * kelvinMetric g (WithLp.ofLp y) i j) atTop (𝓝 m) ∧
  Falloff 2 α ∧
  CompleteTowardInfinity (fun y => Matrix.of fun i j =>
    (lapse uM uJ (WithLp.ofLp y))⁻¹ * kelvinMetric g (WithLp.ofLp y) i j) ∧
  (∀ᶠ R in atTop, SphereIntegrable (admDensity fun i j y =>
    (lapse uM uJ (WithLp.ofLp y))⁻¹ * kelvinMetric g (WithLp.ofLp y) i j) R) ∧
  SliceCharges m (endMetric g uM uJ α) ∧
  (∀ᶠ y in comap eucR atTop, kelvinMetric g y *ᵥ ((eucR y)⁻¹ • y) = (eucR y)⁻¹ • y) ∧
  (∀ i j, Falloff 2 (fun y => kelvinMetric g (WithLp.ofLp y) i j -
    (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) ∧
  Falloff 2 (fun y => lapse uM uJ (WithLp.ofLp y) - (1 - 2 * m / ‖y‖)) ∧
  Falloff 3 (fun y => twistPot uM uJ (WithLp.ofLp y) -
    2 * fderiv ℝ uJ 0 (WithLp.ofLp y) / ‖y‖ ^ 3) ∧
  Falloff 1 (fun y => hansenZ uM (WithLp.ofLp y)) ∧ Falloff 2 (fun y => hansenZ uJ (WithLp.ofLp y)) ∧
  Tendsto (lapse uM uJ) (comap eucR atTop) (𝓝 1) ∧ Tendsto (twistPot uM uJ) (comap eucR atTop) (𝓝 0)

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
    fun y hy i j => ?_, ?_, ?_⟩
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
  · rw [endMetric_undil, hansenZ_eq_lib, hansenZ_eq_lib]
    obtain ⟨ha, hc, hi, hs⟩ := ADM.integrable_realization hρ hU hm ((hjJ 0).trans hJ0) hR₁ hαt hαp
    have hJ₀ : undilPot ρ (evalX U.2) 0 = 0 :=
      undilPot_zero_of_exact (by rw [hjJ 0, hJ0, zero_smul])
    have hh := ADM.radial_asymptotics hU hρ hm hJ₀ (hjJ 1)
    have hd := hh.twist
    simp only [ADM.dipole_of_exact (hjJ 1)] at hd
    exact ⟨ha, hc, hi, hs, hh.radial, fun i j => (hh.orbit.deviation i j).falloff, hh.norm, hd,
      hh.mass_hansen, hh.current_hansen, hh.normalized⟩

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
  curl : ∀ y : E3, R < ‖y‖ → ∀ u v,
    fderiv ℝ α y u v - fderiv ℝ α y v u = twistForm g M J y u v
noncomputable def MarkedEnd.metric (A : MarkedEnd) := endMetric A.g A.M A.J A.α
noncomputable def MarkedEnd.moments (A : MarkedEnd) :=
  (ghMoment A.g (fun x => (A.g x)⁻¹) A.M, ghMoment A.g (fun x => (A.g x)⁻¹) A.J)
def MarkedEnd.Equivalent (A B : MarkedEnd) : Prop :=
  ∃ Φ Ψ, ProductMap outer outer A.metric B.metric Φ Ψ ∧
    let σ := fun x : E3 => (‖x‖ ^ 2)⁻¹ • x
    let F := fun x : E3 => WithLp.toLp 2 (spat (Φ (Fin.cons 0 (WithLp.ofLp x))))
    (∃ κ : X₃ → ℝ, κ 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) κ 0 0 ∧
      ∀ᶠ x in comap (fun y : E3 => ‖y‖) atTop, (‖F x‖ ^ 2)⁻¹ =
        Real.exp (κ (kelvin (WithLp.ofLp x))) * (‖x‖ ^ 2)⁻¹) ∧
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
noncomputable def CompletedEnd.metric (A : CompletedEnd) (p : X₄) :=
  stationaryMetric (A.V (spat p)) (A.α (spat p)) (A.γ (spat p))
/-- Contract the coordinate tensor with the chosen frame before Euclidean STF projection. -/
noncomputable def CompletedEnd.moments (A : CompletedEnd) :=
  let list := fun (φ : X₃ → ℝ) (n : ℕ) => stfProj n (rotT A.axesᵀ
    (WithLp.toLp 2 fun i => ghTensor A.g (fun x => (A.g x)⁻¹) φ n i 0))
  (list A.M, list A.J)
def CompletedEnd.Valid (A : CompletedEnd) : Prop :=
  (∀ i j, AnalyticAt ℝ (fun x => A.g x i j) 0) ∧ (∀ᶠ x in 𝓝 (0 : X₃), (A.g x)ᵀ = A.g x) ∧
  (A.g 0).PosDef ∧ A.axesᵀ * A.g 0 * A.axes = 1 ∧ 0 < A.axes.det ∧
  AnalyticAt ℝ A.Ω 0 ∧ A.Ω 0 = 0 ∧ (∀ i, pd i A.Ω 0 = 0) ∧
  (∀ i j, pd i (pd j A.Ω) 0 = 2 * A.g 0 i j) ∧ AnalyticAt ℝ A.M 0 ∧ AnalyticAt ℝ A.J 0 ∧
  ∀ᶠ x in 𝓝[≠] (0 : X₃), 0 < A.Ω x ∧ 0 < A.V x ∧ A.g x = A.Ω x ^ 2 • A.γ x ∧
    √(A.Ω x) * A.M x = (1 - A.V x ^ 2 - A.W x ^ 2) / (4 * A.V x) ∧
    √(A.Ω x) * A.J x = A.W x / (2 * A.V x) ∧ ContDiffAt ℝ ∞ A.α x ∧
    (∀ i j, pd i (fun y => A.α y j) x - pd j (fun y => A.α y i) x =
      √((A.γ x).det) * (A.V x ^ 2)⁻¹ * ∑ k, ∑ l, levi i j k * (A.γ x)⁻¹ k l * pd l A.W x) ∧
    ∀ i j, ricci A.metric (fun p => (A.metric p)⁻¹) i j (Fin.cons 0 x) = 0
def CompletedEnd.Equivalent (A B : CompletedEnd) : Prop :=
  ∃ Φ Ψ, ProductMap innerEnd innerEnd A.metric B.metric Φ Ψ ∧
    let F := Function.update (fun x => spat (Φ (Fin.cons 0 x))) 0 0
    DifferentiableAt ℝ F 0 ∧ (Matrix.of fun i j => pd j (fun y => F y i) 0) * A.axes = B.axes ∧
    ∃ κ : X₃ → ℝ, κ 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) κ 0 0 ∧
      ∀ᶠ x in 𝓝[≠] 0, B.Ω (F x) = Real.exp (κ x) * A.Ω x

def RegularTail (T : Filter X₄) (G : SpaceTime) : Prop :=
  ∀ᶠ p in T, ∀ i j, ContDiffAt ℝ 3 (fun z => G z i j) p ∧ ContDiffAt ℝ 3 (fun z => (G z)⁻¹ i j) p
def MarkedClassification : Prop :=
  (∀ A : MarkedEnd, RegularTail outer A.metric) ∧
  (∀ A : CompletedEnd, A.Valid → RegularTail innerEnd A.metric) ∧
  (∀ A : MarkedEnd, (∀ᶠ p in outer, ∀ i j k l,
    riemann A.metric (fun z => (A.metric z)⁻¹) i j k l p = 0) ↔ A.moments = 0) ∧
  (∀ A : MarkedEnd, ∃ S > 0, ∀ p, S < eucR (spat p) →
    (∀ i j, ricci A.metric (fun q => (A.metric q)⁻¹) i j p = 0) ∧
    IsLorentzian (A.metric p) ∧ (A.metric p).det < 0 ∧ A.metric p 0 0 < 0 ∧
    (kelvinMetric A.g (spat p)).PosDef) ∧
  (∀ A B : MarkedEnd, A.Equivalent B ↔ A.moments = B.moments) ∧
  (∀ M J : (n : ℕ) → Tensor n, (∃ A : MarkedEnd, A.moments = (M,J)) ↔
    (∀ n, M n ∈ stf n) ∧ (∀ n, J n ∈ stf n) ∧ FactorialClass M ∧ FactorialClass J ∧ J 0 = 0) ∧
  (∀ A : CompletedEnd, A.Valid → Tendsto A.V (𝓝[≠] 0) (𝓝 1) ∧ Tendsto A.W (𝓝[≠] 0) (𝓝 0) ∧
    (∀ᶠ p in innerEnd, IsLorentzian (A.metric p) ∧ (A.metric p).det < 0) ∧
    ((∀ᶠ p in innerEnd, ∀ i j k l, riemann A.metric (fun z => (A.metric z)⁻¹) i j k l p = 0) ↔
      A.moments = 0)) ∧
  (∀ A : CompletedEnd, A.Valid → ∃ B : MarkedEnd, B.moments = A.moments ∧
    ∃ Φ Ψ, ProductMap innerEnd outer A.metric B.metric Φ Ψ) ∧
  (∀ A B : CompletedEnd, A.Valid → B.Valid → (A.Equivalent B ↔ A.moments = B.moments)) ∧
  ∀ M J : (n : ℕ) → Tensor n, (∃ A : CompletedEnd, A.Valid ∧ A.moments = (M,J)) ↔
    (∀ n, M n ∈ stf n) ∧ (∀ n, J n ∈ stf n) ∧ FactorialClass M ∧ FactorialClass J ∧ J 0 = 0



theorem marked_twist (P : Marked.Orbit) {y : E3} (hy : 0 < ‖y‖) (u v : E3) :
    twistForm P.g P.M P.J y u v = P.twist y u v := by
  rw [Marked.Orbit.twist, paperTwist, matBil_apply]
  simp only [twistForm, twistComp_eq_lib _ _ _ (radS_ne_zero_of_lt_norm le_rfl hy)]
  rfl

noncomputable def MarkedEnd.rep (A : MarkedEnd) : Marked.Representative where
  orbit := ⟨A.r, A.hr, A.g, A.M, A.J, isRadialSolution_iff.mp A.sol⟩
  α := A.α
  R := A.R
  pos := A.hR
  smooth := A.smooth
  primitive := fun y hy u v => (A.curl y hy u v).trans
    (marked_twist ⟨A.r, A.hr, A.g, A.M, A.J, isRadialSolution_iff.mp A.sol⟩
      (A.hR.trans hy) u v)

noncomputable def markedEnd (A : Marked.Representative) : MarkedEnd where
  r := A.orbit.r
  hr := A.orbit.hr
  g := A.orbit.g
  M := A.orbit.M
  J := A.orbit.J
  sol := isRadialSolution_iff.mpr A.orbit.sol
  R := A.R
  hR := A.pos
  α := A.α
  smooth := A.smooth
  curl := fun y hy u v => (A.primitive y hy u v).trans
    (marked_twist A.orbit (A.pos.trans hy) u v).symm

theorem MarkedEnd.metric_rep (A : MarkedEnd) : A.metric = A.rep.metric := by
  funext p
  rw [metric, endMetric, stationaryMetric_eq_lib]
  rfl

theorem MarkedEnd.moments_rep (A : MarkedEnd) : A.moments = A.rep.moments := by
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · exact ghMoment_eq_lib A.g (fun x => (A.g x)⁻¹) A.M n
  · exact ghMoment_eq_lib A.g (fun x => (A.g x)⁻¹) A.J n

theorem productMap_iff {T U g h Φ Ψ} :
    ProductMap T U g h Φ Ψ ↔ Punctured.Link T U g h Φ Ψ :=
  ⟨fun x => ⟨x.sends, x.returns, x.left, x.right, x.smooth, x.inv, x.time, x.metric⟩,
    fun x => ⟨x.sends, x.returns, x.left, x.right, x.smooth, x.inv, x.time, x.metric⟩⟩

theorem outer_eq_lib : outer = Marked.atEnd := by
  rw [Punctured.outer_eq, Punctured.beyond, comap_comap]
  rfl

theorem MarkedEnd.equivalent_rep (A B : MarkedEnd) :
    A.Equivalent B ↔ A.rep.Isometric B.rep := by
  unfold Equivalent
  rw [A.metric_rep, B.metric_rep, outer_eq_lib]
  constructor
  · rintro ⟨Φ, Ψ, T, ho, hf⟩
    exact ⟨Φ, Ψ, (productMap_iff.mp T).radial, ho, hf⟩
  · rintro ⟨Φ, Ψ, h, m⟩
    exact ⟨Φ, Ψ, productMap_iff.mpr (Punctured.Link.of_radial h), m.origin, m.frame⟩

theorem CompletedEnd.metric_lib (A : CompletedEnd) : A.metric = stat4 A.V A.α A.γ := by
  funext p
  rw [metric, stationaryMetric_eq_lib]
  rfl

theorem CompletedEnd.valid_iff (A : CompletedEnd) :
    A.Valid ↔ Punctured.ChartAt A.Ω A.g ∧ A.axesᵀ * A.g 0 * A.axes = 1 ∧ 0 < A.axes.det ∧
      AnalyticAt ℝ A.M 0 ∧ AnalyticAt ℝ A.J 0 ∧
      (∀ᶠ x in Punctured.puncture, 0 < A.V x) ∧
      (∀ᶠ x in Punctured.puncture, A.g x = A.Ω x ^ 2 • A.γ x) ∧
      (∀ᶠ x in Punctured.puncture, √(A.Ω x) * A.M x = (1 - A.V x ^ 2 - A.W x ^ 2) / (4 * A.V x)) ∧
      (∀ᶠ x in Punctured.puncture, √(A.Ω x) * A.J x = A.W x / (2 * A.V x)) ∧
      (∀ᶠ x in Punctured.puncture, ContDiffAt ℝ ∞ A.α x) ∧
      (∀ᶠ x in Punctured.puncture, ∀ i j, Punctured.curl A.α x i j =
        StationaryEnds.twistComp A.γ (Eikonal.inverse A.γ) A.V A.W x i j) ∧
      ∀ᶠ x in Punctured.puncture, ∀ i j, StationaryEnds.ricci (stat4 A.V A.α A.γ)
        (fun p => (stat4 A.V A.α A.γ p)⁻¹) i j (SectionChange.slice x) = 0 := by
  unfold Valid
  rw [A.metric_lib]
  constructor
  · rintro ⟨hg, hs, hb, he, ho, hΩ, hv, hd, hdd, hM, hJ, hx⟩
    refine ⟨⟨hg, hs, hb, hΩ, hx.mono (fun _ h => h.1), hv, hd, hdd⟩, he, ho, hM, hJ,
      hx.mono fun _ h => h.2.1, hx.mono fun _ h => h.2.2.1, hx.mono fun _ h => h.2.2.2.1,
      hx.mono fun _ h => h.2.2.2.2.1, hx.mono fun _ h => h.2.2.2.2.2.1,
      hx.mono fun _ h => h.2.2.2.2.2.2.1, hx.mono fun _ h => h.2.2.2.2.2.2.2⟩
  · rintro ⟨C, he, ho, hM, hJ, hp, hg, hm, hj, hs, ht, hv⟩
    refine ⟨C.metric, C.symm, C.positive, he, ho, C.an, C.value, C.grad, C.second, hM, hJ, ?_⟩
    filter_upwards [C.pos, hp, hg, hm, hj, hs, ht, hv] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

noncomputable def CompletedEnd.rep (A : CompletedEnd) (ha : A.Valid) : Punctured.FramedEnd :=
  let h := A.valid_iff.mp ha
  let k := h.2.2.2.2.2
  let l := k.2.2.2.2
  ⟨⟨A.V, A.W, A.γ, A.α, A.Ω, A.g, A.M, A.J, h.1, h.2.2.2.1, h.2.2.2.2.1,
    k.1, k.2.1, k.2.2.1, k.2.2.2.1, l.1, l.2.1, l.2.2⟩, ⟨A.axes, h.2.1, h.2.2.1⟩⟩

noncomputable def completedEnd (C : Punctured.FramedEnd) : CompletedEnd :=
  let A := C.spacetime
  ⟨A.V, A.W, A.γ, A.α, A.Ω, A.h, A.M, A.J, C.axes.basis⟩

theorem valid_completedEnd (C : Punctured.FramedEnd) : (completedEnd C).Valid :=
  let A := C.spacetime
  (completedEnd C).valid_iff.mpr ⟨A.chart, C.axes.isometry, C.axes.positive, A.mass, A.current,
    A.positive, A.metric_extension, A.mass_extension, A.current_extension, A.shift, A.twist, A.vacuum⟩

theorem CompletedEnd.moments_rep (A : CompletedEnd) (ha : A.Valid) :
    A.moments = (A.rep ha).moments := by
  let C := A.rep ha
  simp only [moments, stfProj_eq_lib, ghTensor_eq_lib, rotT_eq_lib]
  exact Prod.ext
    (funext (Punctured.deferred_frame C.spacetime.chart C.axes C.spacetime.mass))
    (funext (Punctured.deferred_frame C.spacetime.chart C.axes C.spacetime.current))

theorem CompletedEnd.equivalent_rep (A B : CompletedEnd) (ha : A.Valid) (hb : B.Valid) :
    A.Equivalent B ↔ (A.rep ha).Isometric (B.rep hb) := by
  unfold Equivalent
  rw [A.metric_lib, B.metric_lib]
  constructor
  · rintro ⟨Φ, Ψ, T, hd, hf, ho⟩
    exact ⟨Φ, Ψ, productMap_iff.mp T, hd, hf, ho⟩
  · rintro ⟨Φ, Ψ, T, h⟩
    exact ⟨Φ, Ψ, productMap_iff.mpr T, h.diff, h.axes, h.origin⟩

theorem marked_classification : MarkedClassification := by
  refine ⟨fun A => ?_, fun A ha => ?_, fun A => ?_, fun A => ?_, fun A B => ?_, fun M J => ?_,
    fun A ha => ?_, fun A ha => ?_, fun A B ha hb => ?_, fun M J => ?_⟩
  · rw [A.metric_rep, outer_eq_lib]
    exact A.rep.metricC3.mono fun _ h i j => ⟨h.smooth i j,h.smoothInv i j⟩
  · rw [A.metric_lib]
    exact (A.rep ha).spacetime.metricC3.mono fun _ h i j => ⟨h.smooth i j,h.smoothInv i j⟩
  · rw [A.metric_rep, A.moments_rep, outer_eq_lib]
    exact A.rep.flat_iff
  · obtain ⟨S, hS, hv⟩ := A.rep.vacuum
    rw [A.metric_rep]
    refine ⟨S, hS, fun p hp => ?_⟩
    obtain ⟨⟨hr, hl, hd, ht, -⟩, hγ⟩ := hv p hp
    exact ⟨hr, hl, hd, ht, hγ⟩
  · rw [A.equivalent_rep B, A.moments_rep, B.moments_rep, Marked.Representative.isometric_iff]
  · simp only [stf_eq_lib]
    change _ ↔ Marked.Admissible (M, J)
    constructor
    · rintro ⟨A, ha⟩
      rw [A.moments_rep] at ha
      rw [← ha]
      exact Marked.admissible (Quotient.mk Marked.Representative.sameGerm A.rep)
    · intro h
      obtain ⟨A, ha, -⟩ := Marked.realize_admissible h
      exact ⟨markedEnd A, (markedEnd A).moments_rep.trans ha⟩
  · let C := A.rep ha
    rw [A.metric_lib, A.moments_rep ha]
    refine ⟨C.spacetime.normalized.1, C.spacetime.normalized.2, ?_, C.flat_iff⟩
    exact C.spacetime.lorentzian.mono fun _ h => ⟨h.1,h.2.1⟩
  · obtain ⟨D, hD, Φ, Ψ, T⟩ := (A.rep ha).radial
    refine ⟨markedEnd D, (markedEnd D).moments_rep.trans (hD.trans (A.moments_rep ha).symm), ?_⟩
    rw [A.metric_lib, MarkedEnd.metric_rep, outer_eq_lib]
    exact ⟨Φ, Ψ, productMap_iff.mpr T⟩
  · rw [A.equivalent_rep B ha hb, A.moments_rep ha, B.moments_rep hb, Punctured.FramedEnd.isometric_iff]
  · simp only [stf_eq_lib]
    change _ ↔ Marked.Admissible (M, J)
    constructor
    · rintro ⟨A, ha, he⟩
      rw [A.moments_rep ha] at he
      rw [← he]
      exact (A.rep ha).admissible
    · intro h
      obtain ⟨C, hc⟩ := Punctured.FramedEnd.realize h
      exact ⟨completedEnd C, valid_completedEnd C,
        ((completedEnd C).moments_rep (valid_completedEnd C)).trans hc⟩

/-- The first occupied rank of the two sequences. -/
def CompletedEnd.First (A : CompletedEnd) (n : ℕ) : Prop :=
  let (M,J) := A.moments
  (M n ≠ 0 ∨ J n ≠ 0) ∧ ∀ k < n, M k = 0 ∧ J k = 0
def CompletedEnd.Centered (A : CompletedEnd) : Prop :=
  let (M,J) := A.moments
  ∀ n, A.First n →
    ∀ a, ∑ I : Fin n → Fin 3, (M n I * M (n+1) (Fin.cons a I) +
      J n I * J (n+1) (Fin.cons a I)) = 0

def CompletedEnd.Isometry (A B : CompletedEnd) (Φ Ψ : X₄ → X₄) : Prop :=
  Tendsto Φ innerEnd innerEnd ∧ Tendsto Ψ innerEnd innerEnd ∧
  Ψ ∘ Φ =ᶠ[innerEnd] id ∧ Φ ∘ Ψ =ᶠ[innerEnd] id ∧
  (∀ᶠ p in innerEnd, ContDiffAt ℝ ∞ Φ p) ∧ (∀ᶠ p in innerEnd, ContDiffAt ℝ ∞ Ψ p) ∧
  ∀ᶠ p in innerEnd, let D := Matrix.of fun i a => pd a (fun z => Φ z i) p
                    Dᵀ * B.metric (Φ p) * D = A.metric p

def CompletedEnd.Unmarked (A B : CompletedEnd) : Prop :=
  ∃ Φ Ψ, A.Isometry B Φ Ψ ∧
    (∀ᶠ p in innerEnd, 0 < (Matrix.of fun i a => pd a (fun z => Φ z i) p).det) ∧
    ∀ᶠ p in innerEnd, let K : X₄ := Pi.single 0 1
                      fderiv ℝ Φ p K ⬝ᵥ (B.metric (Φ p) *ᵥ K) < 0

def CompletedEnd.Center (A : CompletedEnd) (v : X₃) : Prop :=
  ∃ B : CompletedEnd, B.Valid ∧ B.Centered ∧ ∃ Φ Ψ, A.Isometry B Φ Ψ ∧
    ∃ σ : X₃ → ℝ, σ 0 = 0 ∧ DifferentiableAt ℝ σ 0 ∧ (∀ i, pd i σ 0 = v i) ∧
      ∀ᶠ x in 𝓝[≠] 0, B.Ω (spat (Φ (Fin.cons 0 x))) = Real.exp (σ x) * A.Ω x
def CenteredClassification : Prop :=
  (∀ A : CompletedEnd, A.Valid → A.moments ≠ 0 → ∃! v, A.Center v) ∧
  (∀ A B : CompletedEnd, A.Valid → B.Valid → ∀ Φ Ψ, A.Isometry B Φ Ψ →
    ∀ n, A.First n ↔ B.First n) ∧
  (∀ A : CompletedEnd, A.Valid → ∃ B : CompletedEnd, B.Valid ∧ A.Unmarked B ∧ B.Centered) ∧
  ∀ A B : CompletedEnd, A.Valid → B.Valid → A.Centered → B.Centered →
    (A.Unmarked B ↔ ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 ∧ O.det = 1 ∧
      ∀ n, A.moments.1 n = rotT Oᵀ (B.moments.1 n) ∧ A.moments.2 n = rotT Oᵀ (B.moments.2 n)) ∧
    ((∃ Φ Ψ, A.Isometry B Φ Ψ) ↔ ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ),
      Oᵀ * O = 1 ∧ (ε = 1 ∨ ε = -1) ∧ ∀ n, A.moments.1 n = rotT Oᵀ (B.moments.1 n) ∧
        A.moments.2 n = (ε * O.det) • rotT Oᵀ (B.moments.2 n))

theorem append_cons_cast {n : ℕ} (a : Fin 3) (I : Fin n → Fin 3) :
    Fin.append (fun _ : Fin 1 => a) I ∘ finCongr (Nat.add_comm n 1) = Fin.cons a I := by
  ext k
  cases k using Fin.cases with
  | zero =>
    rw [Function.comp_apply, show finCongr (Nat.add_comm n 1) 0 =
      Fin.castAdd n (0 : Fin 1) from Fin.ext rfl, Fin.append_left, Fin.cons_zero]
  | succ i =>
    rw [Function.comp_apply, show finCongr (Nat.add_comm n 1) i.succ =
      Fin.natAdd 1 i from Fin.ext (by simp [Nat.add_comm]), Fin.append_right, Fin.cons_succ]

theorem CompletedEnd.centered_rep (A : CompletedEnd) (ha : A.Valid) :
    A.Centered ↔ Punctured.Centered (A.rep ha).moments := by
  rw [← A.moments_rep ha]
  simp [Centered, First, Punctured.Centered, Punctured.First, Full4D.IsCentered, Full4D.shiftedNext,
    Full4D.castS, castT_apply, append_cons_cast, and_imp]

theorem CompletedEnd.isometry_rep (A B : CompletedEnd) (ha : A.Valid) (hb : B.Valid) (Φ Ψ) :
    A.Isometry B Φ Ψ ↔ Punctured.Bare Punctured.innerEnd Punctured.innerEnd
      (A.rep ha).spacetime.metric (B.rep hb).spacetime.metric Φ Ψ := by
  unfold Isometry
  rw [A.metric_lib, B.metric_lib]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,
    fun h => ⟨h.sends,h.returns,h.left,h.right,h.smooth,h.inv,h.metric⟩⟩

theorem CompletedEnd.unmarked_rep (A B : CompletedEnd) (ha : A.Valid) (hb : B.Valid) :
    A.Unmarked B ↔ (A.rep ha).spacetime.Unmarked (B.rep hb).spacetime := by
  unfold Unmarked
  simp only [A.isometry_rep B ha hb, B.metric_lib]
  rfl

theorem CompletedEnd.first_rep (A : CompletedEnd) (ha : A.Valid) (n : ℕ) :
    A.First n ↔ Punctured.First (A.rep ha).moments n := by
  rw [← A.moments_rep ha]
  rfl

theorem CompletedEnd.center_rep (A : CompletedEnd) (ha : A.Valid) (v : X₃) :
    A.Center v ↔ (A.rep ha).spacetime.IsCenter v := by
  constructor
  · rintro ⟨B, hb, hB, Φ, Ψ, T, σ, h₁, h₂, h₃, h₄⟩
    refine ⟨(B.rep hb).spacetime, (B.rep hb).axes, Φ, Ψ, (A.isometry_rep B ha hb Φ Ψ).mp T,
      (B.centered_rep hb).mp hB, σ, h₁, h₂, h₃, ?_⟩
    filter_upwards [Punctured.pointed_eq Φ, h₄] with x hx he
    rw [hx]
    exact he
  · rintro ⟨D, e, Φ, Ψ, T, hC, σ, h₁, h₂, h₃, h₄⟩
    let C : Punctured.FramedEnd := ⟨D,e⟩
    have hv := valid_completedEnd C
    refine ⟨completedEnd C, hv, ((completedEnd C).centered_rep hv).mpr hC,
      Φ, Ψ, (A.isometry_rep _ ha hv Φ Ψ).mpr T, σ, h₁, h₂, h₃, ?_⟩
    filter_upwards [Punctured.pointed_eq Φ, h₄] with x hx he
    rw [hx] at he
    exact he

theorem centered_classification : CenteredClassification := by
  refine ⟨fun A ha hn => ?_, fun A B ha hb Φ Ψ T n => ?_, fun A ha => ?_, fun A B ha hb hA hB => ?_⟩
  · rw [A.moments_rep ha] at hn
    simpa only [A.center_rep ha] using (A.rep ha).unique_center hn
  · rw [A.first_rep ha, B.first_rep hb]
    exact Punctured.PhysicalEnd.first_iff (A.rep ha).axes (B.rep hb).axes
      ((A.isometry_rep B ha hb Φ Ψ).mp T) n
  · obtain ⟨C, hu, hc⟩ := (A.rep ha).centered_chart
    have hv := valid_completedEnd C
    exact ⟨completedEnd C, hv, (A.unmarked_rep _ ha hv).mpr hu, ((completedEnd C).centered_rep hv).mpr hc⟩
  · have h₁ := (A.centered_rep ha).mp hA
    have h₂ := (B.centered_rep hb).mp hB
    have h := Punctured.PhysicalEnd.centered_iff (A.rep ha).axes (B.rep hb).axes h₁ h₂
    rw [A.unmarked_rep B ha hb, h.1]
    simp only [A.isometry_rep B ha hb, A.moments_rep ha, B.moments_rep hb, Punctured.FramedEnd.moments, rotT_eq_lib]
    constructor
    · constructor
      · rintro ⟨O,hO,hd,he⟩
        refine ⟨O,hO,hd,fun n => ?_⟩
        rw [he]
        simp [Punctured.action, Full4D.actM, Full4D.actJ, hd]
      · rintro ⟨O,hO,hd,he⟩
        refine ⟨O,hO,hd,Prod.ext (funext fun n => (he n).1) (funext fun n => ?_)⟩
        simp only [Punctured.action, Full4D.actJ, hd, mul_one, one_smul]
        exact (he n).2
    · change (A.rep ha).spacetime.Unoriented (B.rep hb).spacetime ↔ _
      rw [h.2]
      constructor
      · rintro ⟨O,ε,hO,hε,he⟩
        refine ⟨O,ε,hO,hε,fun n => ?_⟩
        rw [he]
        exact ⟨rfl,rfl⟩
      · rintro ⟨O,ε,hO,hε,he⟩
        exact ⟨O,ε,hO,hε,Prod.ext (funext fun n => (he n).1) (funext fun n => (he n).2)⟩

/-- Canonical spin and trace-free Ricci derivatives in the nonzero-mass gauge. -/
noncomputable def repeated (g : X₃ → Matrix (Fin 3) (Fin 3) ℝ) {k : ℕ} (Q : TField k) :
    (n : ℕ) → TField (k+n)
  | 0 => Q
  | n+1 => covDeriv g (fun x => (g x)⁻¹) (repeated g Q n)
/-- Translation of the actual conformal moments in an orthonormal frame.
The linear law at the next rank holds for every first occupied rank. -/
def MomentTranslation : Prop :=
  ∀ (g : X₃ → Matrix (Fin 3) (Fin 3) ℝ) (κ φ : X₃ → ℝ),
    let c := fun (t : ℝ) x => Real.exp (2 * (t * κ x))
    let v : Tensor 1 := WithLp.toLp 2 (fun i => pd (i 0) κ 0)
    let P := fun n (t : ℝ) => ghMoment (fun x => c t x • g x)
      (fun x => (c t x)⁻¹ • (g x)⁻¹) (fun x => Real.exp (-(t * κ x)/2) * φ x) n
    let M := ghMoment g (fun x => (g x)⁻¹) φ
    (∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) →
    (∀ᶠ x in 𝓝 0, (g x)ᵀ = g x) → g 0 = 1 →
    AnalyticAt ℝ κ 0 → κ 0 = 0 → AnalyticAt ℝ φ 0 →
    (∀ t, HasDerivAt (P 0) 0 t ∧ P 0 t = M 0) ∧
    (∀ n t, HasDerivAt (P (n+1)) (-ghCoef (n+1) • stfMul (P n t) v) t) ∧
    ((∀ i, pd i κ 0 = 0) → ∀ n t, P n t = M n) ∧
    (∀ t, (∀ n, P n t = 0) ↔ (∀ n, M n = 0)) ∧
    ∀ n, (∀ k < n, M k = 0) →
      (∀ t, P n t = M n) ∧ P (n+1) 1 = M (n+1) - ghCoef (n+1) • stfMul (M n) v
/-- Highest harmonics from the radial metric equation alone. -/
def HighestHarmonics : Prop :=
  ∀ (g : X₃ → Matrix (Fin 3) (Fin 3) ℝ) (u v : X₃ → ℝ),
    let gi := fun x => (g x)⁻¹
    let W := eulerM g
    let S : TField 2 := fun i => tfRicci g gi (i 0) (i 1)
    (∀ i j, AnalyticAt ℝ (fun x => g x i j) 0) → AnalyticAt ℝ u 0 → AnalyticAt ℝ v 0 →
    (∀ i j, Asymptotics.IsBigO (𝓝 (0 : X₃))
      (fun x => g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) (fun x => ‖x‖ ^ 2)) →
    (∀ᶠ z in 𝓝 (0 : X₃),
      eulerM W z - W z =
        -(2 : ℝ) • (ernstPi u v z • (sqRadius z • g z - Matrix.vecMulVec z z) +
          (2 : ℝ) • (sqRadius z • radialK z (g z) (ernstH u v z))) +
        (1/2 : ℝ) • (W z * gi z * W z)) →
    (∃ f : X₃ → ℝ, AnalyticAt ℝ f 0 ∧ ∀ᶠ z in 𝓝 (0 : X₃),
      (gi z * W z).trace = sqRadius z * f z) ∧
    (∀ j, stfProj (2+j) (WithLp.toLp 2 fun i => repeated g S j i 0) = 0) ∧
    ∀ n, ghMoment g gi u n = stfProj n (taylorTensor n u) ∧
      ghMoment g gi v n = stfProj n (taylorTensor n v)
noncomputable def MarkedEnd.nullData (A : MarkedEnd) (m : ℝ) :=
  let u := fun x => A.M x ^ 2 + A.J x ^ 2
  let q := fun x => 2*u x/(m^2*(1+√(1+4*sqRadius x*u x)))
  let h := fun x => Real.exp (2*Real.log (q x)) • A.g x
  let L := fun {k : ℕ} (Q : TField k) (n : ℕ) =>
    stfProj (k+n) (WithLp.toLp 2 fun i => repeated h Q n i 0)
  (L (k:=0) (fun _ x => A.J x / √(q x)),L (k:=2) (fun i => tfRicci h (fun x => (h x)⁻¹) (i 0) (i 1)))
def NullClassification : Prop := ∀ m : ℝ, m ≠ 0 →
  let centered := fun A : MarkedEnd => A.M 0 = m ∧ A.J 0 = 0 ∧ A.moments.1 1 = 0
  (∀ A B, centered A → centered B → (A.Equivalent B ↔ A.nullData m = B.nullData m)) ∧
  ∀ ψ Ψ, (∃ A, centered A ∧ A.nullData m = (ψ,Ψ)) ↔ ψ 0 = 0 ∧
    (∀ n, ψ n ∈ stf (0+n) ∧ Ψ n ∈ stf (2+n)) ∧
    FactorialBound (fun n => ‖ψ n‖) ∧ FactorialBound (fun n => ‖Ψ n‖)

theorem repeated_eq (g : X₃ → Matrix (Fin 3) (Fin 3) ℝ) {k : ℕ} (Q : TField k) (n : ℕ) :
    repeated g Q n = CoordinateHansen.covDerivIter g (Eikonal.inverse g) Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeated,CoordinateHansen.covDerivIter,ih]
    rfl

theorem momentTranslation : MomentTranslation := by
  intro g κ φ c v P M hg hs h0 ha hk hf
  have C : Eikonal.Chart sqR g := by
    refine ⟨hg,hs,h0,analyticAt_sqR 0,eventually_mem_nhdsWithin.mono fun _ hn =>
      sqR_pos hn,by simp [sqR],fun i => by rw [pd_sqR]; simp,?_⟩
    intro i j
    rw [show StationaryEnds.pd j sqR = fun x => 2 * x j from funext fun x => pd_sqR x j,
      pd_const_mul (differentiableAt_coord j _),pd_coord]
    simp [Matrix.one_apply,eq_comm]
  have hP (n : ℕ) : P n = Hansen.moment g κ φ n := by
    funext t
    exact ghMoment_eq_lib _ _ _ _
  have hM (n : ℕ) : M n = CoordinateHansen.ghMoment g (Eikonal.inverse g) φ n :=
    ghMoment_eq_lib _ _ _ _
  simp only [hP,hM,stfMul_eq_lib]
  refine ⟨?_,Hansen.translation C ha hk hf,
    fun hd => Hansen.fixed_origin C ha hk hd hf,Hansen.vanishing_iff C ha hk hf,?_⟩
  · intro t
    have he : Hansen.moment g κ φ 0 = fun _ => CoordinateHansen.ghMoment g (Eikonal.inverse g) φ 0 :=
      funext fun _ => Hansen.monopole g φ hk
    rw [he]
    exact ⟨hasDerivAt_const _ _,rfl⟩
  intro n hn
  have he := Hansen.first_rank C ha hk hf hn
  have hd (t : ℝ) := Hansen.translation C ha hk hf n t
  simp_rw [he] at hd
  refine ⟨he,?_⟩
  rw [Hansen.linear_moment hd,Hansen.moment_zero,neg_smul,sub_eq_add_neg]
  rfl

theorem highestHarmonics : HighestHarmonics := by
  intro g u v gi W S hg hu hv ho he
  have h : Highest.MetricData g u v := ⟨hg,hu,hv,ho,he⟩
  simp only [repeated_eq,ghMoment_eq_lib,stfProj_eq_lib]
  exact Highest.highest h

theorem nullData_eq (A : MarkedEnd) (m : ℝ) :
    A.nullData m = (CanonicalJets.spinList A.rep.orbit m,CanonicalJets.ricciList A.rep.orbit m) := by
  have he : CanonicalJets.metric A.rep.orbit m =
      fun x => Real.exp (2*Real.log (CanonicalJets.ratio m A.M A.J x)) • A.g x := by
    funext x
    simp [CanonicalJets.metric,Hansen.G,Hansen.c,Eikonal.scale,confMetric]
    rfl
  simp only [MarkedEnd.nullData,stfProj_eq_lib,repeated_eq,
    CanonicalJets.spinList,CanonicalJets.ricciList,he]
  rfl

theorem null_classification : NullClassification := by
  intro m hm
  dsimp only
  have hc (A : MarkedEnd) : (A.M 0 = m ∧ A.J 0 = 0 ∧ A.moments.1 1 = 0) ↔
      CanonicalJets.Centered A.rep.orbit m := by
    rw [A.moments_rep]
    exact ⟨fun h => ⟨hm,h.1,h.2.1,h.2.2⟩,fun h => ⟨h.mass,h.current,h.center⟩⟩
  constructor
  · intro A B ha hb
    rw [A.equivalent_rep,nullData_eq,nullData_eq,Prod.mk.injEq]
    exact CanonicalJets.list_isometry ((hc A).mp ha) ((hc B).mp hb)
  intro ψ Ψ
  simp only [stf_eq_lib]
  refine Iff.trans ?_ (CanonicalJets.list_image hm ψ Ψ)
  constructor
  · rintro ⟨A,ha,he⟩
    rw [nullData_eq,Prod.mk.injEq] at he
    exact ⟨A.rep,(hc A).mp ha,he⟩
  rintro ⟨A,ha,he⟩
  refine ⟨markedEnd A,(hc _).mpr ha,?_⟩
  rw [nullData_eq,Prod.mk.injEq]
  exact he

/-- Nonparallel pure dipoles have only time translations as oriented,
time-oriented symmetries. Neither orientation is imposed when ruling
out a constant rotation of static potentials. -/
def DipoleRigidity : Prop :=
  ∀ v w : X₃, v ⨯₃ w ≠ 0 → ∃ A : CompletedEnd,
    A.Valid ∧ A.axes = 1 ∧ A.moments = (dipole v, dipole w) ∧ A.Centered ∧
    (∀ Φ Ψ, A.Isometry A Φ Ψ →
      (∀ᶠ p in innerEnd, 0 < (Matrix.of fun i a => pd a (fun z => Φ z i) p).det) →
      (∀ᶠ p in innerEnd,
        let K : X₄ := Pi.single 0 1
        fderiv ℝ Φ p K ⬝ᵥ (A.metric (Φ p) *ᵥ K) < 0) →
      ∃ c : ℝ, ∀ᶠ p in innerEnd, Φ p = p + c • Pi.single 0 1) ∧
    ∀ B : CompletedEnd, B.Valid → ∀ Φ Ψ, A.Isometry B Φ Ψ →
      ∀ (θ : ℝ) (F : X₃ → ℝ), ¬ ∀ᶠ x in 𝓝[≠] (0 : X₃),
        √(B.Ω x) * B.M x = Real.cos θ * F x ∧
        √(B.Ω x) * B.J x = Real.sin θ * F x

theorem dipoleRigidity : DipoleRigidity := by
  intro v w hvw
  obtain ⟨A,hm,hc,ho,hs⟩ := Dipole.realize hvw
  let D : Punctured.FramedEnd :=
    ⟨Punctured.PhysicalEnd.ofCompact A,Punctured.Frame.standard A.chart.base⟩
  have hd := valid_completedEnd D
  have he : (completedEnd D).moments = A.moments :=
    ((completedEnd D).moments_rep hd).trans (Punctured.PhysicalEnd.moments_ofCompact A)
  refine ⟨completedEnd D,hd,rfl,?_,?_,?_,?_⟩
  · rw [he,dipole_eq_lib,dipole_eq_lib,dipoleF_eq,dipoleF_eq]
    exact hm
  · rw [CompletedEnd.centered_rep _ hd,← CompletedEnd.moments_rep _ hd,he]
    exact hc
  · intro Φ Ψ t hΦ hK
    rw [CompletedEnd.metric_lib] at hK
    exact ho Φ Ψ ((CompletedEnd.isometry_rep _ _ hd hd Φ Ψ).mp t) hΦ hK
  intro B hb Φ Ψ t θ F hF
  let C := B.rep hb
  have hB := (CompletedEnd.isometry_rep _ _ hd hb Φ Ψ).mp t
  have hL := (C.spacetime.frame_link C.axes).bare.reverse Punctured.inner_stable
  exact hs C.compact _ _ (hB.compose hL) θ (F ∘ Punctured.orientSpace C.axes.basis)
    (C.axes.tends.eventually hF)

/-- Quantitative growth of the canonical null tensors. The mass factor
is retained to allow either sign, and gives the stated constants at unit mass. -/
def NullEstimate : Prop :=
  ∀ (A : MarkedEnd) (m C L : ℝ), m ≠ 0 → A.M 0 = m → A.J 0 = 0 → A.moments.1 1 = 0 →
    0 < L → (∀ n, ‖A.moments.1 n‖ + ‖A.moments.2 n‖ ≤ C * L ^ n * n.factorial) →
    ∀ j, ‖(A.nullData m).1 j‖ + ‖(A.nullData m).2 j‖ ≤
      (|m| + 100 * (C/|m|)^2 * L^2) * (32 * (C/|m|) * L)^j * j.factorial


open PowerSeries in
/-- Parameter equations, the canonical null map and the reverse
initial-value problem on the complete real graded tensor algebra. -/
def NullEquations : Prop :=
  ∃ (B : Type) (_ : NormedCommRing B) (_ : NormedAlgebra ℝ B)
      (_ : NormOneClass B) (_ : CompleteSpace B)
      (K : ∀ n, Tensor n →ₗ[ℝ] B) (D : ∀ n, B →L[ℝ] Tensor n),
    (∀ x n, D n x ∈ stf n) ∧
    (∀ x, Summable (fun n => ‖D n x‖) ∧ ‖x‖ = ∑' n, ‖D n x‖) ∧
    (∀ x, HasSum (fun n => K n (D n x)) x) ∧
    (∀ T : (n : ℕ) → Tensor n, (∀ n, T n ∈ stf n) → Summable (fun n => ‖T n‖) →
      ∃ x, ∀ n, D n x = T n) ∧
    (∀ n T, D n (K n T) = stfProj n T) ∧
    (∀ n T k, k ≠ n → D k (K n T) = 0) ∧
    K 0 (WithLp.toLp 2 (fun _ => 1)) = 1 ∧
    (∀ i j S T, K i S * K j T = K (i+j) (stfMul S T)) ∧
    ∀ (E : MarkedEnd) (m : ℝ), m ≠ 0 → E.M 0 = m → E.J 0 = 0 → E.moments.1 1 = 0 →
      let M : PowerSeries B := PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • K n (E.moments.1 n)
      let J : PowerSeries B := PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • K n (E.moments.2 n)
      let φ : PowerSeries B := PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • K (0+n) ((E.nullData m).1 n)
      let R : PowerSeries B := PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • K (2+n) ((E.nullData m).2 n)
      let F := (m⁻¹ • M)^2 + (m⁻¹ • J)^2
      ∃ s T w A U V : PowerSeries B,
        constantCoeff s = 0 ∧ derivative (R := B) s = F^2 ∧
        coeff 0 T = 1 ∧ T^2 = F ∧
        T * subst s φ = J ∧
        F^6 * subst s R = 2 * derivative (R := B) F ^ 2 -
          F * derivative (R := B) (derivative (R := B) F) ∧
        constantCoeff w = 0 ∧ subst w s = X ∧ subst s w = X ∧
        A = subst w F ∧ coeff 0 A = 1 ∧ coeff 1 A = 0 ∧
        derivative (R := B) (derivative (R := B) A) = -(R * A) ∧
        A^2 * derivative (R := B) w = 1 ∧
        coeff 0 U = 1 ∧ U^2 = A ∧ coeff 0 V = algebraMap ℝ B m ∧
        V^2 + φ^2 = (m^2 : ℝ) • (1 : PowerSeries B) ∧
        U * V = subst w M ∧ U * φ = subst w J


theorem null_estimate : NullEstimate := by
  intro A m C L hm hM hJ h₁ hL hb j
  rw [A.moments_rep] at h₁ hb
  rw [nullData_eq]
  have h : CanonicalJets.Centered A.rep.orbit m := ⟨hm,hM,hJ,h₁⟩
  exact h.quantitative hL hb j


theorem null_equations : NullEquations := by
  refine ⟨STFAlg, inferInstance, inferInstance, inferInstance, inferInstance,
    CanonicalJets.rank, CanonicalJets.component, ?_, ?_, CanonicalJets.component_sum, ?_, ?_,
    fun n T k hk => STFAlg.isRank_single n T k hk, STFAlg.single_unitT, ?_, ?_⟩
  · intro x n
    rw [stf_eq_lib]
    exact x.cmp_mem n
  · intro x
    exact ⟨x.summable_norm,x.norm_eq_tsum⟩
  · intro T hT hs
    simp only [stf_eq_lib] at hT
    exact ⟨STFAlg.mk' T hT hs,fun _ => rfl⟩
  · intro n T
    rw [stfProj_eq_lib]
    exact CanonicalJets.rank_component T
  · intro i j S T
    rw [stfMul_eq_lib,← CanonicalJets.rank_mul]
    exact (CanonicalJets.rank_stf _).symm
  · intro E m hm hM hJ h₁
    rw [E.moments_rep] at h₁ ⊢
    rw [nullData_eq]
    have h : CanonicalJets.Centered E.rep.orbit m := ⟨hm,hM,hJ,h₁⟩
    exact h.equations


/-- **Theorem 1, marked and unmarked spacetime germs.** A bare isometry preserves
the first occupied rank. Nonflat data determine a unique center. Centered data agree
up to a rotation for oriented, time-oriented isometry, or under the signed orthogonal
action when both signs are free. For arbitrary analytic compact representatives,
equivalence on spacetime tails preserving the Killing field, frame and origin holds iff all
moments agree. The image consists of factorial STF pairs with zero current monopole.
In radial representatives, vanishing moments are equivalent to eventual flatness. Every
admissible pair is realized with the prescribed covariant moments and STF Taylor tensors,
complete rest space, signed ADM energy and zero momentum on the time slice. Kerr realizes its
full moment sequence, and the canonical null data classify centered ends of fixed nonzero mass. -/
theorem prescribed_moments_4d_vacuum :
    MarkedClassification ∧ CenteredClassification ∧ NullClassification ∧ NullEstimate ∧ NullEquations ∧ DipoleRigidity ∧ MomentTranslation ∧ HighestHarmonics ∧
    (∀ m a : ℝ, ∃ A : CompletedEnd, A.Valid ∧ A.axes = 1 ∧ A.moments = (kerrM m a,kerrJ m a) ∧
    ∀ᶠ x in 𝓝[≠] (0 : X₃),
      let s := sqRadius x; let b := (m^2-a^2)/4*s; let p := 1+b+m*√s
      let D := (1-b)^2-a^2*((x 0)^2+(x 1)^2); let T := p^2+a^2*(x 2)^2
      let L : X₃ := ![-x 1,x 0,0]
      A.Ω x = s/D ∧ A.V x = D/T ∧ A.W x = 2*m*a*√s*x 2/T ∧ A.α x = (2*m*a*p/(√s*D)) • L ∧
      ∀ i j, A.γ x i j = (D*(1 : Matrix (Fin 3) (Fin 3) ℝ) i j+a^2*L i*L j)/s^2) ∧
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
    ∀ v w : Fin 3 → ℝ, v ≠ 0 → w ≠ 0 →
      (∀ n, dipole v n ∈ stf n ∧ dipole w n ∈ stf n) ∧ FactorialClass (dipole v) ∧
      FactorialClass (dipole w) ∧ dipole v 0 = 0 ∧ dipole w 0 = 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∃ g uM uJ, IsRadialChart r g uM uJ ∧
        (∀ n, ghMoment g (fun y => (g y)⁻¹) uM n = dipole v n ∧
          ghMoment g (fun y => (g y)⁻¹) uJ n = dipole w n) ∧ uM ≠ 0 ∧ uJ ≠ 0 ∧
        ∃ (Rext K : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 1 < r * Rext ∧ IsVacuumEnd 0 g uM uJ Rext K α := by
  refine ⟨marked_classification, centered_classification, null_classification, null_estimate, null_equations, dipoleRigidity, momentTranslation, highestHarmonics, ?_, ?_⟩
  · intro m a
    let A := Kerr.framed m a
    have h := valid_completedEnd A
    refine ⟨completedEnd A,h,rfl,?_,?_⟩
    · rw [CompletedEnd.moments_rep _ h,kerrM_eq_lib,kerrJ_eq_lib]
      exact Kerr.moments m a
    filter_upwards [Kerr.Cartesian.eventually_region m a] with x hx
    exact ⟨rfl,rfl,rfl,rfl,hx.metric⟩
  refine ⟨undil_end, fun m a hm ha => ?_, fun v w hv hw => ?_⟩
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
  · have hf (u : Fin 3 → ℝ) : FactorialClass (dipole u) := by
      rw [dipole_eq_lib, dipoleF_eq]
      exact factorialClass_dipoleSeq _
    have hs (u : Fin 3 → ℝ) (n : ℕ) : dipole u n ∈ stf n := by
      rw [dipole_eq_lib, dipoleF_eq, stf_eq_lib]
      exact dipoleSeq_mem_stf _ n
    have hMJ := fun n => And.intro (hs v n) (hs w n)
    have hFM := hf v
    have hFJ := hf w
    have hM0 : dipole v 0 = 0 := rfl
    have hJ0 : dipole w 0 = 0 := rfl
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

/-- Theorem 1, NUT obstruction. A nonzero monopole with an O(|y|⁻³) error
admits no global C¹ potential on any exterior region. For prescribed STF data
of factorial class with J₀ ≠ 0, an analytic local solution gives a closed twist
two-form whose flux tends to 8πJ₀, obstructing a global time section. -/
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

/-- Convergence of the Taylor expansion centered at the added point. -/
def OriginSeries (f : X₃ → ℝ) (x : X₃) : Prop :=
  HasSum (fun n => (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n f 0 (fun _ => x)) (f x)

/-- Proposition 11 has one radius constant for every growth envelope and every STF pair. -/
def UniversalRadius : Prop :=
  ∃ K > (0:ℝ), ∀ C L : ℝ, 0 < C → 0 < L → ∀ M J : (n : ℕ) → Tensor n,
    (∀ n, M n ∈ stf n) → (∀ n, J n ∈ stf n) →
    (∀ n, ‖M n‖ + ‖J n‖ ≤ C * L ^ n * n.factorial) →
    let R := 1 / (K*(C+L))
    ∃ g u v, IsRadialSolution R g u v ∧
      (∀ x ∈ Metric.ball (0:X₃) R, (g x).PosDef ∧ OriginSeries u x ∧ OriginSeries v x ∧
        ∀ i j, OriginSeries (fun y => g y i j) x) ∧
      ∀ n, ghMoment g (fun y => (g y)⁻¹) u n = M n ∧ ghMoment g (fun y => (g y)⁻¹) v n = J n


theorem universal_radius : UniversalRadius := by
  obtain ⟨K,hK,h⟩ := MomentRadius.universal_radius
  refine ⟨K,hK,?_⟩
  intro C L hC hL M J hM hJ hb
  obtain ⟨g,u,v,H⟩ := h C L hC hL M J (fun n => stf_eq_lib n ▸ hM n)
    (fun n => stf_eq_lib n ▸ hJ n) hb
  exact ⟨g,u,v,isRadialSolution_iff.mpr H.equations,H.series,
    fun n => by simp only [ghMoment_eq_lib]; exact H.moments n⟩


/-- Proposition 11 and converse. Factorial STF pairs are exactly the moments
of analytic radial solutions. The moments are the STF Taylor tensors and
determine the solution uniquely on a common ball. Decaying shifts with the
same twist differ by an exact form, and zero moments characterize flat data. -/
theorem factorial_class_iff_analytic_radial_solution : UniversalRadius ∧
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
  refine ⟨universal_radius, fun M J hM hJ => ⟨fun hF => ?_, fun hex => ?_⟩, fun r g uM uJ hr h n => ?_,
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

/-- Analyticity for smooth solutions of polynomial quasilinear elliptic systems
with a common principal part close to the identity. The radial Schwarzschild
potential solves Δu = 8u³ - 2mu². Only the monopole can be nonzero. -/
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
        Mo 0 Fin.elim0 = m ∧ (∀ n, 0 < n → Mo n = 0) ∧ FactorialClass Mo := by
  refine ⟨fun J _ ε A F U u hε hε1 hU hu heq hcl =>
    Elliptic.analyticOnNhd_of_quasilinear_elliptic hε hε1 A F hU hu heq hcl, fun m => ?_⟩
  obtain ⟨h1, h2, h3, Mo, hMo, hMo0, hF⟩ := Elliptic.schwarzschild_potential_witness m
  refine ⟨h1, h2, h3, Mo, fun n => ?_, hMo0, fun n hn => ?_, hF⟩
  · have h := hMo n
    rw [one_pow, one_smul, ← stfProj_eq_lib] at h
    exact h
  · have h := hMo n
    rw [one_pow, one_smul, Elliptic.schwarzschild_higher_zero m hn] at h
    exact h.symm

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

/-- Müller zum Hagen in harmonic coordinates. A smooth positive orbit metric
solving the literal Einstein–Ernst system has analytic entries and potentials.
The factorial bounds here concern rescaled Taylor tensors at an interior point.
For m > 0 the Schwarzschild maps schwY m and schwY (-m) have mass -m and m respectively. -/
theorem harmonic_ernst_analyticity_and_jet_bounds :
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
      IsLiteralEinsteinErnst {y | m < radC y} (schwG m) (schwGi m) (schwY (-m)) ∧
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
    refine ⟨isLiteral_iff.2 hL, isLiteral_iff.2 (HarmonicRicci.schwarzschild_reflected hm),
      fun y hy => HarmonicRicci.schwG_posDef hm hy, ?_⟩
    exact hric

/-! ## Lemma 6. Intrinsic distance in an analytic conformal completion -/

abbrev ChartPoint := Fin 3 → ℝ
abbrev ChartMetric := ChartPoint → Matrix (Fin 3) (Fin 3) ℝ

/-- Smooth extension of a punctured orbit isometry, including its inverse,
for smooth compact metrics and C² defining functions (Lemma 12). -/
def SmoothComparison : Prop :=
  let N := 𝓝[≠] (0 : ChartPoint)
  let D := fun (F : ChartPoint → ChartPoint) x => Matrix.of fun i a => pd a (fun y => F y i) x
  let compact := fun (q : ChartMetric) (Ω : ChartPoint → ℝ) =>
    (∀ᶠ x in 𝓝 0, ∀ i j, ContDiffAt ℝ ∞ (fun y => q y i j) x) ∧ (∀ᶠ x in 𝓝 0, (q x).PosDef) ∧
    ContDiffAt ℝ 2 Ω 0 ∧ (∀ᶠ x in N, 0 < Ω x) ∧ Ω 0 = 0 ∧ (∀ i, pd i Ω 0 = 0) ∧
    ∀ i j, pd i (pd j Ω) 0 = 2 * q 0 i j
  let extend := fun (q : ChartMetric) (Ω : ChartPoint → ℝ) (q' : ChartMetric) (Ω' : ChartPoint → ℝ)
      (F : ChartPoint → ChartPoint) => ∃ κ : ChartPoint → ℝ,
    (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ κ x) ∧
    κ 0 = 0 ∧ (D F 0)ᵀ * q' 0 * D F 0 = q 0 ∧
    (∀ᶠ x in 𝓝 0, Ω' (F x) = Real.exp (κ x) * Ω x) ∧
    ∀ᶠ x in 𝓝 0, (D F x)ᵀ * q' (F x) * D F x = Real.exp (2 * κ x) • q x
  ∀ q Ω q' Ω' (F G : ChartPoint → ChartPoint), compact q Ω → compact q' Ω' →
    F 0 = 0 → G 0 = 0 → Tendsto F N N → Tendsto G N N → G ∘ F =ᶠ[N] id → F ∘ G =ᶠ[N] id →
    (∀ᶠ x in N, ContDiffAt ℝ 4 F x) → (∀ᶠ x in N, ContDiffAt ℝ 4 G x) →
    (∀ᶠ x in N, (D F x)ᵀ * (((Ω' (F x))^2)⁻¹ • q' (F x)) * D F x = (Ω x ^ 2)⁻¹ • q x) →
    extend q Ω q' Ω' F ∧ extend q' Ω' q Ω G ∧ G ∘ F =ᶠ[𝓝 0] id ∧ F ∘ G =ᶠ[𝓝 0] id

theorem smoothComparison : SmoothComparison := by
  unfold SmoothComparison
  intro N D compact extend q Ω q' Ω' F G h h' hz hz' hf hg hl hr hs ht hm
  have comp : ∀ q Ω, compact q Ω → Comparison.SmoothChart q (fun y => (q y)⁻¹) Ω := by
    rintro q Ω ⟨hsm,hp,hw,hw',h0,h1,h2⟩
    have hq := hsm.self_of_nhds
    refine ⟨⟨hq, Completion.Coupled.Ernst.contDiffAt_inv_entries hq hp.self_of_nhds.det_pos.ne', ?_, ?_⟩,
      hp.self_of_nhds,hw,hw',h0,h1,h2⟩
    · exact hp.mono fun _ hx => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne')
    · exact hp.mono fun x hx => (show (q x).IsSymm by simpa using hx.isHermitian)
  obtain ⟨κ,κ',a,b,l,r⟩ := Comparison.comparison (comp _ _ h) (comp _ _ h')
    (F := F) (G := G) ⟨hz,hz',hf,hg,hl,hr,hs,ht,hm⟩
  exact ⟨⟨κ,a.near h.1 h.2.1 h'.1 h'.2.1,a.value,a.frame,a.factors,a.pull⟩,
    ⟨κ',b.near h'.1 h'.2.1 h.1 h.2.1,b.value,b.frame,b.factors,b.pull⟩,l,r⟩

/-- Theorem 2. Recover the normalized twist from a vacuum end and compactify it. -/
def PhysicalCompletion : Prop :=
  let I := comap (fun x : E3 => ‖x‖) atTop
  let P := 𝓝[≠] (0 : ChartPoint)
  let T := comap eucR atTop
  let X : ChartPoint → E3 := WithLp.toLp 2
  let decay := fun (m : ℕ) (p : ℝ) (f : E3 → ℝ) => (∀ᶠ x in I, ContDiffAt ℝ m f x) ∧
    ∀ j ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in I, ‖iteratedFDeriv ℝ j f x‖ ≤ C * ‖x‖ ^ (p - j)
  ∀ (Q : E3 → Matrix (Fin 3) (Fin 3) ℝ) (v : E3 → ℝ) (α : ChartPoint → ChartPoint) (n : ℕ),
    let G : SpaceTime := fun p => stationaryMetric (v (X (spat p))) (α (spat p)) (Q (X (spat p)))
    let A := fun i j (x : E3) => pd i (fun y => α y j) x.ofLp - pd j (fun y => α y i) x.ofLp
    (n = 7 ∧ (∀ᶠ x in I, ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x) ∨
      n = 5 ∧ ∀ᶠ x in I, Q x *ᵥ x.ofLp = x.ofLp) →
    (∀ i j, decay n (-(3/2)) (fun x => Q x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) →
    decay n (-1) (fun x => v x - 1) → (∀ i j, decay (n-1) (-2) (A i j)) →
    (∀ᶠ x in I, (Q x).PosDef ∧ 0 < v x ∧ ContDiffAt ℝ 3 α x.ofLp ∧
      ∀ i j, ricci G (fun p => (G p)⁻¹) i j (event 0 x) = 0) →
    ∃ w : E3 → ℝ, decay n (-1) w ∧ (∀ᶠ x in I, ∀ i j, A i j x =
      -(√((Q x).det) * (v x ^ 2)⁻¹ * ∑ k, ∑ l, levi i j k * (Q x)⁻¹ k l * pd l (w ∘ X) x.ofLp)) ∧
    let Z : Fin 2 → E3 → ℝ := ![fun x => (1 - v x ^ 2 - w x ^ 2)/(4*v x), fun x => w x/(2*v x)]
    ∃ (r : ℝ) (g : ChartMetric) (U : Fin 2 → ChartPoint → ℝ) (F H : ChartPoint → ChartPoint),
      0 < r ∧ IsRadialSolution r g (U 0) (U 1) ∧ (n = 5 → F = kelvin) ∧
      Tendsto F P T ∧ Tendsto H T P ∧ H ∘ F =ᶠ[P] id ∧ F ∘ H =ᶠ[T] id ∧
      (∀ᶠ z in P, ContDiffAt ℝ ∞ F z) ∧ (∀ᶠ y in T, ContDiffAt ℝ ∞ H y) ∧
      let D := fun z => Matrix.of fun i a => pd a (fun u => F u i) z
      let B : CompletedEnd := ⟨v ∘ X ∘ F,w ∘ X ∘ F,fun z => ((z ⬝ᵥ z)^2)⁻¹ • g z,
        fun z => (D z)ᵀ *ᵥ α (F z),fun z => z ⬝ᵥ z,g,U 0,U 1,1⟩
      (∀ᶠ z in P, (D z).det < 0 ∧ g z = (z ⬝ᵥ z)^2 • ((D z)ᵀ * Q (X (F z)) * D z) ∧
                  ∀ k, U k z = Z k (X (F z)) / eucR z) ∧
      ((∀ᶠ x in I, ContDiffAt ℝ ∞ α x.ofLp) → B.Valid) ∧
      let Φ := fun p : Fin 4 → ℝ => Fin.cons (p 0) (F (spat p))
      ∀ᶠ p in comap spat P, let A := Matrix.of fun i a => pd a (fun u => Φ u i) p
                            Aᵀ * G (Φ p) * A = B.metric p

open Completion.Coupled.Ernst in
theorem physicalCompletion : PhysicalCompletion := by
  intro Q v α n G A hn hq hv ha hr
  have he : G = stat4 (inCoords v) α (inCoords Q) := by
    funext p
    exact stationaryMetric_eq_lib _ _ _
  rw [he] at hr ⊢
  have hm : 3 ≤ n := by rcases hn with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have h : RawExterior n Q v α := rawExterior_of_ricci hm
    (fun i j => Completion.Estimate.of_iterated (hq i j).1 (hq i j).2)
    (Completion.Estimate.of_iterated hv.1 hv.2)
    (fun i j => Completion.Estimate.of_iterated (ha i j).1 (ha i j).2) hr
  obtain ⟨w,hb⟩ := h.exterior (by omega)
  have hw := hb.norm_twist.2
  refine ⟨w,⟨hw.smooth,fun _ hj => hw.iterated hj⟩,hb.vacuum.mono fun _ hx => hx.twist,?_⟩
  obtain ⟨Y,hy,hs,hc⟩ : ∃ Y, (n = 5 → radialChange Y = kelvin) ∧ Opposite Y ∧
      AnalyticEnd Q (hansenPair v w) Y := by
    rcases hn with ⟨rfl,hg⟩ | ⟨rfl,hg⟩
    · obtain ⟨d,hd,hc⟩ := theorem2_cartesian hb hg
      exact ⟨_,by simp,opposite_displaced hd,hc⟩
    exact ⟨id, fun _ => rfl, opposite_id, theorem2_radial hb hg⟩
  obtain ⟨d⟩ := hc.chart
  obtain ⟨t,U,hu⟩ := hc.fields
  obtain ⟨r,hr,hsol⟩ := hu.full.radial_solution hu.gauge
  refine ⟨r,_,fun k => inCoords (U k),radialChange Y,ADM.inCoords d.chart.symm,hr,
    isRadialSolution_iff.mpr hsol,hy,ChartChange.forward d,ChartChange.backward d,
    ChartChange.left d,ChartChange.right d,ChartChange.smooth d,ChartChange.smooth_inv d,?_,?_,?_⟩
  · filter_upwards [hu.determinant d hs hb,hu.metric,hu.potentials] with z hd hm hp
    exact ⟨hd,hm,hp⟩
  · exact fun hα => valid_completedEnd (hu.framed d hs hb hα)
  have hl := (hu.link d hs hb).metric
  have hv' := hu.lapse_twist ((ChartChange.forward d).eventually hb.near |>.mono
    fun _ hx => hx.self_of_nhds.lapse)
  filter_upwards [hl,tendsto_comap.eventually hv'] with p hm hp
  simp only [CompletedEnd.metric,stationaryMetric_eq_lib,Function.comp_apply]
  have hV : (completedFields Q Y U).V (spat p) = v (WithLp.toLp 2 (radialChange Y (spat p))) := hp.1
  rw [← hV]
  exact hm

/-- Length of a finite concatenation of C¹ arcs in a closed chart ball. -/
inductive HasPathLength (g : ChartMetric) (r : ℝ) : ChartPoint → ChartPoint → ℝ → Prop where
  | nil {x : ChartPoint} (hx : x ∈ Metric.closedBall 0 r) : HasPathLength g r x x 0
  | cons {x y z : ChartPoint} {l a b : ℝ} (γ v : ℝ → ChartPoint) (hab : a ≤ b)
      (ha : γ a = x) (hb : γ b = y) (hm : MapsTo γ (Icc a b) (Metric.closedBall 0 r))
      (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
      (hc : ContinuousOn v (Icc a b)) (q : HasPathLength g r y z l) :
      HasPathLength g r x z ((∫ t in a..b, √(v t ⬝ᵥ g (γ t) *ᵥ v t)) + l)

def IsRadius (g : ChartMetric) (Ω : ChartPoint → ℝ) (v : ChartPoint) (κ : ChartPoint → ℝ) : Prop :=
  AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧ (∀ y, fderiv ℝ κ 0 y = ∑ i, v i * y i) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 (0 : ChartPoint), Real.exp (κ x) * Ω x =
      sInf {l | HasPathLength (fun y => Real.exp (2 * κ y) • g y) r x 0 l} ^ 2

theorem hasPathLength_iff_lib (g : ChartMetric) (r : ℝ) (x y : ChartPoint) (l : ℝ) :
    HasPathLength g r x y l ↔ Eikonal.Reach g (Metric.closedBall 0 r) x y l := by
  constructor
  · intro h
    induction h with
    | nil hx => exact .nil hx
    | cons γ v hab ha hb hm hd hc _ ih =>
      exact .cons ⟨_, _, hab, γ, v, ha, hb, hm, hd, hc⟩ ih
  · intro h
    induction h with
    | nil hx => exact .nil hx
    | cons p _ ih => exact .cons p.γ p.v p.ab p.start p.finish p.maps p.deriv p.cont ih

theorem isRadius_iff_lib (g : ChartMetric) (Ω : ChartPoint → ℝ) (v : ChartPoint) (κ : ChartPoint → ℝ) :
    IsRadius g Ω v κ ↔ Eikonal.Radius g Ω v κ := by
  simp only [IsRadius, hasPathLength_iff_lib]
  rfl

/-- Analytic radius with prescribed differential in arbitrary coordinates.
The physical Ricci equation uses the literal matrix inverse on the punctured chart. -/
theorem analytic_completion_radius (g : ChartMetric) (Ω M J : ChartPoint → ℝ)
    (hg : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : ChartPoint), (g x)ᵀ = g x) (h0 : (g 0).PosDef)
    (hΩ : AnalyticAt ℝ Ω 0) (hp : ∀ᶠ x in 𝓝[≠] (0 : ChartPoint), 0 < Ω x)
    (hz : Ω 0 = 0) (hd : ∀ i, pd i Ω 0 = 0)
    (h2 : ∀ i j, pd i (pd j Ω) 0 = 2 * g 0 i j)
    (hM : AnalyticAt ℝ M 0) (hJ : AnalyticAt ℝ J 0)
    (hR : ∀ᶠ x in 𝓝[≠] (0 : ChartPoint), ∀ i j,
      ricci (fun y => (Ω y ^ 2)⁻¹ • g y) (fun y => ((Ω y ^ 2)⁻¹ • g y)⁻¹) i j x =
      stressY (fun y => ![√(Ω y) * M y, √(Ω y) * J y,
        √(1 / 4 + Ω y * (M y ^ 2 + J y ^ 2))]) i j x)
    (v : ChartPoint) :
    ∃ κ, IsRadius g Ω v κ ∧
      (∀ᶠ x in 𝓝 (0 : ChartPoint), ∑ i, ∑ j, (Real.exp (-(2 * κ x)) * (g x)⁻¹ i j) *
        (pd i (fun y => Real.exp (κ y) * Ω y) x * pd j (fun y => Real.exp (κ y) * Ω y) x) =
        4 * (Real.exp (κ x) * Ω x)) ∧
      ∀ w, IsRadius g Ω v w → w =ᶠ[𝓝 0] κ := by
  have D : Punctured.ChartAt Ω g := ⟨hg, hs, h0, hΩ, hp, hz, hd, h2⟩
  obtain ⟨κ, hk, hu⟩ := D.radius hM hJ hR v
  refine ⟨κ, (isRadius_iff_lib _ _ _ _).mpr hk, ?_, fun w hw =>
    hu w ((isRadius_iff_lib _ _ _ _).mp hw)⟩
  have he := D.eikonal hk
  have ha : AnalyticAt ℝ (fun y => Real.exp (κ y) * Ω y) 0 := hk.1.rexp.mul hΩ
  filter_upwards [he, ha.eventually_analyticAt] with x hx hy
  simp only [EikonalAt, pdiff_eq_pd_of_differentiableAt hy.differentiableAt] at hx
  exact hx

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

/-- Lemmas 6 and 7. The prescribed first differential determines the analytic
distance gauge. Centering works at the first nonzero rank for any mass. The
O(3) × {±1} action preserves admissibility and centering. The remaining clauses
give Ricci covariance and the asymptotic rigid motion of an orbit isometry,
with exact agreement along rays under the stated second derivative bound. -/
theorem origin_centering_and_chart_rigidity :
    (∀ (g : ChartMetric) (Ω M J : ChartPoint → ℝ)
      (_hg : ∀ i j, AnalyticAt ℝ (fun x => g x i j) 0)
      (_hs : ∀ᶠ x in 𝓝 (0 : ChartPoint), (g x)ᵀ = g x) (_h0 : (g 0).PosDef)
      (_hΩ : AnalyticAt ℝ Ω 0) (_hp : ∀ᶠ x in 𝓝[≠] (0 : ChartPoint), 0 < Ω x)
      (_hz : Ω 0 = 0) (_hd : ∀ i, pd i Ω 0 = 0)
      (_h2 : ∀ i j, pd i (pd j Ω) 0 = 2 * g 0 i j)
      (_hM : AnalyticAt ℝ M 0) (_hJ : AnalyticAt ℝ J 0)
      (_hR : ∀ᶠ x in 𝓝[≠] (0 : ChartPoint), ∀ i j,
        ricci (fun y => (Ω y ^ 2)⁻¹ • g y) (fun y => ((Ω y ^ 2)⁻¹ • g y)⁻¹) i j x =
        stressY (fun y => ![√(Ω y) * M y, √(Ω y) * J y,
          √(1 / 4 + Ω y * (M y ^ 2 + J y ^ 2))]) i j x)
      (v : ChartPoint),
      ∃ κ, IsRadius g Ω v κ ∧
        (∀ᶠ x in 𝓝 (0 : ChartPoint), ∑ i, ∑ j, (Real.exp (-(2 * κ x)) * (g x)⁻¹ i j) *
          (pd i (fun y => Real.exp (κ y) * Ω y) x * pd j (fun y => Real.exp (κ y) * Ω y) x) =
          4 * (Real.exp (κ x) * Ω x)) ∧
        ∀ w, IsRadius g Ω v w → w =ᶠ[𝓝 0] κ) ∧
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
  refine ⟨analytic_completion_radius, fun ℓ M J hM hJ hMJ => ?_, fun O ε hO hε M J hM hJ => ?_,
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

/-- A Dirichlet operator on the unit ball for finite Hölder forcing and boundary trace
norms. Every such problem has a classical solution continuous on the closed ball, and
smooth forcing gives interior smoothness. -/
structure DirichletSchauderB1 (μ : ℝ) where
  sol : (E3 → ℝ) → (E3 → ℝ) → E3 → ℝ
  C₀ : ℝ
  one_le_C₀ : 1 ≤ C₀
  solves : ∀ f b, cjNorm μ 0 (Metric.ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
    SolvesDirichlet (sol f b) f b
  smooth : ∀ f b, cjNorm μ 0 (Metric.ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
    ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball 0 1) → ContDiffOn ℝ (⊤ : ℕ∞) (sol f b) (Metric.ball 0 1)
  schauder : ∀ f b, cjNorm μ 0 (Metric.ball 0 1) f ≠ ⊤ → traceNorm μ b ≠ ⊤ →
    cjNorm μ 2 (Metric.ball 0 1) (sol f b) ≤ ENNReal.ofReal C₀ * (traceNorm μ b + cjNorm μ 0 (Metric.ball 0 1) f)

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

theorem traceNorm_eq_lib (μ : ℝ) (b : E3 → ℝ) :
    traceNorm μ b = Completion.traceNorm μ b := by
  simp only [traceNorm, cjNorm_eq_lib, Completion.traceNorm]

theorem solvesDirichlet_iff_lib (u f b : E3 → ℝ) :
    SolvesDirichlet u f b ↔ Completion.SolvesDirichlet u f b :=
  ⟨fun h => ⟨h.regular, h.continuous, h.lapl_eq, h.trace⟩,
    fun h => ⟨h.regular, h.continuous, h.lapl_eq, h.trace⟩⟩

/-- The unit-ball Green operator, including the assignment of the boundary values. -/
noncomputable def ballSolver {μ : ℝ} (hμ : 0 < μ) (h1 : μ < 1) : DirichletSchauderB1 μ where
  sol := (Completion.greenSolver hμ h1).sol
  C₀ := (Completion.greenSolver hμ h1).C₀
  one_le_C₀ := (Completion.greenSolver hμ h1).one_le_C₀
  solves := by
    simp only [cjNorm_eq_lib, traceNorm_eq_lib, solvesDirichlet_iff_lib]
    exact (Completion.greenSolver hμ h1).solves
  smooth := by
    simp only [cjNorm_eq_lib, traceNorm_eq_lib]
    exact (Completion.greenSolver hμ h1).smooth
  schauder := by
    simp only [cjNorm_eq_lib, traceNorm_eq_lib]
    exact (Completion.greenSolver hμ h1).schauder

/-- Identification of the solver, including the prescribed boundary trace. -/
noncomputable def toLibSolver {μ : ℝ} (S : DirichletSchauderB1 μ) :
    Completion.DirichletSchauderB1 μ where
  sol := S.sol
  C₀ := S.C₀
  one_le_C₀ := S.one_le_C₀
  solves := by
    simp only [← cjNorm_eq_lib, ← traceNorm_eq_lib, ← solvesDirichlet_iff_lib]
    exact S.solves
  smooth := by
    simp only [← cjNorm_eq_lib, ← traceNorm_eq_lib]
    exact S.smooth
  schauder := by
    simp only [← cjNorm_eq_lib, ← traceNorm_eq_lib]
    exact S.schauder

/-- Theorem 3(a) in arbitrary product charts. A finite escaping unit-speed curve tests failure
of completeness. The boundary has smooth local extensions. Both finite affine ends are tested. -/
def AtlasCompleteness : Prop :=
  ∀ (I X : Type) [TopologicalSpace X] [T2Space X] [PreconnectedSpace X] [LocallyCompactSpace X]
    [Nonempty X] (e : I → OpenPartialHomeomorph E3 X) (K : Set X)
    (g : I → E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (V : X → ℝ) (α : I → ChartPoint → ChartPoint),
    let F := fun i j => (e j).symm ∘ e i
    let A := fun i (y u : E3) => α i y.ofLp ⬝ᵥ u.ofLp
    let B : I → SpaceTime := fun i p => let y := WithLp.toLp 2 (spat p)
      stationaryMetric (V (e i y)) (α i (spat p))
        (Matrix.of fun j k => g i y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))
    IsCompact K → (∀ x, x ∉ K ↔ ∃ i, x ∈ (e i).target) →
    (∀ i j, ∀ y ∈ (e i).source, e i y ∈ (e j).target → let D := fderiv ℝ (F i j) y
      ContDiffAt ℝ ∞ (F i j) y ∧ (∀ u w, g i y u w = g j (F i j y) (D u) (D w)) ∧
      ∀ u, A i y u = A j (F i j y) (D u)) →
    (∀ i, ∀ y ∈ (e i).source, ContDiffAt ℝ ∞ (g i) y ∧ (∀ u w, g i y u w = g i y w u) ∧
      (∀ u, u ≠ 0 → 0 < g i y u u) ∧ 0 < V (e i y) ∧ ContDiffAt ℝ ∞ (V ∘ e i) y ∧
      ContDiffAt ℝ ∞ (α i) y.ofLp ∧ ∀ j k, ricci (B i) (fun p => (B i p)⁻¹) j k (event 0 y) = 0) →
    (∀ x ∈ K, ∃ U ∈ 𝓝 x, IsOpen U ∧ ∃ φ : X → E3, ContinuousOn φ U ∧ InjOn φ U ∧
      ∃ (H : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (N : E3 → ℝ) (a : E3 → E3 →L[ℝ] ℝ),
      (∀ᶠ y in 𝓝 (φ x), ContDiffAt ℝ ∞ H y ∧ (∀ u w, H y u w = H y w u) ∧
        (∀ u, u ≠ 0 → 0 < H y u u) ∧ ContDiffAt ℝ ∞ N y ∧ 0 < N y ∧ ContDiffAt ℝ ∞ a y) ∧
      (∀ z ∈ U, z ∉ K → V z = N (φ z)) ∧ ∀ i, ∀ y ∈ (e i).source, e i y ∈ U →
        let D := fderiv ℝ (φ ∘ e i) y
        ContDiffAt ℝ ∞ (φ ∘ e i) y ∧ D.IsInvertible ∧ (∀ u w, g i y u w = H (φ (e i y)) (D u) (D w)) ∧
        ∀ u, A i y u = a (φ (e i y)) (D u)) →
    let complete := fun p : ℝ => ∀ b : ℝ, 0 < b → ∀ d : ℝ → X, Tendsto d (𝓝[>] 0) (cocompact X) →
      (∀ t ∈ Ioo (0:ℝ) b, ∃ i, ∀ᶠ s in 𝓝 t, d s ∈ (e i).target ∧ let q := (e i).symm ∘ d
        ContDiffAt ℝ ∞ q s ∧ V (d s) ^ (-p) * g i (q s) (deriv q s) (deriv q s) = 1) → False
    let geo := fun (c : ℝ → ℝ × X) (t : ℝ) => ∃ i, ∀ᶠ s in 𝓝 t, (c s).2 ∈ (e i).target ∧
      let q := fun r => ((c r).1,(e i).symm (c r).2)
      let P := fun (x u w : ℝ × E3) => event u.1 u.2 ⬝ᵥ B i (event x.1 x.2) *ᵥ event w.1 w.2
      HasDerivAt q (deriv q s) s ∧ DifferentiableAt ℝ (deriv q) s ∧ ∀ w,
        HasDerivAt (fun r => P (q r) (deriv q r) w) (fderiv ℝ (fun y => P y (deriv q s) (deriv q s)) (q s) w / 2) s
    let arrives := fun c : ℝ → ℝ × X => ∃ z, Tendsto c (𝓝[>] (0:ℝ)) (𝓝 z) ∧
      (z.2 ∈ K ∨ ∃ d : ℝ → ℝ × X, d 0 = z ∧ geo d 0 ∧ d =ᶠ[𝓝[>] (0:ℝ)] c)
    (¬ complete 0 →
    ∃ (b : ℝ) (c : ℝ → X), 0 < b ∧ Tendsto c (𝓝[>] 0) (cocompact X) ∧
      (∀ t ∈ Ioo 0 b, c t ∉ K ∧ ∀ i, c t ∈ (e i).target →
        let q := (e i).symm ∘ c
        ContDiffAt ℝ ∞ q t ∧ g i (q t) (deriv q t) (deriv q t) = 1 ∧
          ∀ w, HasDerivAt (fun s => g i (q s) (deriv q s) w)
            (fderiv ℝ (g i) (q t) w (deriv q t) (deriv q t) / 2) t) ∧
      ∀ a d : ℝ, 0 < a → a ≤ d → d ≤ b/2 →
        |Real.log (V (c d))/2 - Real.log (V (c a))/2| ≤ Real.log (d/a)/2 + 3) ∧
    ((∀ a b : ℝ, a < b → ∀ c, (∀ t ∈ Ioo a b, geo c t) →
      arrives (fun t => c (a+t)) ∧ arrives (fun t => c (b-t))) ↔ complete 0) ∧
    (∀ p : ℝ, |p| < 2 → (complete p ↔ complete 0)) ∧ (complete 0 → ∀ p : ℝ, |p| ≤ 2 → complete p)

/-- Radial equivalence on a punctured ball. The left side uses the physical
metric and the right side includes both the Euler equation and reconstruction
by an integrable kernel. -/
def RadialEquivalence : Prop :=
  ∀ (R : ℝ) (G : E3 → Matrix (Fin 3) (Fin 3) ℝ) (U : Fin 2 → E3 → ℝ),
    let weighted := fun (p : ℝ) (f : E3 → ℝ) => ∀ l : List (Fin 3), l.length ≤ 5 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[≠] (0:E3), |ddl l f x| ≤ C * ‖x‖ ^ (p - l.length)
    let g : ChartMetric := fun z => G (WithLp.toLp 2 z)
    let u := fun k (z : ChartPoint) => U k (WithLp.toLp 2 z)
    let c := fun z => (sqRadius z ^ 2)⁻¹
    let q := fun z => c z • g z
    let qi := fun z => (c z)⁻¹ • (g z)⁻¹
    let Z := fun k z => Real.sqrt (sqRadius z) * u k z
    let Y := fun z => ![Z 0 z, Z 1 z, Real.sqrt (1 + 4 * sqRadius z * ernstP (u 0) (u 1) z) / 2]
    0 < R → (∀ x ∈ punct R, ∀ i j, ContDiffAt ℝ 5 (fun y => G y i j) x) →
    (∀ x ∈ punct R, ∀ k, ContDiffAt ℝ 5 (U k) x) →
    (∀ i j, weighted (3/2) (fun x => G x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) →
    (∀ k, weighted 0 (U k)) → (∀ x ∈ punct R, (G x).PosDef) →
    (∀ x ∈ punct R, G x *ᵥ WithLp.ofLp x = WithLp.ofLp x) →
    ((∀ x ∈ punct R,
      let z := WithLp.ofLp x
      (∀ i j, ricci q qi i j z = stressY Y i j z) ∧
      ∀ k, covLap q qi (Z k) z = 2 * (∑ i, ∑ j, qi z i j * stressY Y i j z) * Z k z) ↔
    ∀ x ∈ punct R,
      let z := WithLp.ofLp x
      let W := eulerM g
      let P := ernstPi (u 0) (u 1) z
      let H := ernstH (u 0) (u 1) z
      eulerM W z - W z =
        -(2 : ℝ) • (P • (sqRadius z • g z - Matrix.vecMulVec z z) +
          (2 : ℝ) • (sqRadius z • radialK z (g z) H)) + (1/2:ℝ) • (W z * (g z)⁻¹ * W z) ∧
      (∀ i j, IntervalIntegrable (fun t : ℝ => W (t • z) i j / t) MeasureTheory.volume 0 1 ∧
        g z i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + ∫ t in (0:ℝ)..1, W (t • z) i j / t) ∧
      ∀ k, sqRadius z * covLap g (fun y => (g y)⁻¹) (u k) z =
        (4 * sqRadius z * (P + sqRadius z * ((g z)⁻¹ * H).trace) -
          1/2 * ((g z)⁻¹ * W z).trace) * u k z)

theorem radialEquivalence : RadialEquivalence := by
  intro R G U
  simp only [ddl_eq_lib]
  intro hR hG hU hg hu hp hr
  have h := Completion.Coupled.KelvinBounds.of_weightedFive
    (G := G) (U := U) hR hG hU hg hu hp hr
  refine Iff.trans ?_ (h.ray_equivalence.trans h.cartesian_iff.symm)
  exact ⟨fun ho x hx => ⟨(ho x hx).1, (ho x hx).2⟩,
    fun ho x hx => ⟨(ho x hx).ric, (ho x hx).lap⟩⟩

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
    (∀ i j, ContDiffAt ℝ ∞ (fun y => E.Q y i j) x) ∧ ContDiffAt ℝ ∞ E.v x ∧
    ContDiffAt ℝ ∞ E.α (WithLp.ofLp x) ∧
    ∀ i j, ricci E.metric (fun y => (E.metric y)⁻¹) i j (Fin.cons 0 (WithLp.ofLp x)) = 0
def Pullback (l r : Filter X₄) (g h : SpaceTime) (Φ Ψ : X₄ → X₄) : Prop :=
  Tendsto Φ l r ∧ Tendsto Ψ r l ∧ Ψ ∘ Φ =ᶠ[l] id ∧ Φ ∘ Ψ =ᶠ[r] id ∧
  (∀ᶠ p in l, ContDiffAt ℝ ∞ Φ p) ∧ (∀ᶠ p in r, ContDiffAt ℝ ∞ Ψ p) ∧
  ∀ᶠ p in l, let D := Matrix.of fun i a => pd a (fun z => Φ z i) p
    Dᵀ * h (Φ p) * D = g p
def OrientedIso (g h : SpaceTime) : Prop :=
  ∃ Φ Ψ, Pullback outer outer g h Φ Ψ ∧
    (∀ᶠ p in outer, 0 < (Matrix.of fun i a => pd a (fun z => Φ z i) p).det) ∧
    ∀ᶠ p in outer, let K : X₄ := Pi.single 0 1
      fderiv ℝ Φ p K ⬝ᵥ (h (Φ p) *ᵥ K) < 0
def Exterior.Represents (E : Exterior) (A : CompletedEnd) : Prop :=
  A.Valid ∧ A.Centered ∧ ∃ Φ Ψ, Pullback innerEnd outer A.metric E.metric Φ Ψ ∧
    (∃ a : ℝ, 0 < a ∧ Tendsto (fun x => a * Real.sqrt (E.v x)) (comap (fun x => ‖x‖) atTop) (𝓝 1) ∧
      ∀ᶠ p in innerEnd, fderiv ℝ Φ p (Pi.single 0 1) = a • Pi.single 0 1) ∧
    ∀ᶠ p in innerEnd, (Matrix.of fun i j => pd j (fun z => Φ z i) p).det < 0
/-- Corollary 4 on the unfilled exterior with either intrinsic completeness condition. -/
def FullClassification : Prop :=
  (∀ E : Exterior, E.Valid → ∃ A, E.Represents A) ∧
  (∀ A : CompletedEnd, A.Valid → A.Centered →
    ∃ (E : Exterior) (B : CompletedEnd), E.Valid ∧ E.Represents B ∧ B.moments = A.moments) ∧
  (∀ E F : Exterior, E.Valid → F.Valid → ∀ A B, E.Represents A → F.Represents B →
    (OrientedIso E.metric F.metric ↔ ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 ∧ O.det = 1 ∧
      ∀ n, A.moments.1 n = rotT Oᵀ (B.moments.1 n) ∧ A.moments.2 n = rotT Oᵀ (B.moments.2 n))) ∧
  ∀ E : Exterior, E.Valid → ∀ A, E.Represents A →
    (OrientedIso E.metric (fun _ => minkowski) ↔ A.moments = 0)

section

open Completion.Geometry Completion.Coupled.Ernst

theorem Exterior.metric_eq (E : Exterior) :
    E.metric = stat4 (inCoords E.v) E.α (inCoords E.Q) := by
  funext p; exact stationaryMetric_eq_lib _ _ _

noncomputable def Exterior.rep (E : Exterior) (h : E.Valid) : UnfilledEnd where
  Q := E.Q
  v := E.v
  α := E.α
  regular := h.2.mono fun _ hx => hx.2.2.1
  raw := by
    have hr := h.2
    rw [E.metric_eq] at hr
    exact hr.mono fun x hx => ⟨hx.1,hx.2.1,fun i j => (hx.2.2.1 i j).of_le (by simp),
      hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2⟩
  complete := h.1

def exteriorOf (A : UnfilledEnd) : Exterior := ⟨A.Q,A.v,A.α⟩

theorem exteriorOf_valid (A : UnfilledEnd) : (exteriorOf A).Valid := by
  refine ⟨A.complete,?_⟩
  rw [Exterior.metric_eq]
  filter_upwards [A.raw,A.regular] with x hx hr
  exact ⟨hx.positive,hx.lapse,hr,hx.norm,hx.shift,hx.ricci⟩

theorem pullback_iff (l r : Filter X₄) (g h : SpaceTime) (Φ Ψ : X₄ → X₄) :
    Pullback l r g h Φ Ψ ↔ Punctured.Bare l r g h Φ Ψ :=
  ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,
    fun t => ⟨t.sends,t.returns,t.left,t.right,t.smooth,t.inv,t.metric⟩⟩

theorem oriented_iff (g h : SpaceTime) :
    OrientedIso g h ↔ Product.OrientedIso Marked.atEnd g h := by
  simp only [OrientedIso,pullback_iff,outer_eq_lib]
  rfl

theorem Exterior.clock {E : Exterior} {A : CompletedEnd} (h : E.Represents A) :
    ∃ Φ Ψ, Product.ChartChange Punctured.innerEnd Marked.atEnd A.metric E.metric Φ Ψ := by
  obtain ⟨_,_,Φ,Ψ,hp,⟨a,ha,_,ht⟩,hd⟩ := h
  rw [pullback_iff,outer_eq_lib] at hp
  exact ⟨_,_,hp,⟨_,ha,ht⟩,hd⟩

theorem exterior_compact {E : Exterior} {B : Punctured.Compact} {s : ℝ} {Φ Ψ : X₄ → X₄}
    (h : Realizes E.Q E.v E.α s B Φ Ψ) (hc : Punctured.Centered B.moments)
    (ht : Tendsto (fun x => (√s)⁻¹ * √(E.v x)) ADM.infinity (𝓝 1)) :
    ∃ A, E.Represents A ∧ A.moments = B.moments := by
  let C : Punctured.FramedEnd :=
    ⟨Punctured.PhysicalEnd.ofCompact B,Punctured.Frame.standard B.chart.base⟩
  have hv := valid_completedEnd C
  have he : (completedEnd C).moments = B.moments :=
    ((completedEnd C).moments_rep hv).trans (Punctured.PhysicalEnd.moments_ofCompact B)
  refine ⟨completedEnd C,⟨hv,?_,Φ,Ψ,?_,⟨_,inv_pos.mpr (Real.sqrt_pos.mpr h.positive),ht,h.time⟩,
    h.opposite⟩,he⟩
  · rw [(completedEnd C).centered_rep hv,← (completedEnd C).moments_rep hv,he]
    exact hc
  rw [pullback_iff,outer_eq_lib,(completedEnd C).metric_lib,E.metric_eq]
  exact h.bare

theorem full_classification : FullClassification := by
  refine ⟨fun E h => ?_,fun A h hc => ?_,fun E F _ _ A B he hf => ?_,fun E _ A he => ?_⟩
  · obtain ⟨_,_,_,_,hr,hc,ht⟩ := (E.rep h).centered
    obtain ⟨D,hd,_⟩ := exterior_compact (E:=E) hr hc ht
    exact ⟨D,hd⟩
  · have hm := (A.rep h).admissible
    have hz := (A.centered_rep h).mp hc
    obtain ⟨E,C,_,_,hr,he,hv⟩ := UnfilledEnd.prescribe hm
    have hl : Tendsto (fun x => (√(1:ℝ))⁻¹ * √(E.v x)) ADM.infinity (𝓝 1) := by
      simpa using hv.sqrt
    obtain ⟨D,hd,hD⟩ := exterior_compact (E:=exteriorOf E) hr (he.symm ▸ hz) hl
    exact ⟨_,D,exteriorOf_valid E,hd,hD.trans (he.trans (A.moments_rep h).symm)⟩
  · obtain ⟨_,_,T⟩ := Exterior.clock he
    obtain ⟨_,_,U⟩ := Exterior.clock hf
    rw [oriented_iff,T.oriented_iff U Punctured.inner_stable Punctured.outer_stable]
    have hh := (centered_classification.2.2.2 A B he.1 hf.1 he.2.1 hf.2.1).1
    exact (show Product.OrientedIso Punctured.innerEnd A.metric B.metric ↔ A.Unmarked B from by
      simp only [CompletedEnd.Unmarked,CompletedEnd.Isometry,Product.OrientedIso,← pullback_iff,Pullback]
      rfl).trans hh
  obtain ⟨_,_,T⟩ := Exterior.clock he
  rw [A.metric_lib] at T
  rw [oriented_iff,minkowski_eq_lib,A.moments_rep he.1]
  exact clock_minkowski (A.rep he.1).spacetime (A.rep he.1).axes T

end

/-- Theorem 3 on a stationary exterior with a smooth filling. Orbit completeness gives positive
cubic volume growth and an analytic vacuum completion with the normalized clock.
Completeness toward infinity is measured by the actual exterior distance.
Affine geodesics of the filled spacetime satisfy the Euler–Lagrange equations. -/
def PhysicalCompleteness : Prop :=
  ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (v : E3 → ℝ) (α : ChartPoint → ChartPoint),
    let Q := fun x => Matrix.of fun i j => g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let G : SpaceTime := fun p => stationaryMetric (v (WithLp.toLp 2 (spat p))) (α (spat p))
      (Q (WithLp.toLp 2 (spat p)))
    let B := fun (x u w : ℝ × E3) => event u.1 u.2 ⬝ᵥ G (event x.1 x.2) *ᵥ event w.1 w.2
    ContDiff ℝ ∞ g → (∀ x a b, g x a b = g x b a) → (∀ x a, a ≠ 0 → 0 < g x a a) →
    ContDiff ℝ ∞ v → (∀ x, 0 < v x) → ContDiff ℝ ∞ α →
    (∀ᶠ x in comap (fun z : E3 => ‖z‖) atTop, ∀ i j,
      ricci G (fun p => (G p)⁻¹) i j (event 0 x) = 0) →
    (CompleteTowardInfinity Q →
      let V := fun R => ∫⁻ x in {x | exteriorDistance Q 0 x 0 < ENNReal.ofReal R},
        ENNReal.ofReal √(Q x).det
      (∀ R, V R < ⊤) ∧ (∃ b, 0 < b ∧ Tendsto (fun R => (V R).toReal / R^3) atTop (𝓝 b)) ∧
      ∃ (A : CompletedEnd) (a : ℝ) (Φ Ψ : X₄ → X₄),
      A.Valid ∧ 0 < a ∧ Tendsto (fun x => a * √(v x)) (comap (fun x => ‖x‖) atTop) (𝓝 1) ∧
      Tendsto Φ innerEnd outer ∧ Tendsto Ψ outer innerEnd ∧ Ψ ∘ Φ =ᶠ[innerEnd] id ∧ Φ ∘ Ψ =ᶠ[outer] id ∧
      (∀ᶠ p in innerEnd, ContDiffAt ℝ ∞ Φ p) ∧ (∀ᶠ p in outer, ContDiffAt ℝ ∞ Ψ p) ∧
      (∀ᶠ p in innerEnd, fderiv ℝ Φ p (Pi.single 0 1) = a • Pi.single 0 1) ∧
      ∀ᶠ p in innerEnd, let D := Matrix.of fun i j => pd j (fun z => Φ z i) p
        D.det < 0 ∧ Dᵀ * G (Φ p) * D = A.metric p) ∧
    (CompleteTowardInfinity (fun x => (v x)⁻¹ • Q x) ↔ CompleteTowardInfinity Q) ∧
    (∀ p : ℝ, |p| < 2 → (CompleteTowardInfinity (fun x => (v x)^(-p) • Q x) ↔
      CompleteTowardInfinity Q)) ∧
    (CompleteTowardInfinity Q → ∀ p : ℝ, |p| ≤ 2 →
      CompleteTowardInfinity (fun x => (v x)^(-p) • Q x)) ∧
    ((∀ x u : ℝ × E3, ∃ X U : ℝ → ℝ × E3, X 0 = x ∧ U 0 = u ∧
      ∀ t, HasDerivAt X (U t) t ∧ DifferentiableAt ℝ U t ∧
        ∀ w, HasDerivAt (fun s => B (X s) (U s) w)
          (fderiv ℝ (fun y => B y (U t) (U t)) (X t) w / 2) t) ↔ CompleteTowardInfinity Q)

/-- Bounds on every covariant derivative of the curvature of g, in
the g norm, for the indicated distance to the center. -/
def ExteriorCurvatureDecay (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (d : E3 → ℝ) (r : ℝ) : Prop :=
  ∀ (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3)
    (D : ∀ k : ℕ, E3 → ContinuousMultilinearMap ℝ (fun _ : Fin (k+3) => E3) E3),
    ContDiff ℝ ∞ Γ → (∀ x u v, Γ x u v = Γ x v u) →
    (∀ x u v w, fderiv ℝ g x u v w = g x (Γ x u v) w + g x v (Γ x u w)) →
    (∀ k, ContDiff ℝ ∞ (D k)) →
    (∀ x a b c, D 0 x ![a,b,c] = fderiv ℝ Γ x a b c - fderiv ℝ Γ x b a c +
      Γ x a (Γ x b c) - Γ x b (Γ x a c)) →
    (∀ k x u (V : Fin (k+3) → E3),
      D (k+1) x (Fin.cons u V) = fderiv ℝ (D k) x u V + Γ x u (D k x V) -
        ∑ i, D k x (Function.update V i (Γ x u (V i)))) →
    ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x, r < d x → ∀ V,
      √(g x (D k x V) (D k x V)) ≤ M / d x ^ (k+2) * ∏ i, √(g x (V i) (V i))

/-- Appendix A. Curvature decay and exterior Ricci positivity give
a positive cubic limit. The stationary harmonic equations alone imply
the sharp Euclidean limit uniformly in the center and a smooth exterior
chart with decay at every derivative order. -/
def CubicGrowth : Prop :=
  ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ),
    let Q := fun x => Matrix.of fun i j => g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let q : ChartMetric := fun z => Q (WithLp.toLp 2 z)
    let qi := fun z => (q z)⁻¹
    let V := fun o R => ∫⁻ x in {x | exteriorDistance Q 0 x o < ENNReal.ofReal R},
      ENNReal.ofReal √(Q x).det
    let exterior := comap (fun x : E3 => ‖x‖) atTop
    let flat : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
    ContDiff ℝ ∞ g → (∀ x a b, g x a b = g x b a) → (∀ x a, a ≠ 0 → 0 < g x a a) →
    CompleteTowardInfinity Q → (∀ o R, V o R < ⊤) ∧
    (∀ (o : E3) (r : ℝ), 0 ≤ r →
      let d := fun x => (exteriorDistance Q 0 x o).toReal
      (∀ x, r < d x → ∀ u : E3, 0 ≤ ∑ i, ∑ j, u i * (u j * ricci q qi j i (WithLp.ofLp x))) →
      ExteriorCurvatureDecay g d r →
      let A := fun R => ((V o R).toReal - (V o r).toReal) / (R-r)^3
      AntitoneOn A (Ioi r) ∧ ∃ b, 0 < b ∧ Tendsto A atTop (𝓝 b) ∧
        Tendsto (fun R => (V o R).toReal / R^3) atTop (𝓝 b)) ∧
    ∀ v w : E3 → ℝ,
      let a := fun z : ChartPoint => v (WithLp.toLp 2 z)
      let b := fun z : ChartPoint => w (WithLp.toLp 2 z)
      (∀ᶠ x in exterior,
        let z := WithLp.ofLp x
        let P := fun f h : ChartPoint → ℝ => ∑ i, ∑ j, qi z i j * (pd i f z * pd j h z)
        0 < v x ∧ ContDiffAt ℝ ∞ v x ∧ ContDiffAt ℝ ∞ w x ∧
        (∀ i j, ricci q qi i j z = (pd i a z * pd j a z + pd i b z * pd j b z) / (2 * a z ^ 2)) ∧
        covLap q qi a z = (a z)⁻¹ * (P a a - P b b) ∧
        covLap q qi b z = 2 * (a z)⁻¹ * P a b) →
      TendstoUniformly (fun R o => (V o R).toReal / R^3) (fun _ => Real.pi * 4 / 3) atTop ∧
      (∀ η, η < Real.pi*4/3 * (1/20)^3 →
        ∀ᶠ S : ℝ in atTop, ∀ x, η*S^3 ≤ (V x (S/20)).toReal) ∧
      (∀ o : E3,
        let d := fun x => (exteriorDistance Q 0 x o).toReal
        let K := {z : E3 | ‖z‖ ∈ Icc (1/8 : ℝ) 16}
        (∀ S : ℝ, 0 ≤ S → ∃ x, d x = S) ∧ ∃ e : OpenPartialHomeomorph E3 E3,
        (∀ x ∈ e.source, ContDiffAt ℝ ∞ e x) ∧ (∀ x ∈ e.target, ContDiffAt ℝ ∞ e.symm x) ∧
        (∀ᶠ S : ℝ in atTop, (∀ u ∈ K, S • u ∈ e.target) ∧
          ∀ x, 1/4 ≤ d x/S → d x/S ≤ 4 → x ∈ e.source ∧ S⁻¹ • e x ∈ K) ∧
        TendstoUniformlyOn (fun S u => d (e.symm (S • u))/S) (fun u => ‖u‖) atTop K ∧
        ∀ m : ℕ, TendstoUniformlyOn (fun S : ℝ =>
          let F : E3 → E3 := fun z => e.symm (S • z)
          iteratedFDeriv ℝ m (fun u =>
            (S^2)⁻¹ • (g (F u)).bilinearComp (fderiv ℝ F u) (fderiv ℝ F u) - flat))
          (fun _ => 0) atTop K) ∧
      ∃ e : OpenPartialHomeomorph E3 E3, (∀ᶠ x in exterior, x ∈ e.source) ∧
        (∀ᶠ x in exterior, x ∈ e.target) ∧ Tendsto e exterior exterior ∧
        Tendsto e.symm exterior exterior ∧ (∀ᶠ x in exterior, ContDiffAt ℝ ∞ e x) ∧
        (∀ᶠ x in exterior, ContDiffAt ℝ ∞ e.symm x) ∧
        ∀ m : ℕ, Tendsto (fun x => ‖x‖ ^ m * ‖iteratedFDeriv ℝ m (fun y =>
          (g (e.symm y)).bilinearComp (fderiv ℝ e.symm y) (fderiv ℝ e.symm y) - flat) x‖)
          exterior (𝓝 0)

open Completion.Coupled.Ernst RiemannianAppendix Completion.Geometry in
theorem cubicGrowth : CubicGrowth := by
  intro g Q q qi V exterior flat hg hs hp hc
  let C := MetricConnection.leviCivita hg hs hp
  have h := physical C
  have ha := approximates C
  let : ProperSpace (Space C) :=
    (Completeness.complete_iff_proper h ha C).mp ((Completeness.complete_iff_exterior C).mpr hc)
  let : MeasureTheory.IsFiniteMeasureOnCompacts (measure C) := h.finite_compacts
  have hb (o : E3) (R : ℝ) : measure C (Metric.ball (chart C o) R) = V o R :=
    ball_volume C o R
  have hd (x o : E3) : dist (chart C x) (chart C o) = (exteriorDistance Q 0 x o).toReal :=
    (chart_dist C _ _).trans (congrArg ENNReal.toReal (exterior_zero C x o).symm)
  refine ⟨fun o R => ?_,?_,?_⟩
  · rw [← hb]
    exact MeasureTheory.measure_ball_lt_top
  · intro o r hr d hr' hk A
    have hric : ∀ x, r < dist (chart C x) (chart C o) → ∀ u, 0 ≤ C.ricci x u := by
      intro x hx u
      rw [← C.ricciPair_self,C.ricciPair_expansion]
      simp only [C.ricciPair_component]
      exact hr' x (hx.trans_eq (hd x o)) u
    have hdec : C.tower.Decay (chart C) (chart C o) r := by
      unfold MetricConnection.CurvatureTower.Decay
      simp_rw [hd]
      exact hk C.Γ C.tower.D C.smoothΓ C.torsion C.metric C.tower.smooth
        C.tower.initial C.tower.deriv
    obtain ⟨hm,b,hb',ht,ht',_⟩ := cubic_volume_growth hg hs hp o r hr inferInstance hric hdec
    have he (R : ℝ) (hR : r < R) :
        (measure C).real (Metric.ball (chart C o) R \ Metric.ball (chart C o) r) /
          (R-r)^3 = A R := by
      rw [MeasureTheory.measureReal_sdiff (Metric.ball_subset_ball hR.le)
        measurableSet_ball MeasureTheory.measure_ball_lt_top.ne]
      simp only [MeasureTheory.Measure.real,hb,A]
    refine ⟨?_,b,hb',ht'.congr' ((eventually_gt_atTop r).mono he),?_⟩
    · intro x hx y hy hxy
      rw [← he x hx,← he y hy]
      exact hm hx hy hxy
    exact ht.congr' (Eventually.of_forall fun R => by rw [MeasureTheory.Measure.real,hb])
  intro v w a b H
  have hv : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x := by
    filter_upwards [H] with x hx
    exact ⟨C.chart_positive x,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2⟩
  obtain ⟨ht,e,he⟩ := h.harmonic_jets_and_volume ha hv
  have hμ := (h.harmonic_bands ha (chart C 0) hv).1
  simp_rw [MeasureTheory.Measure.real,hb] at hμ
  refine ⟨Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_),hμ,?_,e,he⟩
  case refine_2 =>
    intro o
    have hB := (h.harmonic_bands ha (chart C o) hv).2
    simp_rw [hd] at hB
    exact hB
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with R hR o
  have hu := hR (chart C o)
  rw [MeasureTheory.Measure.real,hb] at hu
  exact hu

/-- For each excluded exponent the rescaled metric can be complete
at infinity on a vacuum tail with an incomplete orbit metric. -/
def PhysicalSharpness : Prop :=
  ∀ p : ℝ, 2 ≤ |p| → ∃ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (v : E3 → ℝ),
    let Q := fun x => Matrix.of fun i j => g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    let G : SpaceTime := fun p => stationaryMetric (v (WithLp.toLp 2 (spat p))) 0
      (Q (WithLp.toLp 2 (spat p)))
    ContDiff ℝ ∞ g ∧ (∀ x a b, g x a b = g x b a) ∧ (∀ x a, a ≠ 0 → 0 < g x a a) ∧
    ContDiff ℝ ∞ v ∧ (∀ x, 0 < v x) ∧
    (∀ᶠ x in comap (fun z : E3 => ‖z‖) atTop, ∀ i j,
      ricci G (fun p => (G p)⁻¹) i j (event 0 x) = 0) ∧
    ¬ CompleteTowardInfinity Q ∧ CompleteTowardInfinity (fun x => (v x)^(-p) • Q x)

open Completion Completion.Coupled.Ernst Completeness.Full RiemannianAppendix in
set_option maxHeartbeats 800000 in
theorem atlasCompleteness : AtlasCompleteness := by
  intro I X _ _ _ _ _ e K g V α F A B hK hc hf hg hb
  let E : Completeness.Full.Atlas I X := ⟨e,K,hK,
    fun i x hx => (hc x).mpr ⟨i,hx⟩,fun x hx => (hc x).mp hx,
    fun i j y hy hz => (hf i j y hy hz).1⟩
  let G : Riemannian E := ⟨g,fun i y hy => (hg i y hy).1,
    fun i y hy => (hg i y hy).2.1,fun i y hy => (hg i y hy).2.2.1,
    fun i j y hy => (hf i j y hy.1 hy.2).2.1⟩
  have he (i : I) : B i = stat4 (inCoords (V ∘ e i)) (α i) (inCoords (chartMetric (g i))) := by
    funext p
    exact stationaryMetric_eq_lib _ _ _
  have hv (i : I) (y : E3) (hy : y ∈ (e i).source) :
      RawVacuumAt (chartMetric (g i)) (V ∘ e i) (α i) y := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hg i y hy).2.2.2
    rw [he i] at h₄
    exact G.vacuum_of_ricci (i := i) hy h₁ h₂ h₃ h₄
  have hα (i j : I) (y : E3) (hy : y ∈ E.overlap i j) (u : E3) :
      Punctured.shiftOf (α i) y u = Punctured.shiftOf (α j) (E.change i j y)
        (fderiv ℝ (E.change i j) y u) := by
    rw [Riemannian.shift_pair,Riemannian.shift_pair]
    exact (hf _ _ _ hy.1 hy.2).2.2 _
  let S : ProductMetric G := ⟨V,α,hv,hα⟩
  have hs : SmoothBoundary S := by
    intro x hx
    obtain ⟨U,hU,ho,φ,hφ,hφ',H,N,a,hr,hn,ha⟩ := hb x hx
    refine ⟨⟨φ,U,mem_of_mem_nhds hU,ho,hφ,hφ',H,N,a,hr,?_⟩⟩
    refine ⟨?_,?_,hn,?_⟩
    · intro i y hy hz
      refine ⟨?_,(ha i y hy hz).2.1⟩
      filter_upwards [(e i).open_source.mem_nhds hy,(e i).continuousAt hy (ho.mem_nhds hz)]
        with z h₁ h₂
      exact (ha i z h₁ h₂).1
    · intro i y hy hz
      exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w =>
        (ha i y hy hz).2.2.1 u w
    intro i y hy hz u
    exact (Riemannian.shift_pair _ _ _).trans ((ha i y hy hz).2.2.2 u)
  refine ⟨S.logpath,?_⟩
  change (MatrixComplete E B ↔ NoFiniteEscape G V 0) ∧
    (∀ p : ℝ, |p| < 2 → (NoFiniteEscape G V p ↔ NoFiniteEscape G V 0)) ∧
    (NoFiniteEscape G V 0 → ∀ p : ℝ, |p| ≤ 2 → NoFiniteEscape G V p)
  rw [show B = S.matrix from funext he]
  exact S.matrix_completeness hs

open Completion.Coupled.Ernst RiemannianAppendix in
theorem physicalCompleteness : PhysicalCompleteness := by
  intro g v α Q G B hg hsym hp hv hpos hα hr
  let C := MetricConnection.leviCivita hg hsym hp
  have he : G = stat4 (inCoords v) α (inCoords (chartMetric g)) := by
    funext p
    exact stationaryMetric_eq_lib _ _ _
  rw [he] at hr
  have h : ∀ᶠ x in ADM.infinity, RawVacuumAt (chartMetric g) v α x := by
    filter_upwards [hr] with x hx
    refine ⟨C.chart_positive _,hpos _,fun i j => ?_,hv.contDiffAt,hα.contDiffAt,hx⟩
    have h3 : ContDiff ℝ 3 g := hg.of_le (by simp)
    exact (h3.contDiffAt.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine ⟨?_,Completeness.exterior_rest C h hv hpos,
    fun _ ha => Completeness.exterior_conformal C h hv hpos ha,
    fun hq _ ha => Completeness.exterior_endpoint C h hv hpos ha hq,?_⟩
  · intro hq
    let D := Completion.Geometry.RestEnd.ofOrbit C hv hpos h ((Completeness.complete_iff_exterior C).mpr hq)
    have hb := Completion.Geometry.ball_volume D.connection 0
    dsimp only
    refine ⟨fun R => ?_,?_,?_⟩
    · have hm : D.μ (Metric.ball D.origin R) < ⊤ := MeasureTheory.measure_ball_lt_top
      rw [hb] at hm
      exact hm
    · obtain ⟨b,hb',ht⟩ := D.full_cubic
      refine ⟨b,hb',?_⟩
      simp_rw [MeasureTheory.Measure.real, hb] at ht
      exact ht
    obtain ⟨_,s,_,_,A,Φ,Ψ,_,he',_,_,hr⟩ := D.full_entry
    let F : Punctured.FramedEnd :=
      ⟨Punctured.PhysicalEnd.ofCompact A,Punctured.Frame.standard A.chart.base⟩
    rw [he,outer_eq_lib]
    refine ⟨completedEnd F,(√s)⁻¹,Φ,Ψ,valid_completedEnd F,inv_pos.mpr (Real.sqrt_pos.mpr hr.positive),
      he'.unit_limit,hr.bare.sends,hr.bare.returns,hr.bare.left,hr.bare.right,
      hr.bare.smooth,hr.bare.inv,hr.time,?_⟩
    rw [(completedEnd F).metric_lib]
    exact hr.opposite.and hr.bare.metric
  change Completeness.Spacetime.CoordinateComplete G ↔ ADM.CompleteTowardInfinity Q
  rw [he]
  exact Completeness.Spacetime.coordinate_affine C h hv hpos hα

open Completion.Coupled.Ernst Completeness.Sharpness in
theorem physicalSharpness : PhysicalSharpness := by
  intro p hp
  obtain ⟨pos,hr,hn,_,_,hc⟩ := sharpness hp
  let v := Completeness.Sharpness.lapse pos
  refine ⟨filled,v,filled_smooth,filled_symm,filled_pos,lapse_smooth pos,lapse_pos pos,
    ?_,hn,hc⟩
  have he : (fun y => stationaryMetric (v (WithLp.toLp 2 (spat y))) 0
      (chartMetric filled (WithLp.toLp 2 (spat y)))) =
      stat4 (inCoords v) 0 (inCoords (chartMetric filled)) := by
    funext y
    exact stationaryMetric_eq_lib _ _ _
  change ∀ᶠ x in ADM.infinity, ∀ i j,
    let G := fun y => stationaryMetric (v (WithLp.toLp 2 (spat y))) 0
      (chartMetric filled (WithLp.toLp 2 (spat y)))
    ricci G (fun y => (G y)⁻¹) i j (event 0 x) = 0
  rw [he]
  exact hr.mono fun _ h => h.ricci

/-- Theorems 2 and 3. Completeness and the limiting conformal powers are treated
in arbitrary product charts. On filled ball exteriors, completeness suffices for analytic
completion without preliminary decay. Either decay condition of Theorem 2 also gives
analytic radial fields and the spacetime pullback. A punctured orbit isometry of smooth
completions with C² defining functions extends smoothly and conformally with multiplier one.
The estimates below include uniqueness for outgoing geodesics in a weighted ball, the
Gauss identity, a curved test metric, the removable-singularity argument of Lemma 14,
interior Schauder bounds and the nested-ball product and radial-average estimates.
The Dirichlet operator exists with the stated boundary trace and norm bound. The analytic
fixed point agrees with a finite C²,μ solution of the same trace under the stated difference
estimate. The radial average of the cubic supplies a nonlinear example. -/
theorem completion_straightening_and_nested_ball_analyticity :
    PhysicalCompletion ∧ SmoothComparison ∧ AtlasCompleteness ∧ PhysicalCompleteness ∧ PhysicalSharpness ∧
    FullClassification ∧ SharpInverse ∧ RadialEquivalence ∧ CubicGrowth ∧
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
      (∃ S : DirichletSchauderB1 μ, EqOn (S.sol (fun _ => -6) (fun _ => 0))
        (fun x => 1 - ‖x‖ ^ 2) (Metric.closedBall 0 1)) ∧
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
            traceNorm μ b ≤ ENNReal.ofReal β → C₂ * (β + K * δ ^ 3) ≤ δ → C₂ * (K * δ ^ 2) ≤ 1 / 2 →
            ∃ Us : E3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Us (Metric.ball 0 1) ∧
              xNorm μ 2 D Us ≤ ENNReal.ofReal δ ∧ EqOn (S.sol (F Us) b) Us (Metric.ball 0 1) ∧
              (∀ V, ContDiffOn ℝ (⊤ : ℕ∞) V (Metric.ball 0 1) → xNorm μ 2 D V ≤ ENNReal.ofReal δ →
                EqOn (S.sol (F V) b) V (Metric.ball 0 1) → EqOn V Us (Metric.ball 0 1)) ∧
              AnalyticOnNhd ℝ Us (Metric.ball 0 (1 / 2)) ∧
              SolvesDirichlet (S.sol (F Us) b) (F Us) b ∧
              ∀ U : E3 → ℝ, SolvesDirichlet U (F U) b → cjNorm μ 2 (Metric.ball 0 1) U ≠ ⊤ →
                ∀ L : ℝ, 0 ≤ L → S.C₀ * L ≤ 1 / 2 →
                cjNorm μ 0 (Metric.ball 0 1) (fun x => F U x - F Us x) ≤
                  ENNReal.ofReal L * cjNorm μ 2 (Metric.ball 0 1) (fun x => U x - Us x) →
                EqOn U Us (Metric.ball 0 1) ∧ AnalyticOnNhd ℝ U (Metric.ball 0 (1 / 2))) ∧
        ∃ D₀ δ β : ℝ, 1 ≤ D₀ ∧ 0 < δ ∧ 0 < β ∧ ∀ D, D₀ ≤ D → ∀ b : E3 → ℝ,
          traceNorm μ b ≤ ENNReal.ofReal β → ∃ Us : E3 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Us (Metric.ball 0 1) ∧
            xNorm μ 2 D Us ≤ ENNReal.ofReal δ ∧
            EqOn (S.sol (radAvg 1 fun x => Us x * (Us x * Us x)) b) Us (Metric.ball 0 1) ∧
            AnalyticOnNhd ℝ Us (Metric.ball 0 (1 / 2)) := by
  refine ⟨physicalCompletion, smoothComparison, atlasCompleteness, physicalCompleteness, physicalSharpness,
    full_classification, sharp_inverse, radialEquivalence, cubicGrowth, ?_⟩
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
      ⟨ballSolver hμ0 hμ1, Completion.greenSolver_quadratic hμ0 hμ1⟩, fun S => ?_⟩
    · simp only [xNorm_eq_lib]
      exact ⟨fun hua hvb => Completion.xNorm_mul_le hD ha hb hu hv hua hvb,
        Completion.xNorm_radAvg_le hμ0.le hc hv⟩
    · obtain ⟨D₀, C₂, hD₀, hC₂, hcore⟩ := Completion.nested_ball_fixed_point hμ0 hμ1 (toLibSolver S)
      obtain ⟨D₁, δ, β, h1, h2, h3, h4⟩ :=
        Completion.cubeRad_fixed_point_analytic hμ0 hμ1 (toLibSolver S)
      refine ⟨⟨D₀, C₂, hD₀, hC₂, ?_⟩, D₁, δ, β, h1, h2, h3, ?_⟩
      · simp only [xNorm_eq_lib, cjNorm_eq_lib, traceNorm_eq_lib, solvesDirichlet_iff_lib]
        intro D hD F b K δ β hδ hK hβ hsm h0 hl hb hs ht
        obtain ⟨Us, hUs, hUb, hfix, huniq, ha⟩ := hcore D hD F b K δ β hδ hK hβ hsm h0 hl hb hs ht
        have hf : Completion.cjNorm μ 0 (Metric.ball 0 1) (F Us) ≠ ⊤ :=
          (Completion.cjNorm_ball_le_xNorm.trans_lt
            ((h0 Us hUs hUb).trans_lt ENNReal.ofReal_lt_top)).ne
        have hb' := (hb.trans_lt ENNReal.ofReal_lt_top).ne
        refine ⟨Us, hUs, hUb, hfix, huniq, ha, (toLibSolver S).solves _ _ hf hb', ?_⟩
        intro U hU hfin L hL hsL hdiff
        let A := max (Completion.cjNorm μ 2 (Metric.ball 0 1) U).toReal δ
        have h₁ : Completion.cjNorm μ 2 (Metric.ball 0 1) U ≤ ENNReal.ofReal A :=
          (le_of_eq (ENNReal.ofReal_toReal hfin).symm).trans
            (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        have h₂ : Completion.cjNorm μ 2 (Metric.ball 0 1) Us ≤ ENNReal.ofReal A :=
          Completion.cjNorm_ball_le_xNorm.trans
            (hUb.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
        have he := Completion.eqOn_of_dirichlet_small (toLibSolver S) hL hsL hU hf hb'
          (hUs.of_le (by simp)) hfix h₁ h₂ hdiff
        refine ⟨he, fun x hx => (ha x hx).congr ?_⟩
        exact Filter.eventuallyEq_of_mem
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num) hx))
          fun _ hy => (he hy).symm
      · simp only [xNorm_eq_lib, traceNorm_eq_lib]
        exact h4

end StationaryEnds.Challenge

/-! ## Axiom audit for the public proofs and bridges -/

/--
info: 'StationaryEnds.Challenge.DirichletSchauderB1.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.DirichletSchauderB1.mk.sizeOf_spec
/--
info: 'StationaryEnds.Challenge.DirichletSchauderB1.one_le_C₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.DirichletSchauderB1.one_le_C₀
/--
info: 'StationaryEnds.Challenge.DirichletSchauderB1.schauder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.DirichletSchauderB1.schauder
/--
info: 'StationaryEnds.Challenge.DirichletSchauderB1.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.DirichletSchauderB1.smooth
/--
info: 'StationaryEnds.Challenge.DirichletSchauderB1.solves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.DirichletSchauderB1.solves
/--
info: 'StationaryEnds.Challenge.SolvesDirichlet.continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.SolvesDirichlet.continuous
/--
info: 'StationaryEnds.Challenge.SolvesDirichlet.lapl_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.SolvesDirichlet.lapl_eq
/--
info: 'StationaryEnds.Challenge.SolvesDirichlet.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.SolvesDirichlet.regular
/--
info: 'StationaryEnds.Challenge.SolvesDirichlet.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.SolvesDirichlet.trace
/--
info: 'StationaryEnds.Challenge.admFlux_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.admFlux_eq_lib
/--
info: 'StationaryEnds.Challenge.centering_expr_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.centering_expr_rot
/--
info: 'StationaryEnds.Challenge.cjNorm_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.cjNorm_eq_lib
/--
info: 'StationaryEnds.Challenge.completion_straightening_and_nested_ball_analyticity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.completion_straightening_and_nested_ball_analyticity
/--
info: 'StationaryEnds.Challenge.ddl_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ddl_eq_lib
/--
info: 'StationaryEnds.Challenge.dipole_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.dipole_eq_lib
/--
info: 'StationaryEnds.Challenge.endMetric_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.endMetric_undil
/--
info: 'StationaryEnds.Challenge.factorial_class_iff_analytic_radial_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.factorial_class_iff_analytic_radial_solution
/--
info: 'StationaryEnds.Challenge.flux_obstruction_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.flux_obstruction_plain
/--
info: 'StationaryEnds.Challenge.ghMoment_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ghMoment_eq_lib
/--
info: 'StationaryEnds.Challenge.ghTensor_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ghTensor_eq_lib
/--
info: 'StationaryEnds.Challenge.hansenZ_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.hansenZ_eq_lib
/--
info: 'StationaryEnds.Challenge.harmonic_ernst_analyticity_and_jet_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.harmonic_ernst_analyticity_and_jet_bounds
/--
info: 'StationaryEnds.Challenge.isLiteral_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.isLiteral_iff
/--
info: 'StationaryEnds.Challenge.isRadialChart_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.isRadialChart_undil
/--
info: 'StationaryEnds.Challenge.isRadialSolution_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.isRadialSolution_iff
/--
info: 'StationaryEnds.Challenge.kelvinMetric_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.kelvinMetric_inv_eq
/--
info: 'StationaryEnds.Challenge.kerrJ_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.kerrJ_eq_lib
/--
info: 'StationaryEnds.Challenge.kerrM_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.kerrM_eq_lib
/--
info: 'StationaryEnds.Challenge.minkowski_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.minkowski_eq_lib
/--
info: 'StationaryEnds.Challenge.ne_zero_of_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ne_zero_of_jet
/--
info: 'StationaryEnds.Challenge.nut_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.nut_end
/--
info: 'StationaryEnds.Challenge.origin_centering_and_chart_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.origin_centering_and_chart_rigidity
/--
info: 'StationaryEnds.Challenge.prescribed_moments_4d_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.prescribed_moments_4d_vacuum
/--
info: 'StationaryEnds.Challenge.prescribed_moments_nut_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.prescribed_moments_nut_obstruction
/--
info: 'StationaryEnds.Challenge.quasilinear_elliptic_real_analyticity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.quasilinear_elliptic_real_analyticity
/--
info: 'StationaryEnds.Challenge.radC_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.radC_eq_lib
/--
info: 'StationaryEnds.Challenge.radS_ne_zero_of_lt_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.radS_ne_zero_of_lt_norm
/--
info: 'StationaryEnds.Challenge.rotT_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.rotT_eq_lib
/--
info: 'StationaryEnds.Challenge.schwG_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.schwG_eq_lib
/--
info: 'StationaryEnds.Challenge.schwGi_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.schwGi_eq_lib
/--
info: 'StationaryEnds.Challenge.schwY_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.schwY_eq_lib
/--
info: 'StationaryEnds.Challenge.solvesDirichlet_iff_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.solvesDirichlet_iff_lib
/--
info: 'StationaryEnds.Challenge.stationaryMetric_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.stationaryMetric_eq_lib
/--
info: 'StationaryEnds.Challenge.stfMul_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.stfMul_eq_lib
/--
info: 'StationaryEnds.Challenge.stfProj_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.stfProj_eq_lib
/--
info: 'StationaryEnds.Challenge.stf_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.stf_eq_lib
/--
info: 'StationaryEnds.Challenge.stressY_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.stressY_eq_lib
/--
info: 'StationaryEnds.Challenge.traceNorm_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.traceNorm_eq_lib
/--
info: 'StationaryEnds.Challenge.triple_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.triple_eq_lib
/--
info: 'StationaryEnds.Challenge.twistComp_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.twistComp_eq_lib
/--
info: 'StationaryEnds.Challenge.twistComp_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.twistComp_undil
/--
info: 'StationaryEnds.Challenge.twistForm_undil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.twistForm_undil
/--
info: 'StationaryEnds.Challenge.undilTwistPaper_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.undilTwistPaper_apply
/--
info: 'StationaryEnds.Challenge.undil_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.undil_end
/--
info: 'StationaryEnds.Challenge.xNorm_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.xNorm_eq_lib
/--
info: 'StationaryEnds.Challenge.HasPathLength.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.brecOn
/--
info: 'StationaryEnds.Challenge.analytic_completion_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.analytic_completion_radius
/--
info: 'StationaryEnds.Challenge.hasPathLength_iff_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.hasPathLength_iff_lib
/--
info: 'StationaryEnds.Challenge.isRadius_iff_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.isRadius_iff_lib
/--
info: 'StationaryEnds.Challenge.MarkedEnd.curl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.curl
/--
info: 'StationaryEnds.Challenge.MarkedEnd.equivalent_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.equivalent_rep
/--
info: 'StationaryEnds.Challenge.MarkedEnd.hR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.hR
/--
info: 'StationaryEnds.Challenge.MarkedEnd.hr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.hr
/--
info: 'StationaryEnds.Challenge.MarkedEnd.metric_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.metric_rep
/--
info: 'StationaryEnds.Challenge.MarkedEnd.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.mk.sizeOf_spec
/--
info: 'StationaryEnds.Challenge.MarkedEnd.moments_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.moments_rep
/--
info: 'StationaryEnds.Challenge.MarkedEnd.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.smooth
/--
info: 'StationaryEnds.Challenge.MarkedEnd.sol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.sol
/--
info: 'StationaryEnds.Challenge.marked_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.marked_classification
/--
info: 'StationaryEnds.Challenge.marked_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.marked_twist
/--
info: 'StationaryEnds.Challenge.CompletedEnd.equivalent_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.equivalent_rep
/--
info: 'StationaryEnds.Challenge.CompletedEnd.metric_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.metric_lib
/--
info: 'StationaryEnds.Challenge.CompletedEnd.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.mk.sizeOf_spec
/--
info: 'StationaryEnds.Challenge.CompletedEnd.moments_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.moments_rep
/--
info: 'StationaryEnds.Challenge.CompletedEnd.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.valid_iff
/--
info: 'StationaryEnds.Challenge.ProductMap.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.inv
/--
info: 'StationaryEnds.Challenge.ProductMap.left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.left
/--
info: 'StationaryEnds.Challenge.ProductMap.metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.metric
/--
info: 'StationaryEnds.Challenge.ProductMap.returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.returns
/--
info: 'StationaryEnds.Challenge.ProductMap.right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.right
/--
info: 'StationaryEnds.Challenge.ProductMap.sends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.sends
/--
info: 'StationaryEnds.Challenge.ProductMap.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.smooth
/--
info: 'StationaryEnds.Challenge.ProductMap.time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.time
/--
info: 'StationaryEnds.Challenge.outer_eq_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.outer_eq_lib
/--
info: 'StationaryEnds.Challenge.physicalCompletion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.physicalCompletion
/--
info: 'StationaryEnds.Challenge.productMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.productMap_iff
/--
info: 'StationaryEnds.Challenge.valid_completedEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.valid_completedEnd
/--
info: 'StationaryEnds.Challenge.CompletedEnd.metric.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.metric.eq_1
/--
info: 'StationaryEnds.Challenge.CompletedEnd.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.mk.inj
/--
info: 'StationaryEnds.Challenge.CompletedEnd.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.mk.injEq
/--
info: 'StationaryEnds.Challenge.DirichletSchauderB1.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.DirichletSchauderB1.mk.inj
/--
info: 'StationaryEnds.Challenge.DirichletSchauderB1.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.DirichletSchauderB1.mk.injEq
/--
info: 'StationaryEnds.Challenge.IsCenteredBy.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.IsCenteredBy.eq_1
/--
info: 'StationaryEnds.Challenge.IsRadius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.IsRadius.eq_1
/--
info: 'StationaryEnds.Challenge.MarkedEnd.metric.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.metric.eq_1
/--
info: 'StationaryEnds.Challenge.MarkedEnd.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.mk.inj
/--
info: 'StationaryEnds.Challenge.MarkedEnd.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.mk.injEq
/--
info: 'StationaryEnds.Challenge.axialSTF.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.axialSTF.eq_1
/--
info: 'StationaryEnds.Challenge.cjNorm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.cjNorm.eq_1
/--
info: 'StationaryEnds.Challenge.ddl.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ddl.eq_1
/--
info: 'StationaryEnds.Challenge.ddl.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ddl.eq_2
/--
info: 'StationaryEnds.Challenge.dipole.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.dipole.eq_1
/--
info: 'StationaryEnds.Challenge.dipole.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.dipole.eq_2
/--
info: 'StationaryEnds.Challenge.endMetric.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.endMetric.eq_1
/--
info: 'StationaryEnds.Challenge.ghMoment.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ghMoment.eq_1
/--
info: 'StationaryEnds.Challenge.ghTensor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ghTensor.eq_1
/--
info: 'StationaryEnds.Challenge.ghTensor.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ghTensor.eq_2
/--
info: 'StationaryEnds.Challenge.ghTensor.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ghTensor.eq_3
/--
info: 'StationaryEnds.Challenge.hansenZ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.hansenZ.eq_1
/--
info: 'StationaryEnds.Challenge.kerrJ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.kerrJ.eq_1
/--
info: 'StationaryEnds.Challenge.kerrM.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.kerrM.eq_1
/--
info: 'StationaryEnds.Challenge.minkowski.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.minkowski.eq_1
/--
info: 'StationaryEnds.Challenge.pd.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.pd.eq_1
/--
info: 'StationaryEnds.Challenge.smoothComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.smoothComparison
/--
info: 'StationaryEnds.Challenge.stationaryMetric.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.stationaryMetric.eq_1
/--
info: 'StationaryEnds.Challenge.traceNorm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.traceNorm.eq_1
/--
info: 'StationaryEnds.Challenge.twistComp.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.twistComp.eq_1
/--
info: 'StationaryEnds.Challenge.twistForm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.twistForm.eq_1
/--
info: 'StationaryEnds.Challenge.xNorm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.xNorm.eq_1
/--
info: 'StationaryEnds.Completion.greenSolver.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.greenSolver.congr_simp
/--
info: 'StationaryEnds.Completion.traceNorm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.traceNorm.eq_1
/--
info: 'StationaryEnds.Elliptic.ddl.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl.eq_1
/--
info: 'StationaryEnds.Elliptic.ddl.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Elliptic.ddl.eq_2
/--
info: 'StationaryEnds.Challenge.CompletedEnd.Centered.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.Centered.eq_1
/--
info: 'StationaryEnds.Challenge.CompletedEnd.First.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.First.eq_1
/--
info: 'StationaryEnds.Challenge.CompletedEnd.center_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.center_rep
/--
info: 'StationaryEnds.Challenge.CompletedEnd.centered_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.centered_rep
/--
info: 'StationaryEnds.Challenge.CompletedEnd.first_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.first_rep
/--
info: 'StationaryEnds.Challenge.CompletedEnd.isometry_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.isometry_rep
/--
info: 'StationaryEnds.Challenge.CompletedEnd.rep.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.rep.congr_simp
/--
info: 'StationaryEnds.Challenge.CompletedEnd.unmarked_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.unmarked_rep
/--
info: 'StationaryEnds.Challenge.append_cons_cast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.append_cons_cast
/--
info: 'StationaryEnds.Challenge.centered_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.centered_classification
/--
info: 'StationaryEnds.Challenge.CompletedEnd.moments.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.moments.eq_1
/--
info: 'StationaryEnds.Punctured.FramedEnd.moments.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Punctured.FramedEnd.moments.eq_1
/--
info: 'StationaryEnds.Challenge.physicalCompleteness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.physicalCompleteness
/--
info: 'StationaryEnds.Challenge.physicalSharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.physicalSharpness
/--
info: 'StationaryEnds.Challenge.MarkedEnd.nullData.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.MarkedEnd.nullData.eq_1
/--
info: 'StationaryEnds.Challenge.nullData_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.nullData_eq
/--
info: 'StationaryEnds.Challenge.null_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.null_classification
/--
info: 'StationaryEnds.Challenge.repeated.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.repeated.eq_1
/--
info: 'StationaryEnds.Challenge.repeated.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.repeated.eq_2
/--
info: 'StationaryEnds.Challenge.repeated_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.repeated_eq
/--
info: 'StationaryEnds.CoordinateHansen.covDerivIter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.covDerivIter.eq_1
/--
info: 'StationaryEnds.CoordinateHansen.covDerivIter.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.CoordinateHansen.covDerivIter.eq_2
/--
info: 'StationaryEnds.Challenge.atlasCompleteness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.atlasCompleteness
/--
info: 'StationaryEnds.Challenge.CompletedEnd.Isometry.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.Isometry.eq_1
/--
info: 'StationaryEnds.Challenge.CompletedEnd.Unmarked.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.CompletedEnd.Unmarked.eq_1
/--
info: 'StationaryEnds.Challenge.Exterior.clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.Exterior.clock
/--
info: 'StationaryEnds.Challenge.Exterior.metric_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.Exterior.metric_eq
/--
info: 'StationaryEnds.Challenge.Exterior.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.Exterior.mk.inj
/--
info: 'StationaryEnds.Challenge.Exterior.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.Exterior.mk.injEq
/--
info: 'StationaryEnds.Challenge.Exterior.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.Exterior.mk.sizeOf_spec
/--
info: 'StationaryEnds.Challenge.HasPathLength.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.below.casesOn
/--
info: 'StationaryEnds.Challenge.HasPathLength.below.cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.below.cons
/--
info: 'StationaryEnds.Challenge.HasPathLength.below.nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.below.nil
/--
info: 'StationaryEnds.Challenge.HasPathLength.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.below.rec
/--
info: 'StationaryEnds.Challenge.HasPathLength.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.casesOn
/--
info: 'StationaryEnds.Challenge.HasPathLength.cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.cons
/--
info: 'StationaryEnds.Challenge.HasPathLength.nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.nil
/--
info: 'StationaryEnds.Challenge.HasPathLength.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.rec
/--
info: 'StationaryEnds.Challenge.HasPathLength.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.HasPathLength.recOn
/--
info: 'StationaryEnds.Challenge.OrientedIso.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.OrientedIso.eq_1
/--
info: 'StationaryEnds.Challenge.ProductMap.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.ProductMap.mk
/--
info: 'StationaryEnds.Challenge.Pullback.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.Pullback.eq_1
/--
info: 'StationaryEnds.Challenge.SolvesDirichlet.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.SolvesDirichlet.mk
/--
info: 'StationaryEnds.Challenge.cubicGrowth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.cubicGrowth
/--
info: 'StationaryEnds.Challenge.dipoleRigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.dipoleRigidity
/--
info: 'StationaryEnds.Challenge.exteriorOf_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.exteriorOf_valid
/--
info: 'StationaryEnds.Challenge.exterior_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.exterior_compact
/--
info: 'StationaryEnds.Challenge.full_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.full_classification
/--
info: 'StationaryEnds.Challenge.oriented_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.oriented_iff
/--
info: 'StationaryEnds.Challenge.pullback_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.pullback_iff
/--
info: 'StationaryEnds.Challenge.radialEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.radialEquivalence
/--
info: 'StationaryEnds.Challenge.sharp_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.sharp_inverse
/--
info: 'StationaryEnds.Completion.Coupled.Ernst.Product.OrientedIso.eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Completion.Coupled.Ernst.Product.OrientedIso.eq_1
/--
info: 'StationaryEnds.Challenge.highestHarmonics' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.highestHarmonics
/--
info: 'StationaryEnds.Challenge.momentTranslation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.momentTranslation
/--
info: 'StationaryEnds.Challenge.null_equations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.null_equations
/--
info: 'StationaryEnds.Challenge.null_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.null_estimate
/--
info: 'StationaryEnds.Challenge.universal_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.StationaryEnds.Challenge.universal_radius
