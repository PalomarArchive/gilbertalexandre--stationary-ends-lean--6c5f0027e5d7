module

public import StationaryEnds.Completion.CoupledDirichlet

/-!
# A polynomial Dirichlet contraction for the Einstein–Ernst system

Iterate the two potentials together with the factored metric coefficients,
the reciprocal of d and the matrix inverse correction. The correction removes
the linear term of the inverse. Every right hand side has order at least two,
and the same estimates hold in the finite and nested Hölder norms.

Here σ denotes the regular quotient Σ/s. The equivalence with the radial
equations requires the reciprocal, inverse and radial identities.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

/-- Auxiliary fields. A and z are the factored metric coefficients. The
reciprocal field is d⁻¹−1 and the matrix correction is g⁻¹−I+(g−I). -/
inductive Aux
  | mat (i j : Fin 3)
  | z
  | inv (i j : Fin 3)
  | recip
  deriving DecidableEq, Fintype

abbrev Index := Fin 2 ⊕ Aux
abbrev State := Fields Index
abbrev Expr := Formula Index
abbrev Tensor := Fin 3 → Fin 3 → Expr

noncomputable def num (c : ℝ) : Expr := fun _ _ => c
noncomputable def eye (i j : Fin 3) : Expr := num (if i = j then 1 else 0)
noncomputable def x (i : Fin 3) : Expr := fun _ => cproj i
noncomputable def s : Expr := ∑ i, x i * x i
noncomputable def deriv (i : Fin 3) (F : Expr) : Expr := fun V => dd i (F V)
noncomputable def radial (c : ℕ) (F : Expr) : Expr := fun V => radAvg c (F V)

noncomputable def pot (k : Fin 2) : Expr := fun V => V (.inl k)
noncomputable def A (i j : Fin 3) : Expr := fun V => V (.inr (.mat i j))
noncomputable def z : Expr := fun V => V (.inr .z)
noncomputable def corr (i j : Fin 3) : Expr := fun V => V (.inr (.inv i j))
noncomputable def recip : Expr := fun V => V (.inr .recip)

noncomputable def p : Expr := ∑ k, pot k * pot k
noncomputable def v (i : Fin 3) : Expr := ∑ k, pot k * deriv i (pot k)
noncomputable def invD : Expr := num 1 + recip
noncomputable def PiE : Expr := (p + num 2 * ∑ i, x i * v i) * invD

noncomputable def H (i j : Fin 3) : Expr :=
  (∑ k, deriv i (pot k) * deriv j (pot k)) - num 4 * s * invD * (v i * v j)

/-- Reconstruct g = I+h and g⁻¹ = I+invH. -/
noncomputable def h (i j : Fin 3) : Expr :=
  s * radial 2 (A i j) + x i * x j * radial 2 z

noncomputable def g (i j : Fin 3) : Expr := eye i j + h i j
noncomputable def invH (i j : Fin 3) : Expr := corr i j - h i j
noncomputable def gi (i j : Fin 3) : Expr := eye i j + invH i j

noncomputable def tr (D : Tensor) : Expr := ∑ i, ∑ j, gi i j * D j i
noncomputable def tau : Expr := num 2 * (PiE + s * tr H)
noncomputable def sigma : Expr := tr A + z
noncomputable def HX (i : Fin 3) : Expr := ∑ j, H i j * x j
noncomputable def HXX : Expr := ∑ i, x i * HX i

noncomputable def KH (i j : Fin 3) : Expr :=
  s * H i j + HXX * g i j - (x i * HX j + HX i * x j)
    - num (1/2) * tr H * (s * g i j - x i * x j)

noncomputable def quadratic (i j : Fin 3) : Expr := ∑ a, ∑ b, A i a * gi a b * A b j

/-- The two factored metric equations of Lemma 10 in integral form. -/
noncomputable def nextA (i j : Fin 3) : Expr :=
  radial 1 (num (-2) * PiE * g i j - num 4 * KH i j + num (1/2) * s * quadratic i j)

noncomputable def nextZ : Expr := radial 1 (num 2 * PiE - num (1/2) * s * (z * z))

/-- Reciprocal and inverse equations. Removing the linear term of the
inverse before iteration makes their right hand sides at least quadratic. -/
noncomputable def nextRecip : Expr := num (-4) * s * p * invD
noncomputable def nextCorr (i j : Fin 3) : Expr := ∑ k, h i k * (h k j - corr k j)

noncomputable def christoffel (k i j : Fin 3) : Expr :=
  num (1/2) * ∑ a, gi k a * (deriv i (h a j) + deriv j (h a i) - deriv a (h i j))

/-- (Δδ−Δg) applied to one potential. -/
noncomputable def lapDiff (k : Fin 2) : Expr :=
  ∑ i, ∑ j, (gi i j * (∑ a, christoffel a i j * deriv a (pot k)) -
    invH i j * deriv i (deriv j (pot k)))

noncomputable def nextPot (k : Fin 2) : Expr :=
  (num 2 * tau - num (1/2) * sigma) * pot k + lapDiff k

noncomputable def system : System (Fin 2) Aux
  | .inl k => nextPot k
  | .inr (.mat i j) => nextA i j
  | .inr .z => nextZ
  | .inr (.inv i j) => nextCorr i j
  | .inr .recip => nextRecip

section Estimates

abbrev Est := Estimate (level : Index → ℕ)

theorem num_est (c : ℝ) (j : ℕ) : Est j 0 (num c) := Estimate.const _ _ _

theorem eye_est (i j : Fin 3) : Est 1 0 (eye i j) := num_est _ _

theorem x_est (i : Fin 3) : Est 1 0 (x i) := Estimate.coord _ _ _

theorem s_est : Est 1 0 s :=
  Estimate.sum _ _ fun i => (x_est i).mul (x_est i)

theorem pot_est (k : Fin 2) : Est 2 1 (pot k) :=
  Estimate.input (level : Index → ℕ) (.inl k)

theorem A_est (i j : Fin 3) : Est 1 1 (A i j) :=
  Estimate.input (level : Index → ℕ) (.inr (.mat i j))

theorem z_est : Est 1 1 z :=
  Estimate.input (level : Index → ℕ) (.inr .z)

theorem corr_est (i j : Fin 3) : Est 1 1 (corr i j) :=
  Estimate.input (level : Index → ℕ) (.inr (.inv i j))

theorem recip_est : Est 1 1 recip :=
  Estimate.input (level : Index → ℕ) (.inr .recip)

theorem pot1_est (k : Fin 2) : Est 1 1 (pot k) :=
  (pot_est k).lower (by decide)

theorem dpot_est (i : Fin 3) (k : Fin 2) : Est 1 1 (deriv i (pot k)) :=
  (pot_est k).deriv i

theorem p_est : Est 1 2 p :=
  Estimate.sum _ _ fun k => (pot1_est k).mul (pot1_est k)

theorem v_est (i : Fin 3) : Est 1 2 (v i) :=
  Estimate.sum _ _ fun k => (pot1_est k).mul (dpot_est i k)

theorem invD_est : Est 1 0 invD := (num_est _ _).add (recip_est.weaken (by decide))

theorem pi_est : Est 1 2 PiE :=
  (p_est.add ((num_est _ _).mul (Estimate.sum _ _ fun i => (x_est i).mul (v_est i)))).mul invD_est

theorem H_est (i j : Fin 3) : Est 1 2 (H i j) :=
  (Estimate.sum _ _ fun k => (dpot_est i k).mul (dpot_est j k)).sub
    ((((num_est _ _).mul s_est).mul invD_est).mul ((v_est i).mul (v_est j)) |>.weaken (by decide))

theorem h_est (i j : Fin 3) : Est 1 1 (h i j) :=
  (s_est.mul ((A_est i j).radial (by decide : 1 ≤ 2))).add
    (((x_est i).mul (x_est j)).mul (z_est.radial (by decide : 1 ≤ 2)))

theorem g_est (i j : Fin 3) : Est 1 0 (g i j) :=
  (eye_est i j).add ((h_est i j).weaken (by decide))

theorem invH_est (i j : Fin 3) : Est 1 1 (invH i j) := (corr_est i j).sub (h_est i j)

theorem gi_est (i j : Fin 3) : Est 1 0 (gi i j) :=
  (eye_est i j).add ((invH_est i j).weaken (by decide))

theorem tr_est {D : Tensor} {k : ℕ} (hD : ∀ i j, Est 1 k (D i j)) : Est 1 k (tr D) := by
  have ht : Est 1 (0+k) (tr D) :=
    Estimate.sum _ _ fun i => Estimate.sum _ _ fun j => (gi_est i j).mul (hD j i)
  rwa [zero_add] at ht

theorem tau_est : Est 1 2 tau := (num_est _ _).mul (pi_est.add (s_est.mul (tr_est H_est)))

theorem sigma_est : Est 1 1 sigma := (tr_est A_est).add z_est

theorem HX_est (i : Fin 3) : Est 1 2 (HX i) :=
  Estimate.sum _ _ fun j => (H_est i j).mul (x_est j)

theorem HXX_est : Est 1 2 HXX := Estimate.sum _ _ fun i => (x_est i).mul (HX_est i)

theorem KH_est (i j : Fin 3) : Est 1 2 (KH i j) :=
  (((s_est.mul (H_est i j)).add (HXX_est.mul (g_est i j))).sub
    (((x_est i).mul (HX_est j)).add ((HX_est i).mul (x_est j)))).sub
      (((num_est _ _).mul (tr_est H_est)).mul
        ((s_est.mul (g_est i j)).sub ((x_est i).mul (x_est j))))

theorem quadratic_est (i j : Fin 3) : Est 1 2 (quadratic i j) :=
  Estimate.sum _ _ fun a => Estimate.sum _ _ fun b =>
    ((A_est i a).mul (gi_est a b)).mul (A_est b j)

theorem nextA_est (i j : Fin 3) : Est 1 2 (nextA i j) :=
  ((((num_est _ _).mul pi_est).mul (g_est i j)).sub ((num_est _ _).mul (KH_est i j)) |>.add
    (((num_est _ _).mul s_est).mul (quadratic_est i j))).radial (c := 1) le_rfl

theorem nextZ_est : Est 1 2 nextZ :=
  (((num_est _ _).mul pi_est).sub (((num_est _ _).mul s_est).mul (z_est.mul z_est))).radial
    (c := 1) le_rfl

theorem nextRecip_est : Est 1 2 nextRecip :=
  (((num_est _ _).mul s_est).mul p_est).mul invD_est

theorem nextCorr_est (i j : Fin 3) : Est 1 2 (nextCorr i j) :=
  Estimate.sum _ _ fun k => (h_est i k).mul ((h_est k j).sub (corr_est k j))

theorem christoffel_est (k i j : Fin 3) : Est 0 1 (christoffel k i j) :=
  (num_est _ _).mul (Estimate.sum _ _ fun a =>
    ((gi_est k a).lower (by decide : 0 ≤ 1)).mul
      ((((h_est a j).deriv i).add ((h_est a i).deriv j)).sub ((h_est i j).deriv a)))

theorem lapDiff_est (k : Fin 2) : Est 0 2 (lapDiff k) :=
  Estimate.sum _ _ fun i => Estimate.sum _ _ fun j =>
    (((gi_est i j).lower (by decide : 0 ≤ 1)).mul (Estimate.sum _ _ fun a =>
      (christoffel_est a i j).mul ((dpot_est a k).lower (by decide)))).sub
      (((invH_est i j).lower (by decide : 0 ≤ 1)).mul ((dpot_est j k).deriv i))

theorem nextPot_est (k : Fin 2) : Est 0 2 (nextPot k) :=
  ((((num_est _ _).mul (tau_est.weaken (by decide : 1 ≤ 2))).sub
    ((num_est _ _).mul sigma_est)).lower (by decide : 0 ≤ 1) |>.mul
      ((pot_est k).lower (by decide))).add (lapDiff_est k)

theorem system_est : ∀ i, Est (output i) 2 (system i)
  | .inl k => nextPot_est k
  | .inr (.mat i j) => nextA_est i j
  | .inr .z => nextZ_est
  | .inr (.inv i j) => nextCorr_est i j
  | .inr .recip => nextRecip_est

end Estimates

theorem dirichlet {μ : ℝ} (lo : 0 < μ) (hi : μ < 1) :
    ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧ ∀ b : Fields (Fin 2),
      (∀ i, traceNorm μ (b i) ≤ ENNReal.ofReal H) →
      ∃ U, InBall (.finite lo hi) level δ U ∧ Equations system b U ∧ AnalyticFields U ∧
        ∀ V, InBall (.finite lo hi) level δ V → Equations system b V →
          Agree V U ∧ AnalyticFields V :=
  coupled_dirichlet lo hi system_est

theorem analytic_small {μ : ℝ} (lo : 0 < μ) (hi : μ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U, InBall (.finite lo hi) level δ U →
      ∀ b, Equations system b U → AnalyticFields U :=
  analytic_of_small lo hi system_est

end Ernst

end StationaryEnds.Completion.Coupled
