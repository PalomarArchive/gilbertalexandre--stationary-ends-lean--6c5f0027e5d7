module

public import StationaryEnds.CurvedConservation

/-!
# Curvature identities of coordinate metrics: Bianchi identities and `div (Ric - ½ R g) = 0`

Point algebra of the curvature of a connection given by Christoffel arrays, in matrix form
(`(A i) k l = Γᵏᵢₗ`, `F i j = ∂ᵢ Aⱼ - ∂ⱼ Aᵢ + [Aᵢ, Aⱼ]`, `(F i j) k l = Rᵏₗᵢⱼ`), matching the
conventions `chrAt`, `christoffel`, `riemann`, `covDiv` of `CurvedConservation`.

* `gauge_bianchi`, `second_bianchi_point`: the differential Bianchi identity
  `∇ₐ Rᵏₗᵢⱼ + ∇ᵢ Rᵏₗⱼₐ + ∇ⱼ Rᵏₗₐᵢ = 0` for torsion-free point data;
  `first_bianchi_point`: `Rᵏₗᵢⱼ + Rᵏᵢⱼₗ + Rᵏⱼₗᵢ = 0`;
  `pair_antisymm_point`: `g Fᵢⱼ + Fᵢⱼᵀ g = 0` for metric-compatible data.
* `contracted_bianchi_point`: `Σ gⁱᵐ ∇ᵢ Ric_{mj} = ½ ∂ⱼ R`.
* For metric fields (`MetricC3`: `C³` metric with `C³` inverse near `x`, any dimension):
  the Ricci tensor `ricci`, scalar curvature `scalarCurv`, Einstein tensor `einsteinTensor`,
  `MetricC3.ricci_symm` (`Ric_{lj} = Ric_{jl}`) and the contracted second Bianchi identity
  `MetricC3.covDiv_einsteinTensor` (`div_g (Ric - ½ R g) = 0`).
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix

/-! ### Point algebra of the curvature -/

section CurvPoint

variable {n : ℕ}

/-- The connection matrix `(A i) k l = Γᵏᵢₗ` of a Christoffel array. -/
def connMat (Γ : Fin n → Fin n → Fin n → ℝ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => Γ k i l

/-- The derivative matrices `(dA a i) k l = ∂ₐ Γᵏᵢₗ`. -/
def dconnMat (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (a i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => dΓ a k i l

/-- The coordinate Riemann tensor `Rᵏₗᵢⱼ = ∂ᵢ Γᵏⱼₗ - ∂ⱼ Γᵏᵢₗ + Γᵏᵢₘ Γᵐⱼₗ - Γᵏⱼₘ Γᵐᵢₗ` of point
data `Γ`, `dΓ a k i j = ∂ₐ Γᵏᵢⱼ`. -/
noncomputable def riemAt (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (k l i j : Fin n) : ℝ :=
  dΓ i k j l - dΓ j k i l + ∑ m, Γ k i m * Γ m j l - ∑ m, Γ k j m * Γ m i l

/-- The derivative `∂ₐ Rᵏₗᵢⱼ` of point data with second derivatives `d2Γ a b k i j = ∂ₐ ∂_b Γᵏᵢⱼ`. -/
noncomputable def driemAt (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (a k l i j : Fin n) : ℝ :=
  d2Γ a i k j l - d2Γ a j k i l +
    ∑ m, (dΓ a k i m * Γ m j l + Γ k i m * dΓ a m j l) -
    ∑ m, (dΓ a k j m * Γ m i l + Γ k j m * dΓ a m i l)

/-- The curvature matrices `F i j = dA i j - dA j i + Aᵢ Aⱼ - Aⱼ Aᵢ`. -/
noncomputable def curvMat (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  dconnMat dΓ i j - dconnMat dΓ j i + connMat Γ i * connMat Γ j - connMat Γ j * connMat Γ i

theorem riemAt_eq_curvMat (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (k l i j : Fin n) :
    riemAt Γ dΓ k l i j = curvMat Γ dΓ i j k l := by
  simp [riemAt, curvMat, connMat, dconnMat, Matrix.mul_apply]

/-- The derivative of the curvature matrices. -/
noncomputable def dcurvMat (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (a i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  dconnMat (d2Γ a) i j - dconnMat (d2Γ a) j i + dconnMat dΓ a i * connMat Γ j +
    connMat Γ i * dconnMat dΓ a j - dconnMat dΓ a j * connMat Γ i - connMat Γ j * dconnMat dΓ a i

theorem driemAt_eq_dcurvMat (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (a k l i j : Fin n) : driemAt Γ dΓ d2Γ a k l i j = dcurvMat Γ dΓ d2Γ a i j k l := by
  simp only [driemAt, dcurvMat, connMat, dconnMat, Matrix.mul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.of_apply, Finset.sum_add_distrib]
  ring

/-- **The gauge Bianchi identity** `∑_cyc (∂ₐ Fᵢⱼ + [Aₐ, Fᵢⱼ]) = 0`, for second derivatives
symmetric in the differentiation indices. -/
theorem gauge_bianchi (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    {d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hd2 : ∀ a b k i l, d2Γ a b k i l = d2Γ b a k i l) (a i j : Fin n) :
    (dcurvMat Γ dΓ d2Γ a i j + connMat Γ a * curvMat Γ dΓ i j - curvMat Γ dΓ i j * connMat Γ a) +
      (dcurvMat Γ dΓ d2Γ i j a + connMat Γ i * curvMat Γ dΓ j a -
        curvMat Γ dΓ j a * connMat Γ i) +
      (dcurvMat Γ dΓ d2Γ j a i + connMat Γ j * curvMat Γ dΓ a i -
        curvMat Γ dΓ a i * connMat Γ j) = 0 := by
  have e1 : dconnMat (d2Γ i) a j = dconnMat (d2Γ a) i j := by
    ext k l; simp [dconnMat, hd2 i a]
  have e2 : dconnMat (d2Γ j) a i = dconnMat (d2Γ a) j i := by
    ext k l; simp [dconnMat, hd2 j a]
  have e3 : dconnMat (d2Γ j) i a = dconnMat (d2Γ i) j a := by
    ext k l; simp [dconnMat, hd2 j i]
  simp only [dcurvMat, curvMat, e1, e2, e3]
  noncomm_ring

theorem riemAt_antisymm (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (k l i j : Fin n) : riemAt Γ dΓ k l j i = -riemAt Γ dΓ k l i j := by
  simp only [riemAt]; ring

theorem driemAt_antisymm (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (a k l i j : Fin n) :
    driemAt Γ dΓ d2Γ a k l j i = -driemAt Γ dΓ d2Γ a k l i j := by
  simp only [driemAt]; ring

/-- The covariant derivative `∇ₐ Rᵏₗᵢⱼ` of the curvature of point data. -/
noncomputable def covRiemAt (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (a k l i j : Fin n) : ℝ :=
  driemAt Γ dΓ d2Γ a k l i j + ∑ m, Γ k a m * riemAt Γ dΓ m l i j -
    ∑ m, Γ m a l * riemAt Γ dΓ k m i j - ∑ m, Γ m a i * riemAt Γ dΓ k l m j -
    ∑ m, Γ m a j * riemAt Γ dΓ k l i m

/-- **The second Bianchi identity** `∇ₐ Rᵏₗᵢⱼ + ∇ᵢ Rᵏₗⱼₐ + ∇ⱼ Rᵏₗₐᵢ = 0` for torsion-free point
data with symmetric second derivatives. -/
theorem second_bianchi_point {Γ : Fin n → Fin n → Fin n → ℝ}
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    {d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hd2 : ∀ a b k i l, d2Γ a b k i l = d2Γ b a k i l) (a k l i j : Fin n) :
    covRiemAt Γ dΓ d2Γ a k l i j + covRiemAt Γ dΓ d2Γ i k l j a +
      covRiemAt Γ dΓ d2Γ j k l a i = 0 := by
  have hg := congrFun (congrFun (gauge_bianchi Γ dΓ hd2 a i j) k) l
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply] at hg
  simp only [← riemAt_eq_curvMat, ← driemAt_eq_dcurvMat] at hg
  simp only [connMat, Matrix.of_apply] at hg
  have t1 : ∑ m, Γ m a i * riemAt Γ dΓ k l m j + ∑ m, Γ m i a * riemAt Γ dΓ k l j m = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => by rw [hΓ m i a, riemAt_antisymm]; ring
  have t2 : ∑ m, Γ m a j * riemAt Γ dΓ k l i m + ∑ m, Γ m j a * riemAt Γ dΓ k l m i = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => by rw [hΓ m j a, riemAt_antisymm Γ dΓ k l i m]; ring
  have t3 : ∑ m, Γ m i j * riemAt Γ dΓ k l m a + ∑ m, Γ m j i * riemAt Γ dΓ k l a m = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => by rw [hΓ m j i, riemAt_antisymm Γ dΓ k l a m]; ring
  have r1 : ∑ m, riemAt Γ dΓ k m i j * Γ m a l = ∑ m, Γ m a l * riemAt Γ dΓ k m i j :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  have r2 : ∑ m, riemAt Γ dΓ k m j a * Γ m i l = ∑ m, Γ m i l * riemAt Γ dΓ k m j a :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  have r3 : ∑ m, riemAt Γ dΓ k m a i * Γ m j l = ∑ m, Γ m j l * riemAt Γ dΓ k m a i :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [r1, r2, r3] at hg
  simp only [covRiemAt]
  linear_combination hg - t1 - t2 - t3

/-- **The first Bianchi identity** `Rᵏₗᵢⱼ + Rᵏᵢⱼₗ + Rᵏⱼₗᵢ = 0` for torsion-free point data whose
derivatives are symmetric in the lower indices. -/
theorem first_bianchi_point {Γ : Fin n → Fin n → Fin n → ℝ}
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) {dΓ : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hdΓ : ∀ a k i j, dΓ a k i j = dΓ a k j i) (k l i j : Fin n) :
    riemAt Γ dΓ k l i j + riemAt Γ dΓ k i j l + riemAt Γ dΓ k j l i = 0 := by
  have h1 : ∑ m, Γ k j m * Γ m l i = ∑ m, Γ k j m * Γ m i l :=
    Finset.sum_congr rfl fun m _ => by rw [hΓ m l i]
  have h2 : ∑ m, Γ k l m * Γ m j i = ∑ m, Γ k l m * Γ m i j :=
    Finset.sum_congr rfl fun m _ => by rw [hΓ m j i]
  have h3 : ∑ m, Γ k i m * Γ m l j = ∑ m, Γ k i m * Γ m j l :=
    Finset.sum_congr rfl fun m _ => by rw [hΓ m l j]
  simp only [riemAt, h1, h2, h3, hdΓ j k l i, hdΓ l k j i, hdΓ i k l j]
  ring

/-- **Pair antisymmetry of the lowered curvature**: for metric-compatible point data
(`∂ₐ G = Aₐᵀ G + G Aₐ`, differentiated, with symmetric second derivatives of `G`),
`G Fᵢⱼ + Fᵢⱼᵀ G = 0`. -/
theorem pair_antisymm_point (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) {G : Matrix (Fin n) (Fin n) ℝ}
    {dG : Fin n → Matrix (Fin n) (Fin n) ℝ} {d2G : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ a, dG a = (connMat Γ a)ᵀ * G + G * connMat Γ a)
    (hdc : ∀ b a, d2G b a = (dconnMat dΓ b a)ᵀ * G + (connMat Γ a)ᵀ * dG b +
      dG b * connMat Γ a + G * dconnMat dΓ b a)
    (hs : ∀ a b, d2G a b = d2G b a) (i j : Fin n) :
    G * curvMat Γ dΓ i j + (curvMat Γ dΓ i j)ᵀ * G = 0 := by
  have hX : (dconnMat dΓ i j)ᵀ * G = d2G i j - (connMat Γ j)ᵀ * dG i - dG i * connMat Γ j -
      G * dconnMat dΓ i j := by
    rw [hdc]; abel
  have hY : (dconnMat dΓ j i)ᵀ * G = d2G j i - (connMat Γ i)ᵀ * dG j - dG j * connMat Γ i -
      G * dconnMat dΓ j i := by
    rw [hdc]; abel
  have expand : G * curvMat Γ dΓ i j + (curvMat Γ dΓ i j)ᵀ * G =
      G * (dconnMat dΓ i j - dconnMat dΓ j i + connMat Γ i * connMat Γ j -
        connMat Γ j * connMat Γ i) +
      ((dconnMat dΓ i j)ᵀ * G - (dconnMat dΓ j i)ᵀ * G +
        (connMat Γ j)ᵀ * (connMat Γ i)ᵀ * G - (connMat Γ i)ᵀ * (connMat Γ j)ᵀ * G) := by
    simp only [curvMat, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul]
    noncomm_ring
  rw [expand, hX, hY, hs j i, hc i, hc j]
  noncomm_ring

/-- The Ricci contraction `Ric_{lj} = Σₖ Rᵏₗₖⱼ` of point data. -/
noncomputable def ricAt (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (l j : Fin n) : ℝ :=
  ∑ k, riemAt Γ dΓ k l k j

/-- Its derivative `∂ₐ Ric_{lj}`. -/
noncomputable def dricAt (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (a l j : Fin n) : ℝ :=
  ∑ k, driemAt Γ dΓ d2Γ a k l k j

/-- The covariant derivative `∇ₐ Ric_{lj}`. -/
noncomputable def covRicAt (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (a l j : Fin n) : ℝ :=
  dricAt Γ dΓ d2Γ a l j - ∑ m, Γ m a l * ricAt Γ dΓ m j - ∑ m, Γ m a j * ricAt Γ dΓ l m

/-- **Contraction of `∇R` on the last index**: `Σₖ ∇ₐ Rᵏₗⱼₖ = -∇ₐ Ric_{lj}`. -/
theorem sum_covRiemAt_last (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (a l j : Fin n) :
    ∑ k, covRiemAt Γ dΓ d2Γ a k l j k = -covRicAt Γ dΓ d2Γ a l j := by
  have h1 : ∑ k, driemAt Γ dΓ d2Γ a k l j k = -dricAt Γ dΓ d2Γ a l j := by
    simp only [dricAt, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => driemAt_antisymm Γ dΓ d2Γ a k l k j
  have h2 : ∑ k, ∑ m, Γ k a m * riemAt Γ dΓ m l j k = ∑ k, ∑ m, Γ m a k * riemAt Γ dΓ k l j m :=
    Finset.sum_comm
  have h3 : ∑ k, ∑ m, Γ m a l * riemAt Γ dΓ k m j k = -∑ m, Γ m a l * ricAt Γ dΓ m j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [ricAt, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [riemAt_antisymm Γ dΓ k m k j]; ring
  have h4 : ∑ k, ∑ m, Γ m a j * riemAt Γ dΓ k l m k = -∑ m, Γ m a j * ricAt Γ dΓ l m := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [ricAt, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [riemAt_antisymm Γ dΓ k l k m]; ring
  simp only [covRiemAt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, covRicAt]
  ring

theorem covRiemAt_antisymm (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (a k l i j : Fin n) : covRiemAt Γ dΓ d2Γ a k l j i = -covRiemAt Γ dΓ d2Γ a k l i j := by
  have e1 : ∑ m, Γ k a m * riemAt Γ dΓ m l j i = -∑ m, Γ k a m * riemAt Γ dΓ m l i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [riemAt_antisymm]; ring
  have e2 : ∑ m, Γ m a l * riemAt Γ dΓ k m j i = -∑ m, Γ m a l * riemAt Γ dΓ k m i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [riemAt_antisymm]; ring
  have e3 : ∑ m, Γ m a j * riemAt Γ dΓ k l m i = -∑ m, Γ m a j * riemAt Γ dΓ k l i m := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [riemAt_antisymm Γ dΓ k l i m]; ring
  have e4 : ∑ m, Γ m a i * riemAt Γ dΓ k l j m = -∑ m, Γ m a i * riemAt Γ dΓ k l m j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [riemAt_antisymm Γ dΓ k l m j]; ring
  simp only [covRiemAt, driemAt_antisymm Γ dΓ d2Γ a k l i j, e1, e2, e3, e4]
  ring

/-- **The contracted second Bianchi identity, point form**:
`Σₖ ∇ₖ Rᵏₗᵢⱼ = ∇ᵢ Ric_{lj} - ∇ⱼ Ric_{li}`. -/
theorem contracted_second_bianchi_point {Γ : Fin n → Fin n → Fin n → ℝ}
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    {d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hd2 : ∀ a b k i l, d2Γ a b k i l = d2Γ b a k i l) (l i j : Fin n) :
    ∑ k, covRiemAt Γ dΓ d2Γ k k l i j =
      covRicAt Γ dΓ d2Γ i l j - covRicAt Γ dΓ d2Γ j l i := by
  have hB : ∑ k, (covRiemAt Γ dΓ d2Γ k k l i j + covRiemAt Γ dΓ d2Γ i k l j k +
      covRiemAt Γ dΓ d2Γ j k l k i) = 0 :=
    Finset.sum_eq_zero fun k _ => second_bianchi_point hΓ dΓ hd2 k k l i j
  have h2 := sum_covRiemAt_last Γ dΓ d2Γ i l j
  have h3 : ∑ k, covRiemAt Γ dΓ d2Γ j k l k i = covRicAt Γ dΓ d2Γ j l i := by
    rw [← neg_neg (covRicAt Γ dΓ d2Γ j l i), ← sum_covRiemAt_last Γ dΓ d2Γ j l i,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [covRiemAt_antisymm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h3] at hB
  linarith

/-- Rotating a triple sum: `Σₗ Σᵢ Σₘ f = Σₘ Σₗ Σᵢ f`. -/
theorem sum3_rotate {β : Type*} [AddCommMonoid β] (f : Fin n → Fin n → Fin n → β) :
    ∑ l, ∑ i, ∑ m, f l i m = ∑ m, ∑ l, ∑ i, f l i m := by
  calc ∑ l, ∑ i, ∑ m, f l i m = ∑ l, ∑ m, ∑ i, f l i m :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ m, ∑ l, ∑ i, f l i m := Finset.sum_comm

/-- Trace form of raising against `∂H = -(H Aᵀ + A H)`:
`Σ H_{li} ((Aᵀ M)_{li} + (M A)_{li}) = Σ (H Aᵀ + A H)_{li} M_{li}`. -/
theorem sum_raise_trace (A M H : Matrix (Fin n) (Fin n) ℝ) :
    ∑ l, ∑ i, H l i * ((Aᵀ * M) l i + (M * A) l i) = ∑ l, ∑ i, (H * Aᵀ + A * H) l i * M l i := by
  have e1 : ∑ l, ∑ i, H l i * ((Aᵀ * M) l i + (M * A) l i) =
      (H * (Aᵀ * M)ᵀ).trace + (H * (M * A)ᵀ).trace := by
    rw [← sum_sum_mul_eq_trace, ← sum_sum_mul_eq_trace, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_add_distrib]; simp only [mul_add]
  have e2 : ∑ l, ∑ i, (H * Aᵀ + A * H) l i * M l i = ((H * Aᵀ + A * H) * Mᵀ).trace :=
    sum_sum_mul_eq_trace _ _
  rw [e1, e2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (H * Mᵀ) A, Matrix.mul_assoc A H]
  ring

/-- The raised curvature `Tᵏⱼ = Σ H_{li} Rᵏₗᵢⱼ` of point data. -/
noncomputable def raisedAt (H : Matrix (Fin n) (Fin n) ℝ) (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (k j : Fin n) : ℝ :=
  ∑ l, ∑ i, H l i * riemAt Γ dΓ k l i j

/-- **Raising commutes with `∇`**: `Σ H_{li} ∇ₐ Rᵏₗᵢⱼ = ∂ₐ Tᵏⱼ + Γᵏₐₘ Tᵐⱼ - Γᵐₐⱼ Tᵏₘ` when
`∂ₐ H = -(H Aₐᵀ + Aₐ H)`. -/
theorem sum_H_covRiemAt (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) {dH : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hdH : ∀ a, dH a = -(H * (connMat Γ a)ᵀ + connMat Γ a * H)) (a k j : Fin n) :
    ∑ l, ∑ i, H l i * covRiemAt Γ dΓ d2Γ a k l i j =
      ∑ l, ∑ i, (dH a l i * riemAt Γ dΓ k l i j + H l i * driemAt Γ dΓ d2Γ a k l i j) +
        ∑ m, Γ k a m * raisedAt H Γ dΓ m j - ∑ m, Γ m a j * raisedAt H Γ dΓ k m := by
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun l i => riemAt Γ dΓ k l i j with hM
  have hraise := sum_raise_trace (connMat Γ a) M H
  have hL : ∀ l i, (∑ m, Γ m a l * riemAt Γ dΓ k m i j) + ∑ m, Γ m a i * riemAt Γ dΓ k l m j =
      ((connMat Γ a)ᵀ * M) l i + (M * connMat Γ a) l i := fun l i => by
    simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, connMat, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have hT1 : ∑ l, ∑ i, H l i * ∑ m, Γ k a m * riemAt Γ dΓ m l i j =
      ∑ m, Γ k a m * raisedAt H Γ dΓ m j := by
    simp only [raisedAt, Finset.mul_sum]
    rw [sum3_rotate]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => by ring
  have hT2 : ∑ l, ∑ i, H l i * ∑ m, Γ m a j * riemAt Γ dΓ k l i m =
      ∑ m, Γ m a j * raisedAt H Γ dΓ k m := by
    simp only [raisedAt, Finset.mul_sum]
    rw [sum3_rotate]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => by ring
  have hT3 : ∑ l, ∑ i, H l i * ((∑ m, Γ m a l * riemAt Γ dΓ k m i j) +
      ∑ m, Γ m a i * riemAt Γ dΓ k l m j) = -∑ l, ∑ i, dH a l i * riemAt Γ dΓ k l i j := by
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [hL l i], hraise]
    simp only [hdH, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, hM,
      Matrix.of_apply]
  have hexp : ∑ l, ∑ i, H l i * covRiemAt Γ dΓ d2Γ a k l i j =
      ∑ l, ∑ i, H l i * driemAt Γ dΓ d2Γ a k l i j +
        ∑ l, ∑ i, H l i * ∑ m, Γ k a m * riemAt Γ dΓ m l i j -
        ∑ l, ∑ i, H l i * ((∑ m, Γ m a l * riemAt Γ dΓ k m i j) +
          ∑ m, Γ m a i * riemAt Γ dΓ k l m j) -
        ∑ l, ∑ i, H l i * ∑ m, Γ m a j * riemAt Γ dΓ k l i m := by
    have e : ∀ l i, H l i * covRiemAt Γ dΓ d2Γ a k l i j =
        H l i * driemAt Γ dΓ d2Γ a k l i j + H l i * ∑ m, Γ k a m * riemAt Γ dΓ m l i j -
          H l i * ((∑ m, Γ m a l * riemAt Γ dΓ k m i j) + ∑ m, Γ m a i * riemAt Γ dΓ k l m j) -
          H l i * ∑ m, Γ m a j * riemAt Γ dΓ k l i m := fun l i => by
      simp only [covRiemAt]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, hT1, hT2, hT3, Finset.sum_congr rfl fun l _ => Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib]
  ring

/-- The mixed Ricci tensor `Sᵏⱼ = Σ H_{kp} Ric_{pj}` of point data. -/
noncomputable def mixedRicAt (H : Matrix (Fin n) (Fin n) ℝ) (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (k j : Fin n) : ℝ :=
  ∑ p, H k p * ricAt Γ dΓ p j

/-- **Lowering commutes with the divergence**:
`Σₖ (∂ₖ Sᵏⱼ + Γᵏₖₘ Sᵐⱼ - Γᵐₖⱼ Sᵏₘ) = Σ H_{kp} ∇ₖ Ric_{pj}`. -/
theorem sum_div_mixedRicAt (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) {dH : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hdH : ∀ a, dH a = -(H * (connMat Γ a)ᵀ + connMat Γ a * H)) (j : Fin n) :
    ∑ k, ((∑ p, (dH k k p * ricAt Γ dΓ p j + H k p * dricAt Γ dΓ d2Γ k p j)) +
        ∑ m, Γ k k m * mixedRicAt H Γ dΓ m j - ∑ m, Γ m k j * mixedRicAt H Γ dΓ k m) =
      ∑ k, ∑ p, H k p * covRicAt Γ dΓ d2Γ k p j := by
  have hdHe : ∀ k p, dH k k p = -(∑ m, H k m * Γ p k m) - ∑ m, Γ k k m * H m p := fun k p => by
    rw [hdH]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      connMat, Matrix.of_apply]
    ring
  have e1 : ∑ k, ∑ p, (∑ m, Γ k k m * H m p) * ricAt Γ dΓ p j =
      ∑ k, ∑ m, Γ k k m * mixedRicAt H Γ dΓ m j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mixedRicAt, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => by ring
  have e2 : ∑ k, ∑ p, (∑ m, H k m * Γ p k m) * ricAt Γ dΓ p j =
      ∑ k, ∑ p, H k p * ∑ m, Γ m k p * ricAt Γ dΓ m j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => by ring
  have e3 : ∑ k, ∑ m, Γ m k j * mixedRicAt H Γ dΓ k m =
      ∑ k, ∑ p, H k p * ∑ m, Γ m k j * ricAt Γ dΓ p m := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mixedRicAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => by ring
  have lhs : ∑ k, ((∑ p, (dH k k p * ricAt Γ dΓ p j + H k p * dricAt Γ dΓ d2Γ k p j)) +
        ∑ m, Γ k k m * mixedRicAt H Γ dΓ m j - ∑ m, Γ m k j * mixedRicAt H Γ dΓ k m) =
      ∑ k, ∑ p, H k p * dricAt Γ dΓ d2Γ k p j -
        ∑ k, ∑ p, (∑ m, H k m * Γ p k m) * ricAt Γ dΓ p j -
        ∑ k, ∑ p, (∑ m, Γ k k m * H m p) * ricAt Γ dΓ p j +
        ∑ k, ∑ m, Γ k k m * mixedRicAt H Γ dΓ m j - ∑ k, ∑ m, Γ m k j * mixedRicAt H Γ dΓ k m := by
    simp only [hdHe, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have rhs : ∑ k, ∑ p, H k p * covRicAt Γ dΓ d2Γ k p j =
      ∑ k, ∑ p, H k p * dricAt Γ dΓ d2Γ k p j -
        ∑ k, ∑ p, H k p * ∑ m, Γ m k p * ricAt Γ dΓ m j -
        ∑ k, ∑ p, H k p * ∑ m, Γ m k j * ricAt Γ dΓ p m := by
    simp only [covRicAt, mul_sub, Finset.sum_sub_distrib]
  rw [lhs, rhs, e1, e2, e3]
  ring

/-- **The trace derivative is covariant**: `Σ H_{li} ∇ⱼ Ric_{li} = ∂ⱼ (H^{li} Ric_{li})`. -/
theorem sum_H_covRicAt (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) {dH : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hdH : ∀ a, dH a = -(H * (connMat Γ a)ᵀ + connMat Γ a * H)) (j : Fin n) :
    ∑ l, ∑ i, H l i * covRicAt Γ dΓ d2Γ j l i =
      ∑ l, ∑ i, (dH j l i * ricAt Γ dΓ l i + H l i * dricAt Γ dΓ d2Γ j l i) := by
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun l i => ricAt Γ dΓ l i with hM
  have hraise := sum_raise_trace (connMat Γ j) M H
  have hL : ∀ l i, (∑ m, Γ m j l * ricAt Γ dΓ m i) + ∑ m, Γ m j i * ricAt Γ dΓ l m =
      ((connMat Γ j)ᵀ * M) l i + (M * connMat Γ j) l i := fun l i => by
    simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, connMat, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have hT : ∑ l, ∑ i, H l i * ((∑ m, Γ m j l * ricAt Γ dΓ m i) +
      ∑ m, Γ m j i * ricAt Γ dΓ l m) = -∑ l, ∑ i, dH j l i * ricAt Γ dΓ l i := by
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [hL l i], hraise]
    simp only [hdH, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, hM,
      Matrix.of_apply]
  have hexp : ∑ l, ∑ i, H l i * covRicAt Γ dΓ d2Γ j l i =
      ∑ l, ∑ i, H l i * dricAt Γ dΓ d2Γ j l i - ∑ l, ∑ i, H l i * ((∑ m, Γ m j l * ricAt Γ dΓ m i) +
        ∑ m, Γ m j i * ricAt Γ dΓ l m) := by
    have e : ∀ l i, H l i * covRicAt Γ dΓ d2Γ j l i = H l i * dricAt Γ dΓ d2Γ j l i -
        H l i * ((∑ m, Γ m j l * ricAt Γ dΓ m i) + ∑ m, Γ m j i * ricAt Γ dΓ l m) := fun l i => by
      simp only [covRicAt]; ring
    simp only [e, Finset.sum_sub_distrib]
  rw [hexp, hT, Finset.sum_congr rfl fun l _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- **Pair antisymmetry raises the curvature to minus the mixed Ricci tensor**:
`Σ H_{li} Rᵏₗᵢⱼ = -Σ H_{kp} Ric_{pj}`. -/
theorem raisedAt_eq_neg_mixedRicAt (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) {G H : Matrix (Fin n) (Fin n) ℝ}
    (hGH : G * H = 1) (hHG : H * G = 1)
    (hpair : ∀ i j, G * curvMat Γ dΓ i j + (curvMat Γ dΓ i j)ᵀ * G = 0) (k j : Fin n) :
    raisedAt H Γ dΓ k j = -mixedRicAt H Γ dΓ k j := by
  have hF : ∀ i, curvMat Γ dΓ i j * H = -(H * (curvMat Γ dΓ i j)ᵀ) := fun i => by
    have h := congrArg (fun M => H * M * H) (hpair i j)
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hHG, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul] at h
    rw [Matrix.mul_assoc _ G H, hGH, Matrix.mul_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have hl : ∀ i, ∑ l, H l i * riemAt Γ dΓ k l i j = -∑ p, H k p * riemAt Γ dΓ i p i j := fun i => by
    have := congrFun (congrFun (hF i) k) i
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply] at this
    simp only [riemAt_eq_curvMat]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simp only [raisedAt, mixedRicAt, ricAt]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  simp only [hl, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

/-- **The contracted Bianchi identity, point form**: `Σ H_{im} ∇ᵢ Ric_{mj} = ½ ∂ⱼ R`, given the
derivative of the pair-antisymmetry relation `∂ₐ Tᵏⱼ = -∂ₐ Sᵏⱼ`. -/
theorem contracted_bianchi_point {Γ : Fin n → Fin n → Fin n → ℝ}
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    {d2Γ : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hd2 : ∀ a b k i l, d2Γ a b k i l = d2Γ b a k i l) {G H : Matrix (Fin n) (Fin n) ℝ}
    (hH : Hᵀ = H) (hGH : G * H = 1) (hHG : H * G = 1)
    (hpair : ∀ i j, G * curvMat Γ dΓ i j + (curvMat Γ dΓ i j)ᵀ * G = 0)
    {dH : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hdH : ∀ a, dH a = -(H * (connMat Γ a)ᵀ + connMat Γ a * H))
    (hdTS : ∀ a k j,
      ∑ l, ∑ i, (dH a l i * riemAt Γ dΓ k l i j + H l i * driemAt Γ dΓ d2Γ a k l i j) =
        -∑ p, (dH a k p * ricAt Γ dΓ p j + H k p * dricAt Γ dΓ d2Γ a p j)) (j : Fin n) :
    ∑ i, ∑ m, H i m * covRicAt Γ dΓ d2Γ i m j =
      (1 / 2) * ∑ l, ∑ i, (dH j l i * ricAt Γ dΓ l i + H l i * dricAt Γ dΓ d2Γ j l i) := by
  have hcb : ∀ l i, H l i * ∑ k, covRiemAt Γ dΓ d2Γ k k l i j =
      H l i * covRicAt Γ dΓ d2Γ i l j - H l i * covRicAt Γ dΓ d2Γ j l i := fun l i => by
    rw [contracted_second_bianchi_point hΓ dΓ hd2 l i j]; ring
  have hsum := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) =>
    Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hcb l i
  simp only [Finset.sum_sub_distrib] at hsum
  have hA : ∑ l, ∑ i, H l i * ∑ k, covRiemAt Γ dΓ d2Γ k k l i j =
      -∑ k, ∑ p, H k p * covRicAt Γ dΓ d2Γ k p j := by
    have e : ∑ l, ∑ i, H l i * ∑ k, covRiemAt Γ dΓ d2Γ k k l i j =
        ∑ k, ∑ l, ∑ i, H l i * covRiemAt Γ dΓ d2Γ k k l i j := by
      simp only [Finset.mul_sum]
      rw [sum3_rotate]
    rw [e, ← sum_div_mixedRicAt Γ dΓ d2Γ H hdH j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_H_covRiemAt Γ dΓ d2Γ H hdH, hdTS]
    simp only [raisedAt_eq_neg_mixedRicAt Γ dΓ hGH hHG hpair, mul_neg, Finset.sum_neg_distrib]
    ring
  have hB : ∑ l, ∑ i, H l i * covRicAt Γ dΓ d2Γ i l j =
      ∑ i, ∑ m, H i m * covRicAt Γ dΓ d2Γ i m j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by
      rw [symm_apply_of_transpose hH m i]
  rw [hA, hB, sum_H_covRicAt Γ dΓ d2Γ H hdH j] at hsum
  linarith

/-- **Symmetry of the Ricci contraction** for torsion-free point data with symmetric derivatives
and pair-antisymmetric lowered curvature (`G` symmetric, `H` a symmetric inverse). -/
theorem ricAt_symm {Γ : Fin n → Fin n → Fin n → ℝ} (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    {dΓ : Fin n → Fin n → Fin n → Fin n → ℝ} (hdΓ : ∀ a k i j, dΓ a k i j = dΓ a k j i)
    {G H : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) (hH : Hᵀ = H) (hHG : H * G = 1)
    (hpair : ∀ i j, G * curvMat Γ dΓ i j + (curvMat Γ dΓ i j)ᵀ * G = 0) (l j : Fin n) :
    ricAt Γ dΓ l j = ricAt Γ dΓ j l := by
  have htr : ∑ k, riemAt Γ dΓ k k j l = 0 := by
    set F := curvMat Γ dΓ j l
    have hP : (G * F)ᵀ = -(G * F) := by
      rw [Matrix.transpose_mul, hG]; exact eq_neg_of_add_eq_zero_right (hpair j l)
    have h0 : (H * (G * F)).trace = 0 := by
      have e1 : (H * (G * F)).trace = ((G * F)ᵀ * Hᵀ).trace := by
        rw [← Matrix.transpose_mul, Matrix.trace_transpose]
      rw [hP, hH, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm (G * F) H] at e1
      linarith
    rw [← Matrix.mul_assoc, hHG, Matrix.one_mul] at h0
    simpa [Matrix.trace, riemAt_eq_curvMat] using h0
  have hb : ∑ k, (riemAt Γ dΓ k l k j + riemAt Γ dΓ k k j l + riemAt Γ dΓ k j l k) = 0 :=
    Finset.sum_eq_zero fun k _ => first_bianchi_point hΓ hdΓ k l k j
  have h3 : ∑ k, riemAt Γ dΓ k j l k = -ricAt Γ dΓ j l := by
    simp only [ricAt, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => riemAt_antisymm Γ dΓ k j k l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htr, h3] at hb
  simp only [ricAt] at hb ⊢
  linarith

end CurvPoint

/-! ### Curvature of `C³` metric fields -/

section CurvFields

variable {n : ℕ}

theorem contDiffAt_pd {m k : WithTop ℕ∞} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ k f x) (hmk : m + 1 ≤ k) (i : Fin n) : ContDiffAt ℝ m (pd i f) x :=
  (hf.fderiv_right hmk).clm_apply contDiffAt_const

theorem pd_add {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  rw [pd_of_hasFDerivAt (hf.hasFDerivAt.fun_add hg.hasFDerivAt), pd, pd]
  rfl

/-- Symmetry of second coordinate derivatives of a `C²` function. -/
theorem pd_comm {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hD := differentiableAt_fderiv_of_contDiffAt hf
  have hsymm := hf.isSymmSndFDerivAt (n := 2) (by simp)
  rw [pd_pd hD, pd_pd hD, hsymm]

/-- A `C³` metric field with `C³` inverse field near `x`. -/
structure MetricC3 (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop where
  smooth : ∀ a b, ContDiffAt ℝ 3 (fun y => g y a b) x
  smoothInv : ∀ a b, ContDiffAt ℝ 3 (fun y => gi y a b) x
  inv : ∀ᶠ y in 𝓝 x, g y * gi y = 1
  symm : ∀ᶠ y in 𝓝 x, (g y)ᵀ = g y

/-- The Christoffel array `Γᵏᵢⱼ(x)`. -/
noncomputable def chrArr (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → Fin n → Fin n → ℝ :=
  fun k i j => christoffel g gi k i j x

/-- The derivative array `∂ₐ Γᵏᵢⱼ(x)`. -/
noncomputable def dchrArr (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun a k i j => pd a (christoffel g gi k i j) x

/-- The second derivative array `∂ₐ ∂_b Γᵏᵢⱼ(x)`. -/
noncomputable def d2chrArr (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun a b k i j => pd a (pd b (christoffel g gi k i j)) x

theorem riemann_eq_riemAt (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k l i j : Fin n)
    (x : Fin n → ℝ) : riemann g gi k l i j x = riemAt (chrArr g gi x) (dchrArr g gi x) k l i j :=
  rfl

theorem christoffel_eq (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k i j : Fin n) :
    christoffel g gi k i j = fun y => (1 / 2) * ∑ l, gi y k l *
      (pd i (fun z => g z l j) y + pd j (fun z => g z l i) y - pd l (fun z => g z i j) y) := by
  funext y
  simp only [christoffel, chrAt, dMat, Matrix.of_apply]

namespace MetricC3

variable {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

theorem eventually (h : MetricC3 g gi x) : ∀ᶠ y in 𝓝 x, MetricC3 g gi y := by
  have hs : ∀ᶠ y in 𝓝 x, ∀ a b, ContDiffAt ℝ 3 (fun z => g z a b) y :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (h.smooth a b).eventually (by simp)
  have hsi : ∀ᶠ y in 𝓝 x, ∀ a b, ContDiffAt ℝ 3 (fun z => gi z a b) y :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (h.smoothInv a b).eventually (by simp)
  filter_upwards [hs, hsi, h.inv.eventually_nhds, h.symm.eventually_nhds] with y h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem metricNear (h : MetricC3 g gi x) : MetricNear g gi x where
  diff a b := (h.smooth a b).differentiableAt (by norm_num)
  diffInv a b := (h.smoothInv a b).differentiableAt (by norm_num)
  inv := h.inv
  symm := h.symm

theorem contDiffAt_pdg (h : MetricC3 g gi x) (a b c : Fin n) :
    ContDiffAt ℝ 2 (pd a (fun z => g z b c)) x :=
  contDiffAt_pd (h.smooth b c) (by norm_num) a

theorem contDiffAt_christoffel (h : MetricC3 g gi x) (k i j : Fin n) :
    ContDiffAt ℝ 2 (christoffel g gi k i j) x := by
  rw [christoffel_eq]
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ => ((h.smoothInv k l).of_le (by norm_num)).mul
    (((h.contDiffAt_pdg i l j).add (h.contDiffAt_pdg j l i)).sub (h.contDiffAt_pdg l i j)))

theorem diff_christoffel (h : MetricC3 g gi x) (k i j : Fin n) :
    DifferentiableAt ℝ (christoffel g gi k i j) x :=
  (h.contDiffAt_christoffel k i j).differentiableAt (by norm_num)

theorem diff_pd_christoffel (h : MetricC3 g gi x) (a k i j : Fin n) :
    DifferentiableAt ℝ (pd a (christoffel g gi k i j)) x :=
  (contDiffAt_pd (h.contDiffAt_christoffel k i j) (m := 1) (by norm_num) a).differentiableAt
    (by norm_num)

theorem chrArr_symm (h : MetricC3 g gi x) (k i j : Fin n) :
    chrArr g gi x k i j = chrArr g gi x k j i :=
  chrAt_symm h.metricNear.dMat_symm k i j

theorem dchrArr_symm (h : MetricC3 g gi x) (a k i j : Fin n) :
    dchrArr g gi x a k i j = dchrArr g gi x a k j i := by
  have hev : christoffel g gi k i j =ᶠ[𝓝 x] christoffel g gi k j i :=
    h.eventually.mono fun y hy => hy.chrArr_symm k i j
  exact pd_congr hev a

theorem d2chrArr_symm (h : MetricC3 g gi x) (a b k i j : Fin n) :
    d2chrArr g gi x a b k i j = d2chrArr g gi x b a k i j :=
  pd_comm (h.contDiffAt_christoffel k i j) a b

theorem diff_riemann (h : MetricC3 g gi x) (k l i j : Fin n) :
    DifferentiableAt ℝ (riemann g gi k l i j) x := by
  have e : riemann g gi k l i j = fun y => (pd i (christoffel g gi k j l) y -
      pd j (christoffel g gi k i l) y + ∑ m, christoffel g gi k i m y * christoffel g gi m j l y) -
      ∑ m, christoffel g gi k j m y * christoffel g gi m i l y := by
    funext y; rfl
  rw [e]
  exact (((h.diff_pd_christoffel i k j l).sub (h.diff_pd_christoffel j k i l)).add
    (DifferentiableAt.fun_sum fun m _ => (h.diff_christoffel k i m).fun_mul
      (h.diff_christoffel m j l))).sub
    (DifferentiableAt.fun_sum fun m _ => (h.diff_christoffel k j m).fun_mul
      (h.diff_christoffel m i l))

/-- `∂ₐ Rᵏₗᵢⱼ(x)` equals the point expression `driemAt`. -/
theorem pd_riemann (h : MetricC3 g gi x) (a k l i j : Fin n) :
    pd a (riemann g gi k l i j) x =
      driemAt (chrArr g gi x) (dchrArr g gi x) (d2chrArr g gi x) a k l i j := by
  have e : riemann g gi k l i j = fun y => (pd i (christoffel g gi k j l) y -
      pd j (christoffel g gi k i l) y + ∑ m, christoffel g gi k i m y * christoffel g gi m j l y) -
      ∑ m, christoffel g gi k j m y * christoffel g gi m i l y := by
    funext y; rfl
  have hs1 : DifferentiableAt ℝ (fun y => ∑ m, christoffel g gi k i m y *
      christoffel g gi m j l y) x := DifferentiableAt.fun_sum fun m _ =>
    (h.diff_christoffel k i m).fun_mul (h.diff_christoffel m j l)
  have hs2 : DifferentiableAt ℝ (fun y => ∑ m, christoffel g gi k j m y *
      christoffel g gi m i l y) x := DifferentiableAt.fun_sum fun m _ =>
    (h.diff_christoffel k j m).fun_mul (h.diff_christoffel m i l)
  have hd12 := (h.diff_pd_christoffel i k j l).fun_sub (h.diff_pd_christoffel j k i l)
  rw [e, pd_sub (hd12.fun_add hs1) hs2, pd_add hd12 hs1,
    pd_sub (h.diff_pd_christoffel i k j l) (h.diff_pd_christoffel j k i l),
    pd_sum _ (fun m _ => (h.diff_christoffel k i m).fun_mul (h.diff_christoffel m j l)),
    pd_sum _ (fun m _ => (h.diff_christoffel k j m).fun_mul (h.diff_christoffel m i l))]
  simp only [pd_mul (h.diff_christoffel _ _ _) (h.diff_christoffel _ _ _)]
  rfl


/-- Metric compatibility at `x` in matrix form: `∂ₐ g = Aₐᵀ g + g Aₐ`. -/
theorem compat (h : MetricC3 g gi x) (a : Fin n) :
    dMat g a x = (connMat (chrArr g gi x) a)ᵀ * g x + g x * connMat (chrArr g gi x) a := by
  have hN := h.metricNear
  ext p q
  have hc := chrAt_metric_compat (dg := fun l => dMat g l x) hN.symm_at hN.inv_symm hN.inv_mul
    hN.dMat_symm a p q
  rw [← hc]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, connMat, Matrix.of_apply,
    chrArr, christoffel]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The derivative of the inverse metric in connection form: `∂ₐ g⁻¹ = -(g⁻¹ Aₐᵀ + Aₐ g⁻¹)`. -/
theorem dMat_inv_conn (h : MetricC3 g gi x) (a : Fin n) :
    dMat gi a x = -(gi x * (connMat (chrArr g gi x) a)ᵀ + connMat (chrArr g gi x) a * gi x) := by
  have hN := h.metricNear
  have hGH : g x * gi x = 1 := hN.inv.self_of_nhds
  have hHG := hN.inv_mul
  set A := connMat (chrArr g gi x) a
  have e1 : gi x * (Aᵀ * g x) * gi x = gi x * Aᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hGH, Matrix.mul_one]
  have e2 : gi x * (g x * A) * gi x = A * gi x := by
    rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  rw [hN.dMat_inv, h.compat a, Matrix.mul_add, Matrix.add_mul, e1, e2]

/-- **Pair antisymmetry of the lowered curvature of a `C³` metric**: `g Fᵢⱼ + Fᵢⱼᵀ g = 0`. -/
theorem pair_antisymm (h : MetricC3 g gi x) (i j : Fin n) :
    g x * curvMat (chrArr g gi x) (dchrArr g gi x) i j +
      (curvMat (chrArr g gi x) (dchrArr g gi x) i j)ᵀ * g x = 0 := by
  refine pair_antisymm_point (chrArr g gi x) (dchrArr g gi x) (dG := fun a => dMat g a x)
    (d2G := fun b a => Matrix.of fun p q => pd b (pd a (fun z => g z p q)) x) h.compat ?_ ?_ i j
  · intro b a
    ext p q
    have hev : pd a (fun z => g z p q) =ᶠ[𝓝 x] fun z => ∑ k, christoffel g gi k a p z * g z k q +
        ∑ k, g z p k * christoffel g gi k a q z :=
      h.eventually.mono fun z hz => by
        have := congrFun (congrFun (hz.compat a) p) q
        simp only [dMat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, connMat, chrArr] at this
        exact this
    have hd1 : ∀ k, DifferentiableAt ℝ (fun z => christoffel g gi k a p z * g z k q) x :=
      fun k => (h.diff_christoffel k a p).fun_mul (h.metricNear.diff k q)
    have hd2 : ∀ k, DifferentiableAt ℝ (fun z => g z p k * christoffel g gi k a q z) x :=
      fun k => (h.metricNear.diff p k).fun_mul (h.diff_christoffel k a q)
    simp only [Matrix.of_apply]
    rw [pd_congr hev b, pd_add (DifferentiableAt.fun_sum fun k _ => hd1 k)
      (DifferentiableAt.fun_sum fun k _ => hd2 k), pd_sum _ (fun k _ => hd1 k),
      pd_sum _ (fun k _ => hd2 k)]
    simp only [pd_mul (h.diff_christoffel _ _ _) (h.metricNear.diff _ _),
      pd_mul (h.metricNear.diff _ _) (h.diff_christoffel _ _ _)]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, dconnMat, connMat,
      Matrix.of_apply, dMat, Finset.sum_add_distrib, chrArr, dchrArr]
    ring
  · intro a b
    ext p q
    simp only [Matrix.of_apply]
    exact pd_comm ((h.smooth p q).of_le (by norm_num)) a b

end MetricC3

/-- The Ricci tensor `Ric_{lj} = Σₖ Rᵏₗₖⱼ` of a metric field. -/
noncomputable def ricci (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (l j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  ∑ k, riemann g gi k l k j x

/-- The scalar curvature `R = gˡʲ Ric_{lj}`. -/
noncomputable def scalarCurv (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ℝ :=
  ∑ l, ∑ j, gi x l j * ricci g gi l j x

/-- The Einstein tensor `Ric - ½ R g`. -/
noncomputable def einsteinTensor (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (m j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  ricci g gi m j x - (1 / 2) * scalarCurv g gi x * g x m j

theorem ricci_eq_ricAt (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (l j : Fin n)
    (x : Fin n → ℝ) : ricci g gi l j x = ricAt (chrArr g gi x) (dchrArr g gi x) l j := rfl

namespace MetricC3

variable {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

/-- **Symmetry of the Ricci tensor** of a `C³` metric field. -/
theorem ricci_symm (h : MetricC3 g gi x) (l j : Fin n) : ricci g gi l j x = ricci g gi j l x :=
  ricAt_symm h.chrArr_symm h.dchrArr_symm h.metricNear.symm_at h.metricNear.inv_symm
    h.metricNear.inv_mul h.pair_antisymm l j

theorem diff_ricci (h : MetricC3 g gi x) (l j : Fin n) :
    DifferentiableAt ℝ (ricci g gi l j) x :=
  DifferentiableAt.fun_sum fun k _ => h.diff_riemann k l k j

theorem pd_ricci (h : MetricC3 g gi x) (a l j : Fin n) :
    pd a (ricci g gi l j) x = dricAt (chrArr g gi x) (dchrArr g gi x) (d2chrArr g gi x) a l j := by
  rw [show ricci g gi l j = fun y => ∑ k, riemann g gi k l k j y from rfl,
    pd_sum _ (fun k _ => h.diff_riemann k l k j)]
  simp only [h.pd_riemann]
  rfl

theorem diff_scalarCurv (h : MetricC3 g gi x) : DifferentiableAt ℝ (scalarCurv g gi) x :=
  DifferentiableAt.fun_sum fun l _ => DifferentiableAt.fun_sum fun j _ =>
    (h.metricNear.diffInv l j).fun_mul (h.diff_ricci l j)

theorem pd_scalarCurv (h : MetricC3 g gi x) (a : Fin n) :
    pd a (scalarCurv g gi) x = ∑ l, ∑ i, (dMat gi a x l i * ricAt (chrArr g gi x) (dchrArr g gi x) l i +
      gi x l i * dricAt (chrArr g gi x) (dchrArr g gi x) (d2chrArr g gi x) a l i) := by
  rw [show scalarCurv g gi = fun y => ∑ l, ∑ j, gi y l j * ricci g gi l j y from rfl,
    pd_sum _ (fun l _ => DifferentiableAt.fun_sum fun j _ =>
      (h.metricNear.diffInv l j).fun_mul (h.diff_ricci l j))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_sum _ (fun j _ => (h.metricNear.diffInv l j).fun_mul (h.diff_ricci l j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_mul (h.metricNear.diffInv l i) (h.diff_ricci l i), h.pd_ricci]
  rfl

/-- The derivative of the pair-antisymmetry relation `Tᵏⱼ = -Sᵏⱼ`. -/
theorem pd_raised_mixed (h : MetricC3 g gi x) (a k j : Fin n) :
    ∑ l, ∑ i, (dMat gi a x l i * riemAt (chrArr g gi x) (dchrArr g gi x) k l i j +
        gi x l i * driemAt (chrArr g gi x) (dchrArr g gi x) (d2chrArr g gi x) a k l i j) =
      -∑ p, (dMat gi a x k p * ricAt (chrArr g gi x) (dchrArr g gi x) p j +
        gi x k p * dricAt (chrArr g gi x) (dchrArr g gi x) (d2chrArr g gi x) a p j) := by
  set T : (Fin n → ℝ) → ℝ := fun y => ∑ l, ∑ i, gi y l i * riemann g gi k l i j y with hT
  set S : (Fin n → ℝ) → ℝ := fun y => ∑ p, gi y k p * ricci g gi p j y with hS
  have hTS : (fun y => T y + S y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    h.eventually.mono fun y hy => by
      have hN := hy.metricNear
      have e := raisedAt_eq_neg_mixedRicAt (chrArr g gi y) (dchrArr g gi y) hN.inv.self_of_nhds
        hN.inv_mul hy.pair_antisymm k j
      simp only [raisedAt, mixedRicAt] at e
      simp only [hT, hS, riemann_eq_riemAt, ricci_eq_ricAt]
      linarith
  have hdT : DifferentiableAt ℝ T x := DifferentiableAt.fun_sum fun l _ =>
    DifferentiableAt.fun_sum fun i _ => (h.metricNear.diffInv l i).fun_mul (h.diff_riemann k l i j)
  have hdS : DifferentiableAt ℝ S x := DifferentiableAt.fun_sum fun p _ =>
    (h.metricNear.diffInv k p).fun_mul (h.diff_ricci p j)
  have h0 := pd_eventually_const hTS a
  rw [pd_add hdT hdS] at h0
  have epT : pd a T x = ∑ l, ∑ i, (dMat gi a x l i * riemAt (chrArr g gi x) (dchrArr g gi x) k l i j +
      gi x l i * driemAt (chrArr g gi x) (dchrArr g gi x) (d2chrArr g gi x) a k l i j) := by
    rw [hT, pd_sum _ (fun l _ => DifferentiableAt.fun_sum fun i _ =>
      (h.metricNear.diffInv l i).fun_mul (h.diff_riemann k l i j))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pd_sum _ (fun i _ => (h.metricNear.diffInv l i).fun_mul (h.diff_riemann k l i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_mul (h.metricNear.diffInv l i) (h.diff_riemann k l i j), h.pd_riemann]
    rfl
  have epS : pd a S x = ∑ p, (dMat gi a x k p * ricAt (chrArr g gi x) (dchrArr g gi x) p j +
      gi x k p * dricAt (chrArr g gi x) (dchrArr g gi x) (d2chrArr g gi x) a p j) := by
    rw [hS, pd_sum _ (fun p _ => (h.metricNear.diffInv k p).fun_mul (h.diff_ricci p j))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pd_mul (h.metricNear.diffInv k p) (h.diff_ricci p j), h.pd_ricci]
    rfl
  rw [← epT, ← epS]
  linarith

/-- **The contracted Bianchi identity** `div_g Ric = ½ dR` for a `C³` metric field. -/
theorem covDiv_ricci (h : MetricC3 g gi x) (j : Fin n) :
    covDiv g gi (ricci g gi) j x = (1 / 2) * pd j (scalarCurv g gi) x := by
  have hN := h.metricNear
  rw [h.pd_scalarCurv]
  have e : covDiv g gi (ricci g gi) j x = ∑ i, ∑ m, gi x i m *
      covRicAt (chrArr g gi x) (dchrArr g gi x) (d2chrArr g gi x) i m j := by
    unfold covDiv
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    rw [h.pd_ricci]
    rfl
  rw [e]
  exact contracted_bianchi_point h.chrArr_symm (dchrArr g gi x) h.d2chrArr_symm hN.inv_symm
    hN.inv.self_of_nhds hN.inv_mul h.pair_antisymm h.dMat_inv_conn h.pd_raised_mixed j

/-- **The contracted second Bianchi identity** `div_g (Ric - ½ R g) = 0` for any `C³` metric field
`g` with `C³` inverse field near `x`, in any dimension. -/
theorem covDiv_einsteinTensor (h : MetricC3 g gi x) (j : Fin n) :
    covDiv g gi (einsteinTensor g gi) j x = 0 := by
  have hN := h.metricNear
  have hdR := h.diff_scalarCurv
  have hpd : ∀ i m, pd i (einsteinTensor g gi m j) x = pd i (ricci g gi m j) x -
      (1 / 2) * (pd i (scalarCurv g gi) x * g x m j + scalarCurv g gi x * dMat g i x m j) := by
    intro i m
    have hRg : DifferentiableAt ℝ (fun y => (1 / 2) * scalarCurv g gi y * g y m j) x :=
      (hdR.const_mul _).fun_mul (hN.diff m j)
    rw [show einsteinTensor g gi m j = fun y => ricci g gi m j y -
        (1 / 2) * scalarCurv g gi y * g y m j from rfl, pd_sub (h.diff_ricci m j) hRg,
      pd_mul (hdR.const_mul _) (hN.diff m j), pd_const_mul hdR]
    simp only [dMat, Matrix.of_apply]
    ring
  have hcompat : ∀ i m, dMat g i x m j - ∑ k, christoffel g gi k i m x * g x k j -
      ∑ k, christoffel g gi k i j x * g x m k = 0 := fun i m => by
    have := chrAt_metric_compat (dg := fun l => dMat g l x) hN.symm_at hN.inv_symm hN.inv_mul
      hN.dMat_symm i m j
    simp only [christoffel]
    linarith
  have hsplit : covDiv g gi (einsteinTensor g gi) j x = covDiv g gi (ricci g gi) j x -
      (1 / 2) * ∑ i, ∑ m, gi x i m * (pd i (scalarCurv g gi) x * g x m j) := by
    unfold covDiv
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hpd]
    have hc := hcompat i m
    simp only [einsteinTensor, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have e1 : ∑ k, christoffel g gi k i m x * ((1 / 2) * scalarCurv g gi x * g x k j) =
        (1 / 2) * scalarCurv g gi x * ∑ k, christoffel g gi k i m x * g x k j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, christoffel g gi k i j x * ((1 / 2) * scalarCurv g gi x * g x m k) =
        (1 / 2) * scalarCurv g gi x * ∑ k, christoffel g gi k i j x * g x m k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    simp only [← Finset.mul_sum, e1, e2]
    linear_combination (-(1 / 2) * gi x i m * scalarCurv g gi x) * hc
  have hδ : ∑ i, ∑ m, gi x i m * (pd i (scalarCurv g gi) x * g x m j) =
      pd j (scalarCurv g gi) x := by
    have hgδ : ∀ i, ∑ m, gi x i m * g x m j = if i = j then 1 else 0 := fun i => by
      rw [← Matrix.mul_apply, hN.inv_mul, Matrix.one_apply]
    have : ∀ i, ∑ m, gi x i m * (pd i (scalarCurv g gi) x * g x m j) =
        pd i (scalarCurv g gi) x * ∑ m, gi x i m * g x m j := fun i => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    simp only [this, hgδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [hsplit, hδ, h.covDiv_ricci]
  ring

end MetricC3

end CurvFields

end StationaryEnds
