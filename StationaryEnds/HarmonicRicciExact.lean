module

public import StationaryEnds.UndilatedAndADM
public import StationaryEnds.EllipticRegularity.EinsteinErnstAnalyticity

/-!
# The exact harmonic-coordinate Ricci polynomial and unconditional Müller zum Hagen analyticity

`EinsteinErnstAnalyticity` proves real analyticity for the system
`ι^{ab} ∂_a∂_b γ_ij = Q_ij(γ, ι, ∂γ) - 2T_ij`, `ι^{ab} ∂_a∂_b Y = 2λY` for an *arbitrary*
polynomial `Q`. This file derives the literal polynomial `Q` from the coordinate Ricci tensor
`ricci` of `Bianchi` and removes the free parameter.

* **Jets.** `chrG`, `dchrG`, `ricG` are the Christoffel symbols, their derivatives and the Ricci
  tensor of a two-jet `(ι = γ⁻¹, ∂γ, ∂∂γ)` over any commutative `ℝ`-algebra, with
  `∂ ι = -ι ∂γ ι` (`dInvG`); `dHarmG` is the derivative `∂_k H_d` of the lowered harmonic vector
  `H_d = ι^{ab} (∂_a γ_bd - ½ ∂_d γ_ab)`.
* `deturck_jet`: **the DeTurck identity of jets**,
  `2 Ric_ij + ι^{ab} ∂_a∂_b γ_ij = Q_ij(ι, ∂γ) + ∂_i H_j + ∂_j H_i`, with the explicit polynomial
  `QG ι ∂γ = 2 Ric(ι, ∂γ, 0) - ∂H(ι, ∂γ, 0) - ∂H(ι, ∂γ, 0)ᵀ`, quadratic in `∂γ`.
* `QExact`: the same polynomial in `MvPolynomial Elliptic.QIdx ℝ`; `eval_QExact`.
* `ricci_deturck_eq`, **`ricci_harmonic_coords_eq`**: for a `C²` metric field with inverse field,
  `2 Ric_ij(γ) + ι^{ab}∂_a∂_b γ_ij = QExact_ij(γ, ι, ∂γ)` wherever the coordinates are harmonic,
  `ι^{ab} Γᶜ_ab = 0` (`IsHarmonicCoords`) on an open set; equivalently
  `-2 Ric_ij = ι^{ab}∂_a∂_b γ_ij + Q^{harm}_ij` with `Q^{harm} = -QExact`.
* `LiteralEinsteinErnst`: the literal stationary vacuum system in harmonic coordinates
  (`Ric_γ = 2⟨dY, dY⟩_{2,1}`, `Δ_γ Y = 2 λ Y`, `⟨Y, Y⟩_{2,1} = -¼`, with the library's
  `ricci`, `covLap`, `stressT`, `curvedTrace`); `einsteinErnstHarmonic_of_literal`: it implies
  `EinsteinErnstHarmonic QExact`.
* **`muller_zum_hagen_exact`**: every smooth solution of the literal system with positive
  definite metric is real-analytic on its whole (open) domain, through an affine change of
  coordinates (`LiteralEinsteinErnst.pull_affMap`) normalizing the metric at each point;
  `factorialClass_of_literal`: its moments at an interior point are of factorial class.
* Non-vacuity: `exact_einstein_ernst_minkowski_witness` and the non-flat
  `exact_einstein_ernst_schwarzschild_witness` (the Schwarzschild orbit metric
  `γ = (1 - m²/r²) δ + m² x xᵀ / r⁴`, in which the Cartesian coordinates `x = R n` are harmonic).
-/

@[expose] public section

namespace StationaryEnds

namespace HarmonicRicci

open Finset Filter Topology Matrix MvPolynomial
open scoped ContDiff

local notation "E3" => Fin 3 → ℝ

/-! ### Jets over a commutative `ℝ`-algebra -/

section Generic

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Christoffel symbols `Γᵏᵢⱼ = ½ ιᵏˡ (∂ᵢ γ_lj + ∂ⱼ γ_li - ∂ₗ γ_ij)` of a jet; `dG c a b = ∂_c γ_ab`. -/
noncomputable def chrG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (k i j : Fin 3) :
    R :=
  (1 / 2 : ℝ) • ∑ l, H k l * (dG i l j + dG j l i - dG l i j)

/-- The derivative of the inverse metric `∂ₐ ι = -ι (∂ₐ γ) ι`. -/
noncomputable def dInvG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (a k l : Fin 3) :
    R :=
  -∑ p, ∑ q, H k p * dG a p q * H q l

/-- `∂ₐ Γᵏᵢⱼ` of a two-jet; `d2G a b p q = ∂ₐ ∂_b γ_pq`. -/
noncomputable def dchrG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R)
    (d2G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R) (a k i j : Fin 3) : R :=
  (1 / 2 : ℝ) • ∑ l, (dInvG H dG a k l * (dG i l j + dG j l i - dG l i j) +
    H k l * (d2G a i l j + d2G a j l i - d2G a l i j))

/-- The Ricci tensor `Ric_lj = Σₖ (∂ₖ Γᵏⱼₗ - ∂ⱼ Γᵏₖₗ + Γᵏₖₘ Γᵐⱼₗ - Γᵏⱼₘ Γᵐₖₗ)` of a two-jet. -/
noncomputable def ricG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R)
    (d2G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R) (l j : Fin 3) : R :=
  ∑ k, (dchrG H dG d2G k k j l - dchrG H dG d2G j k k l +
    ∑ m, chrG H dG k k m * chrG H dG m j l - ∑ m, chrG H dG k j m * chrG H dG m k l)

/-- The derivative `∂ₐ H_d` of the lowered harmonic vector `H_d = ι^{pq}(∂_p γ_qd - ½ ∂_d γ_pq)`. -/
noncomputable def dHarmG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R)
    (d2G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R) (a d : Fin 3) : R :=
  ∑ p, ∑ q, (dInvG H dG a p q * (dG p q d - (1 / 2 : ℝ) • dG d p q) +
    H p q * (d2G a p q d - (1 / 2 : ℝ) • d2G a d p q))

/-- **The harmonic-gauge lower-order Ricci polynomial**
`Q_ij = 2 Ric_ij(ι, ∂γ, 0) - ∂ᵢH_j(ι, ∂γ, 0) - ∂ⱼH_i(ι, ∂γ, 0)`, quadratic in `∂γ`. -/
noncomputable def QG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (i j : Fin 3) : R :=
  (2 : ℝ) • ricG H dG 0 i j - dHarmG H dG 0 i j - dHarmG H dG 0 j i

variable {S : Type*} [CommRing S] [Algebra ℝ S] (f : R →ₐ[ℝ] S)

theorem map_chrG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (k i j : Fin 3) :
    f (chrG H dG k i j) = chrG (fun a b => f (H a b)) (fun c a b => f (dG c a b)) k i j := by
  simp [chrG, map_sum]

theorem map_dInvG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (a k l : Fin 3) :
    f (dInvG H dG a k l) = dInvG (fun a b => f (H a b)) (fun c a b => f (dG c a b)) a k l := by
  simp [dInvG, map_sum]

theorem map_dchrG_zero (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (a k i j : Fin 3) :
    f (dchrG H dG 0 a k i j) =
      dchrG (fun a b => f (H a b)) (fun c a b => f (dG c a b)) 0 a k i j := by
  simp [dchrG, map_sum, map_dInvG]

theorem map_ricG_zero (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (l j : Fin 3) :
    f (ricG H dG 0 l j) = ricG (fun a b => f (H a b)) (fun c a b => f (dG c a b)) 0 l j := by
  simp [ricG, map_sum, map_dchrG_zero, map_chrG]

theorem map_dHarmG_zero (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (a d : Fin 3) :
    f (dHarmG H dG 0 a d) =
      dHarmG (fun a b => f (H a b)) (fun c a b => f (dG c a b)) 0 a d := by
  simp [dHarmG, map_sum, map_dInvG]

theorem map_QG (H : Fin 3 → Fin 3 → R) (dG : Fin 3 → Fin 3 → Fin 3 → R) (i j : Fin 3) :
    f (QG H dG i j) = QG (fun a b => f (H a b)) (fun c a b => f (dG c a b)) i j := by
  simp [QG, map_ricG_zero, map_dHarmG_zero]

end Generic

/-! ### The DeTurck identity of jets -/

section DeTurck

variable (H : Fin 3 → Fin 3 → ℝ) (dG : Fin 3 → Fin 3 → Fin 3 → ℝ)
  (d2G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)

theorem dchrG_split (a k i j : Fin 3) :
    dchrG H dG d2G a k i j = dchrG H dG 0 a k i j +
      (1 / 2) * ∑ l, H k l * (d2G a i l j + d2G a j l i - d2G a l i j) := by
  simp only [dchrG, smul_eq_mul, Pi.zero_apply, sub_self, add_zero, mul_zero]
  rw [← mul_add, ← Finset.sum_add_distrib]

theorem ricG_split (l j : Fin 3) :
    ricG H dG d2G l j = ricG H dG 0 l j +
      ∑ k, ((1 / 2) * ∑ p, H k p * (d2G k j p l + d2G k l p j - d2G k p j l) -
        (1 / 2) * ∑ p, H k p * (d2G j k p l + d2G j l p k - d2G j p k l)) := by
  simp only [ricG, dchrG_split H dG d2G]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem dHarmG_split (a d : Fin 3) :
    dHarmG H dG d2G a d = dHarmG H dG 0 a d +
      ∑ p, ∑ q, H p q * (d2G a p q d - (1 / 2) * d2G a d p q) := by
  simp only [dHarmG, smul_eq_mul, Pi.zero_apply, sub_self, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]

/-- The second-order part of the DeTurck identity. -/
theorem deturck_second_order (hH : ∀ a b, H a b = H b a)
    (hd : ∀ a b p q, d2G a b p q = d2G b a p q) (hs : ∀ a b p q, d2G a b p q = d2G a b q p)
    (l j : Fin 3) :
    2 * ∑ k, ((1 / 2) * ∑ p, H k p * (d2G k j p l + d2G k l p j - d2G k p j l) -
        (1 / 2) * ∑ p, H k p * (d2G j k p l + d2G j l p k - d2G j p k l)) +
      ∑ a, ∑ b, H a b * d2G a b l j =
    ∑ p, ∑ q, H p q * (d2G l p q j - (1 / 2) * d2G l j p q) +
      ∑ p, ∑ q, H p q * (d2G j p q l - (1 / 2) * d2G j l p q) := by
  have e1 : ∀ k p, d2G k j p l = d2G j k p l := fun k p => hd k j p l
  have e2 : ∀ k p, d2G k l p j = d2G l k p j := fun k p => hd k l p j
  have e3 : ∀ k p, d2G k p j l = d2G k p l j := fun k p => hs k p j l
  have e4 : ∀ k p, d2G j l p k = d2G j l k p := fun k p => hs j l p k
  have e5 : ∀ p q, d2G l j p q = d2G j l p q := fun p q => hd l j p q
  simp only [e1, e2, e3, e4, e5, Fin.sum_univ_three]
  rw [hH 1 0, hH 2 0, hH 2 1]
  ring

/-- **The DeTurck identity of jets**:
`2 Ric_lj + ι^{ab} ∂_a∂_b γ_lj = Q_lj + ∂_l H_j + ∂_j H_l` for a symmetric inverse metric `ι` and a
symmetric second-derivative array. -/
theorem deturck_jet (hH : ∀ a b, H a b = H b a)
    (hd : ∀ a b p q, d2G a b p q = d2G b a p q) (hs : ∀ a b p q, d2G a b p q = d2G a b q p)
    (l j : Fin 3) :
    2 * ricG H dG d2G l j + ∑ a, ∑ b, H a b * d2G a b l j =
      QG H dG l j + dHarmG H dG d2G l j + dHarmG H dG d2G j l := by
  have h2 := deturck_second_order H d2G hH hd hs l j
  rw [ricG_split H dG d2G, dHarmG_split H dG d2G, dHarmG_split H dG d2G]
  simp only [QG, smul_eq_mul]
  linarith

end DeTurck

/-! ### The coordinate Ricci tensor of a `C²` metric field -/

section Chart

variable {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ} {x : E3}

/-- A `C²` metric field near `x` with an inverse field differentiable at `x`. -/
structure MetricC2 (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : Prop where
  smooth : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x
  diffInv : ∀ a b, DifferentiableAt ℝ (fun y => gi y a b) x
  inv : ∀ᶠ y in 𝓝 x, g y * gi y = 1
  symm : ∀ᶠ y in 𝓝 x, (g y)ᵀ = g y

/-- The inverse-metric jet `ι = gi(x)`. -/
noncomputable def jH (gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : Fin 3 → Fin 3 → ℝ :=
  fun a b => gi x a b

/-- The first-derivative jet `dG c a b = ∂_c g_ab(x)`. -/
noncomputable def jD (g : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun c a b => dMat g c x a b

/-- The second-derivative jet `d2G c d a b = ∂_c ∂_d g_ab(x)`. -/
noncomputable def jD2 (g : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) :
    Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun c d a b => d2Mat g c d x a b

/-- The harmonic vector `Hᶜ = ι^{ab} Γᶜ_ab`. -/
noncomputable def harmUp (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3) (y : E3) : ℝ :=
  ∑ a, ∑ b, gi y a b * christoffel g gi c a b y

/-- The lowered harmonic vector `H_d = ι^{pq} (∂_p g_qd - ½ ∂_d g_pq)`. -/
noncomputable def harmLow (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3) (y : E3) : ℝ :=
  ∑ p, ∑ q, gi y p q * (pd p (fun z => g z q d) y - (1 / 2) * pd d (fun z => g z p q) y)

/-- **Harmonic coordinates** on `U`: `ι^{ab} Γᶜ_ab = 0`, i.e. `Δ_g xᶜ = 0`. -/
def IsHarmonicCoords (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (U : Set E3) : Prop :=
  ∀ y ∈ U, ∀ c, harmUp g gi c y = 0

namespace MetricC2

theorem metricNear (h : MetricC2 g gi x) : MetricNear g gi x where
  diff a b := (h.smooth a b).differentiableAt (by norm_num)
  diffInv := h.diffInv
  inv := h.inv
  symm := h.symm

theorem diff_pd (h : MetricC2 g gi x) (c a b : Fin 3) :
    DifferentiableAt ℝ (pd c fun y => g y a b) x :=
  (contDiffAt_pd (m := 1) (h.smooth a b) (by norm_num) c).differentiableAt (by norm_num)

theorem inv_symm' (h : MetricC2 g gi x) (a b : Fin 3) : gi x a b = gi x b a :=
  (symm_apply_of_transpose h.metricNear.inv_symm a b)

theorem d2_comm (h : MetricC2 g gi x) (c d a b : Fin 3) :
    jD2 g x c d a b = jD2 g x d c a b := by
  simp only [jD2, d2Mat, Matrix.of_apply]
  exact pd_comm (h.smooth a b) c d

theorem d2_symm (h : MetricC2 g gi x) (c d a b : Fin 3) :
    jD2 g x c d a b = jD2 g x c d b a := by
  simp only [jD2, d2Mat, Matrix.of_apply]
  refine pd_congr ?_ c
  filter_upwards [h.symm.eventually_nhds] with y hy
  exact pd_congr (hy.mono fun z hz => symm_apply_of_transpose hz a b) d

end MetricC2

theorem christoffel_eq_chrG (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (y : E3) (k i j : Fin 3) :
    christoffel g gi k i j y = chrG (jH gi y) (jD g y) k i j := by
  simp [christoffel, chrAt, chrG, jH, jD]

theorem neg_mul_mul_apply (H D : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 3) :
    (-(H * D * H)) k l = -∑ p, ∑ q, H k p * D p q * H q l := by
  simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `∂ₐ Γᵏᵢⱼ(x)` of a `C²` metric field is the jet expression `dchrG`. -/
theorem pd_christoffel_eq (h : MetricC2 g gi x) (a k i j : Fin 3) :
    pd a (christoffel g gi k i j) x = dchrG (jH gi x) (jD g x) (jD2 g x) a k i j := by
  have hN := h.metricNear
  have hd := h.diff_pd
  have hS : ∀ l, DifferentiableAt ℝ (fun y => pd i (fun z => g z l j) y + pd j (fun z => g z l i) y -
      pd l (fun z => g z i j) y) x := fun l => ((hd i l j).fun_add (hd j l i)).fun_sub (hd l i j)
  have hT : ∀ l, DifferentiableAt ℝ (fun y => gi y k l * (pd i (fun z => g z l j) y +
      pd j (fun z => g z l i) y - pd l (fun z => g z i j) y)) x := fun l =>
    (hN.diffInv k l).fun_mul (hS l)
  rw [christoffel_eq, pd_const_mul (DifferentiableAt.fun_sum fun l _ => hT l), pd_sum _ fun l _ => hT l]
  simp only [dchrG, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_mul (hN.diffInv k l) (hS l), pd_sub ((hd i l j).fun_add (hd j l i)) (hd l i j),
    pd_add (hd i l j) (hd j l i)]
  have e : pd a (fun y => gi y k l) x = dMat gi a x k l := by simp only [dMat, Matrix.of_apply]
  rw [e, hN.dMat_inv, neg_mul_mul_apply]
  simp only [dInvG, jH, jD, jD2, dMat, d2Mat, Matrix.of_apply]

/-- **The coordinate Ricci tensor of a `C²` metric field is the jet Ricci tensor.** -/
theorem ricci_eq_ricG (h : MetricC2 g gi x) (l j : Fin 3) :
    ricci g gi l j x = ricG (jH gi x) (jD g x) (jD2 g x) l j := by
  simp only [ricci, riemann, pd_christoffel_eq h, christoffel_eq_chrG, ricG]

/-- **The lowered harmonic vector** `H_d = g_dc Hᶜ`. -/
theorem harmLow_eq {y : E3} (hinv : g y * gi y = 1) (hN : MetricNear g gi y) (d : Fin 3) :
    harmLow g gi d y = ∑ c, g y d c * harmUp g gi c y := by
  have hGI : ∀ d l, ∑ c, g y d c * gi y c l = if d = l then 1 else 0 := fun d l => by
    rw [← Matrix.mul_apply, hinv, Matrix.one_apply]
  have hiS : ∀ a b, gi y a b = gi y b a := fun a b => symm_apply_of_transpose hN.inv_symm a b
  have hdS : ∀ c a b, pd c (fun z => g z a b) y = pd c (fun z => g z b a) y := fun c a b => by
    have := symm_apply_of_transpose (hN.dMat_symm c) a b
    simpa [dMat] using this
  have contract : ∀ X : Fin 3 → ℝ, ∑ c, g y d c * ∑ l, gi y c l * X l = X d := fun X => by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hGI]
    simp
  have sw : ∀ c, harmUp g gi c y = ∑ l, gi y c l * (∑ a, ∑ b, gi y a b *
      ((1 / 2) * (pd a (fun z => g z l b) y + pd b (fun z => g z l a) y -
        pd l (fun z => g z a b) y))) := fun c => by
    simp only [harmUp, christoffel, chrAt, dMat, Matrix.of_apply, Fin.sum_univ_three]
    ring
  simp only [sw, contract]
  have hd' : ∀ a b, pd a (fun z => g z d b) y = pd a (fun z => g z b d) y := fun a b => hdS a d b
  simp only [harmLow, hd', Fin.sum_univ_three]
  rw [hiS 1 0, hiS 2 0, hiS 2 1]
  ring

/-- `∂ₖ H_d(x)` of a `C²` metric field is the jet expression `dHarmG`. -/
theorem pd_harmLow_eq (h : MetricC2 g gi x) (k d : Fin 3) :
    pd k (harmLow g gi d) x = dHarmG (jH gi x) (jD g x) (jD2 g x) k d := by
  have hN := h.metricNear
  have hd := h.diff_pd
  have hS : ∀ p q, DifferentiableAt ℝ (fun y => pd p (fun z => g z q d) y -
      (1 / 2) * pd d (fun z => g z p q) y) x := fun p q =>
    (hd p q d).fun_sub ((hd d p q).const_mul _)
  have hT : ∀ p q, DifferentiableAt ℝ (fun y => gi y p q * (pd p (fun z => g z q d) y -
      (1 / 2) * pd d (fun z => g z p q) y)) x := fun p q => (hN.diffInv p q).fun_mul (hS p q)
  rw [show harmLow g gi d = fun y => ∑ p, ∑ q, gi y p q * (pd p (fun z => g z q d) y -
      (1 / 2) * pd d (fun z => g z p q) y) from rfl,
    pd_sum _ fun p _ => DifferentiableAt.fun_sum fun q _ => hT p q]
  simp only [dHarmG, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pd_sum _ fun q _ => hT p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pd_mul (hN.diffInv p q) (hS p q), pd_sub (hd p q d) ((hd d p q).const_mul _),
    pd_const_mul (hd d p q)]
  have e : pd k (fun y => gi y p q) x = dMat gi k x p q := by simp only [dMat, Matrix.of_apply]
  rw [e, hN.dMat_inv, neg_mul_mul_apply]
  simp only [dInvG, jH, jD, jD2, dMat, d2Mat, Matrix.of_apply]

/-- **The coordinate DeTurck identity**: for a `C²` metric field,
`2 Ric_ij + ι^{ab}∂_a∂_b g_ij = Q_ij(ι, ∂g) + ∂ᵢ H_j + ∂ⱼ H_i`. -/
theorem ricci_deturck_eq (h : MetricC2 g gi x) (i j : Fin 3) :
    2 * ricci g gi i j x + ∑ a, ∑ b, gi x a b * pd a (pd b fun y => g y i j) x =
      QG (jH gi x) (jD g x) i j + pd i (harmLow g gi j) x + pd j (harmLow g gi i) x := by
  rw [ricci_eq_ricG h, pd_harmLow_eq h, pd_harmLow_eq h]
  exact deturck_jet (jH gi x) (jD g x) (jD2 g x) h.inv_symm' h.d2_comm h.d2_symm i j

/-- **The harmonic-coordinate Ricci identity**: on an open set where the coordinates are harmonic,
`2 Ric_ij + ι^{ab}∂_a∂_b g_ij = Q_ij(ι, ∂g)` with the explicit polynomial `QG`. -/
theorem ricci_harmonic_coords_eq' {U : Set E3} (hU : IsOpen U) (hH : IsHarmonicCoords g gi U)
    (hinv : ∀ y ∈ U, g y * gi y = 1) (hsymm : ∀ y ∈ U, (g y)ᵀ = g y)
    (hdiff : ∀ y ∈ U, ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y ∧
      DifferentiableAt ℝ (fun z => gi z a b) y)
    (hx : x ∈ U) (h : MetricC2 g gi x) (i j : Fin 3) :
    2 * ricci g gi i j x + ∑ a, ∑ b, gi x a b * pd a (pd b fun y => g y i j) x =
      QG (jH gi x) (jD g x) i j := by
  have hz : ∀ d, harmLow g gi d =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun d => by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hNy : MetricNear g gi y :=
      ⟨fun a b => (hdiff y hy a b).1, fun a b => (hdiff y hy a b).2,
        Filter.eventually_of_mem (hU.mem_nhds hy) hinv,
        Filter.eventually_of_mem (hU.mem_nhds hy) hsymm⟩
    rw [harmLow_eq (hinv y hy) hNy]
    simp [hH y hy]
  rw [ricci_deturck_eq h, pd_eventually_const (hz j), pd_eventually_const (hz i)]
  ring

end Chart

/-! ### The explicit polynomial `QExact` -/

section Polynomial

open Elliptic

/-- The atom `ι_ab` of `QIdx`. -/
noncomputable def qI (a b : Fin 3) : MvPolynomial Elliptic.QIdx ℝ := X (Sum.inr (Sum.inl (a, b)))

/-- The atom `∂_c γ_ab` of `QIdx`. -/
noncomputable def qD (c a b : Fin 3) : MvPolynomial Elliptic.QIdx ℝ := X (Sum.inr (Sum.inr (a, b, c)))

/-- **The exact harmonic-coordinate Ricci polynomial** `Q_ij(γ, ι, ∂γ)` (it does not depend on the
atoms `γ`): `2 Ric_ij + ι^{ab}∂_a∂_b γ_ij = Q_ij` in harmonic coordinates. -/
noncomputable def QExact (i j : Fin 3) : MvPolynomial Elliptic.QIdx ℝ := QG qI qD i j

theorem eval_QExact (φ : Elliptic.QIdx → ℝ) (i j : Fin 3) :
    eval φ (QExact i j) =
      QG (fun a b => φ (Sum.inr (Sum.inl (a, b)))) (fun c a b => φ (Sum.inr (Sum.inr (a, b, c))))
        i j := by
  rw [← aeval_eq_eval, QExact, map_QG]
  simp [qI, qD]

/-- `ricciLower QExact` is the jet polynomial `QG` of `(ι, ∂γ)`. -/
theorem ricciLower_QExact (γ ι : Fin 3 → Fin 3 → R3 → ℝ) (i j : Fin 3) (x : R3) :
    ricciLower QExact γ ι i j x = QG (fun a b => ι a b x) (fun c a b => dd c (γ a b) x) i j := by
  rw [ricciLower, eval_QExact]
  rfl

/-- `QExact` is quadratic: it vanishes on jets with `∂γ = 0`. -/
theorem QG_zero_dG (H : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : QG H (fun _ _ _ => 0) i j = 0 := by
  simp [QG, ricG, dchrG, dInvG, chrG, dHarmG]

end Polynomial

/-! ### The literal stationary vacuum system in harmonic coordinates -/

section Literal

/-- **The literal stationary vacuum Einstein–Ernst system in harmonic coordinates** on an open set
`U` of the coordinate chart, for the conformal orbit metric `g` with inverse field `gi` and the Ernst
map `Y = (Z_M, Z_J, χ)` into the hyperboloid `⟨Y, Y⟩_{2,1} = -¼`: the coordinate Ricci tensor
`Ric_g = 2 ⟨dY, dY⟩_{2,1}`, the covariant Laplacian `Δ_g Y = 2 λ Y` with `λ = tr_g T`, and the
harmonic gauge `ι^{ab} Γᶜ_ab = 0`. -/
structure LiteralEinsteinErnst (U : Set E3) (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (Y : E3 → E3) :
    Prop where
  isOpen : IsOpen U
  smooth_g : ∀ a b, ContDiffOn ℝ ∞ (fun y => g y a b) U
  smooth_gi : ∀ a b, ContDiffOn ℝ ∞ (fun y => gi y a b) U
  smooth_Y : ContDiffOn ℝ ∞ Y U
  inv : ∀ y ∈ U, g y * gi y = 1
  symm : ∀ y ∈ U, (g y)ᵀ = g y
  harmonic : IsHarmonicCoords g gi U
  ricci_eq : ∀ y ∈ U, ∀ i j, ricci g gi i j y = stressT minkowski21L Y i j y
  ernst : ∀ y ∈ U, covLap g gi Y y = (2 * curvedTrace gi minkowski21L Y y) • Y y
  hyperboloid : ∀ y ∈ U, minkowski21L (Y y) (Y y) = -1 / 4

variable {U : Set E3} {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ} {Y : E3 → E3}

theorem pd_apply_comp {V : E3 → E3} {y : E3} (hV : DifferentiableAt ℝ V y) (k c : Fin 3) :
    pd k (fun z => V z c) y = pd k V y c := by
  have h := (ContinuousLinearMap.proj c : E3 →L[ℝ] ℝ).hasFDerivAt.comp y hV.hasFDerivAt
  rw [show (fun z => V z c) = (ContinuousLinearMap.proj c : E3 →L[ℝ] ℝ) ∘ V from rfl,
    pd_of_hasFDerivAt h, pd]
  rfl

/-- The covariant Laplacian of a coordinate function: `Δ_g xᶜ = -Hᶜ`. -/
theorem covLap_coord (g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3) (y : E3) :
    covLap g gi (fun w : E3 => w c) y = -harmUp g gi c y := by
  have h1 : ∀ k z, pd k (fun w : E3 => w c) z = if c = k then 1 else 0 := fun k z => pd_coord k c z
  have h2 : ∀ i j, pd i (pd j fun w : E3 => w c) y = 0 := fun i j => by
    rw [show pd j (fun w : E3 => w c) = fun _ => if c = j then (1 : ℝ) else 0 from funext (h1 j)]
    exact pd_const_fun _ i y
  simp only [covLap, covLapAt, covHessAt, h1, h2, smul_eq_mul, harmUp, christoffel]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    zero_sub, mul_neg, Finset.sum_neg_distrib]

/-- In harmonic coordinates the covariant Laplacian is `ι^{ab} ∂_a ∂_b`. -/
theorem covLap_harmonic_eq {f : E3 → ℝ} {y : E3} (hH : ∀ c, harmUp g gi c y = 0) :
    covLap g gi f y = ∑ a, ∑ b, gi y a b * pd a (pd b f) y := by
  have e : covLap g gi f y = ∑ a, ∑ b, gi y a b * pd a (pd b f) y -
      ∑ a, ∑ b, gi y a b * ∑ k, christoffel g gi k a b y * pd k f y := by
    simp only [covLap, covLapAt, covHessAt, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rfl
  have key : ∑ a, ∑ b, gi y a b * ∑ k, christoffel g gi k a b y * pd k f y =
      ∑ k, harmUp g gi k y * pd k f y := by
    simp only [harmUp, Fin.sum_univ_three]
    ring
  rw [e, key]
  simp [hH]

namespace LiteralEinsteinErnst

theorem mem_nhds (hL : LiteralEinsteinErnst U g gi Y) {y : E3} (hy : y ∈ U) : U ∈ 𝓝 y :=
  hL.isOpen.mem_nhds hy

theorem contDiffAt_g (hL : LiteralEinsteinErnst U g gi Y) {y : E3} (hy : y ∈ U) (a b : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => g z a b) y :=
  (hL.smooth_g a b).contDiffAt (hL.mem_nhds hy)

theorem contDiffAt_gi (hL : LiteralEinsteinErnst U g gi Y) {y : E3} (hy : y ∈ U) (a b : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => gi z a b) y :=
  (hL.smooth_gi a b).contDiffAt (hL.mem_nhds hy)

theorem contDiffAt_Y (hL : LiteralEinsteinErnst U g gi Y) {y : E3} (hy : y ∈ U) :
    ContDiffAt ℝ ∞ Y y :=
  hL.smooth_Y.contDiffAt (hL.mem_nhds hy)

theorem metricC3 (hL : LiteralEinsteinErnst U g gi Y) {y : E3} (hy : y ∈ U) : MetricC3 g gi y where
  smooth a b := (hL.contDiffAt_g hy a b).of_le (by norm_num)
  smoothInv a b := (hL.contDiffAt_gi hy a b).of_le (by norm_num)
  inv := Filter.eventually_of_mem (hL.mem_nhds hy) hL.inv
  symm := Filter.eventually_of_mem (hL.mem_nhds hy) hL.symm

theorem metricC2 (hL : LiteralEinsteinErnst U g gi Y) {y : E3} (hy : y ∈ U) : MetricC2 g gi y where
  smooth a b := (hL.contDiffAt_g hy a b).of_le (by norm_num)
  diffInv a b := (hL.contDiffAt_gi hy a b).differentiableAt (by norm_num)
  inv := Filter.eventually_of_mem (hL.mem_nhds hy) hL.inv
  symm := Filter.eventually_of_mem (hL.mem_nhds hy) hL.symm

/-- **The literal Ricci equation in harmonic coordinates** with the exact polynomial:
`ι^{ab}∂_a∂_b g_ij = Q_ij(ι, ∂g) - 2 T_ij`. -/
theorem harmonic_ricci (hL : LiteralEinsteinErnst U g gi Y) {y : E3} (hy : y ∈ U) (i j : Fin 3) :
    ∑ a, ∑ b, gi y a b * pd a (pd b fun z => g z i j) y =
      QG (jH gi y) (jD g y) i j - 2 * stressT minkowski21L Y i j y := by
  have h := ricci_harmonic_coords_eq' hL.isOpen hL.harmonic hL.inv hL.symm
    (fun z hz a b => ⟨(hL.contDiffAt_g hz a b).differentiableAt (by norm_num),
      (hL.contDiffAt_gi hz a b).differentiableAt (by norm_num)⟩) hy (hL.metricC2 hy) i j
  rw [hL.ricci_eq y hy] at h
  linarith

end LiteralEinsteinErnst

/-- **The exact harmonic-coordinate Ricci identity** (`-2 Ric = ι^{ab}∂_a∂_b γ + Q^{harm}`,
`Q^{harm} = -QExact`): for a `C²` metric field in harmonic coordinates on an open set. -/
theorem ricci_harmonic_coords_eq {U : Set E3} (hU : IsOpen U) (hH : IsHarmonicCoords g gi U)
    (hinv : ∀ y ∈ U, g y * gi y = 1) (hsymm : ∀ y ∈ U, (g y)ᵀ = g y)
    (hC2 : ∀ y ∈ U, MetricC2 g gi y) {x : E3} (hx : x ∈ U) (i j : Fin 3) :
    -2 * ricci g gi i j x = ∑ a, ∑ b, gi x a b * pd a (pd b fun y => g y i j) x -
      MvPolynomial.eval (fun t => Sum.elim (fun p => g x p.1 p.2)
        (Sum.elim (fun p => gi x p.1 p.2) fun t => dMat g t.2.2 x t.1 t.2.1) t)
        (QExact i j) := by
  have h := ricci_harmonic_coords_eq' hU hH hinv hsymm
    (fun y hy a b => ⟨(hC2 y hy).metricNear.diff a b, (hC2 y hy).diffInv a b⟩) hx (hC2 x hx) i j
  rw [eval_QExact]
  simp only [Sum.elim_inr, Sum.elim_inl]
  change -2 * ricci g gi i j x = _ - QG (jH gi x) (jD g x) i j
  linarith

end Literal

/-! ### From the literal system to `EinsteinErnstHarmonic QExact` -/

section Bridge

open Elliptic

variable {U : Set E3} {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ} {Y : E3 → E3}

/-- A matrix field of the coordinate chart, read on `R3`. -/
noncomputable def matR (g : E3 → Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → Fin 3 → R3 → ℝ :=
  fun a b x => g (eqv x) a b

/-- A vector field of the coordinate chart, read on `R3` by components. -/
noncomputable def vecR (Y : E3 → E3) : Fin 3 → R3 → ℝ := fun c x => Y (eqv x) c

theorem dd_matR (g : E3 → Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3) :
    dd c (matR g a b) = fun x => pd c (fun y => g y a b) (eqv x) :=
  dd_comp_eqv (fun y => g y a b) c

theorem dd_dd_matR (g : E3 → Matrix (Fin 3) (Fin 3) ℝ) (a b c d : Fin 3) :
    dd c (dd d (matR g a b)) = fun x => pd c (pd d fun y => g y a b) (eqv x) := by
  rw [dd_matR]
  exact dd_comp_eqv (pd d fun y => g y a b) c

theorem dd_vecR (Y : E3 → E3) (c k : Fin 3) :
    dd k (vecR Y c) = fun x => pd k (fun y => Y y c) (eqv x) :=
  dd_comp_eqv (fun y => Y y c) k

theorem dd_dd_vecR (Y : E3 → E3) (c k l : Fin 3) :
    dd k (dd l (vecR Y c)) = fun x => pd k (pd l fun y => Y y c) (eqv x) := by
  rw [dd_vecR]
  exact dd_comp_eqv (pd l fun y => Y y c) k

theorem hansenT_vecR {y : E3} (hY : DifferentiableAt ℝ Y y) (i j : Fin 3) (x : R3)
    (hx : eqv x = y) : hansenT (vecR Y) i j x = stressT minkowski21L Y i j y := by
  simp only [hansenT, dd_vecR, hx, pd_apply_comp hY, stressT, minkowski21L_apply, minkowski21]

theorem eqv_symm_apply_eqv (x : R3) : eqv.symm (eqv x) = x := eqv.symm_apply_apply x

/-- **The literal system implies the polynomial system with the exact `Q`.** -/
theorem einsteinErnstHarmonic_of_literal (hL : LiteralEinsteinErnst U g gi Y) :
    EinsteinErnstHarmonic QExact (eqv ⁻¹' U) (matR g) (matR gi) (vecR Y) where
  smooth_γ a b := (hL.smooth_g a b).comp_continuousLinearMap (eqv : R3 →L[ℝ] E3)
  smooth_ι a b := (hL.smooth_gi a b).comp_continuousLinearMap (eqv : R3 →L[ℝ] E3)
  smooth_Y c := (((ContinuousLinearMap.proj c : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
    hL.smooth_Y).comp_continuousLinearMap (eqv : R3 →L[ℝ] E3))
  inv_right x hx a c := by
    have h := congrFun (congrFun (hL.inv _ hx) a) c
    simpa [Matrix.mul_apply, Matrix.one_apply, kd, matR] using h
  inv_left x hx a c := by
    have h0 : gi (eqv x) * g (eqv x) = 1 := mul_eq_one_comm.mp (hL.inv _ hx)
    have h := congrFun (congrFun h0 a) c
    simpa [Matrix.mul_apply, Matrix.one_apply, kd, matR] using h
  ricci x hx i j := by
    have hY : DifferentiableAt ℝ Y (eqv x) := (hL.contDiffAt_Y hx).differentiableAt (by norm_num)
    rw [ricciLower_QExact, hansenT_vecR hY i j x rfl]
    have h := hL.harmonic_ricci hx i j
    simp only [opA, dd_dd_matR]
    simp only [dd_matR]
    exact h
  hansen x hx c := by
    have hYc : ContDiffAt ℝ 2 Y (eqv x) := (hL.contDiffAt_Y hx).of_le (by norm_num)
    have hY : DifferentiableAt ℝ Y (eqv x) := hYc.differentiableAt (by norm_num)
    have hE := congrFun (hL.ernst _ hx) c
    have hcl : covLap g gi (fun y => Y y c) (eqv x) = covLap g gi Y (eqv x) c :=
      covLap_clm_comp g gi (ContinuousLinearMap.proj c : E3 →L[ℝ] ℝ) hYc
    rw [← hcl] at hE
    simp only [Pi.smul_apply, smul_eq_mul] at hE
    rw [covLap_harmonic_eq (hL.harmonic _ hx)] at hE
    simp only [opA, dd_dd_vecR, matR, vecR]
    rw [hE]
    congr 2
    simp only [hansenLam, curvedTrace, hansenT_vecR hY _ _ x rfl, matR]

end Bridge

/-! ### Affine covariance of the literal system -/

section Affine

variable {U : Set E3} {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ} {Y : E3 → E3}

/-- The covariant Laplacian of a function with constant gradient `v`: `Δ_g F = -vₖ Hᵏ`. -/
theorem covLap_of_pd_const {F : E3 → ℝ} {v : Fin 3 → ℝ} (hF : ∀ w k, pd k F w = v k) (y : E3) :
    covLap g gi F y = -∑ k, v k * harmUp g gi k y := by
  have h2 : ∀ i j, pd i (pd j F) y = 0 := fun i j => by
    rw [show pd j F = fun _ => v j from funext fun w => hF w j]
    exact pd_const_fun _ i y
  simp only [covLap, covLapAt, covHessAt, smul_eq_mul, h2, hF, harmUp, christoffel]
  simp only [Fin.sum_univ_three]
  ring

theorem matrix_inv_mul_cancel {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det)
    {G Gi : Matrix (Fin 3) (Fin 3) ℝ} (h : G * Gi = 1) :
    Aᵀ * G * A * (A⁻¹ * Gi * A⁻¹ᵀ) = 1 := by
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have h2 : Aᵀ * A⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA, Matrix.transpose_one]
  calc Aᵀ * G * A * (A⁻¹ * Gi * A⁻¹ᵀ) = Aᵀ * G * (A * A⁻¹) * Gi * A⁻¹ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Aᵀ * A⁻¹ᵀ := by rw [h1, Matrix.mul_one, Matrix.mul_assoc Aᵀ G Gi, h, Matrix.mul_one]
    _ = 1 := h2

/-- The coordinate map `Ψ y = A⁻¹ (y - p)` inverting `affMap p A`. -/
noncomputable def affInv (p : E3) (A : Matrix (Fin 3) (Fin 3) ℝ) (y : E3) : E3 := A⁻¹ *ᵥ (y - p)

theorem affInv_affMap {p : E3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) (z : E3) :
    affInv p A (affMap p A z) = z := by
  simp [affInv, affMap, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA]

theorem affMap_affInv {p : E3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) (y : E3) :
    affMap p A (affInv p A y) = y := by
  simp [affInv, affMap, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA]

theorem pd_affInv_coord (p : E3) (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3) (w : E3) (k : Fin 3) :
    pd k (fun y => affInv p A y c) w = A⁻¹ c k := by
  have e : (fun y => affInv p A y c) = fun y => ∑ j, A⁻¹ c j * (y j - p j) := by
    funext y
    simp [affInv, Matrix.mulVec, dotProduct]
  have hd : ∀ j, DifferentiableAt ℝ (fun y : E3 => A⁻¹ c j * (y j - p j)) w := fun j => by
    fun_prop
  rw [e, pd_sum _ fun j _ => hd j]
  have hj : ∀ j, pd k (fun y : E3 => A⁻¹ c j * (y j - p j)) w = A⁻¹ c j * if j = k then 1 else 0 :=
    fun j => by
      rw [pd_const_mul (by fun_prop), pd_sub (differentiableAt_coord j w)
        (differentiableAt_const _), pd_coord, pd_const_fun]
      simp
  simp [hj]

theorem analyticAt_affInv (p : E3) (A : Matrix (Fin 3) (Fin 3) ℝ) (y : E3) :
    AnalyticAt ℝ (affInv p A) y := by
  have e : affInv p A = fun y => (Matrix.toLin' A⁻¹).toContinuousLinearMap (y - p) := by
    funext y; simp [affInv, Matrix.toLin'_apply]
  rw [e]
  exact ((Matrix.toLin' A⁻¹).toContinuousLinearMap.analyticAt _).comp
    (analyticAt_id.sub analyticAt_const)

/-- **The harmonic vector under an affine change of coordinates**:
`H'ᶜ(z) = (A⁻¹)ᶜₖ Hᵏ(p + Az)`. -/
theorem harmUp_pull_affMap (p : E3) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) {z : E3}
    (hN : MetricNear g gi (affMap p A z))
    (hinv : (A⁻¹ * gi (affMap p A z) * A⁻¹ᵀ) * pullMetric (affMap p A) g z = 1) (c : Fin 3) :
    harmUp (fun w => Aᵀ * g (affMap p A w) * A) (fun w => A⁻¹ * gi (affMap p A w) * A⁻¹ᵀ) c z =
      ∑ k, A⁻¹ c k * harmUp g gi k (affMap p A z) := by
  have hcoord : (fun w : E3 => w c) = fun w => affInv p A (affMap p A w) c := by
    funext w; rw [affInv_affMap hA]
  have hF2 : ContDiffAt ℝ 2 (fun y => affInv p A y c) (affMap p A z) :=
    (((ContinuousLinearMap.proj c : E3 →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_affInv p A (affMap p A z))).contDiffAt
  rw [← neg_neg (harmUp _ _ c z), ← covLap_coord, hcoord, ← pullMetric_affMap p A,
    covLap_pull (Y := fun y => affInv p A y c) hN
      (contDiff_affMap (k := 2) p A).contDiffAt hF2 hinv,
    covLap_of_pd_const (fun w k => pd_affInv_coord p A c w k)]
  simp

namespace LiteralEinsteinErnst

variable (p : E3) {A : Matrix (Fin 3) (Fin 3) ℝ}

theorem smooth_pull_g (hL : LiteralEinsteinErnst U g gi Y) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => (Aᵀ * g (affMap p A z) * A) a b) (affMap p A ⁻¹' U) := by
  have hc : ∀ i j, ContDiffOn ℝ ∞ (fun z => g (affMap p A z) i j) (affMap p A ⁻¹' U) :=
    fun i j => (hL.smooth_g i j).comp (contDiff_affMap p A).contDiffOn (Set.mapsTo_preimage _ _)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffOn.sum fun j _ => (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hc i j)).mul
    contDiffOn_const

theorem smooth_pull_gi (hL : LiteralEinsteinErnst U g gi Y) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => (A⁻¹ * gi (affMap p A z) * A⁻¹ᵀ) a b) (affMap p A ⁻¹' U) := by
  have hc : ∀ i j, ContDiffOn ℝ ∞ (fun z => gi (affMap p A z) i j) (affMap p A ⁻¹' U) :=
    fun i j => (hL.smooth_gi i j).comp (contDiff_affMap p A).contDiffOn (Set.mapsTo_preimage _ _)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffOn.sum fun j _ => (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hc i j)).mul
    contDiffOn_const

/-- **Affine covariance of the literal system**: pulling back by `z ↦ p + A z` (`A` invertible)
gives a solution with metric `Aᵀ g(p + Az) A`, inverse `A⁻¹ gi(p + Az) A⁻ᵀ` and Ernst map
`Y(p + Az)`, still in harmonic coordinates. -/
theorem pull_affMap (hL : LiteralEinsteinErnst U g gi Y) (hA : IsUnit A.det) :
    LiteralEinsteinErnst (affMap p A ⁻¹' U) (fun z => Aᵀ * g (affMap p A z) * A)
      (fun z => A⁻¹ * gi (affMap p A z) * A⁻¹ᵀ) (fun z => Y (affMap p A z)) := by
  set Φ := affMap p A with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := contDiff_affMap p A
  have hO : IsOpen (Φ ⁻¹' U) := hL.isOpen.preimage hΦc.continuous
  have hpm : pullMetric Φ g = fun z => Aᵀ * g (Φ z) * A := pullMetric_affMap p A
  have hjac : ∀ z, jacMat Φ z = A := jacMat_affMap p A
  have hinv : ∀ z ∈ Φ ⁻¹' U, (Aᵀ * g (Φ z) * A) * (A⁻¹ * gi (Φ z) * A⁻¹ᵀ) = 1 := fun z hz =>
    matrix_inv_mul_cancel hA (hL.inv _ hz)
  have hinv' : ∀ z ∈ Φ ⁻¹' U, (A⁻¹ * gi (Φ z) * A⁻¹ᵀ) * pullMetric Φ g z = 1 := fun z hz => by
    rw [hpm]; exact mul_eq_one_comm.mp (hinv z hz)
  have hgi' : ∀ z ∈ Φ ⁻¹' U, ∀ a b, DifferentiableAt ℝ (fun w => (A⁻¹ * gi (Φ w) * A⁻¹ᵀ) a b) z :=
    fun z hz a b => ((smooth_pull_gi p hL a b).contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by norm_num)
  have hΦd : ∀ z, DifferentiableAt ℝ Φ z := fun z => (hΦc.differentiable (by norm_num)) z
  refine ⟨hO, smooth_pull_g p hL, smooth_pull_gi p hL,
    hL.smooth_Y.comp hΦc.contDiffOn (Set.mapsTo_preimage _ _), hinv, fun z hz => ?_,
    fun z hz c => ?_, fun z hz i j => ?_, fun z hz => ?_, fun z hz => hL.hyperboloid _ hz⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hL.symm _ hz,
      Matrix.mul_assoc]
  · -- harmonic coordinates are preserved
    have hcoord : (fun w : E3 => w c) = fun w => affInv p A (Φ w) c := by
      funext w; rw [affInv_affMap hA]
    have hF2 : ContDiffAt ℝ 2 (fun y => affInv p A y c) (Φ z) :=
      (((ContinuousLinearMap.proj c : E3 →L[ℝ] ℝ).analyticAt _).comp
        (analyticAt_affInv p A (Φ z))).contDiffAt
    rw [← neg_neg (harmUp _ _ c z), ← covLap_coord, hcoord, ← hpm,
      covLap_pull (Y := fun y => affInv p A y c) (hL.metricC3 hz).metricNear
        (hΦc.contDiffAt.of_le (by norm_num)) hF2 (hinv' z hz),
      covLap_of_pd_const (fun w k => pd_affInv_coord p A c w k)]
    simp [hL.harmonic _ hz]
  · rw [← hpm, ricci_pull (hL.metricC3 hz) (hΦc.contDiffAt.of_le (by norm_num)) (fun a b => hgi' z hz a b)
      (Filter.eventually_of_mem (hO.mem_nhds hz) hinv') i j,
      stressT_pull minkowski21L ((hL.contDiffAt_Y hz).differentiableAt (by norm_num)) (hΦd z)]
    simp only [hjac, hL.ricci_eq _ hz]
  · have hY2 : ContDiffAt ℝ 2 Y (Φ z) := (hL.contDiffAt_Y hz).of_le (by norm_num)
    rw [← hpm, covLap_pull (hL.metricC3 hz).metricNear (hΦc.contDiffAt.of_le (by norm_num)) hY2
      (hinv' z hz), curvedTrace_pull minkowski21L (hL.metricC3 hz).metricNear (hinv' z hz)
      (hY2.differentiableAt (by norm_num)) (hΦd z)]
    exact hL.ernst _ hz

end LiteralEinsteinErnst

end Affine

/-! ### Unconditional Müller zum Hagen analyticity -/

section Analytic

open Elliptic

variable {U : Set E3} {g gi : E3 → Matrix (Fin 3) (Fin 3) ℝ} {Y : E3 → E3}

/-- **Normalization of a positive definite matrix**: `Aᵀ G A = I` for some invertible `A`
(`A = U D^{-1/2}` from the spectral theorem). -/
theorem exists_normalizing {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsUnit A.det ∧ Aᵀ * G * A = 1 := by
  set Uu := hG.1.eigenvectorUnitary
  set U : Matrix (Fin 3) (Fin 3) ℝ := (Uu : Matrix (Fin 3) (Fin 3) ℝ) with hU
  set ev := hG.1.eigenvalues
  have hpos : ∀ i, 0 < ev i := hG.eigenvalues_pos
  have hD : Uᵀ * G * U = Matrix.diagonal ev := by
    have h := hG.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [hU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  set S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i => (√(ev i))⁻¹ with hS
  have hSS : S * Matrix.diagonal ev * S = 1 := by
    rw [hS, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have h1 := Real.sq_sqrt (hpos i).le
    have h2 : 0 < √(ev i) := Real.sqrt_pos.mpr (hpos i)
    field_simp
    nlinarith
  have hA : (U * S)ᵀ * G * (U * S) = 1 := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc S * Uᵀ * G * (U * S) = S * (Uᵀ * G * U) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD, hSS]
  refine ⟨U * S, ?_, hA⟩
  have hdet := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  exact (Ne.isUnit fun h0 => by rw [h0] at hdet; simp at hdet)

/-- **Analyticity at a normalized point**: if `g(0) = I`, the literal solution is real-analytic at
`0`, by `EinsteinErnstHarmonic QExact` and `muller_zum_hagen_einstein_ernst`. -/
theorem LiteralEinsteinErnst.analyticAt_of_normal (hL : LiteralEinsteinErnst U g gi Y)
    (h0 : (0 : E3) ∈ U) (hg0 : g 0 = 1) :
    (∀ a b, AnalyticAt ℝ (fun y => g y a b) 0) ∧ (∀ a b, AnalyticAt ℝ (fun y => gi y a b) 0) ∧
      AnalyticAt ℝ Y 0 := by
  have hEE := einsteinErnstHarmonic_of_literal hL
  have hU' : IsOpen (eqv ⁻¹' U) := hL.isOpen.preimage eqv.continuous
  have h0' : (0 : R3) ∈ eqv ⁻¹' U := by simpa using h0
  have hγ0 : ∀ i j, matR g i j 0 = kd i j := fun i j => by
    simp [matR, hg0, Matrix.one_apply, kd]
  obtain ⟨hA1, hA2, hA3⟩ := muller_zum_hagen_einstein_ernst hU' h0' hEE hγ0
  have tr : ∀ {f : R3 → ℝ}, AnalyticAt ℝ f 0 → AnalyticAt ℝ (f ∘ eqv.symm) 0 := fun hf =>
    hf.comp_of_eq ((eqv.symm : E3 →L[ℝ] R3).analyticAt 0) (by simp)
  have back : ∀ (F : E3 → ℝ), (F ∘ eqv) ∘ eqv.symm = F := fun F => by
    funext y; simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun a b => ?_, fun a b => ?_, ?_⟩
  · have := tr (hA1 a b); rwa [show matR g a b = (fun y => g y a b) ∘ eqv from rfl, back] at this
  · have := tr (hA2 a b); rwa [show matR gi a b = (fun y => gi y a b) ∘ eqv from rfl, back] at this
  · refine analyticAt_pi_iff.mpr fun c => ?_
    have := tr (hA3 c); rwa [show vecR Y c = (fun y => Y y c) ∘ eqv from rfl, back] at this

theorem analyticAt_conj_entry {M : E3 → Matrix (Fin 3) (Fin 3) ℝ} {p : E3}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) p) (B C : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    AnalyticAt ℝ (fun y => (B * M y * C) a b) p := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun j _ => (Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (hM i j)).mul analyticAt_const

/-- **Unconditional Müller zum Hagen theorem.** Every smooth solution of the literal stationary
vacuum Einstein–Ernst system in harmonic coordinates with positive definite orbit metric is
real-analytic on its whole open domain: the metric, its inverse and the Ernst map. There is no
free polynomial: the lower-order Ricci part is the exact `QExact`. -/
theorem muller_zum_hagen_exact (hL : LiteralEinsteinErnst U g gi Y)
    (hpd : ∀ y ∈ U, (g y).PosDef) :
    (∀ a b, AnalyticOnNhd ℝ (fun y => g y a b) U) ∧
      (∀ a b, AnalyticOnNhd ℝ (fun y => gi y a b) U) ∧ AnalyticOnNhd ℝ Y U := by
  have key : ∀ p ∈ U, (∀ a b, AnalyticAt ℝ (fun y => g y a b) p) ∧
      (∀ a b, AnalyticAt ℝ (fun y => gi y a b) p) ∧ AnalyticAt ℝ Y p := by
    intro p hp
    obtain ⟨A, hA, hAG⟩ := exists_normalizing (hpd p hp)
    have hP := hL.pull_affMap p hA
    have h0 : (0 : E3) ∈ affMap p A ⁻¹' U := by simpa [affMap_zero] using hp
    obtain ⟨hg', hgi', hY'⟩ := hP.analyticAt_of_normal h0 (by rw [affMap_zero]; exact hAG)
    have hΨ := analyticAt_affInv p A p
    have hΨ0 : affInv p A p = 0 := by simp [affInv]
    have comp : ∀ {F : E3 → ℝ}, AnalyticAt ℝ F 0 → AnalyticAt ℝ (fun y => F (affInv p A y)) p :=
      fun hF => hF.comp_of_eq hΨ hΨ0
    have hAt : Aᵀ * A⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA, Matrix.transpose_one]
    have hA1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
    refine ⟨fun a b => ?_, fun a b => ?_, ?_⟩
    · have e : (fun y => g y a b) = fun y =>
          (A⁻¹ᵀ * (Aᵀ * g (affMap p A (affInv p A y)) * A) * A⁻¹) a b := by
        funext y
        rw [affMap_affInv hA]
        calc g y a b = ((A⁻¹ᵀ * Aᵀ) * g y * (A * A⁻¹)) a b := by
              rw [hA1, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hA, Matrix.transpose_one,
                Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e]
      exact analyticAt_conj_entry (M := fun y => Aᵀ * g (affMap p A (affInv p A y)) * A)
        (fun i j => comp (hg' i j)) _ _ a b
    · have e : (fun y => gi y a b) = fun y =>
          (A * (A⁻¹ * gi (affMap p A (affInv p A y)) * A⁻¹ᵀ) * Aᵀ) a b := by
        funext y
        rw [affMap_affInv hA]
        calc gi y a b = ((A * A⁻¹) * gi y * (A⁻¹ᵀ * Aᵀ)) a b := by
              rw [← Matrix.transpose_mul, hA1, Matrix.transpose_one, Matrix.one_mul,
                Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e]
      exact analyticAt_conj_entry (M := fun y => A⁻¹ * gi (affMap p A (affInv p A y)) * A⁻¹ᵀ)
        (fun i j => comp (hgi' i j)) _ _ a b
    · have e : Y = fun y => Y (affMap p A (affInv p A y)) := by
        funext y; rw [affMap_affInv hA]
      rw [e]
      exact hY'.comp_of_eq hΨ hΨ0
  exact ⟨fun a b p hp => (key p hp).1 a b, fun a b p hp => (key p hp).2.1 a b,
    fun p hp => (key p hp).2.2⟩

/-- **Literal stationary vacuum ends have moments of factorial class**: the rescaled STF Taylor
tensors at an interior point `0` of the Hansen potentials of a smooth literal solution are of
factorial class. -/
theorem factorialClass_of_literal (hL : LiteralEinsteinErnst U g gi Y)
    (hpd : ∀ y ∈ U, (g y).PosDef) (h0 : (0 : E3) ∈ U) {ρ : ℝ} (hρ : 0 < ρ)
    {M J : (n : ℕ) → Tensor n}
    (hM : ∀ n, stfProj n (taylorTensor n fun y => Y y 0) = ρ ^ (n + 1) • M n)
    (hJ : ∀ n, stfProj n (taylorTensor n fun y => Y y 1) = ρ ^ (n + 1) • J n) :
    FactorialClass M ∧ FactorialClass J := by
  have hY := (muller_zum_hagen_exact hL hpd).2.2 0 h0
  have hc : ∀ c, AnalyticAt ℝ (fun y => Y y c) 0 := fun c =>
    ((ContinuousLinearMap.proj c : E3 →L[ℝ] ℝ).analyticAt _).comp hY
  exact ⟨factorialClass_of_analyticAt (hc 0) hρ hM, factorialClass_of_analyticAt (hc 1) hρ hJ⟩

end Analytic

/-! ### Non-vacuity: Minkowski space -/

section Minkowski

open Elliptic

theorem christoffel_const_fun (M Mi : Matrix (Fin 3) (Fin 3) ℝ) (k i j : Fin 3) :
    christoffel (fun _ => M) (fun _ => Mi) k i j = fun _ => 0 := by
  funext y
  simp [christoffel, chrAt, dMat, pd_const_fun]

theorem pd_pd_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) (i j : Fin 3)
    (y : E3) : pd i (pd j fun _ : E3 => c) y = 0 := by
  rw [show (pd j fun _ : E3 => c) = fun _ => 0 from funext (pd_const_fun c j)]
  exact pd_const_fun _ i y

/-- **The literal system is satisfiable**: the flat orbit metric with the constant Ernst point
`(Z_M, Z_J, χ) = (0, 0, ½)` (Minkowski space), in the harmonic Cartesian coordinates. -/
theorem literal_minkowski_witness :
    LiteralEinsteinErnst Set.univ (fun _ => 1) (fun _ => 1) (fun _ => ![0, 0, 1 / 2]) where
  isOpen := isOpen_univ
  smooth_g _ _ := contDiffOn_const
  smooth_gi _ _ := contDiffOn_const
  smooth_Y := contDiffOn_const
  inv _ _ := Matrix.mul_one 1
  symm _ _ := Matrix.transpose_one
  harmonic y _ c := by simp [harmUp, christoffel_const_fun]
  ricci_eq y _ i j := by
    simp [ricci, riemann, christoffel_const_fun, pd_const_fun, stressT]
  ernst y _ := by
    simp [covLap, covLapAt, covHessAt, pd_pd_const, pd_const_fun, curvedTrace, stressT]
  hyperboloid _ _ := by simp [minkowski21]; norm_num

/-- **`EinsteinErnstHarmonic` with the exact polynomial is satisfiable**: `γ = ι = I` and
`(Z_M, Z_J, χ) = (0, 0, ½)`, with `Q = QExact` (no free parameter). -/
theorem exact_einstein_ernst_minkowski_witness :
    EinsteinErnstHarmonic QExact Set.univ (fun i j _ => kd i j) (fun i j _ => kd i j)
      (fun c _ => if c = 2 then 1 / 2 else 0) ∧ (∀ i j, (fun i j (_ : R3) => kd i j) i j 0 = kd i j) := by
  refine ⟨⟨fun i j => contDiffOn_const, fun i j => contDiffOn_const, fun c => contDiffOn_const,
    fun x _ a c => sum_kd_mul a (fun b => kd b c), fun x _ a c => sum_kd_mul a (fun b => kd b c),
    fun x _ i j => ?_, fun x _ c => ?_⟩, fun i j => rfl⟩
  · rw [ricciLower_QExact]
    simp only [dd_const]
    rw [QG_zero_dG]
    simp [opA, hansenT, dd_const]
  · simp [opA, hansenLam, hansenT, dd_const]

end Minkowski

/-! ### Radial calculus on the coordinate chart -/

section Radial

/-- The Euclidean radius `R = √(Σ yᵢ²)`. -/
noncomputable def rad (y : E3) : ℝ := √(sqR y)

theorem sqR_nonneg'' (y : E3) : 0 ≤ sqR y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)

theorem rad_sq (y : E3) : rad y ^ 2 = sqR y := Real.sq_sqrt (sqR_nonneg'' y)

theorem rad_pos {y : E3} (hy : 0 < sqR y) : 0 < rad y := Real.sqrt_pos.mpr hy

theorem hasFDerivAt_sqR (y : E3) : HasFDerivAt sqR (fderiv ℝ sqR y) y :=
  ((contDiff_sqR.differentiable (by simp)) y).hasFDerivAt

/-- `∂ₖ F(R) = F'(R) yₖ / R`, written as `∂ₖ F(R) = F̂(R) yₖ` when `F'(R) = F̂(R) R`. -/
theorem pd_rad_fun {F Fh : ℝ → ℝ} {y : E3} (hy : 0 < sqR y)
    (hF : HasDerivAt F (Fh (rad y) * rad y) (rad y)) (k : Fin 3) :
    pd k (fun z => F (rad z)) y = Fh (rad y) * y k := by
  have hr := rad_pos hy
  have hs : HasDerivAt (fun t => √t) (1 / (2 * √(sqR y))) (sqR y) := Real.hasDerivAt_sqrt hy.ne'
  have hR : HasFDerivAt rad ((1 / (2 * √(sqR y))) • fderiv ℝ sqR y) y :=
    hs.comp_hasFDerivAt y (hasFDerivAt_sqR y)
  have h := hF.comp_hasFDerivAt y hR
  rw [show (fun z => F (rad z)) = F ∘ rad from rfl, pd_of_hasFDerivAt h k]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hp : fderiv ℝ sqR y (Pi.single k 1) = 2 * y k := by rw [← pd, pd_sqR]
  rw [hp]
  change Fh (rad y) * rad y * (1 / (2 * rad y) * (2 * y k)) = Fh (rad y) * y k
  field_simp

theorem differentiableAt_rad_fun {F : ℝ → ℝ} {d : ℝ} {y : E3} (hy : 0 < sqR y)
    (hF : HasDerivAt F d (rad y)) : DifferentiableAt ℝ (fun z => F (rad z)) y := by
  have hs : HasDerivAt (fun t => √t) (1 / (2 * √(sqR y))) (sqR y) := Real.hasDerivAt_sqrt hy.ne'
  exact (hF.comp_hasFDerivAt y (hs.comp_hasFDerivAt y (hasFDerivAt_sqR y))).differentiableAt

theorem contDiffAt_rad {y : E3} (hy : 0 < sqR y) : ContDiffAt ℝ ∞ rad y :=
  (contDiff_sqR.contDiffAt.of_le le_top).sqrt hy.ne'

/-- The Kronecker delta as a real number. -/
def dl (a b : Fin 3) : ℝ := if a = b then 1 else 0

theorem pd_coord_dl (k a : Fin 3) (y : E3) : pd k (fun z : E3 => z a) y = dl a k := pd_coord k a y

theorem pd_coord_mul (k a b : Fin 3) (y : E3) :
    pd k (fun z : E3 => z a * z b) y = dl a k * y b + y a * dl b k := by
  rw [pd_mul (differentiableAt_coord a y) (differentiableAt_coord b y), pd_coord_dl, pd_coord_dl]

theorem pd_coord_mul3 (k d a b : Fin 3) (y : E3) :
    pd k (fun z : E3 => z d * (z a * z b)) y =
      dl d k * (y a * y b) + y d * (dl a k * y b + y a * dl b k) := by
  rw [pd_mul (g := fun z : E3 => z a * z b) (differentiableAt_coord d y)
    ((differentiableAt_coord a y).fun_mul (differentiableAt_coord b y)), pd_coord_dl, pd_coord_mul]

end Radial

/-! ### The Schwarzschild orbit metric in harmonic coordinates -/

section SchwarzschildData

/-- `A(R) = 1 - m²/R²`. -/
noncomputable def sA (m R : ℝ) : ℝ := 1 - m ^ 2 / R ^ 2
/-- `B(R) = m²/R⁴`. -/
noncomputable def sB (m R : ℝ) : ℝ := m ^ 2 / R ^ 4
/-- `A'(R)/R`. -/
noncomputable def sA1 (m R : ℝ) : ℝ := 2 * m ^ 2 / R ^ 4
/-- `B'(R)/R`. -/
noncomputable def sB1 (m R : ℝ) : ℝ := -4 * m ^ 2 / R ^ 6
/-- `(A'/R)'/R`. -/
noncomputable def sA2 (m R : ℝ) : ℝ := -8 * m ^ 2 / R ^ 6
/-- `(B'/R)'/R`. -/
noncomputable def sB2 (m R : ℝ) : ℝ := 24 * m ^ 2 / R ^ 8
/-- The inverse metric coefficients `C(R) = R²/(R² - m²)`, `D(R) = -m²/(R²(R² - m²))`. -/
noncomputable def sC (m R : ℝ) : ℝ := R ^ 2 / (R ^ 2 - m ^ 2)
noncomputable def sD (m R : ℝ) : ℝ := -m ^ 2 / (R ^ 2 * (R ^ 2 - m ^ 2))
/-- The Hansen mass potential `Z_M = -mR/(R² - m²)` and its radial derivatives. -/
noncomputable def sP (m R : ℝ) : ℝ := -m * R / (R ^ 2 - m ^ 2)
noncomputable def sP1 (m R : ℝ) : ℝ := m * (R ^ 2 + m ^ 2) / (R * (R ^ 2 - m ^ 2) ^ 2)
noncomputable def sP2 (m R : ℝ) : ℝ :=
  m * (m ^ 4 - 6 * R ^ 2 * m ^ 2 - 3 * R ^ 4) / (R ^ 3 * (R ^ 2 - m ^ 2) ^ 3)
/-- The Hansen potential `χ = (R² + m²)/(2(R² - m²))` and its radial derivatives. -/
noncomputable def sX (m R : ℝ) : ℝ := (R ^ 2 + m ^ 2) / (2 * (R ^ 2 - m ^ 2))
noncomputable def sX1 (m R : ℝ) : ℝ := -2 * m ^ 2 / (R ^ 2 - m ^ 2) ^ 2
noncomputable def sX2 (m R : ℝ) : ℝ := 8 * m ^ 2 / (R ^ 2 - m ^ 2) ^ 3

variable {m : ℝ}

theorem sq_sub_pos {R : ℝ} (hm : 0 < m) (hR : m < R) : 0 < R ^ 2 - m ^ 2 := by nlinarith

theorem hasDerivAt_sA (m : ℝ) {R : ℝ} (hR : R ≠ 0) : HasDerivAt (sA m) (sA1 m R * R) R := by
  have h := (hasDerivAt_const R (1 : ℝ)).sub
    ((hasDerivAt_const R (m ^ 2)).div (hasDerivAt_pow 2 R) (pow_ne_zero 2 hR))
  refine h.congr_deriv ?_
  simp only [sA1]
  norm_num
  field_simp

theorem hasDerivAt_sB (m : ℝ) {R : ℝ} (hR : R ≠ 0) : HasDerivAt (sB m) (sB1 m R * R) R := by
  have h := (hasDerivAt_const R (m ^ 2)).div (hasDerivAt_pow 4 R) (pow_ne_zero 4 hR)
  refine h.congr_deriv ?_
  simp only [sB1]
  norm_num
  field_simp

theorem hasDerivAt_sA1 (m : ℝ) {R : ℝ} (hR : R ≠ 0) : HasDerivAt (sA1 m) (sA2 m R * R) R := by
  have h := (hasDerivAt_const R (2 * m ^ 2)).div (hasDerivAt_pow 4 R) (pow_ne_zero 4 hR)
  refine h.congr_deriv ?_
  simp only [sA2]
  norm_num
  field_simp
  ring

theorem hasDerivAt_sB1 (m : ℝ) {R : ℝ} (hR : R ≠ 0) : HasDerivAt (sB1 m) (sB2 m R * R) R := by
  have h := (hasDerivAt_const R (-4 * m ^ 2)).div (hasDerivAt_pow 6 R) (pow_ne_zero 6 hR)
  refine h.congr_deriv ?_
  simp only [sB2]
  norm_num
  field_simp
  ring

theorem hasDerivAt_sP (hm : 0 < m) {R : ℝ} (hR : m < R) : HasDerivAt (sP m) (sP1 m R * R) R := by
  have hD := (sq_sub_pos hm hR).ne'
  have hR0 : R ≠ 0 := by linarith
  have h := ((hasDerivAt_id R).const_mul (-m)).div ((hasDerivAt_pow 2 R).sub_const (m ^ 2)) hD
  refine h.congr_deriv ?_
  simp only [sP1, id]
  norm_num
  field_simp
  ring

theorem hasDerivAt_sP1 (hm : 0 < m) {R : ℝ} (hR : m < R) : HasDerivAt (sP1 m) (sP2 m R * R) R := by
  have hD := (sq_sub_pos hm hR).ne'
  have hR0 : R ≠ 0 := by linarith
  have h := (((hasDerivAt_pow 2 R).add_const (m ^ 2)).const_mul m).div
    ((hasDerivAt_id R).mul (((hasDerivAt_pow 2 R).sub_const (m ^ 2)).pow 2))
    (mul_ne_zero hR0 (pow_ne_zero 2 hD))
  refine h.congr_deriv ?_
  simp only [sP2, id]
  norm_num
  field_simp
  ring

theorem hasDerivAt_sX (hm : 0 < m) {R : ℝ} (hR : m < R) : HasDerivAt (sX m) (sX1 m R * R) R := by
  have hD := (sq_sub_pos hm hR).ne'
  have h := ((hasDerivAt_pow 2 R).add_const (m ^ 2)).div
    (((hasDerivAt_pow 2 R).sub_const (m ^ 2)).const_mul 2) (mul_ne_zero two_ne_zero hD)
  refine h.congr_deriv ?_
  simp only [sX1]
  norm_num
  field_simp
  ring

theorem hasDerivAt_sX1 (hm : 0 < m) {R : ℝ} (hR : m < R) : HasDerivAt (sX1 m) (sX2 m R * R) R := by
  have hD := (sq_sub_pos hm hR).ne'
  have h := (hasDerivAt_const R (-2 * m ^ 2)).div (((hasDerivAt_pow 2 R).sub_const (m ^ 2)).pow 2)
    (pow_ne_zero 2 hD)
  refine h.congr_deriv ?_
  simp only [sX2]
  norm_num
  field_simp
  ring

end SchwarzschildData

/-! #### Radial derivatives on the exterior `|y| > m` -/

section SchwarzschildJets

variable {m : ℝ}

/-- The exterior `|y| > m` of the harmonic Schwarzschild chart. -/
def schwU (m : ℝ) : Set E3 := {y | m < rad y}

theorem continuous_rad : Continuous rad := Real.continuous_sqrt.comp contDiff_sqR.continuous

theorem isOpen_schwU (m : ℝ) : IsOpen (schwU m) := isOpen_lt continuous_const continuous_rad

theorem sqR_pos_of_mem (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) : 0 < sqR y := by
  rw [← rad_sq]; have : 0 < rad y := hm.trans hy; positivity

/-- `∂ₖ F(R) = F₁(R) yₖ` on the exterior. -/
theorem pd_radial (hm : 0 < m) {F F1 : ℝ → ℝ} (hF : ∀ R, m < R → HasDerivAt F (F1 R * R) R)
    {y : E3} (hy : y ∈ schwU m) (k : Fin 3) : pd k (fun z => F (rad z)) y = F1 (rad y) * y k :=
  pd_rad_fun (sqR_pos_of_mem hm hy) (hF _ hy) k

theorem differentiableAt_radial (hm : 0 < m) {F F1 : ℝ → ℝ}
    (hF : ∀ R, m < R → HasDerivAt F (F1 R * R) R) {y : E3} (hy : y ∈ schwU m) :
    DifferentiableAt ℝ (fun z => F (rad z)) y :=
  differentiableAt_rad_fun (sqR_pos_of_mem hm hy) (hF _ hy)

/-- Product rule for `F(R) P(y)`. -/
theorem pd_radial_mul (hm : 0 < m) {F F1 : ℝ → ℝ} (hF : ∀ R, m < R → HasDerivAt F (F1 R * R) R)
    {P : E3 → ℝ} {y : E3} (hy : y ∈ schwU m) (hP : DifferentiableAt ℝ P y) (k : Fin 3) :
    pd k (fun z => F (rad z) * P z) y = F1 (rad y) * y k * P y + F (rad y) * pd k P y := by
  rw [pd_mul (differentiableAt_radial hm hF hy) hP, pd_radial hm hF hy]

/-- `∂ₗ ∂ₖ F(R) = F₂(R) yₗ yₖ + F₁(R) δₖₗ` on the exterior. -/
theorem pd2_radial (hm : 0 < m) {F F1 F2 : ℝ → ℝ} (hF : ∀ R, m < R → HasDerivAt F (F1 R * R) R)
    (hF1 : ∀ R, m < R → HasDerivAt F1 (F2 R * R) R) {y : E3} (hy : y ∈ schwU m) (k l : Fin 3) :
    pd l (pd k fun z => F (rad z)) y = F2 (rad y) * y l * y k + F1 (rad y) * dl k l := by
  have hev : pd k (fun z => F (rad z)) =ᶠ[𝓝 y] fun z => F1 (rad z) * z k := by
    filter_upwards [(isOpen_schwU m).mem_nhds hy] with z hz
    exact pd_radial hm hF hz k
  rw [pd_congr hev l, pd_radial_mul hm hF1 hy (differentiableAt_coord k y), pd_coord_dl]

/-- The harmonic-coordinate Schwarzschild orbit metric `γ = (1 - m²/R²) δ + m² y yᵀ / R⁴`. -/
noncomputable def schwG (m : ℝ) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => sA m (rad y) * dl a b + sB m (rad y) * (y a * y b)

/-- Its inverse `γ⁻¹ = R²/(R² - m²) δ - m² y yᵀ / (R² (R² - m²))`. -/
noncomputable def schwGi (m : ℝ) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => sC m (rad y) * dl a b + sD m (rad y) * (y a * y b)

/-- The Schwarzschild Ernst map `(Z_M, Z_J, χ) = (-mR/(R² - m²), 0, (R² + m²)/(2(R² - m²)))`. -/
noncomputable def schwY (m : ℝ) (y : E3) : E3 := ![sP m (rad y), 0, sX m (rad y)]

theorem schwG_entry_eq (m : ℝ) (a b : Fin 3) : (fun z => schwG m z a b) =
    fun z => sA m (rad z) * dl a b + sB m (rad z) * (z a * z b) := rfl

/-- First derivatives of the metric. -/
theorem pd_schwG (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) (k a b : Fin 3) :
    pd k (fun z => schwG m z a b) y = sA1 m (rad y) * y k * dl a b +
      (sB1 m (rad y) * y k * (y a * y b) + sB m (rad y) * (dl a k * y b + y a * dl b k)) := by
  have hFA : ∀ R, m < R → HasDerivAt (sA m) (sA1 m R * R) R := fun R hR =>
    hasDerivAt_sA m (by linarith)
  have hFB : ∀ R, m < R → HasDerivAt (sB m) (sB1 m R * R) R := fun R hR =>
    hasDerivAt_sB m (by linarith)
  have hP : DifferentiableAt ℝ (fun z : E3 => z a * z b) y :=
    (differentiableAt_coord a y).fun_mul (differentiableAt_coord b y)
  rw [schwG_entry_eq, pd_add ((differentiableAt_radial hm hFA hy).fun_mul (differentiableAt_const _))
    ((differentiableAt_radial hm hFB hy).fun_mul hP),
    pd_radial_mul hm hFA hy (differentiableAt_const _), pd_radial_mul hm hFB hy hP,
    pd_const_fun, pd_coord_mul]
  ring

/-- Second derivatives of the metric. -/
theorem pd2_schwG (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) (c d a b : Fin 3) :
    pd c (pd d fun z => schwG m z a b) y =
      (sA2 m (rad y) * y c * y d + sA1 m (rad y) * dl d c) * dl a b +
      (sB2 m (rad y) * y c * (y d * (y a * y b)) +
        sB1 m (rad y) * (dl d c * (y a * y b) + y d * (dl a c * y b + y a * dl b c))) +
      (sB1 m (rad y) * y c * (dl a d * y b + y a * dl b d) +
        sB m (rad y) * (dl a d * dl b c + dl a c * dl b d)) := by
  have hFA1 : ∀ R, m < R → HasDerivAt (sA1 m) (sA2 m R * R) R := fun R hR =>
    hasDerivAt_sA1 m (by linarith)
  have hFB : ∀ R, m < R → HasDerivAt (sB m) (sB1 m R * R) R := fun R hR =>
    hasDerivAt_sB m (by linarith)
  have hFB1 : ∀ R, m < R → HasDerivAt (sB1 m) (sB2 m R * R) R := fun R hR =>
    hasDerivAt_sB1 m (by linarith)
  have hev : pd d (fun z => schwG m z a b) =ᶠ[𝓝 y] fun z =>
      sA1 m (rad z) * (z d * dl a b) + (sB1 m (rad z) * (z d * (z a * z b)) +
        sB m (rad z) * (dl a d * z b + z a * dl b d)) := by
    filter_upwards [(isOpen_schwU m).mem_nhds hy] with z hz
    rw [pd_schwG hm hz]
    ring
  have h1 : DifferentiableAt ℝ (fun z : E3 => z d * dl a b) y :=
    (differentiableAt_coord d y).fun_mul (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun z : E3 => z d * (z a * z b)) y :=
    (differentiableAt_coord d y).fun_mul
      ((differentiableAt_coord a y).fun_mul (differentiableAt_coord b y))
  have h3 : DifferentiableAt ℝ (fun z : E3 => dl a d * z b + z a * dl b d) y :=
    ((differentiableAt_const _).fun_mul (differentiableAt_coord b y)).fun_add
      ((differentiableAt_coord a y).fun_mul (differentiableAt_const _))
  rw [pd_congr hev c, pd_add ((differentiableAt_radial hm hFA1 hy).fun_mul h1)
    (((differentiableAt_radial hm hFB1 hy).fun_mul h2).fun_add
      ((differentiableAt_radial hm hFB hy).fun_mul h3)),
    pd_add ((differentiableAt_radial hm hFB1 hy).fun_mul h2)
      ((differentiableAt_radial hm hFB hy).fun_mul h3),
    pd_radial_mul hm hFA1 hy h1, pd_radial_mul hm hFB1 hy h2, pd_radial_mul hm hFB hy h3,
    pd_mul (differentiableAt_coord d y) (differentiableAt_const _), pd_coord_mul3,
    pd_add ((differentiableAt_const _).fun_mul (differentiableAt_coord b y))
      ((differentiableAt_coord a y).fun_mul (differentiableAt_const _)),
    pd_mul (differentiableAt_const _) (differentiableAt_coord b y),
    pd_mul (differentiableAt_coord a y) (differentiableAt_const _), pd_coord_dl, pd_coord_dl,
    pd_coord_dl, pd_const_fun, pd_const_fun, pd_const_fun]
  ring

end SchwarzschildJets

/-! #### Inverse, smoothness and `O(3)`-equivariance -/

section SchwarzschildGlobal

variable {m : ℝ}

theorem radial_mul_radial (A B C D : ℝ) (y : E3) (a c : Fin 3) :
    ∑ b, (A * dl a b + B * (y a * y b)) * (C * dl b c + D * (y b * y c)) =
      A * C * dl a c + (A * D + B * C + B * D * sqR y) * (y a * y c) := by
  simp only [sqR, Fin.sum_univ_three]
  fin_cases a <;> fin_cases c <;> simp [dl] <;> ring

theorem schwG_mul_schwGi (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) : schwG m y * schwGi m y = 1 := by
  have hR : m < rad y := hy
  have hR0 : rad y ≠ 0 := by linarith
  have hD := (sq_sub_pos hm hR).ne'
  have hs : sqR y = rad y ^ 2 := (rad_sq y).symm
  ext a c
  simp only [Matrix.mul_apply, schwG, schwGi, Matrix.of_apply, radial_mul_radial, Matrix.one_apply]
  have h1 : sA m (rad y) * sC m (rad y) = 1 := by
    simp only [sA, sC]; field_simp
  have h2 : sA m (rad y) * sD m (rad y) + sB m (rad y) * sC m (rad y) +
      sB m (rad y) * sD m (rad y) * sqR y = 0 := by
    rw [hs]; simp only [sA, sB, sC, sD]; field_simp; ring
  rw [h1, h2]
  simp [dl]

theorem schwG_symm (m : ℝ) (y : E3) : (schwG m y)ᵀ = schwG m y := by
  ext a b
  simp only [Matrix.transpose_apply, schwG, Matrix.of_apply, dl, eq_comm (a := b)]
  ring

theorem contDiffAt_radial_fun {F : ℝ → ℝ} {y : E3} (hy : 0 < sqR y)
    (hF : ContDiffAt ℝ ∞ F (rad y)) : ContDiffAt ℝ ∞ (fun z => F (rad z)) y :=
  hF.comp y (contDiffAt_rad hy)

theorem contDiffAt_sA (m : ℝ) {R : ℝ} (hR : R ≠ 0) : ContDiffAt ℝ ∞ (sA m) R :=
  contDiffAt_const.sub (contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hR))

theorem contDiffAt_sB (m : ℝ) {R : ℝ} (hR : R ≠ 0) : ContDiffAt ℝ ∞ (sB m) R :=
  contDiffAt_const.div (contDiffAt_id.pow 4) (pow_ne_zero 4 hR)

theorem contDiffAt_sC {R : ℝ} (hD : R ^ 2 - m ^ 2 ≠ 0) : ContDiffAt ℝ ∞ (sC m) R :=
  (contDiffAt_id.pow 2).div ((contDiffAt_id.pow 2).sub contDiffAt_const) hD

theorem contDiffAt_sD {R : ℝ} (hR : R ≠ 0) (hD : R ^ 2 - m ^ 2 ≠ 0) : ContDiffAt ℝ ∞ (sD m) R :=
  contDiffAt_const.div ((contDiffAt_id.pow 2).mul ((contDiffAt_id.pow 2).sub contDiffAt_const))
    (mul_ne_zero (pow_ne_zero 2 hR) hD)

theorem contDiffAt_sP {R : ℝ} (hD : R ^ 2 - m ^ 2 ≠ 0) : ContDiffAt ℝ ∞ (sP m) R :=
  (contDiffAt_const.mul contDiffAt_id).div ((contDiffAt_id.pow 2).sub contDiffAt_const) hD

theorem contDiffAt_sX {R : ℝ} (hD : R ^ 2 - m ^ 2 ≠ 0) : ContDiffAt ℝ ∞ (sX m) R :=
  ((contDiffAt_id.pow 2).add contDiffAt_const).div
    (contDiffAt_const.mul ((contDiffAt_id.pow 2).sub contDiffAt_const)) (mul_ne_zero two_ne_zero hD)

theorem contDiffOn_radial_entry (hm : 0 < m) {F G : ℝ → ℝ}
    (hF : ∀ R, m < R → ContDiffAt ℝ ∞ F R) (hG : ∀ R, m < R → ContDiffAt ℝ ∞ G R) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => F (rad y) * dl a b + G (rad y) * (y a * y b)) (schwU m) := by
  intro y hy
  have hs := sqR_pos_of_mem hm hy
  refine ContDiffAt.contDiffWithinAt ?_
  exact ((contDiffAt_radial_fun hs (hF _ hy)).mul contDiffAt_const).add
    ((contDiffAt_radial_fun hs (hG _ hy)).mul
      ((ContinuousLinearMap.proj a : E3 →L[ℝ] ℝ).contDiff.contDiffAt.mul
        (ContinuousLinearMap.proj b : E3 →L[ℝ] ℝ).contDiff.contDiffAt))

theorem contDiffOn_schwG (hm : 0 < m) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => schwG m y a b) (schwU m) :=
  contDiffOn_radial_entry hm (fun R hR => contDiffAt_sA m (by linarith))
    (fun R hR => contDiffAt_sB m (by linarith)) a b

theorem contDiffOn_schwGi (hm : 0 < m) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => schwGi m y a b) (schwU m) :=
  contDiffOn_radial_entry hm (fun R hR => contDiffAt_sC (sq_sub_pos hm hR).ne')
    (fun R hR => contDiffAt_sD (by linarith) (sq_sub_pos hm hR).ne') a b

theorem contDiffOn_schwY (hm : 0 < m) : ContDiffOn ℝ ∞ (schwY m) (schwU m) := by
  intro y hy
  have hs := sqR_pos_of_mem hm hy
  have hD := (sq_sub_pos hm hy).ne'
  refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.2 fun c => ?_)
  fin_cases c
  · exact contDiffAt_radial_fun hs (contDiffAt_sP hD)
  · exact contDiffAt_const
  · exact contDiffAt_radial_fun hs (contDiffAt_sX hD)

/-! #### Orthogonal invariance -/

theorem sqR_mulVec {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (z : E3) :
    sqR (O *ᵥ z) = sqR z := by
  rw [sqR_eq_dot, sqR_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

theorem rad_mulVec {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (z : E3) :
    rad (O *ᵥ z) = rad z := by
  simp only [rad, sqR_mulVec hO]

theorem radialMat_eq (F G : ℝ) (y : E3) :
    (Matrix.of fun a b => F * dl a b + G * (y a * y b) : Matrix (Fin 3) (Fin 3) ℝ) =
      F • (1 : Matrix (Fin 3) (Fin 3) ℝ) + G • vecMulVec y y := by
  ext a b
  simp [dl, Matrix.one_apply, vecMulVec_apply]

theorem conj_radialMat {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (F G : ℝ) (z : E3) :
    Oᵀ * (F • (1 : Matrix (Fin 3) (Fin 3) ℝ) + G • vecMulVec (O *ᵥ z) (O *ᵥ z)) * O =
      F • (1 : Matrix (Fin 3) (Fin 3) ℝ) + G • vecMulVec z z := by
  have hv : vecMulVec (O *ᵥ z) (O *ᵥ z) = O * vecMulVec z z * Oᵀ := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  rw [hv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hO,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  rw [show Oᵀ * (O * vecMulVec z z * Oᵀ) * O = (Oᵀ * O) * vecMulVec z z * (Oᵀ * O) by
    simp only [Matrix.mul_assoc], hO, Matrix.one_mul, Matrix.mul_one]

theorem schwG_conj {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (z : E3) :
    Oᵀ * schwG m (O *ᵥ z) * O = schwG m z := by
  simp only [schwG, radialMat_eq, rad_mulVec hO, conj_radialMat hO]

theorem inv_eq_transpose {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) : O⁻¹ = Oᵀ :=
  Matrix.inv_eq_left_inv hO

theorem schwGi_conj {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (z : E3) :
    O⁻¹ * schwGi m (O *ᵥ z) * O⁻¹ᵀ = schwGi m z := by
  simp only [inv_eq_transpose hO, Matrix.transpose_transpose, schwGi, radialMat_eq,
    rad_mulVec hO, conj_radialMat hO]

theorem schwY_mulVec {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (z : E3) :
    schwY m (O *ᵥ z) = schwY m z := by
  simp only [schwY, rad_mulVec hO]

theorem det_isUnit_of_orth {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) : IsUnit O.det := by
  have h := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact Ne.isUnit fun h0 => by rw [h0] at h; simp at h

/-- **A reflection onto the axis**: for every `x ≠ 0` some orthogonal `O` maps `(|x|, 0, 0)` to
`x` (a Householder reflection, or the identity). -/
theorem exists_orth_axis (x : E3) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 ∧ O *ᵥ ![rad x, 0, 0] = x := by
  set e : E3 := ![rad x, 0, 0] with he
  by_cases hxe : x = e
  · exact ⟨1, by simp, by rw [Matrix.one_mulVec, hxe]⟩
  set v := x - e with hv
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hxe
  have hvv : 0 < v ⬝ᵥ v := by
    rw [← sqR_eq_dot]
    rcases Function.ne_iff.mp hv0 with ⟨i, hi⟩
    have hi' : v i ≠ 0 := by simpa using hi
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi')))
      (Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j))
        (Finset.mem_univ i))
  have hxx : x ⬝ᵥ x = rad x ^ 2 := by rw [rad_sq, sqR_eq_dot]
  have hee : e ⬝ᵥ e = rad x ^ 2 := by simp [he, dotProduct, Fin.sum_univ_three]; ring
  have hxe' : x ⬝ᵥ e = e ⬝ᵥ x := dotProduct_comm _ _
  have hve : 2 * (v ⬝ᵥ e) = -(v ⬝ᵥ v) := by
    simp only [hv, sub_dotProduct, dotProduct_sub]
    rw [hxx, hee, hxe']; ring
  set c := 2 / (v ⬝ᵥ v) with hc
  refine ⟨1 - c • vecMulVec v v, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, transpose_vecMulVec]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, smul_smul]
    have hcv : c * c * (v ⬝ᵥ v) = 2 * c := by rw [hc]; field_simp
    rw [show vecMulVec v ((v ⬝ᵥ v) • v) = (v ⬝ᵥ v) • vecMulVec v v by
      ext i j; simp [vecMulVec_apply]; ring, smul_smul, hcv]
    rw [two_mul, add_smul]
    abel
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec]
    have hce : c * (v ⬝ᵥ e) = -1 := by
      rw [hc]; field_simp; linarith
    have hop : (MulOpposite.op (v ⬝ᵥ e) • v) = (v ⬝ᵥ e) • v := op_smul_eq_smul _ _
    rw [hop, smul_smul, hce, neg_one_smul, sub_neg_eq_add, hv, add_sub_cancel]

end SchwarzschildGlobal

/-! #### The computation on the axis `(r, 0, 0)` -/

section SchwarzschildAxis

variable {m r : ℝ}

/-- The axis point `(r, 0, 0)`. -/
noncomputable def axisPt (r : ℝ) : E3 := ![r, 0, 0]

theorem rad_axisPt {r : ℝ} (hr : 0 ≤ r) : rad (axisPt r) = r := by
  simp [rad, axisPt, sqR, Fin.sum_univ_three, Real.sqrt_sq hr]

theorem axisPt_mem (hm : 0 < m) (hr : m < r) : axisPt r ∈ schwU m := by
  show m < rad (axisPt r); rw [rad_axisPt (by linarith)]; exact hr

theorem metricC2_schw (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) :
    MetricC2 (schwG m) (schwGi m) y where
  smooth a b := ((contDiffOn_schwG hm a b).contDiffAt ((isOpen_schwU m).mem_nhds hy)).of_le
    (by norm_num)
  diffInv a b := ((contDiffOn_schwGi hm a b).contDiffAt
    ((isOpen_schwU m).mem_nhds hy)).differentiableAt (by norm_num)
  inv := Filter.eventually_of_mem ((isOpen_schwU m).mem_nhds hy) fun z hz => schwG_mul_schwGi hm hz
  symm := Filter.Eventually.of_forall fun z => schwG_symm m z

theorem jH_axis (r : ℝ) (hr : 0 ≤ r) : jH (schwGi m) (axisPt r) =
    fun a b => sC m r * dl a b + sD m r * (axisPt r a * axisPt r b) := by
  funext a b; simp only [jH, schwGi, Matrix.of_apply, rad_axisPt hr]

theorem jD_axis (hm : 0 < m) (hr : m < r) : jD (schwG m) (axisPt r) = fun k a b =>
    sA1 m r * axisPt r k * dl a b + (sB1 m r * axisPt r k * (axisPt r a * axisPt r b) +
      sB m r * (dl a k * axisPt r b + axisPt r a * dl b k)) := by
  funext k a b
  simp only [jD, dMat, Matrix.of_apply]
  rw [pd_schwG hm (axisPt_mem hm hr), rad_axisPt (by linarith)]

theorem jD2_axis (hm : 0 < m) (hr : m < r) : jD2 (schwG m) (axisPt r) = fun c d a b =>
    (sA2 m r * axisPt r c * axisPt r d + sA1 m r * dl d c) * dl a b +
      (sB2 m r * axisPt r c * (axisPt r d * (axisPt r a * axisPt r b)) +
        sB1 m r * (dl d c * (axisPt r a * axisPt r b) +
          axisPt r d * (dl a c * axisPt r b + axisPt r a * dl b c))) +
      (sB1 m r * axisPt r c * (dl a d * axisPt r b + axisPt r a * dl b d) +
        sB m r * (dl a d * dl b c + dl a c * dl b d)) := by
  funext c d a b
  simp only [jD2, d2Mat, Matrix.of_apply]
  rw [pd2_schwG hm (axisPt_mem hm hr), rad_axisPt (by linarith)]

/-- **The coordinates are harmonic on the axis.** -/
theorem harmUp_axis (hm : 0 < m) (hr : m < r) (c : Fin 3) :
    harmUp (schwG m) (schwGi m) c (axisPt r) = 0 := by
  have hr0 : r ≠ 0 := by linarith
  have hD := (sq_sub_pos hm hr).ne'
  have e1 : ∀ a b, schwGi m (axisPt r) a b = jH (schwGi m) (axisPt r) a b := fun a b => rfl
  simp only [harmUp, christoffel_eq_chrG, e1, jH_axis r (by linarith : (0 : ℝ) ≤ r),
    jD_axis hm hr, chrG, smul_eq_mul, Fin.sum_univ_three]
  fin_cases c <;> simp [axisPt, dl, sA1, sB1, sB, sC, sD]
  field_simp
  ring

theorem schwY_comp0 (m : ℝ) : (fun z => schwY m z 0) = fun z => sP m (rad z) := by
  funext z; simp [schwY]

theorem schwY_comp1 (m : ℝ) : (fun z => schwY m z 1) = fun _ => 0 := by
  funext z; simp [schwY]

theorem schwY_comp2 (m : ℝ) : (fun z => schwY m z 2) = fun z => sX m (rad z) := by
  funext z; simp [schwY]

theorem hP' (hm : 0 < m) : ∀ R, m < R → HasDerivAt (sP m) (sP1 m R * R) R := fun _ hR =>
  hasDerivAt_sP hm hR

theorem hP1' (hm : 0 < m) : ∀ R, m < R → HasDerivAt (sP1 m) (sP2 m R * R) R := fun _ hR =>
  hasDerivAt_sP1 hm hR

theorem hX' (hm : 0 < m) : ∀ R, m < R → HasDerivAt (sX m) (sX1 m R * R) R := fun _ hR =>
  hasDerivAt_sX hm hR

theorem hX1' (hm : 0 < m) : ∀ R, m < R → HasDerivAt (sX1 m) (sX2 m R * R) R := fun _ hR =>
  hasDerivAt_sX1 hm hR

theorem differentiableAt_schwY (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) :
    DifferentiableAt ℝ (schwY m) y :=
  ((contDiffOn_schwY hm).contDiffAt ((isOpen_schwU m).mem_nhds hy)).differentiableAt (by norm_num)

/-- The stress of the Schwarzschild Ernst map: `T_ab = 2 (P₁² - X₁²) y_a y_b`. -/
theorem stressT_schwY (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) (a b : Fin 3) :
    stressT minkowski21L (schwY m) a b y =
      2 * (sP1 m (rad y) ^ 2 - sX1 m (rad y) ^ 2) * (y a * y b) := by
  have hY := differentiableAt_schwY hm hy
  simp only [stressT, minkowski21L_apply, minkowski21, ← pd_apply_comp hY, schwY_comp0,
    schwY_comp1, schwY_comp2, pd_radial hm (hP' hm) hy, pd_radial hm (hX' hm) hy, pd_const_fun]
  ring

set_option maxHeartbeats 1000000 in
/-- The Ricci tensor of the axis jets. -/
theorem ricG_axis (hm : 0 < m) (hr : m < r) (b d : Fin 3) :
    ricG (fun a b => sC m r * dl a b + sD m r * (axisPt r a * axisPt r b))
      (fun k a b => sA1 m r * axisPt r k * dl a b + (sB1 m r * axisPt r k * (axisPt r a * axisPt r b) +
      sB m r * (dl a k * axisPt r b + axisPt r a * dl b k)))
      (fun c d a b => (sA2 m r * axisPt r c * axisPt r d + sA1 m r * dl d c) * dl a b +
      (sB2 m r * axisPt r c * (axisPt r d * (axisPt r a * axisPt r b)) +
        sB1 m r * (dl d c * (axisPt r a * axisPt r b) +
          axisPt r d * (dl a c * axisPt r b + axisPt r a * dl b c))) +
      (sB1 m r * axisPt r c * (dl a d * axisPt r b + axisPt r a * dl b d) +
        sB m r * (dl a d * dl b c + dl a c * dl b d))) b d =
      2 * (sP1 m r ^ 2 - sX1 m r ^ 2) * (axisPt r b * axisPt r d) := by
  have hr0 : r ≠ 0 := by linarith
  have hD := (sq_sub_pos hm hr).ne'
  fin_cases b <;> fin_cases d <;>
  simp [ricG, dchrG, chrG, dInvG, Fin.sum_univ_three, axisPt, dl, sA1, sB1, sA2, sB2, sB, sC,
      sD, sP1, sX1] <;> field_simp <;> ring

/-- **The Ricci equation on the axis.** -/
theorem ricci_axis (hm : 0 < m) (hr : m < r) (b d : Fin 3) :
    ricci (schwG m) (schwGi m) b d (axisPt r) =
      stressT minkowski21L (schwY m) b d (axisPt r) := by
  have hr0 : r ≠ 0 := by linarith
  have hD := (sq_sub_pos hm hr).ne'
  rw [ricci_eq_ricG (metricC2_schw hm (axisPt_mem hm hr)), stressT_schwY hm (axisPt_mem hm hr),
    rad_axisPt (by linarith), jH_axis r (by linarith), jD_axis hm hr, jD2_axis hm hr]
  exact ricG_axis hm hr b d

theorem schwGi_axis (hr : 0 ≤ r) (a b : Fin 3) :
    schwGi m (axisPt r) a b = sC m r * dl a b + sD m r * (axisPt r a * axisPt r b) := by
  simp only [schwGi, Matrix.of_apply, rad_axisPt hr]

/-- The Laplacian of a radial function on the axis. -/
theorem covLap_radial_axis (hm : 0 < m) (hr : m < r) {F F1 F2 : ℝ → ℝ}
    (hF : ∀ R, m < R → HasDerivAt F (F1 R * R) R)
    (hF1 : ∀ R, m < R → HasDerivAt F1 (F2 R * R) R) :
    covLap (schwG m) (schwGi m) (fun z => F (rad z)) (axisPt r) =
      F2 r * r ^ 2 * (sC m r + sD m r * r ^ 2) + F1 r * (3 * sC m r + sD m r * r ^ 2) := by
  have he := axisPt_mem hm hr
  rw [covLap_harmonic_eq (harmUp_axis hm hr)]
  simp only [schwGi_axis (by linarith : (0 : ℝ) ≤ r), pd2_radial hm hF hF1 he,
    rad_axisPt (by linarith : (0 : ℝ) ≤ r)]
  simp [Fin.sum_univ_three, axisPt, dl]
  ring

theorem curvedTrace_axis (hm : 0 < m) (hr : m < r) :
    curvedTrace (schwGi m) minkowski21L (schwY m) (axisPt r) =
      2 * (sP1 m r ^ 2 - sX1 m r ^ 2) * r ^ 2 * (sC m r + sD m r * r ^ 2) := by
  have he := axisPt_mem hm hr
  simp only [curvedTrace, stressT_schwY hm he, schwGi_axis (by linarith : (0 : ℝ) ≤ r),
    rad_axisPt (by linarith : (0 : ℝ) ≤ r)]
  simp [Fin.sum_univ_three, axisPt, dl]
  ring

/-- **The Ernst equations on the axis.** -/
theorem ernst_axis (hm : 0 < m) (hr : m < r) :
    covLap (schwG m) (schwGi m) (schwY m) (axisPt r) =
      (2 * curvedTrace (schwGi m) minkowski21L (schwY m) (axisPt r)) • schwY m (axisPt r) := by
  have hr0 : r ≠ 0 := by linarith
  have hD := (sq_sub_pos hm hr).ne'
  have he := axisPt_mem hm hr
  have hY2 : ContDiffAt ℝ 2 (schwY m) (axisPt r) :=
    ((contDiffOn_schwY hm).contDiffAt ((isOpen_schwU m).mem_nhds he)).of_le (by norm_num)
  have hYe : schwY m (axisPt r) = ![sP m r, 0, sX m r] := by
    simp only [schwY, rad_axisPt (by linarith : (0 : ℝ) ≤ r)]
  have h0 : covLap (schwG m) (schwGi m) (fun z => schwY m z 0) (axisPt r) =
      2 * curvedTrace (schwGi m) minkowski21L (schwY m) (axisPt r) * schwY m (axisPt r) 0 := by
    rw [schwY_comp0, covLap_radial_axis hm hr (hP' hm) (hP1' hm), curvedTrace_axis hm hr, hYe]
    simp only [Matrix.cons_val_zero, sC, sD, sP, sP1, sP2, sX1]
    field_simp
    ring
  have h1 : covLap (schwG m) (schwGi m) (fun z => schwY m z 1) (axisPt r) =
      2 * curvedTrace (schwGi m) minkowski21L (schwY m) (axisPt r) * schwY m (axisPt r) 1 := by
    rw [schwY_comp1, hYe]
    simp [covLap, covLapAt, covHessAt, pd_pd_const, pd_const_fun]
  have h2 : covLap (schwG m) (schwGi m) (fun z => schwY m z 2) (axisPt r) =
      2 * curvedTrace (schwGi m) minkowski21L (schwY m) (axisPt r) * schwY m (axisPt r) 2 := by
    rw [schwY_comp2, covLap_radial_axis hm hr (hX' hm) (hX1' hm), curvedTrace_axis hm hr, hYe]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sC, sD, sX, sX1, sX2, sP1]
    field_simp
    ring
  have e0 : covLap (schwG m) (schwGi m) (schwY m) (axisPt r) 0 =
      covLap (schwG m) (schwGi m) (fun z => schwY m z 0) (axisPt r) :=
    (covLap_clm_comp _ _ (ContinuousLinearMap.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) hY2).symm
  have e1 : covLap (schwG m) (schwGi m) (schwY m) (axisPt r) 1 =
      covLap (schwG m) (schwGi m) (fun z => schwY m z 1) (axisPt r) :=
    (covLap_clm_comp _ _ (ContinuousLinearMap.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) hY2).symm
  have e2 : covLap (schwG m) (schwGi m) (schwY m) (axisPt r) 2 =
      covLap (schwG m) (schwGi m) (fun z => schwY m z 2) (axisPt r) :=
    (covLap_clm_comp _ _ (ContinuousLinearMap.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) hY2).symm
  funext c
  rw [Pi.smul_apply, smul_eq_mul]
  fin_cases c
  · exact e0.trans h0
  · exact e1.trans h1
  · exact e2.trans h2

end SchwarzschildAxis

/-! #### From the axis to the whole exterior -/

section SchwarzschildWitness

open Elliptic

variable {m : ℝ}

theorem metricC3_schw (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) : MetricC3 (schwG m) (schwGi m) y where
  smooth a b := ((contDiffOn_schwG hm a b).contDiffAt ((isOpen_schwU m).mem_nhds hy)).of_le
    (by norm_num)
  smoothInv a b := ((contDiffOn_schwGi hm a b).contDiffAt ((isOpen_schwU m).mem_nhds hy)).of_le
    (by norm_num)
  inv := Filter.eventually_of_mem ((isOpen_schwU m).mem_nhds hy) fun z hz => schwG_mul_schwGi hm hz
  symm := Filter.Eventually.of_forall fun z => schwG_symm m z

theorem matrix_conj_cancel {O R : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) :
    O * (Oᵀ * R * O) * Oᵀ = R := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  calc O * (Oᵀ * R * O) * Oᵀ = (O * Oᵀ) * R * (O * Oᵀ) := by simp only [Matrix.mul_assoc]
    _ = R := by rw [hO', Matrix.one_mul, Matrix.mul_one]

/-- **The harmonic-coordinate Schwarzschild exterior solves the literal system.** On `|y| > m`,
`γ = (1 - m²/R²) δ + m² y yᵀ/R⁴` (the orbit metric `dR² + (R² - m²) dΩ²` of Schwarzschild with
`R = r - m`, in which `y = R n` are harmonic coordinates), with Ernst map
`(Z_M, Z_J, χ) = (-mR/(R² - m²), 0, (R² + m²)/(2(R² - m²)))`. -/
theorem schwarzschild_literal (hm : 0 < m) :
    LiteralEinsteinErnst (schwU m) (schwG m) (schwGi m) (schwY m) := by
  have key : ∀ x ∈ schwU m, (∀ c, harmUp (schwG m) (schwGi m) c x = 0) ∧
      (∀ b d, ricci (schwG m) (schwGi m) b d x = stressT minkowski21L (schwY m) b d x) ∧
      covLap (schwG m) (schwGi m) (schwY m) x =
        (2 * curvedTrace (schwGi m) minkowski21L (schwY m) x) • schwY m x := by
    intro x hx
    obtain ⟨O, hO, hOe⟩ := exists_orth_axis x
    have hOu := det_isUnit_of_orth hO
    set r := rad x with hr_def
    have hr : m < r := hx
    have he : axisPt r ∈ schwU m := axisPt_mem hm hr
    have hΦe : affMap 0 O (axisPt r) = x := by rw [affMap_zero_eq]; exact hOe
    have hgp : (fun w => Oᵀ * schwG m (affMap 0 O w) * O) = schwG m := funext fun w => by
      rw [affMap_zero_eq, schwG_conj hO]
    have hgip : (fun w => O⁻¹ * schwGi m (affMap 0 O w) * O⁻¹ᵀ) = schwGi m := funext fun w => by
      rw [affMap_zero_eq, schwGi_conj hO]
    have hgp' : (fun w => Oᵀ * schwG m (O *ᵥ w) * O) = schwG m := funext fun w => schwG_conj hO w
    have hgip' : (fun w => O⁻¹ * schwGi m (O *ᵥ w) * O⁻¹ᵀ) = schwGi m :=
      funext fun w => schwGi_conj hO w
    have hYp : (fun w => schwY m (affMap 0 O w)) = schwY m := funext fun w => by
      rw [affMap_zero_eq, schwY_mulVec hO]
    have hpm : pullMetric (affMap 0 O) (schwG m) = schwG m := by
      rw [pullMetric_affMap]; exact hgp
    have hNx : MetricNear (schwG m) (schwGi m) (affMap 0 O (axisPt r)) := by
      rw [hΦe]; exact (metricC3_schw hm hx).metricNear
    have hinve : schwGi m (axisPt r) * pullMetric (affMap 0 O) (schwG m) (axisPt r) = 1 := by
      rw [hpm]; exact mul_eq_one_comm.mp (schwG_mul_schwGi hm he)
    have hΦd : DifferentiableAt ℝ (affMap 0 O) (axisPt r) :=
      ((contDiff_affMap (k := 1) 0 O).differentiable (by norm_num)) _
    have hY2 : ContDiffAt ℝ 2 (schwY m) (affMap 0 O (axisPt r)) := by
      rw [hΦe]
      exact ((contDiffOn_schwY hm).contDiffAt ((isOpen_schwU m).mem_nhds hx)).of_le (by norm_num)
    refine ⟨fun c => ?_, fun b d => ?_, ?_⟩
    · -- harmonic gauge
      have hgie := congrFun hgip (axisPt r)
      have h := fun c => harmUp_pull_affMap 0 hOu hNx (by rw [hgie]; exact hinve) c
      simp only [hgp, hgip, hΦe, harmUp_axis hm hr] at h
      set H : E3 := fun k => harmUp (schwG m) (schwGi m) k x with hH
      have hz : O⁻¹ *ᵥ H = 0 := funext fun c => by
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]; exact (h c).symm
      have := congrArg (O *ᵥ ·) hz
      simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv O hOu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact congrFun this c
    · -- Ricci equation
      have hC3 : MetricC3 (schwG m) (schwGi m) (O *ᵥ axisPt r) := by
        rw [← affMap_zero_eq, hΦe]; exact metricC3_schw hm hx
      have hR := fun b d => ricci_linear_pull hOu hC3 b d
      simp only [hgp', hgip'] at hR
      have hT := fun b d => stressT_pull minkowski21L (Φ := affMap 0 O) (y := axisPt r)
        (hY2.differentiableAt (by norm_num)) hΦd b d
      simp only [hYp, jacMat_affMap, hΦe] at hT
      rw [← affMap_zero_eq, hΦe] at hR
      have hM : Oᵀ * (Matrix.of fun l j => ricci (schwG m) (schwGi m) l j x) * O =
          Oᵀ * (Matrix.of fun l j => stressT minkowski21L (schwY m) l j x) * O := by
        ext b d
        have h1 := hR b d
        have h2 := hT b d
        rw [ricci_axis hm hr, h2] at h1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
        have eR : ∑ j, ∑ l, O l b * ricci (schwG m) (schwGi m) l j x * O j d =
            ∑ l, ∑ j, O l b * O j d * ricci (schwG m) (schwGi m) l j x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
        have eT : ∑ j, ∑ l, O l b * stressT minkowski21L (schwY m) l j x * O j d =
            ∑ l, ∑ j, O l b * O j d * stressT minkowski21L (schwY m) l j x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
        rw [eR, eT]
        exact h1.symm
      have := congrArg (fun R => O * R * Oᵀ) hM
      simp only [matrix_conj_cancel hO] at this
      exact congrFun (congrFun this b) d
    · -- Ernst equations
      have hc := covLap_pull (gi' := schwGi m) hNx
        (contDiff_affMap (k := 2) 0 O).contDiffAt hY2 hinve
      have ht := curvedTrace_pull minkowski21L hNx hinve (hY2.differentiableAt (by norm_num)) hΦd
      rw [hpm, hYp, hΦe] at hc
      rw [hYp, hΦe] at ht
      rw [← hc, ← ht, ← hOe, schwY_mulVec hO]
      exact ernst_axis hm hr
  refine ⟨isOpen_schwU m, contDiffOn_schwG hm, contDiffOn_schwGi hm, contDiffOn_schwY hm,
    fun y hy => schwG_mul_schwGi hm hy, fun y _ => schwG_symm m y,
    fun y hy c => (key y hy).1 c, fun y hy b d => (key y hy).2.1 b d, fun y hy => (key y hy).2.2,
    fun y hy => ?_⟩
  have hr : m < rad y := hy
  have hD := (sq_sub_pos hm hr).ne'
  simp only [minkowski21L_apply, minkowski21, schwY, sP, sX, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem schwG_posDef (hm : 0 < m) {y : E3} (hy : y ∈ schwU m) : (schwG m y).PosDef := by
  have hr : m < rad y := hy
  have hA : 0 < sA m (rad y) := by
    have h0 : 0 < rad y := hm.trans hr
    simp only [sA]
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have hB : 0 ≤ sB m (rad y) := by simp only [sB]; positivity
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · exact schwG_symm m y
  · rw [schwG, radialMat_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    simp only [star_trivial, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hvv : 0 < v ⬝ᵥ v := by
      rw [← sqR_eq_dot]
      rcases Function.ne_iff.mp hv with ⟨i, hi⟩
      have hi' : v i ≠ 0 := by simpa using hi
      exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi')))
        (Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j))
          (Finset.mem_univ i))
    have : v ⬝ᵥ y * (v ⬝ᵥ y) ≥ 0 := mul_self_nonneg _
    rw [dotProduct_comm y v]
    nlinarith [mul_nonneg hB this]

/-- **Non-flat witness for the unconditional Müller zum Hagen theorem.** For every `m > 0`, the
harmonic-coordinate Schwarzschild exterior `|y| > m` solves the literal stationary vacuum system,
hence the polynomial system `EinsteinErnstHarmonic QExact`; it is not flat (`Ric₀₀ ≠ 0` on the
axis), and `muller_zum_hagen_exact` makes it real-analytic on the whole exterior. -/
theorem exact_einstein_ernst_schwarzschild_witness (hm : 0 < m) :
    LiteralEinsteinErnst (schwU m) (schwG m) (schwGi m) (schwY m) ∧
      EinsteinErnstHarmonic QExact (eqv ⁻¹' schwU m) (matR (schwG m)) (matR (schwGi m))
        (vecR (schwY m)) ∧
      ricci (schwG m) (schwGi m) 0 0 (axisPt (2 * m)) ≠ 0 ∧
      (∀ a b, AnalyticOnNhd ℝ (fun y => schwG m y a b) (schwU m)) ∧
      AnalyticOnNhd ℝ (schwY m) (schwU m) := by
  have hL := schwarzschild_literal hm
  have hA := muller_zum_hagen_exact hL fun y hy => schwG_posDef hm hy
  refine ⟨hL, einsteinErnstHarmonic_of_literal hL, ?_, hA.1, hA.2.2⟩
  have hr : m < 2 * m := by linarith
  rw [ricci_axis hm hr, stressT_schwY hm (axisPt_mem hm hr), rad_axisPt (by linarith)]
  simp only [axisPt, Matrix.cons_val_zero, sP1, sX1]
  have hD := (sq_sub_pos hm hr).ne'
  have h2 : (2 * m) ≠ 0 := by positivity
  field_simp
  ring_nf
  positivity

end SchwarzschildWitness

end HarmonicRicci

end StationaryEnds
