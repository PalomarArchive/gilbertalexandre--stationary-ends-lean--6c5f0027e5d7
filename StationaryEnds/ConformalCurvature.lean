module

public import StationaryEnds.Bianchi

/-!
# Conformal change of coordinate metrics

For a metric field `g` with inverse `g⁻¹` and a positive conformal factor `c`, the metric
`γ = c g` (`confMetric`) with inverse `c⁻¹ g⁻¹` (`confInv`) has, with `φ = dc / (2c)`
(`confPhi`, the differential of `log √c`):

* `christoffel_conf`: `Γ_γ = Γ_g + B`, `Bᵏᵢⱼ = δᵏᵢ φⱼ + δᵏⱼ φᵢ - gᵢⱼ gᵏᵐ φₘ` (`confB`);
* `covLap_conf`: `Δ_γ f = c⁻¹ (Δ_g f + (n - 2) ⟨φ, df⟩_g)`;
* `covDiv_conf`: `(div_γ Q)ⱼ = c⁻¹ ((div_g Q)ⱼ + (n - 2) Q(φ^♯, ∂ⱼ) - φⱼ tr_g Q)` for symmetric `Q`;
* `ricAt_conf`, `MetricC3.ricci_conf`: `Ric_γ = Ric_g - (n - 2)(∇dφ - φ ⊗ φ) - (Δ_g φ +
  (n - 2)|φ|²_g) g`;
* `MetricC3.conf`: `C³` regularity is preserved;
* `weyl3_mixed`: in dimension three every array antisymmetric in both index pairs is the
  Kulkarni–Nomizu product of `δ` with its mixed Schouten contraction (vanishing Weyl tensor).
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix

section Conformal

variable {n : ℕ}

/-- The conformal metric field `c g`. -/
def confMetric (c : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
  fun y => c y • g y

/-- Its inverse field `c⁻¹ g⁻¹`. -/
noncomputable def confInv (c : (Fin n → ℝ) → ℝ) (gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
  fun y => (c y)⁻¹ • gi y

/-- The conformal one-form `φ = dc / (2c) = d log √c`. -/
noncomputable def confPhi (c : (Fin n → ℝ) → ℝ) (l : Fin n) (y : Fin n → ℝ) : ℝ :=
  pd l c y / (2 * c y)

/-- The difference tensor `Bᵏᵢⱼ = δᵏᵢ φⱼ + δᵏⱼ φᵢ - gᵢⱼ gᵏᵐ φₘ` of point data. -/
noncomputable def confB (G H : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (if k = i then φ j else 0) + (if k = j then φ i else 0) - G i j * (H *ᵥ φ) k

theorem sum_mul_inv_eq_ite {G H : Matrix (Fin n) (Fin n) ℝ} (hHG : H * G = 1) (k j : Fin n) :
    ∑ l, H k l * G l j = if k = j then 1 else 0 := by
  rw [← Matrix.mul_apply, hHG, Matrix.one_apply]

theorem dMat_confMetric {c : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hcd : DifferentiableAt ℝ c x)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x) (l a b : Fin n) :
    dMat (confMetric c g) l x a b = pd l c x * g x a b + c x * dMat g l x a b := by
  simp only [dMat, Matrix.of_apply, confMetric, Matrix.smul_apply, smul_eq_mul]
  exact pd_mul hcd (hgd a b) l

/-- **Conformal Christoffel symbols**: `Γ_{c g} = Γ_g + B` with `φ = dc/(2c)`. -/
theorem christoffel_conf {c : (Fin n → ℝ) → ℝ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hcd : DifferentiableAt ℝ c x) (hc0 : c x ≠ 0)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x) (hHG : gi x * g x = 1)
    (k i j : Fin n) :
    christoffel (confMetric c g) (confInv c gi) k i j x =
      christoffel g gi k i j x + confB (g x) (gi x) (fun l => confPhi c l x) k i j := by
  have hδ := sum_mul_inv_eq_ite hHG
  simp only [christoffel, chrAt, confInv, Matrix.smul_apply, smul_eq_mul,
    dMat_confMetric hcd hgd, confB, confPhi]
  have e : ∀ l, (c x)⁻¹ * gi x k l * (pd i c x * g x l j + c x * dMat g i x l j +
      (pd j c x * g x l i + c x * dMat g j x l i) - (pd l c x * g x i j + c x * dMat g l x i j)) =
      gi x k l * (dMat g i x l j + dMat g j x l i - dMat g l x i j) +
        (c x)⁻¹ * (pd i c x * (gi x k l * g x l j) + pd j c x * (gi x k l * g x l i) -
          g x i j * (gi x k l * pd l c x)) := fun l => by
    field_simp
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hδ]
  have e2 : ∑ l, gi x k l * pd l c x =
      2 * c x * (gi x *ᵥ fun l => pd l c x / (2 * c x)) k := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by field_simp
  rw [e2]
  split_ifs <;> field_simp <;> ring

/-- Contraction of the difference tensor with a covector: `Σₖ Bᵏᵢⱼ vₖ`. -/
theorem sum_confB_mul (G H : Matrix (Fin n) (Fin n) ℝ) (φ v : Fin n → ℝ) (i j : Fin n) :
    ∑ k, confB G H φ k i j * v k =
      φ j * v i + φ i * v j - G i j * ∑ k, ∑ m, H k m * φ m * v k := by
  simp only [confB, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  rw [mul_assoc, Finset.sum_mul]

theorem sum_sum_symm_swap {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (φ v : Fin n → ℝ) :
    ∑ i, ∑ j, H i j * φ j * v i = ∑ i, ∑ j, H i j * φ i * v j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [symm_apply_of_transpose hH j i]

theorem sum_sum_mul_inv_trace {G H : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) (hHG : H * G = 1) :
    ∑ i, ∑ j, H i j * G i j = n := by
  rw [sum_sum_mul_eq_trace, hG, hHG, Matrix.trace_one, Fintype.card_fin]

/-- The Laplacian contraction of the difference tensor: `gⁱʲ Bᵏᵢⱼ vₖ = (2 - n) ⟨φ, v⟩_g`. -/
theorem sum_H_confB_lap {G H : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) (hH : Hᵀ = H)
    (hHG : H * G = 1) (φ v : Fin n → ℝ) :
    ∑ i, ∑ j, H i j * ∑ k, confB G H φ k i j * v k =
      (2 - (n : ℝ)) * ∑ i, ∑ j, H i j * φ i * v j := by
  have e : ∀ i j, H i j * ∑ k, confB G H φ k i j * v k = H i j * φ j * v i + H i j * φ i * v j -
      (H i j * G i j) * ∑ i, ∑ j, H i j * φ i * v j := fun i j => by
    rw [sum_confB_mul, ← sum_sum_symm_swap hH φ v]; ring
  calc ∑ i, ∑ j, H i j * ∑ k, confB G H φ k i j * v k =
        ∑ i, ∑ j, H i j * φ j * v i + ∑ i, ∑ j, H i j * φ i * v j -
          (∑ i, ∑ j, H i j * G i j) * ∑ i, ∑ j, H i j * φ i * v j := by
        simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by rw [sum_sum_mul_inv_trace hG hHG, sum_sum_symm_swap hH φ v]; ring

/-- The first divergence contraction: `gⁱᵐ Bᵏᵢₘ Q_{kj} = (2 - n) gᵏᵖ φₚ Q_{kj}`. -/
theorem sum_H_confB_div1 {G H : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) (hH : Hᵀ = H)
    (hHG : H * G = 1) (φ : Fin n → ℝ) (q : Fin n → ℝ) :
    ∑ i, ∑ m, H i m * ∑ k, confB G H φ k i m * q k =
      (2 - (n : ℝ)) * ∑ k, ∑ p, H k p * φ p * q k := by
  rw [sum_H_confB_lap hG hH hHG, ← sum_sum_symm_swap hH φ q]

/-- The second divergence contraction: `gⁱᵐ Bᵏᵢⱼ Q_{mk} = φⱼ tr_g Q` for symmetric `Q`. -/
theorem sum_H_confB_div2 {G H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (hHG : H * G = 1)
    (φ : Fin n → ℝ) {Q : Fin n → Fin n → ℝ} (hQ : ∀ a b, Q a b = Q b a) (j : Fin n) :
    ∑ i, ∑ m, H i m * ∑ k, confB G H φ k i j * Q m k = φ j * ∑ a, ∑ b, H a b * Q a b := by
  have hδ := sum_mul_inv_eq_ite hHG
  have e : ∀ i m, H i m * ∑ k, confB G H φ k i j * Q m k = H i m * φ j * Q m i +
      H i m * φ i * Q m j - (H i m * G i j) * ∑ k, ∑ p, H k p * φ p * Q m k := fun i m => by
    rw [sum_confB_mul]; ring
  have e2 : ∑ i, ∑ m, (H i m * G i j) * ∑ k, ∑ p, H k p * φ p * Q m k =
      ∑ k, ∑ p, H k p * φ p * Q j k := by
    rw [Finset.sum_comm]
    have : ∀ m, ∑ i, H i m * G i j * ∑ k, ∑ p, H k p * φ p * Q m k =
        (∑ i, H m i * G i j) * ∑ k, ∑ p, H k p * φ p * Q m k := fun m => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [symm_apply_of_transpose hH i m]
    simp only [this, hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have e3 : ∑ i, ∑ m, H i m * φ i * Q m j = ∑ k, ∑ p, H k p * φ p * Q j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by
      rw [hQ m j, symm_apply_of_transpose hH i m]
  have e4 : ∑ i, ∑ m, H i m * φ j * Q m i = φ j * ∑ a, ∑ b, H a b * Q a b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [hQ m i]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, e3, e4]
  ring

/-- **The conformal Laplacian**: `Δ_{c g} f = c⁻¹ (Δ_g f + (n - 2) ⟨φ, df⟩_g)`. -/
theorem covLap_conf {c : (Fin n → ℝ) → ℝ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hcd : DifferentiableAt ℝ c x) (hc0 : c x ≠ 0)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x) (hG : (g x)ᵀ = g x)
    (hH : (gi x)ᵀ = gi x) (hHG : gi x * g x = 1) (f : (Fin n → ℝ) → ℝ) :
    covLap (confMetric c g) (confInv c gi) f x = (c x)⁻¹ * (covLap g gi f x +
      ((n : ℝ) - 2) * ∑ i, ∑ j, gi x i j * confPhi c i x * pd j f x) := by
  have hB := sum_H_confB_lap hG hH hHG (fun l => confPhi c l x) (fun k => pd k f x)
  simp only [covLap, covLapAt, covHessAt, confInv, Matrix.smul_apply, smul_eq_mul]
  have hchr : ∀ k i j, chrAt ((c x)⁻¹ • gi x) (fun l => dMat (confMetric c g) l x) k i j =
      christoffel g gi k i j x + confB (g x) (gi x) (fun l => confPhi c l x) k i j :=
    christoffel_conf hcd hc0 hgd hHG
  simp only [hchr, add_mul, Finset.sum_add_distrib]
  have e3 : ∀ i j, (c x)⁻¹ * gi x i j * (pd i (pd j f) x - (∑ k, christoffel g gi k i j x *
      pd k f x + ∑ k, confB (g x) (gi x) (fun l => confPhi c l x) k i j * pd k f x)) =
      (c x)⁻¹ * (gi x i j * (pd i (pd j f) x - ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j *
        pd k f x)) - (c x)⁻¹ * (gi x i j *
          ∑ k, confB (g x) (gi x) (fun l => confPhi c l x) k i j * pd k f x) :=
    fun i j => by simp only [christoffel]; ring
  simp only [e3, Finset.sum_sub_distrib, ← Finset.mul_sum, hB]
  ring

/-- **The conformal divergence** of a symmetric two-tensor:
`(div_{c g} Q)ⱼ = c⁻¹ ((div_g Q)ⱼ + (n - 2) Σ gᵏᵖ φₚ Q_{kj} - φⱼ tr_g Q)`. -/
theorem covDiv_conf {c : (Fin n → ℝ) → ℝ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hcd : DifferentiableAt ℝ c x) (hc0 : c x ≠ 0)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x) (hG : (g x)ᵀ = g x)
    (hH : (gi x)ᵀ = gi x) (hHG : gi x * g x = 1) (Q : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hQ : ∀ a b, Q a b x = Q b a x) (j : Fin n) :
    covDiv (confMetric c g) (confInv c gi) Q j x = (c x)⁻¹ * (covDiv g gi Q j x +
      ((n : ℝ) - 2) * ∑ k, ∑ p, gi x k p * confPhi c p x * Q k j x -
      confPhi c j x * ∑ a, ∑ b, gi x a b * Q a b x) := by
  have hB1 := sum_H_confB_div1 hG hH hHG (fun l => confPhi c l x) (fun k => Q k j x)
  have hB2 := sum_H_confB_div2 (G := g x) hH hHG (fun l => confPhi c l x)
    (Q := fun a b => Q a b x) hQ j
  simp only [covDiv, confInv, Matrix.smul_apply, smul_eq_mul]
  have hchr : ∀ k i j, christoffel (confMetric c g) (confInv c gi) k i j x =
      christoffel g gi k i j x + confB (g x) (gi x) (fun l => confPhi c l x) k i j :=
    christoffel_conf hcd hc0 hgd hHG
  simp only [hchr, add_mul, Finset.sum_add_distrib]
  have e3 : ∀ i m, (c x)⁻¹ * gi x i m * (pd i (Q m j) x -
      (∑ k, christoffel g gi k i m x * Q k j x +
        ∑ k, confB (g x) (gi x) (fun l => confPhi c l x) k i m * Q k j x) -
      (∑ k, christoffel g gi k i j x * Q m k x +
        ∑ k, confB (g x) (gi x) (fun l => confPhi c l x) k i j * Q m k x)) =
      (c x)⁻¹ * (gi x i m * (pd i (Q m j) x - ∑ k, christoffel g gi k i m x * Q k j x -
        ∑ k, christoffel g gi k i j x * Q m k x)) -
        (c x)⁻¹ * (gi x i m * ∑ k, confB (g x) (gi x) (fun l => confPhi c l x) k i m * Q k j x) -
        (c x)⁻¹ * (gi x i m * ∑ k, confB (g x) (gi x) (fun l => confPhi c l x) k i j * Q m k x) :=
    fun i m => by ring
  simp only [e3, Finset.sum_sub_distrib, ← Finset.mul_sum, hB1, hB2]
  ring

/-! ### The conformal Ricci formula, point form -/

/-- The derivative of the difference tensor:
`∂ₐ Bᵏᵢⱼ = δᵏᵢ ∂ₐφⱼ + δᵏⱼ ∂ₐφᵢ - (∂ₐgᵢⱼ (g⁻¹φ)ᵏ + gᵢⱼ ∂ₐ(g⁻¹φ)ᵏ)`. -/
noncomputable def confDB (G H : Matrix (Fin n) (Fin n) ℝ) (dG dH : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin n → ℝ) (dφ : Fin n → Fin n → ℝ) (a k i j : Fin n) : ℝ :=
  (if k = i then dφ a j else 0) + (if k = j then dφ a i else 0) -
    (dG a i j * (H *ᵥ φ) k + G i j * (dH a *ᵥ φ + H *ᵥ dφ a) k)

theorem mulVec_raise_lower {G H : Matrix (Fin n) (Fin n) ℝ} (hGH : G * H = 1) (φ : Fin n → ℝ) :
    G *ᵥ (H *ᵥ φ) = φ := by
  rw [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec]

/-- **The conformal Ricci formula, point form**: for `Γ' = Γ + B` and `∂Γ' = ∂Γ + ∂B`,
`Ric'ₗⱼ = Ricₗⱼ - (n - 2)(∂ⱼφₗ - Γᵐⱼₗ φₘ - φⱼ φₗ) - (Δφ + (n - 2)|φ|²) gⱼₗ`. -/
theorem ricAt_conf {Γ : Fin n → Fin n → Fin n → ℝ} (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) {G H : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (hGH : G * H = 1)
    {dG dH : Fin n → Matrix (Fin n) (Fin n) ℝ} (hdGs : ∀ a, (dG a)ᵀ = dG a)
    (hc : ∀ a, dG a = (connMat Γ a)ᵀ * G + G * connMat Γ a)
    (hdH : ∀ a, dH a = -(H * (connMat Γ a)ᵀ + connMat Γ a * H))
    (φ : Fin n → ℝ) {dφ : Fin n → Fin n → ℝ} (hdφ : ∀ a l, dφ a l = dφ l a) (l j : Fin n) :
    ricAt (fun k i j => Γ k i j + confB G H φ k i j)
        (fun a k i j => dΓ a k i j + confDB G H dG dH φ dφ a k i j) l j =
      ricAt Γ dΓ l j - ((n : ℝ) - 2) * (dφ j l - ∑ m, Γ m j l * φ m - φ j * φ l) -
        ((∑ i, ∑ k, H i k * (dφ i k - ∑ m, Γ m i k * φ m)) +
          ((n : ℝ) - 2) * ∑ m, φ m * (H *ᵥ φ) m) * G j l := by
  have hlow := mulVec_raise_lower hGH φ
  have hG' : ∀ a b, G a b = G b a := fun a b => symm_apply_of_transpose hG a b
  have hdG' : ∀ c a b, dG c a b = dG c b a := fun c a b => symm_apply_of_transpose (hdGs c) a b
  have hGdH : ∀ a, G * dH a = -(dG a * H) := fun a => by
    calc G * dH a = -(G * H * (connMat Γ a)ᵀ + G * connMat Γ a * H) := by rw [hdH a]; noncomm_ring
      _ = -((connMat Γ a)ᵀ * (G * H) + G * connMat Γ a * H) := by
          rw [hGH, Matrix.one_mul, Matrix.mul_one]
      _ = -(dG a * H) := by rw [hc a]; noncomm_ring
  -- P_a
  have hPa : ∑ k, confDB G H dG dH φ dφ k k j l = dφ j l + dφ l j -
      ∑ k, dG k j l * (H *ᵥ φ) k - G j l * ∑ k, (dH k *ᵥ φ + H *ᵥ dφ k) k := by
    simp only [confDB, Finset.sum_add_distrib, Finset.sum_sub_distrib, 
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    ring
  -- P_b
  have hPb : ∑ k, confDB G H dG dH φ dφ j k k l = (n : ℝ) * dφ j l := by
    have e1 : ∑ k, G k l * (dH j *ᵥ φ + H *ᵥ dφ j) k = -∑ p, dG j l p * (H *ᵥ φ) p + dφ j l := by
      have h := congrFun (show G *ᵥ (dH j *ᵥ φ + H *ᵥ dφ j) = -(dG j *ᵥ (H *ᵥ φ)) + dφ j by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGdH, hGH,
          Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec]) l
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.neg_apply] at h ⊢
      rw [← h]
      exact Finset.sum_congr rfl fun k _ => by rw [hG' k l]
    have e4 : ∑ k, dG j k l * (H *ᵥ φ) k = ∑ p, dG j l p * (H *ᵥ φ) p :=
      Finset.sum_congr rfl fun k _ => by rw [hdG' j k l]
    simp only [confDB, Finset.sum_add_distrib, Finset.sum_sub_distrib, 
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, e1, e4, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  set B := confB G H φ with hB
  set ψ := H *ᵥ φ with hψ
  have hGψ : ∀ a, ∑ k, G a k * ψ k = φ a := fun a => by
    have := congrFun hlow a; simpa [Matrix.mulVec, dotProduct] using this
  have hψG : ∀ a, ∑ k, G k a * ψ k = φ a := fun a => by
    rw [← hGψ a]; exact Finset.sum_congr rfl fun k _ => by rw [hG' k a]
  have hBe : ∀ k i j, B k i j = (if k = i then φ j else 0) + (if k = j then φ i else 0) -
      G i j * ψ k := fun k i j => rfl
  -- P_c
  have hPc : ∑ k, ∑ m, Γ k k m * B m j l = (∑ k, Γ k k j) * φ l + (∑ k, Γ k k l) * φ j -
      G j l * ∑ k, ∑ m, Γ k k m * ψ m := by
    simp only [hBe, mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  have hBkk : ∀ m, ∑ k, B k k m = (n : ℝ) * φ m := fun m => by
    simp only [hBe, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_true,
      Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hψG]
    ring
  have hPd : ∑ k, ∑ m, B k k m * Γ m j l = (n : ℝ) * ∑ m, φ m * Γ m j l := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hBkk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hφB : ∀ a b, ∑ m, φ m * B m a b = φ a * φ b + φ b * φ a -
      G a b * ∑ m, φ m * ψ m := fun a b => by
    simp only [hBe, mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hPe : ∑ k, ∑ m, B k k m * B m j l =
      (n : ℝ) * (2 * φ j * φ l - G j l * ∑ m, φ m * ψ m) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hBkk]
    rw [show ∑ m, (n : ℝ) * φ m * B m j l = (n : ℝ) * ∑ m, φ m * B m j l by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring, hφB]
    ring
  have hPf : ∑ k, ∑ m, Γ k j m * B m k l = (∑ k, Γ k j k) * φ l + ∑ k, Γ k j l * φ k -
      ∑ k, ∑ m, Γ k j m * G k l * ψ m := by
    simp only [hBe, mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_mul, mul_assoc]
  have hPg : ∑ k, ∑ m, B k j m * Γ m k l = ∑ m, φ m * Γ m j l + φ j * ∑ k, Γ k k l -
      ∑ k, ∑ m, G j m * ψ k * Γ m k l := by
    simp only [hBe, add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    have e : (∑ k, ∑ m, if k = j then φ m * Γ m k l else 0) = ∑ m, φ m * Γ m j l := by
      rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e]
  have hGB : ∀ k, ∑ m, G j m * B m k l = G j k * φ l + G j l * φ k - G k l * φ j := fun k => by
    simp only [hBe, mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hGψ j, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have hPh : ∑ k, ∑ m, B k j m * B m k l = ((n : ℝ) + 2) * φ j * φ l -
      2 * G j l * ∑ m, φ m * ψ m := by
    have e1 : ∀ k m, B k j m * B m k l = (if k = j then φ m * B m k l else 0) +
        (if k = m then φ j * B m k l else 0) - ψ k * (G j m * B m k l) := fun k m => by
      rw [hBe k j m]; split_ifs <;> ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : (∑ k, ∑ m, if k = j then φ m * B m k l else 0) = ∑ m, φ m * B m j l := by
      rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have s2 : (∑ k, ∑ m, if k = m then φ j * B m k l else 0) = φ j * ∑ k, B k k l := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    have s3 : ∑ k, ∑ m, ψ k * (G j m * B m k l) = G j l * ∑ m, φ m * ψ m := by
      simp only [← Finset.mul_sum, hGB]
      have : ∀ k, ψ k * (G j k * φ l + G j l * φ k - G k l * φ j) =
          G j k * ψ k * φ l + G j l * (φ k * ψ k) - G k l * ψ k * φ j := fun k => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hGψ,
        hψG, ← Finset.mul_sum]
      ring
    rw [s1, s2, s3, hφB, hBkk]
    ring
  have hcross : ∑ k, ∑ m, Γ k j m * G k l * ψ m + ∑ k, ∑ m, G j m * ψ k * Γ m k l =
      ∑ k, dG k j l * ψ k := by
    have hdGe : ∀ k, dG k j l = ∑ p, Γ p k j * G p l + ∑ p, G j p * Γ p k l := fun k => by
      rw [hc k]; simp [Matrix.add_apply, Matrix.mul_apply, connMat]
    simp only [hdGe, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by
        rw [hΓ k j m]
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  have hlap : ∑ k, (dH k *ᵥ φ + H *ᵥ dφ k) k + ∑ k, ∑ m, Γ k k m * ψ m =
      ∑ i, ∑ k, H i k * (dφ i k - ∑ m, Γ m i k * φ m) := by
    have hdHe : ∀ k m, dH k k m = -(∑ p, H k p * Γ m k p) - ∑ p, Γ k k p * H p m :=
      fun k m => by
        rw [hdH k]
        simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          connMat, Matrix.of_apply]
        ring
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hdHe, Finset.sum_add_distrib, sub_mul,
      neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul, mul_sub,
      Finset.mul_sum]
    have e1 : ∑ k, ∑ m, ∑ p, Γ k k p * H p m * φ m = ∑ k, ∑ m, Γ k k m * ψ m := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => by
        simp only [hψ, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    have e2 : ∑ k, ∑ m, ∑ p, H k p * Γ m k p * φ m = ∑ i, ∑ k, ∑ m, H i k * (Γ m i k * φ m) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
    rw [e1, e2]
    ring
  have hexp : ricAt (fun k i j => Γ k i j + B k i j)
      (fun a k i j => dΓ a k i j + confDB G H dG dH φ dφ a k i j) l j =
      ricAt Γ dΓ l j + (∑ k, confDB G H dG dH φ dφ k k j l) -
        (∑ k, confDB G H dG dH φ dφ j k k l) +
        (∑ k, ∑ m, Γ k k m * B m j l + ∑ k, ∑ m, B k k m * Γ m j l +
          ∑ k, ∑ m, B k k m * B m j l) -
        (∑ k, ∑ m, Γ k j m * B m k l + ∑ k, ∑ m, B k j m * Γ m k l +
          ∑ k, ∑ m, B k j m * B m k l) := by
    simp only [ricAt, riemAt, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have htor : ∑ k, Γ k k j = ∑ k, Γ k j k := Finset.sum_congr rfl fun k _ => hΓ k k j
  have hcomm : ∑ m, Γ m j l * φ m = ∑ m, φ m * Γ m j l :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [hexp, hPa, hPb, hPc, hPd, hPe, hPf, hPg, hPh, ← hcross, ← hlap, htor, hdφ l j, hcomm]
  ring


/-! ### The conformal Ricci formula for fields -/

theorem contDiffAt_confPhi {c : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hc : ContDiffAt ℝ 3 c x)
    (hc0 : c x ≠ 0) (l : Fin n) : ContDiffAt ℝ 2 (confPhi c l) x :=
  (contDiffAt_pd hc (by norm_num) l).div (contDiffAt_const.mul (hc.of_le (by norm_num)))
    (mul_ne_zero two_ne_zero hc0)

theorem pd_confPhi {c : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hc : ContDiffAt ℝ 3 c x)
    (hc0 : c x ≠ 0) (a l : Fin n) :
    pd a (confPhi c l) x = (pd a (pd l c) x - 2 * confPhi c l x * pd a c x) / (2 * c x) := by
  have hne : ∀ᶠ y in 𝓝 x, c y ≠ 0 := hc.continuousAt.eventually_ne hc0
  have hev : (fun y => confPhi c l y * (2 * c y)) =ᶠ[𝓝 x] pd l c :=
    hne.mono fun y hy => by simp only [confPhi]; field_simp
  have hcd : DifferentiableAt ℝ c x := hc.differentiableAt (by norm_num)
  have hφd : DifferentiableAt ℝ (confPhi c l) x :=
    (contDiffAt_confPhi hc hc0 l).differentiableAt (by norm_num)
  have h := pd_congr hev a
  rw [pd_mul hφd (hcd.const_mul 2), pd_const_mul hcd] at h
  field_simp
  linarith

theorem pd_confPhi_symm {c : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hc : ContDiffAt ℝ 3 c x)
    (hc0 : c x ≠ 0) (a l : Fin n) : pd a (confPhi c l) x = pd l (confPhi c a) x := by
  rw [pd_confPhi hc hc0, pd_confPhi hc hc0, pd_comm (hc.of_le (by norm_num)) a l]
  simp only [confPhi]
  field_simp

namespace MetricC3

variable {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {c : (Fin n → ℝ) → ℝ}

/-- `C³` regularity of the conformal metric `c g`. -/
theorem conf (h : MetricC3 g gi x) (hc : ContDiffAt ℝ 3 c x) (hc0 : c x ≠ 0) :
    MetricC3 (confMetric c g) (confInv c gi) x where
  smooth a b := by
    simp only [confMetric, Matrix.smul_apply, smul_eq_mul]
    exact hc.mul (h.smooth a b)
  smoothInv a b := by
    simp only [confInv, Matrix.smul_apply, smul_eq_mul]
    exact (hc.inv hc0).mul (h.smoothInv a b)
  inv := by
    filter_upwards [hc.continuousAt.eventually_ne hc0, h.inv] with y hy hgy
    simp only [confMetric, confInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hgy,
      inv_mul_cancel₀ hy, one_smul]
  symm := by
    filter_upwards [h.symm] with y hy
    simp only [confMetric, Matrix.transpose_smul, hy]

theorem pd_confB (h : MetricC3 g gi x) {φ : Fin n → (Fin n → ℝ) → ℝ}
    (hφ : ∀ l, DifferentiableAt ℝ (φ l) x) (a k i j : Fin n) :
    pd a (fun y => confB (g y) (gi y) (fun l => φ l y) k i j) x =
      confDB (g x) (gi x) (fun b => dMat g b x) (fun b => dMat gi b x) (fun l => φ l x)
        (fun b l => pd b (φ l) x) a k i j := by
  have hN := h.metricNear
  have e : (fun y => confB (g y) (gi y) (fun l => φ l y) k i j) = fun y =>
      ((if k = i then (1 : ℝ) else 0) * φ j y + (if k = j then (1 : ℝ) else 0) * φ i y) -
        g y i j * ∑ m, gi y k m * φ m y := by
    funext y
    simp only [confB, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  have hs : DifferentiableAt ℝ (fun y => ∑ m, gi y k m * φ m y) x :=
    DifferentiableAt.fun_sum fun m _ => (hN.diffInv k m).fun_mul (hφ m)
  have h1 : DifferentiableAt ℝ (fun y => (if k = i then (1 : ℝ) else 0) * φ j y) x :=
    (hφ j).const_mul _
  have h2 : DifferentiableAt ℝ (fun y => (if k = j then (1 : ℝ) else 0) * φ i y) x :=
    (hφ i).const_mul _
  rw [e, pd_sub (h1.fun_add h2) ((hN.diff i j).fun_mul hs), pd_add h1 h2, pd_const_mul (hφ j),
    pd_const_mul (hφ i), pd_mul (hN.diff i j) hs,
    pd_sum _ (fun m _ => (hN.diffInv k m).fun_mul (hφ m))]
  simp only [pd_mul (hN.diffInv _ _) (hφ _), confDB, Matrix.mulVec, dotProduct, Pi.add_apply,
    ite_mul, one_mul, zero_mul, dMat, Matrix.of_apply, Finset.sum_add_distrib]

theorem diff_confB (h : MetricC3 g gi x) {φ : Fin n → (Fin n → ℝ) → ℝ}
    (hφ : ∀ l, DifferentiableAt ℝ (φ l) x) (k i j : Fin n) :
    DifferentiableAt ℝ (fun y => confB (g y) (gi y) (fun l => φ l y) k i j) x := by
  have hN := h.metricNear
  have e : (fun y => confB (g y) (gi y) (fun l => φ l y) k i j) = fun y =>
      ((if k = i then (1 : ℝ) else 0) * φ j y + (if k = j then (1 : ℝ) else 0) * φ i y) -
        g y i j * ∑ m, gi y k m * φ m y := by
    funext y
    simp only [confB, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [e]
  exact (((hφ j).const_mul _).fun_add ((hφ i).const_mul _)).fun_sub ((hN.diff i j).fun_mul
    (DifferentiableAt.fun_sum fun m _ => (hN.diffInv k m).fun_mul (hφ m)))

/-- **The conformal Ricci formula** for `γ = c g` with `φ = dc/(2c)`:
`Ric_γ = Ric_g - (n - 2)(∇dφ - φ ⊗ φ) - (Δ_g φ + (n - 2)|φ|²_g) g`. -/
theorem ricci_conf (h : MetricC3 g gi x) (hc : ContDiffAt ℝ 3 c x) (hc0 : c x ≠ 0) (l j : Fin n) :
    ricci (confMetric c g) (confInv c gi) l j x = ricci g gi l j x -
      ((n : ℝ) - 2) * (pd j (confPhi c l) x - ∑ m, christoffel g gi m j l x * confPhi c m x -
        confPhi c j x * confPhi c l x) -
      ((∑ i, ∑ k, gi x i k * (pd i (confPhi c k) x -
          ∑ m, christoffel g gi m i k x * confPhi c m x)) +
        ((n : ℝ) - 2) * ∑ m, confPhi c m x * (gi x *ᵥ fun l => confPhi c l x) m) * g x j l := by
  have hN := h.metricNear
  have hev : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel (confMetric c g) (confInv c gi) k i j y =
      christoffel g gi k i j y + confB (g y) (gi y) (fun l => confPhi c l y) k i j := by
    filter_upwards [h.eventually, hc.eventually (by simp), hc.continuousAt.eventually_ne hc0]
      with y hy hcy hcy0
    exact fun k i j => christoffel_conf (hcy.differentiableAt (by norm_num)) hcy0
      hy.metricNear.diff hy.metricNear.inv_mul k i j
  have hφd : ∀ l, DifferentiableAt ℝ (confPhi c l) x := fun l =>
    (contDiffAt_confPhi hc hc0 l).differentiableAt (by norm_num)
  have hA : chrArr (confMetric c g) (confInv c gi) x = fun k i j =>
      chrArr g gi x k i j + confB (g x) (gi x) (fun l => confPhi c l x) k i j := by
    funext k i j; exact hev.self_of_nhds k i j
  have hdA : dchrArr (confMetric c g) (confInv c gi) x = fun a k i j => dchrArr g gi x a k i j +
      confDB (g x) (gi x) (fun b => dMat g b x) (fun b => dMat gi b x) (fun l => confPhi c l x)
        (fun b l => pd b (confPhi c l) x) a k i j := by
    funext a k i j
    have hk : christoffel (confMetric c g) (confInv c gi) k i j =ᶠ[𝓝 x] fun y =>
        christoffel g gi k i j y + confB (g y) (gi y) (fun l => confPhi c l y) k i j :=
      hev.mono fun y hy => hy k i j
    simp only [dchrArr]
    rw [pd_congr hk a, pd_add (h.diff_christoffel k i j) (h.diff_confB hφd k i j),
      h.pd_confB hφd]
  rw [ricci_eq_ricAt, hA, hdA, ricAt_conf h.chrArr_symm (dchrArr g gi x) hN.symm_at
    hN.inv.self_of_nhds hN.dMat_symm h.compat h.dMat_inv_conn _ (pd_confPhi_symm hc hc0)]
  rfl

end MetricC3


end Conformal

/-! ### The Weyl tensor vanishes in dimension three -/

/-- The mixed Ricci contraction `Σₖ Aᵏˡₖⱼ` of a four-index array on `ℝ³`. -/
def mixRic (A : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (l j : Fin 3) : ℝ := ∑ k, A k l k j

/-- Its trace. -/
def mixScal (A : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ := ∑ l, mixRic A l l

/-- The mixed Schouten tensor `Pˡⱼ = Ricˡⱼ - ¼ R δˡⱼ`. -/
noncomputable def mixSchouten (A : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (l j : Fin 3) : ℝ :=
  mixRic A l j - (if l = j then mixScal A / 4 else 0)


set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
/-- **Vanishing of the Weyl tensor in dimension three**, mixed form: every array antisymmetric in
its first and in its last index pair is the Kulkarni–Nomizu product of `δ` with its Schouten
contraction. -/
theorem weyl3_mixed (A : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h1 : ∀ k l i j, A l k i j = -A k l i j) (h2 : ∀ k l i j, A k l j i = -A k l i j)
    (k l i j : Fin 3) :
    A k l i j = (if k = i then mixSchouten A l j else 0) + (if l = j then mixSchouten A k i else 0) -
      (if k = j then mixSchouten A l i else 0) - (if l = i then mixSchouten A k j else 0) := by
  have n0000 : A 0 0 0 0 = 0 := by linarith [h1 0 0 0 0]
  have n0001 : A 0 0 0 1 = 0 := by linarith [h1 0 0 0 1]
  have n0002 : A 0 0 0 2 = 0 := by linarith [h1 0 0 0 2]
  have n0010 : A 0 0 1 0 = 0 := by linarith [h1 0 0 1 0]
  have n0011 : A 0 0 1 1 = 0 := by linarith [h1 0 0 1 1]
  have n0012 : A 0 0 1 2 = 0 := by linarith [h1 0 0 1 2]
  have n0020 : A 0 0 2 0 = 0 := by linarith [h1 0 0 2 0]
  have n0021 : A 0 0 2 1 = 0 := by linarith [h1 0 0 2 1]
  have n0022 : A 0 0 2 2 = 0 := by linarith [h1 0 0 2 2]
  have n0100 : A 0 1 0 0 = 0 := by linarith [h2 0 1 0 0]
  have n0110 : A 0 1 1 0 = -A 0 1 0 1 := h2 0 1 0 1
  have n0111 : A 0 1 1 1 = 0 := by linarith [h2 0 1 1 1]
  have n0120 : A 0 1 2 0 = -A 0 1 0 2 := h2 0 1 0 2
  have n0121 : A 0 1 2 1 = -A 0 1 1 2 := h2 0 1 1 2
  have n0122 : A 0 1 2 2 = 0 := by linarith [h2 0 1 2 2]
  have n0200 : A 0 2 0 0 = 0 := by linarith [h2 0 2 0 0]
  have n0210 : A 0 2 1 0 = -A 0 2 0 1 := h2 0 2 0 1
  have n0211 : A 0 2 1 1 = 0 := by linarith [h2 0 2 1 1]
  have n0220 : A 0 2 2 0 = -A 0 2 0 2 := h2 0 2 0 2
  have n0221 : A 0 2 2 1 = -A 0 2 1 2 := h2 0 2 1 2
  have n0222 : A 0 2 2 2 = 0 := by linarith [h2 0 2 2 2]
  have n1000 : A 1 0 0 0 = 0 := by linarith [h2 1 0 0 0]
  have n1001 : A 1 0 0 1 = -A 0 1 0 1 := h1 0 1 0 1
  have n1002 : A 1 0 0 2 = -A 0 1 0 2 := h1 0 1 0 2
  have n1010 : A 1 0 1 0 = A 0 1 0 1 := by linarith [h1 0 1 1 0, h2 0 1 0 1]
  have n1011 : A 1 0 1 1 = 0 := by linarith [h2 1 0 1 1]
  have n1012 : A 1 0 1 2 = -A 0 1 1 2 := h1 0 1 1 2
  have n1020 : A 1 0 2 0 = A 0 1 0 2 := by linarith [h1 0 1 2 0, h2 0 1 0 2]
  have n1021 : A 1 0 2 1 = A 0 1 1 2 := by linarith [h1 0 1 2 1, h2 0 1 1 2]
  have n1022 : A 1 0 2 2 = 0 := by linarith [h2 1 0 2 2]
  have n1100 : A 1 1 0 0 = 0 := by linarith [h1 1 1 0 0]
  have n1101 : A 1 1 0 1 = 0 := by linarith [h1 1 1 0 1]
  have n1102 : A 1 1 0 2 = 0 := by linarith [h1 1 1 0 2]
  have n1110 : A 1 1 1 0 = 0 := by linarith [h1 1 1 1 0]
  have n1111 : A 1 1 1 1 = 0 := by linarith [h1 1 1 1 1]
  have n1112 : A 1 1 1 2 = 0 := by linarith [h1 1 1 1 2]
  have n1120 : A 1 1 2 0 = 0 := by linarith [h1 1 1 2 0]
  have n1121 : A 1 1 2 1 = 0 := by linarith [h1 1 1 2 1]
  have n1122 : A 1 1 2 2 = 0 := by linarith [h1 1 1 2 2]
  have n1200 : A 1 2 0 0 = 0 := by linarith [h2 1 2 0 0]
  have n1210 : A 1 2 1 0 = -A 1 2 0 1 := h2 1 2 0 1
  have n1211 : A 1 2 1 1 = 0 := by linarith [h2 1 2 1 1]
  have n1220 : A 1 2 2 0 = -A 1 2 0 2 := h2 1 2 0 2
  have n1221 : A 1 2 2 1 = -A 1 2 1 2 := h2 1 2 1 2
  have n1222 : A 1 2 2 2 = 0 := by linarith [h2 1 2 2 2]
  have n2000 : A 2 0 0 0 = 0 := by linarith [h2 2 0 0 0]
  have n2001 : A 2 0 0 1 = -A 0 2 0 1 := h1 0 2 0 1
  have n2002 : A 2 0 0 2 = -A 0 2 0 2 := h1 0 2 0 2
  have n2010 : A 2 0 1 0 = A 0 2 0 1 := by linarith [h1 0 2 1 0, h2 0 2 0 1]
  have n2011 : A 2 0 1 1 = 0 := by linarith [h2 2 0 1 1]
  have n2012 : A 2 0 1 2 = -A 0 2 1 2 := h1 0 2 1 2
  have n2020 : A 2 0 2 0 = A 0 2 0 2 := by linarith [h1 0 2 2 0, h2 0 2 0 2]
  have n2021 : A 2 0 2 1 = A 0 2 1 2 := by linarith [h1 0 2 2 1, h2 0 2 1 2]
  have n2022 : A 2 0 2 2 = 0 := by linarith [h2 2 0 2 2]
  have n2100 : A 2 1 0 0 = 0 := by linarith [h2 2 1 0 0]
  have n2101 : A 2 1 0 1 = -A 1 2 0 1 := h1 1 2 0 1
  have n2102 : A 2 1 0 2 = -A 1 2 0 2 := h1 1 2 0 2
  have n2110 : A 2 1 1 0 = A 1 2 0 1 := by linarith [h1 1 2 1 0, h2 1 2 0 1]
  have n2111 : A 2 1 1 1 = 0 := by linarith [h2 2 1 1 1]
  have n2112 : A 2 1 1 2 = -A 1 2 1 2 := h1 1 2 1 2
  have n2120 : A 2 1 2 0 = A 1 2 0 2 := by linarith [h1 1 2 2 0, h2 1 2 0 2]
  have n2121 : A 2 1 2 1 = A 1 2 1 2 := by linarith [h1 1 2 2 1, h2 1 2 1 2]
  have n2122 : A 2 1 2 2 = 0 := by linarith [h2 2 1 2 2]
  have n2200 : A 2 2 0 0 = 0 := by linarith [h1 2 2 0 0]
  have n2201 : A 2 2 0 1 = 0 := by linarith [h1 2 2 0 1]
  have n2202 : A 2 2 0 2 = 0 := by linarith [h1 2 2 0 2]
  have n2210 : A 2 2 1 0 = 0 := by linarith [h1 2 2 1 0]
  have n2211 : A 2 2 1 1 = 0 := by linarith [h1 2 2 1 1]
  have n2212 : A 2 2 1 2 = 0 := by linarith [h1 2 2 1 2]
  have n2220 : A 2 2 2 0 = 0 := by linarith [h1 2 2 2 0]
  have n2221 : A 2 2 2 1 = 0 := by linarith [h1 2 2 2 1]
  have n2222 : A 2 2 2 2 = 0 := by linarith [h1 2 2 2 2]
  fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, mixSchouten, mixScal,
      mixRic, Fin.sum_univ_three, ite_true, ite_false, n0000, n0001, n0002, n0010, n0011, n0012, n0020, n0021, n0022, n0100, n0110, n0111, n0120, n0121, n0122, n0200, n0210, n0211, n0220, n0221, n0222, n1000, n1001, n1002, n1010, n1011, n1012, n1020, n1021, n1022, n1100, n1101, n1102, n1110, n1111, n1112, n1120, n1121, n1122, n1200, n1210, n1211, n1220, n1221, n1222, n2000, n2001, n2002, n2010, n2011, n2012, n2020, n2021, n2022, n2100, n2101, n2102, n2110, n2111, n2112, n2120, n2121, n2122, n2200, n2201, n2202, n2210, n2211, n2212, n2220, n2221, n2222] <;> ring


end StationaryEnds
