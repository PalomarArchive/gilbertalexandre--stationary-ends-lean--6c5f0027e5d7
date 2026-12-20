module

public import StationaryEnds.TwistAndMonopole

/-!
# The four-dimensional Kaluza–Klein Ricci identity

For a norm `V > 0`, a shift one-form `α` and a Riemannian metric `γ` on an open set of `ℝ³`, the
stationary Lorentzian metric `g₄ = -V (dt + α)² + V⁻¹ γ` on `ℝ × ℝ³` (`stationaryMetric4D`) is
Ricci flat at a point as soon as the three-dimensional Einstein–Ernst system holds there and `dα` is
the twist form of the twist potential `ω`.

* `ricci_eq_ricJet`: the coordinate Ricci tensor of a `C³` metric in terms of its two-jet;
* `kk_ricJet_normal`, `ricci4D_normal`: the Kaluza–Klein identity at a normal point
  (`V = 1`, `α = 0`, `γ = I`);
* `ricci4D_stationaryMetric_eq_zero`: the vacuum equations at an arbitrary point, by an affine
  change of coordinates of `ℝ × ℝ³` (`affA_conj`, `ricci_pull`, `ricci_smul`, `twistComp_aff`);
* `twistForm_closed`: `dF = 0` wherever `Δ_γ ω = 2 V⁻¹ ⟨dV, dω⟩_γ`;
* `exterior_ricci4D_eq_zero`, `exterior_twistForm_closed`: the physical exterior `|y| > 4` of the
  evaluated prescribed-moment solution.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix

/-! ### The Ricci tensor of a two-jet -/

section Jets

variable {n : ℕ}

/-- The second-derivative matrices `(∂ₐ ∂ᵢ g)_{pq}`. -/
noncomputable def d2Mat (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (a i : Fin n) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q => pd a (pd i (fun y => g y p q)) x

/-- The derivative `∂ₐ Γᵏᵢⱼ` of the Christoffel symbols of a two-jet `(H = g⁻¹, ∂g, ∂∂g)`. -/
noncomputable def dchrJet (H : Matrix (Fin n) (Fin n) ℝ) (dG : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (d2G : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) (a k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, ((-(H * dG a * H)) k l * (dG i l j + dG j l i - dG l i j) +
    H k l * (d2G a i l j + d2G a j l i - d2G a l i j))

/-- The Ricci tensor of a two-jet. -/
noncomputable def ricJet (H : Matrix (Fin n) (Fin n) ℝ) (dG : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (d2G : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) (l j : Fin n) : ℝ :=
  ricAt (chrAt H dG) (dchrJet H dG d2G) l j

variable {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

theorem dchrArr_eq_dchrJet (h : MetricC3 g gi x) :
    dchrArr g gi x = dchrJet (gi x) (fun a => dMat g a x) (fun a i => d2Mat g a i x) := by
  funext a k i j
  have hN := h.metricNear
  have hd : ∀ p q r, DifferentiableAt ℝ (pd p (fun y => g y q r)) x := fun p q r =>
    (h.contDiffAt_pdg p q r).differentiableAt (by norm_num)
  have hS : ∀ l, DifferentiableAt ℝ (fun y => pd i (fun z => g z l j) y + pd j (fun z => g z l i) y -
      pd l (fun z => g z i j) y) x := fun l => ((hd i l j).fun_add (hd j l i)).fun_sub (hd l i j)
  have hT : ∀ l, DifferentiableAt ℝ (fun y => gi y k l * (pd i (fun z => g z l j) y +
      pd j (fun z => g z l i) y - pd l (fun z => g z i j) y)) x := fun l =>
    (hN.diffInv k l).fun_mul (hS l)
  simp only [dchrArr, christoffel_eq]
  rw [pd_const_mul (DifferentiableAt.fun_sum fun l _ => hT l), pd_sum _ fun l _ => hT l]
  simp only [dchrJet]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_mul (hN.diffInv k l) (hS l), pd_sub ((hd i l j).fun_add (hd j l i)) (hd l i j),
    pd_add (hd i l j) (hd j l i)]
  have e : pd a (fun y => gi y k l) x = dMat gi a x k l := by simp only [dMat, Matrix.of_apply]
  rw [e, hN.dMat_inv]
  simp only [dMat, d2Mat, Matrix.of_apply]

theorem ricci_eq_ricJet (h : MetricC3 g gi x) (l j : Fin n) :
    ricci g gi l j x = ricJet (gi x) (fun a => dMat g a x) (fun a i => d2Mat g a i x) l j := by
  rw [ricJet, ← dchrArr_eq_dchrJet h]
  rfl

end Jets

/-! ### The Kaluza–Klein identity at a normal point -/

section NormalPoint

/-- The symmetric block matrix `[[s, vᵀ], [v, N]]`. -/
def blk4 (s : ℝ) (v : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s, v 0, v 1, v 2; v 0, N 0 0, N 0 1, N 0 2; v 1, N 1 0, N 1 1, N 1 2; v 2, N 2 0, N 2 1, N 2 2]

/-- The Minkowski metric `diag(-1, 1, 1, 1)`. -/
def eta4 : Matrix (Fin 4) (Fin 4) ℝ := blk4 (-1) 0 1

theorem eta4_mul_blk4_mul_eta4 (s : ℝ) (v : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) :
    eta4 * blk4 s v N * eta4 = blk4 s (-v) N := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [eta4, blk4, Matrix.mul_apply, Fin.sum_univ_four]

theorem levi_eq : levi = fun i j k => (![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
    ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] :
      Fin 3 → Fin 3 → Fin 3 → ℝ) i j k := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [levi]

/-- The twist derivative `Tₘₖ` (`∂ₘ F_{ij} = ε_{ijk} Tₘₖ` at a normal point). -/
noncomputable def twT (V1 w1 : Fin 3 → ℝ) (w2 : Fin 3 → Fin 3 → ℝ) (d1 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (m k : Fin 3) : ℝ :=
  (1 / 2) * (∑ i, d1 i i m) * w1 k - 2 * V1 m * w1 k + w2 m k - ∑ l, d1 k l m * w1 l

/-- `ε_{ijk} Tₘₖ`. -/
noncomputable def twA (T : Fin 3 → Fin 3 → ℝ) (m i j : Fin 3) : ℝ := ∑ k, levi i j k * T m k

/-- The second derivatives `∂ₘ∂ᵢαⱼ` from their totally symmetric part `S` and the twist
derivative `T`. -/
noncomputable def bJet (S : Fin 3 → Fin 3 → Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) (m i j : Fin 3) : ℝ :=
  S m i j + (1 / 3) * (twA T m i j + twA T i m j)

/-- The first derivatives `∂_μ g₄` at a normal point. -/
noncomputable def dG4 (V1 : Fin 3 → ℝ) (a : Fin 3 → Fin 3 → ℝ) (d1 : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let J : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun k =>
    blk4 (-V1 k) (fun i => -a k i) (Matrix.of fun i j => -V1 k * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      d1 i j k)
  ![0, J 0, J 1, J 2]

/-- The second derivatives `∂_μ ∂_ν g₄` at a normal point. -/
noncomputable def d2G4 (V1 : Fin 3 → ℝ) (V2 : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → Fin 3 → ℝ)
    (b : Fin 3 → Fin 3 → Fin 3 → ℝ) (d1 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let K : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun l k =>
    blk4 (-V2 l k) (fun i => -(V1 k * a l i + V1 l * a k i + b l k i))
      (Matrix.of fun i j => (2 * V1 l * V1 k - V2 l k) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
        V1 k * d1 i j l - V1 l * d1 i j k + c i j l k - (a l j * a k i + a l i * a k j))
  ![![0, 0, 0, 0], ![0, K 0 0, K 0 1, K 0 2], ![0, K 1 0, K 1 1, K 1 2], ![0, K 2 0, K 2 1, K 2 2]]

/-- The first derivatives `∂ₖγ` at a point. -/
def dG3 (d1 : Fin 3 → Fin 3 → Fin 3 → ℝ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun k => Matrix.of fun i j => d1 i j k

/-- The second derivatives `∂ₗ∂ₖγ` at a point. -/
def d2G3 (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun l k => Matrix.of fun i j => c i j l k

theorem eta4_conj_dG4 (V1 : Fin 3 → ℝ) (a : Fin 3 → Fin 3 → ℝ) (d1 : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (μ : Fin 4) : eta4 * dG4 V1 a d1 μ * eta4 = ![0,
      blk4 (-V1 0) (fun i => a 0 i) (Matrix.of fun i j => -V1 0 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        d1 i j 0),
      blk4 (-V1 1) (fun i => a 1 i) (Matrix.of fun i j => -V1 1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        d1 i j 1),
      blk4 (-V1 2) (fun i => a 2 i) (Matrix.of fun i j => -V1 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        d1 i j 2)] μ := by
  fin_cases μ <;> simp only [dG4] <;>
    simp [eta4_mul_blk4_mul_eta4, neg_neg, Pi.neg_def]

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **The Kaluza–Klein identity for two-jets at a normal point.** If the three-dimensional jets
satisfy `Ric(γ)ᵢⱼ = ½ (∂ᵢV ∂ⱼV + ∂ᵢω ∂ⱼω)`, `Δ V = |∇V|² - |∇ω|²`, `∂ₖαᵢ - ∂ᵢαₖ = ε_{kij} ∂ⱼω`
and the second derivatives of `α` have the twist derivative as antisymmetric part, then the
four-dimensional Ricci tensor of the two-jet of `-V (dt + α)² + V⁻¹γ` vanishes. -/
theorem kk_ricJet_normal (V1 w1 : Fin 3 → ℝ) (V2 w2 a : Fin 3 → Fin 3 → ℝ)
    (d1 S : Fin 3 → Fin 3 → Fin 3 → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hV2 : ∀ k l, V2 k l = V2 l k) (hw2 : ∀ k l, w2 k l = w2 l k)
    (hd1 : ∀ i j k, d1 i j k = d1 j i k) (hc1 : ∀ i j l k, c i j l k = c j i l k)
    (hc2 : ∀ i j l k, c i j l k = c i j k l) (hS1 : ∀ m i j, S m i j = S i m j)
    (hS2 : ∀ m i j, S m i j = S m j i)
    (ha : ∀ k i, a k i - a i k = ∑ j, levi k i j * w1 j)
    (hE : ∀ i j, ricJet 1 (dG3 d1) (d2G3 c) i j = (1 / 2) * (V1 i * V1 j + w1 i * w1 j))
    (hEV : ∑ i, (V2 i i - ∑ k, chrAt 1 (dG3 d1) k i i * V1 k) = ∑ i, V1 i ^ 2 - ∑ i, w1 i ^ 2)
    (μ ν : Fin 4) :
    ricJet eta4 (dG4 V1 a d1) (d2G4 V1 V2 a (bJet S (twT V1 w1 w2 d1)) d1 c) μ ν = 0 := by
  have ha10 : a 1 0 = a 0 1 - w1 2 := by
    have := ha 1 0; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  have ha20 : a 2 0 = a 0 2 + w1 1 := by
    have := ha 2 0; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  have ha21 : a 2 1 = a 1 2 - w1 0 := by
    have := ha 2 1; simp [levi_eq, Fin.sum_univ_three] at this; linarith
  have e00 := hE 0 0
  have e01 := hE 0 1
  have e02 := hE 0 2
  have e11 := hE 1 1
  have e12 := hE 1 2
  have e22 := hE 2 2
  simp only [ricJet, ricAt, riemAt, chrAt, dchrJet, Fin.sum_univ_three, dG3, d2G3, Matrix.of_apply,
    Matrix.mul_apply, Matrix.one_apply, Matrix.neg_apply] at e00 e01 e02 e11 e12 e22 hEV
  norm_num at e00 e01 e02 e11 e12 e22 hEV
  simp only [hV2 1 0, hV2 2 0, hV2 2 1, hw2 1 0, hw2 2 0, hw2 2 1, hd1 1 0 0, hd1 1 0 1, hd1 1 0 2, hd1 2 0 0, hd1 2 0 1, hd1 2 0 2, hd1 2 1 0, hd1 2 1 1, hd1 2 1 2, hc1 1 0 0 0, hc1 1 0 0 1, hc1 1 0 0 2, hc1 1 0 1 0, hc1 1 0 1 1, hc1 1 0 1 2, hc1 1 0 2 0, hc1 1 0 2 1, hc1 1 0 2 2, hc1 2 0 0 0, hc1 2 0 0 1, hc1 2 0 0 2, hc1 2 0 1 0, hc1 2 0 1 1, hc1 2 0 1 2, hc1 2 0 2 0, hc1 2 0 2 1, hc1 2 0 2 2, hc1 2 1 0 0, hc1 2 1 0 1, hc1 2 1 0 2, hc1 2 1 1 0, hc1 2 1 1 1, hc1 2 1 1 2, hc1 2 1 2 0, hc1 2 1 2 1, hc1 2 1 2 2, hc2 0 0 1 0, hc2 0 0 2 0, hc2 0 0 2 1, hc2 0 1 1 0, hc2 0 1 2 0, hc2 0 1 2 1, hc2 0 2 1 0, hc2 0 2 2 0, hc2 0 2 2 1, hc2 1 0 1 0, hc2 1 0 2 0, hc2 1 0 2 1, hc2 1 1 1 0, hc2 1 1 2 0, hc2 1 1 2 1, hc2 1 2 1 0, hc2 1 2 2 0, hc2 1 2 2 1, hc2 2 0 1 0, hc2 2 0 2 0, hc2 2 0 2 1, hc2 2 1 1 0, hc2 2 1 2 0, hc2 2 1 2 1, hc2 2 2 1 0, hc2 2 2 2 0, hc2 2 2 2 1, hS1 1 0 0, hS1 1 0 1, hS1 1 0 2, hS1 2 0 0, hS1 2 0 1, hS1 2 0 2, hS1 2 1 0, hS1 2 1 1, hS1 2 1 2, hS2 0 1 0, hS2 0 2 0, hS2 0 2 1, hS2 1 1 0, hS2 1 2 0, hS2 1 2 1, hS2 2 1 0, hS2 2 2 0, hS2 2 2 1] at e00 e01 e02 e11 e12 e22 hEV
  unfold ricJet ricAt riemAt dchrJet
  simp only [eta4_conj_dG4]
  fin_cases μ <;> fin_cases ν <;>
    simp [chrAt, Fin.sum_univ_four, eta4, blk4, dG4, d2G4, bJet, twA, twT, levi_eq,
      Fin.sum_univ_three, Matrix.one_apply] <;>
    simp only [hV2 1 0, hV2 2 0, hV2 2 1, hw2 1 0, hw2 2 0, hw2 2 1, hd1 1 0 0, hd1 1 0 1, hd1 1 0 2, hd1 2 0 0, hd1 2 0 1, hd1 2 0 2, hd1 2 1 0, hd1 2 1 1, hd1 2 1 2, hc1 1 0 0 0, hc1 1 0 0 1, hc1 1 0 0 2, hc1 1 0 1 0, hc1 1 0 1 1, hc1 1 0 1 2, hc1 1 0 2 0, hc1 1 0 2 1, hc1 1 0 2 2, hc1 2 0 0 0, hc1 2 0 0 1, hc1 2 0 0 2, hc1 2 0 1 0, hc1 2 0 1 1, hc1 2 0 1 2, hc1 2 0 2 0, hc1 2 0 2 1, hc1 2 0 2 2, hc1 2 1 0 0, hc1 2 1 0 1, hc1 2 1 0 2, hc1 2 1 1 0, hc1 2 1 1 1, hc1 2 1 1 2, hc1 2 1 2 0, hc1 2 1 2 1, hc1 2 1 2 2, hc2 0 0 1 0, hc2 0 0 2 0, hc2 0 0 2 1, hc2 0 1 1 0, hc2 0 1 2 0, hc2 0 1 2 1, hc2 0 2 1 0, hc2 0 2 2 0, hc2 0 2 2 1, hc2 1 0 1 0, hc2 1 0 2 0, hc2 1 0 2 1, hc2 1 1 1 0, hc2 1 1 2 0, hc2 1 1 2 1, hc2 1 2 1 0, hc2 1 2 2 0, hc2 1 2 2 1, hc2 2 0 1 0, hc2 2 0 2 0, hc2 2 0 2 1, hc2 2 1 1 0, hc2 2 1 2 0, hc2 2 1 2 1, hc2 2 2 1 0, hc2 2 2 2 0, hc2 2 2 2 1, hS1 1 0 0, hS1 1 0 1, hS1 1 0 2, hS1 2 0 0, hS1 2 0 1, hS1 2 0 2, hS1 2 1 0, hS1 2 1 1, hS1 2 1 2, hS2 0 1 0, hS2 0 2 0, hS2 0 2 1, hS2 1 1 0, hS2 1 2 0, hS2 1 2 1, hS2 2 1 0, hS2 2 2 0, hS2 2 2 1, ha10, ha20, ha21]
  · linear_combination (1 / 2 : ℝ) * hEV
  · ring
  · ring
  · ring
  · ring
  · linear_combination (1 / 2 : ℝ) * hEV + e00
  · linear_combination e01
  · linear_combination e02
  · ring
  · linear_combination e01
  · linear_combination (1 / 2 : ℝ) * hEV + e11
  · linear_combination e12
  · ring
  · linear_combination e02
  · linear_combination e12
  · linear_combination (1 / 2 : ℝ) * hEV + e22

end NormalPoint

/-! ### Second derivatives of products -/

section SecondDerivatives

variable {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}

theorem pd_neg (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pd i (fun y => -f y) x = -pd i f x := by
  rw [pd_of_hasFDerivAt (f := fun y => -f y) hf.hasFDerivAt.neg, pd]
  rfl

theorem differentiableAt_pd_of_c2 (hf : ContDiffAt ℝ 2 f x) (k : Fin n) :
    DifferentiableAt ℝ (pd k f) x :=
  (contDiffAt_pd hf (m := 1) (by norm_num) k).differentiableAt (by norm_num)

theorem eventually_differentiableAt_of_c2 (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

theorem pd2_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (l k : Fin n) :
    pd l (pd k (fun y => f y * g y)) x = pd l (pd k f) x * g x + pd k f x * pd l g x +
      pd l f x * pd k g x + f x * pd l (pd k g) x := by
  have hev : pd k (fun y => f y * g y) =ᶠ[𝓝 x] fun y => pd k f y * g y + f y * pd k g y := by
    filter_upwards [eventually_differentiableAt_of_c2 hf, eventually_differentiableAt_of_c2 hg]
      with y hy1 hy2
    exact pd_mul hy1 hy2 k
  have hpf := differentiableAt_pd_of_c2 hf k
  have hpg := differentiableAt_pd_of_c2 hg k
  have hfd := hf.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  rw [pd_congr hev l, pd_add (hpf.fun_mul hgd) (hfd.fun_mul hpg), pd_mul hpf hgd, pd_mul hfd hpg]
  ring

theorem pd2_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (l k : Fin n) :
    pd l (pd k (fun y => f y - g y)) x = pd l (pd k f) x - pd l (pd k g) x := by
  have hev : pd k (fun y => f y - g y) =ᶠ[𝓝 x] fun y => pd k f y - pd k g y := by
    filter_upwards [eventually_differentiableAt_of_c2 hf, eventually_differentiableAt_of_c2 hg]
      with y hy1 hy2
    exact pd_sub hy1 hy2 k
  rw [pd_congr hev l, pd_sub (differentiableAt_pd_of_c2 hf k) (differentiableAt_pd_of_c2 hg k)]

theorem pd2_neg (hf : ContDiffAt ℝ 2 f x) (l k : Fin n) :
    pd l (pd k (fun y => -f y)) x = -pd l (pd k f) x := by
  have hev : pd k (fun y => -f y) =ᶠ[𝓝 x] fun y => -pd k f y := by
    filter_upwards [eventually_differentiableAt_of_c2 hf] with y hy
    exact pd_neg hy k
  rw [pd_congr hev l, pd_neg (differentiableAt_pd_of_c2 hf k)]

theorem pd_sq (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pd i (fun y => f y ^ 2) x = 2 * f x * pd i f x := by
  have e : (fun y => f y ^ 2) = fun y => f y * f y := funext fun y => sq _
  rw [e, pd_mul hf hf]; ring

theorem pd2_inv (hf : ContDiffAt ℝ 2 f x) (hx : f x ≠ 0) (l k : Fin n) :
    pd l (pd k (fun y => (f y)⁻¹)) x =
      2 * (f x ^ 3)⁻¹ * pd l f x * pd k f x - (f x ^ 2)⁻¹ * pd l (pd k f) x := by
  have hne : ∀ᶠ y in 𝓝 x, f y ≠ 0 :=
    (hf.continuousAt).eventually (isOpen_ne.mem_nhds hx)
  have hev : pd k (fun y => (f y)⁻¹) =ᶠ[𝓝 x] fun y => -((f y ^ 2)⁻¹ * pd k f y) := by
    filter_upwards [eventually_differentiableAt_of_c2 hf, hne] with y hy1 hy2
    rw [pd_inv_fun hy1 hy2]; ring
  have hfd := hf.differentiableAt (by norm_num)
  have hsq : DifferentiableAt ℝ (fun y => f y ^ 2) x := hfd.pow 2
  have hsq0 : f x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hisq : DifferentiableAt ℝ (fun y => (f y ^ 2)⁻¹) x := hsq.inv hsq0
  have hpf := differentiableAt_pd_of_c2 hf k
  rw [pd_congr hev l, pd_neg (hisq.fun_mul hpf), pd_mul hisq hpf,
    pd_inv_fun (f := fun y => f y ^ 2) hsq hsq0, pd_sq hfd]
  field_simp
  ring

end SecondDerivatives

/-! ### The stationary metric as a field on `ℝ × ℝ³` -/

section Fields

/-- The spatial part `y` of a spacetime point `p = (t, y)`. -/
def spat (p : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => p i.succ

/-- The spatial projection as a continuous linear map. -/
def spatL : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

theorem spatL_apply (p : Fin 4 → ℝ) : spatL p = spat p := rfl

theorem spatL_single_zero : spatL (Pi.single 0 1) = 0 := by
  funext i
  simp [spatL, Fin.succ_ne_zero]

theorem spatL_single_succ (k : Fin 3) : spatL (Pi.single k.succ 1) = Pi.single k 1 := by
  funext i
  simp [spatL, Pi.single_apply, Fin.succ_inj]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem hasFDerivAt_spat {f : (Fin 3 → ℝ) → W} {p : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (spat p)) :
    HasFDerivAt (fun q => f (spat q)) ((fderiv ℝ f (spat p)).comp spatL) p :=
  hf.hasFDerivAt.comp p spatL.hasFDerivAt

theorem pd_spat_zero {f : (Fin 3 → ℝ) → W} {p : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f (spat p)) :
    pd 0 (fun q => f (spat q)) p = 0 := by
  rw [pd_of_hasFDerivAt (hasFDerivAt_spat hf), ContinuousLinearMap.comp_apply, spatL_single_zero,
    map_zero]

theorem pd_spat_succ {f : (Fin 3 → ℝ) → W} {p : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f (spat p))
    (k : Fin 3) : pd k.succ (fun q => f (spat q)) p = pd k f (spat p) := by
  rw [pd_of_hasFDerivAt (hasFDerivAt_spat hf), ContinuousLinearMap.comp_apply, spatL_single_succ]
  rfl

theorem eventually_spat {P : (Fin 3 → ℝ) → Prop} {p : Fin 4 → ℝ}
    (h : ∀ᶠ y in 𝓝 (spat p), P y) : ∀ᶠ q in 𝓝 p, P (spat q) :=
  (spatL.continuous.tendsto p).eventually h

theorem contDiffAt_spat {k : WithTop ℕ∞} {f : (Fin 3 → ℝ) → ℝ} {p : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ k f (spat p)) : ContDiffAt ℝ k (fun q => f (spat q)) p :=
  hf.comp p spatL.contDiff.contDiffAt

/-- The stationary metric `-V (dt + α)² + V⁻¹ γ` as a field on `ℝ × ℝ³`. -/
noncomputable def stat4 (V : (Fin 3 → ℝ) → ℝ) (α : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (γ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  stationaryMetric4D (V (spat p)) (α (spat p)) (γ (spat p))

/-- Its inverse field. -/
noncomputable def stat4Inv (V : (Fin 3 → ℝ) → ℝ) (α : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  stationaryMetric4DInv (V (spat p)) (α (spat p)) (γi (spat p))

theorem stationaryMetric4DInv_zero_zero (V : ℝ) (α : Fin 3 → ℝ) (γi : Matrix (Fin 3) (Fin 3) ℝ) :
    stationaryMetric4DInv V α γi 0 0 = -V⁻¹ + V * (α ⬝ᵥ (γi *ᵥ α)) := rfl

theorem stationaryMetric4DInv_zero_succ (V : ℝ) (α : Fin 3 → ℝ) (γi : Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin 3) : stationaryMetric4DInv V α γi 0 j.succ = -V * (α ᵥ* γi) j := by
  fin_cases j <;> rfl

theorem stationaryMetric4DInv_succ_zero (V : ℝ) (α : Fin 3 → ℝ) (γi : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) : stationaryMetric4DInv V α γi i.succ 0 = -V * (γi *ᵥ α) i := by
  fin_cases i <;> rfl

theorem stationaryMetric4DInv_succ_succ (V : ℝ) (α : Fin 3 → ℝ) (γi : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : stationaryMetric4DInv V α γi i.succ j.succ = V * γi i j := by
  fin_cases i <;> fin_cases j <;> rfl

variable {V : (Fin 3 → ℝ) → ℝ} {α : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}

theorem contDiffAt_stationaryMetric4D_entry (hV : ContDiffAt ℝ 3 V y) (hV0 : V y ≠ 0)
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) y) (hγ : ∀ i j, ContDiffAt ℝ 3 (fun z => γ z i j) y)
    (r s : Fin 4) : ContDiffAt ℝ 3 (fun z => stationaryMetric4D (V z) (α z) (γ z) r s) y := by
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s
  · simp only [stationaryMetric4D_zero_zero]; exact hV.neg
  · simp only [stationaryMetric4D_zero_succ]; exact hV.neg.mul (hα j)
  · simp only [stationaryMetric4D_succ_zero]; exact hV.neg.mul (hα i)
  · simp only [stationaryMetric4D_succ_succ]
    exact ((hV.inv hV0).mul (hγ i j)).sub ((hV.mul (hα i)).mul (hα j))

theorem contDiffAt_stationaryMetric4DInv_entry (hV : ContDiffAt ℝ 3 V y) (hV0 : V y ≠ 0)
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) y) (hγi : ∀ i j, ContDiffAt ℝ 3 (fun z => γi z i j) y)
    (r s : Fin 4) : ContDiffAt ℝ 3 (fun z => stationaryMetric4DInv (V z) (α z) (γi z) r s) y := by
  have hmv : ∀ i, ContDiffAt ℝ 3 (fun z => (γi z *ᵥ α z) i) y := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hγi i j).mul (hα j)
  have hvm : ∀ j, ContDiffAt ℝ 3 (fun z => (α z ᵥ* γi z) j) y := fun j => by
    simp only [Matrix.vecMul, dotProduct]
    exact ContDiffAt.sum fun i _ => (hα i).mul (hγi i j)
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s
  · simp only [stationaryMetric4DInv_zero_zero]
    refine (hV.inv hV0).neg.add (hV.mul ?_)
    simp only [dotProduct]
    exact ContDiffAt.sum fun i _ => (hα i).mul (hmv i)
  · simp only [stationaryMetric4DInv_zero_succ]; exact hV.neg.mul (hvm j)
  · simp only [stationaryMetric4DInv_succ_zero]; exact hV.neg.mul (hmv i)
  · simp only [stationaryMetric4DInv_succ_succ]; exact hV.mul (hγi i j)

/-- The stationary metric field of `C³` data with `V ≠ 0` is a `C³` metric field. -/
theorem metricC3_stat4 {p : Fin 4 → ℝ} (hV : ContDiffAt ℝ 3 V (spat p)) (hV0 : V (spat p) ≠ 0)
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p)) (hγ : MetricC3 γ γi (spat p)) :
    MetricC3 (stat4 V α γ) (stat4Inv V α γi) p where
  smooth r s := contDiffAt_spat (f := fun z => stationaryMetric4D (V z) (α z) (γ z) r s)
    (contDiffAt_stationaryMetric4D_entry hV hV0 hα hγ.smooth r s)
  smoothInv r s := contDiffAt_spat (f := fun z => stationaryMetric4DInv (V z) (α z) (γi z) r s)
    (contDiffAt_stationaryMetric4DInv_entry hV hV0 hα hγ.smoothInv r s)
  inv := by
    have hne : ∀ᶠ z in 𝓝 (spat p), V z ≠ 0 := hV.continuousAt.eventually (isOpen_ne.mem_nhds hV0)
    filter_upwards [eventually_spat hne, eventually_spat hγ.inv] with q h1 h2
    exact stationaryMetric4D_mul_inv h1 h2
  symm := by
    filter_upwards [eventually_spat hγ.symm] with q h
    exact stationaryMetric4D_transpose h

end Fields

/-! ### The two-jet of the stationary metric at a normal point -/

section NormalJets

theorem blk4_zero_zero (s : ℝ) (v : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) :
    blk4 s v N 0 0 = s := rfl

theorem blk4_zero_succ (s : ℝ) (v : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    blk4 s v N 0 j.succ = v j := by
  fin_cases j <;> rfl

theorem blk4_succ_zero (s : ℝ) (v : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    blk4 s v N i.succ 0 = v i := by
  fin_cases i <;> rfl

theorem blk4_succ_succ (s : ℝ) (v : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    blk4 s v N i.succ j.succ = N i j := by
  fin_cases i <;> fin_cases j <;> rfl

variable (V1 : Fin 3 → ℝ) (V2 a : Fin 3 → Fin 3 → ℝ) (b d1 : Fin 3 → Fin 3 → Fin 3 → ℝ)
  (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)

theorem dG4_zero : dG4 V1 a d1 0 = 0 := rfl

theorem dG4_succ (k : Fin 3) : dG4 V1 a d1 k.succ = blk4 (-V1 k) (fun i => -a k i)
    (Matrix.of fun i j => -V1 k * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + d1 i j k) := by
  fin_cases k <;> rfl

theorem d2G4_zero_left (ν : Fin 4) : d2G4 V1 V2 a b d1 c 0 ν = 0 := by
  fin_cases ν <;> rfl

theorem d2G4_succ_zero (l : Fin 3) : d2G4 V1 V2 a b d1 c l.succ 0 = 0 := by
  fin_cases l <;> rfl

theorem d2G4_succ_succ (l k : Fin 3) : d2G4 V1 V2 a b d1 c l.succ k.succ =
    blk4 (-V2 l k) (fun i => -(V1 k * a l i + V1 l * a k i + b l k i))
      (Matrix.of fun i j => (2 * V1 l * V1 k - V2 l k) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
        V1 k * d1 i j l - V1 l * d1 i j k + c i j l k - (a l j * a k i + a l i * a k j)) := by
  fin_cases l <;> fin_cases k <;> rfl

variable {V : (Fin 3 → ℝ) → ℝ} {α : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {γ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}

/-- The first derivatives of the entries of the stationary metric at a normal point. -/
theorem pd_entry_normal (hV : ContDiffAt ℝ 3 V y) (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) y)
    (hγ : ∀ i j, ContDiffAt ℝ 3 (fun z => γ z i j) y) (hV1 : V y = 1) (hα0 : α y = 0)
    (hγ1 : γ y = 1) (k : Fin 3) (r s : Fin 4) :
    pd k (fun z => stationaryMetric4D (V z) (α z) (γ z) r s) y =
      dG4 (fun k => pd k V y) (fun k i => pd k (fun z => α z i) y)
        (fun i j k => pd k (fun z => γ z i j) y) k.succ r s := by
  have hVd : DifferentiableAt ℝ V y := hV.differentiableAt (by norm_num)
  have hαd : ∀ i, DifferentiableAt ℝ (fun z => α z i) y := fun i =>
    (hα i).differentiableAt (by norm_num)
  have hγd : ∀ i j, DifferentiableAt ℝ (fun z => γ z i j) y := fun i j =>
    (hγ i j).differentiableAt (by norm_num)
  have hα0' : ∀ i, α y i = 0 := fun i => by rw [hα0]; rfl
  rw [dG4_succ]
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s
  · simp only [stationaryMetric4D_zero_zero, blk4_zero_zero]
    exact pd_neg hVd k
  · simp only [stationaryMetric4D_zero_succ, blk4_zero_succ]
    rw [pd_mul (f := fun z => -V z) hVd.neg (hαd j), pd_neg hVd, hα0', hV1]; ring
  · simp only [stationaryMetric4D_succ_zero, blk4_succ_zero]
    rw [pd_mul (f := fun z => -V z) hVd.neg (hαd i), pd_neg hVd, hα0', hV1]; ring
  · simp only [stationaryMetric4D_succ_succ, blk4_succ_succ, Matrix.of_apply]
    have hVi : DifferentiableAt ℝ (fun z => (V z)⁻¹) y := hVd.inv (by rw [hV1]; norm_num)
    rw [pd_sub (hVi.fun_mul (hγd i j)) ((hVd.fun_mul (hαd i)).fun_mul (hαd j)),
      pd_mul hVi (hγd i j), pd_mul (hVd.fun_mul (hαd i)) (hαd j), pd_mul hVd (hαd i),
      pd_inv_fun hVd (by rw [hV1]; norm_num), hV1, hα0', hα0', hγ1]
    ring

/-- The second derivatives of the entries of the stationary metric at a normal point. -/
theorem pd2_entry_normal (hV : ContDiffAt ℝ 3 V y) (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) y)
    (hγ : ∀ i j, ContDiffAt ℝ 3 (fun z => γ z i j) y) (hV1 : V y = 1) (hα0 : α y = 0)
    (hγ1 : γ y = 1) (l k : Fin 3) (r s : Fin 4) :
    pd l (pd k (fun z => stationaryMetric4D (V z) (α z) (γ z) r s)) y =
      d2G4 (fun k => pd k V y) (fun l k => pd l (pd k V) y) (fun k i => pd k (fun z => α z i) y)
        (fun l k i => pd l (pd k (fun z => α z i)) y) (fun i j k => pd k (fun z => γ z i j) y)
        (fun i j l k => pd l (pd k (fun z => γ z i j)) y) l.succ k.succ r s := by
  have hV2 : ContDiffAt ℝ 2 V y := hV.of_le (by norm_num)
  have hα2 : ∀ i, ContDiffAt ℝ 2 (fun z => α z i) y := fun i => (hα i).of_le (by norm_num)
  have hγ2 : ∀ i j, ContDiffAt ℝ 2 (fun z => γ z i j) y := fun i j => (hγ i j).of_le (by norm_num)
  have hVd : DifferentiableAt ℝ V y := hV.differentiableAt (by norm_num)
  have hαd : ∀ i, DifferentiableAt ℝ (fun z => α z i) y := fun i =>
    (hα i).differentiableAt (by norm_num)
  have hα0' : ∀ i, α y i = 0 := fun i => by rw [hα0]; rfl
  have hV0 : V y ≠ 0 := by rw [hV1]; norm_num
  rw [d2G4_succ_succ]
  refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) s
  · simp only [stationaryMetric4D_zero_zero, blk4_zero_zero]
    exact pd2_neg hV2 l k
  · simp only [stationaryMetric4D_zero_succ, blk4_zero_succ]
    rw [pd2_mul (f := fun z => -V z) hV2.neg (hα2 j), pd2_neg hV2, pd_neg hVd, pd_neg hVd, hα0', hV1]; ring
  · simp only [stationaryMetric4D_succ_zero, blk4_succ_zero]
    rw [pd2_mul (f := fun z => -V z) hV2.neg (hα2 i), pd2_neg hV2, pd_neg hVd, pd_neg hVd, hα0', hV1]; ring
  · simp only [stationaryMetric4D_succ_succ, blk4_succ_succ, Matrix.of_apply]
    rw [pd2_sub (f := fun z => (V z)⁻¹ * γ z i j) (g := fun z => V z * α z i * α z j)
        ((hV2.inv hV0).mul (hγ2 i j)) ((hV2.mul (hα2 i)).mul (hα2 j)),
      pd2_mul (f := fun z => (V z)⁻¹) (hV2.inv hV0) (hγ2 i j),
      pd2_mul (f := fun z => V z * α z i) (hV2.mul (hα2 i)) (hα2 j), pd2_inv hV2 hV0,
      pd_inv_fun hVd hV0, pd_inv_fun hVd hV0, pd_mul hVd (hαd i), pd_mul hVd (hαd i), hV1, hα0',
      hα0', hγ1]
    ring

theorem dMat_stat4_normal {p : Fin 4 → ℝ} (hV : ContDiffAt ℝ 3 V (spat p))
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p))
    (hγ : ∀ i j, ContDiffAt ℝ 3 (fun z => γ z i j) (spat p)) (hV1 : V (spat p) = 1)
    (hα0 : α (spat p) = 0) (hγ1 : γ (spat p) = 1) :
    (fun μ => dMat (stat4 V α γ) μ p) = dG4 (fun k => pd k V (spat p))
      (fun k i => pd k (fun z => α z i) (spat p)) (fun i j k => pd k (fun z => γ z i j) (spat p)) := by
  have hV0 : V (spat p) ≠ 0 := by rw [hV1]; norm_num
  funext μ
  ext r s
  have hE := (contDiffAt_stationaryMetric4D_entry hV hV0 hα hγ r s).differentiableAt
    (by norm_num)
  simp only [dMat, Matrix.of_apply]
  change pd μ (fun q => (fun z => stationaryMetric4D (V z) (α z) (γ z) r s) (spat q)) p = _
  refine Fin.cases ?_ (fun k => ?_) μ
  · rw [pd_spat_zero hE, dG4_zero]; rfl
  · rw [pd_spat_succ hE k]
    exact pd_entry_normal hV hα hγ hV1 hα0 hγ1 k r s

theorem d2Mat_stat4_normal {p : Fin 4 → ℝ} (hV : ContDiffAt ℝ 3 V (spat p))
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p))
    (hγ : ∀ i j, ContDiffAt ℝ 3 (fun z => γ z i j) (spat p)) (hV1 : V (spat p) = 1)
    (hα0 : α (spat p) = 0) (hγ1 : γ (spat p) = 1) :
    (fun μ ν => d2Mat (stat4 V α γ) μ ν p) = d2G4 (fun k => pd k V (spat p))
      (fun l k => pd l (pd k V) (spat p)) (fun k i => pd k (fun z => α z i) (spat p))
      (fun l k i => pd l (pd k (fun z => α z i)) (spat p))
      (fun i j k => pd k (fun z => γ z i j) (spat p))
      (fun i j l k => pd l (pd k (fun z => γ z i j)) (spat p)) := by
  have hV0 : V (spat p) ≠ 0 := by rw [hV1]; norm_num
  funext μ ν
  ext r s
  set E : (Fin 3 → ℝ) → ℝ := fun z => stationaryMetric4D (V z) (α z) (γ z) r s with hEdef
  have hE3 : ContDiffAt ℝ 3 E (spat p) := contDiffAt_stationaryMetric4D_entry hV hV0 hα hγ r s
  have hEev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ E (spat q) :=
    eventually_spat (eventually_differentiableAt_of_c2 (hE3.of_le (by norm_num)))
  simp only [d2Mat, Matrix.of_apply]
  change pd μ (pd ν (fun q => E (spat q))) p = _
  refine Fin.cases ?_ (fun k => ?_) ν
  · have hev : pd 0 (fun q => E (spat q)) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hEev] with q hq
      exact pd_spat_zero hq
    rw [pd_eventually_const hev]
    refine Fin.cases ?_ (fun l => ?_) μ
    · rw [d2G4_zero_left]; rfl
    · rw [d2G4_succ_zero]; rfl
  · have hev : pd k.succ (fun q => E (spat q)) =ᶠ[𝓝 p] fun q => pd k E (spat q) := by
      filter_upwards [hEev] with q hq
      exact pd_spat_succ hq k
    have hdk : DifferentiableAt ℝ (pd k E) (spat p) :=
      differentiableAt_pd_of_c2 (hE3.of_le (by norm_num)) k
    rw [pd_congr hev μ]
    refine Fin.cases ?_ (fun l => ?_) μ
    · rw [pd_spat_zero hdk, d2G4_zero_left]; rfl
    · rw [pd_spat_succ hdk l]
      exact pd2_entry_normal hV hα hγ hV1 hα0 hγ1 l k r s

end NormalJets

/-! ### Vacuum at a normal point -/

section NormalVacuum

variable {V ω : (Fin 3 → ℝ) → ℝ} {α : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}

theorem stationaryMetric4DInv_normal : stationaryMetric4DInv 1 0 1 = eta4 := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [stationaryMetric4DInv, eta4, blk4]

theorem invQuad_one {n : ℕ} (u : Fin n → ℝ) : invQuad 1 u u = ∑ i, u i ^ 2 := by
  simp only [invQuad, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sq]

/-- **Kaluza–Klein vacuum at a normal point.** At a point with `V = 1`, `α = 0`, `γ = I`, the
three-dimensional Einstein–Ernst equations `Ric(γ) = (dV dV + dω dω)/(2V²)`,
`Δ_γ V = V⁻¹(|dV|² - |dω|²)` and the twist relation `dα = F` near the point make the stationary
metric `-V (dt + α)² + V⁻¹ γ` Ricci flat at every spacetime point above it. -/
theorem ricci4D_normal {p : Fin 4 → ℝ} (hV : ContDiffAt ℝ 3 V (spat p))
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p)) (hγ : MetricC3 γ γi (spat p))
    (hω : ContDiffAt ℝ 2 ω (spat p)) (hV1 : V (spat p) = 1) (hα0 : α (spat p) = 0)
    (hγ1 : γ (spat p) = 1)
    (hRic : ∀ b d, ricci γ γi b d (spat p) = (pd b V (spat p) * pd d V (spat p) +
      pd b ω (spat p) * pd d ω (spat p)) / (2 * V (spat p) ^ 2))
    (hLap : covLap γ γi V (spat p) = (V (spat p))⁻¹ * (invQuad (γi (spat p)) (grad V (spat p))
      (grad V (spat p)) - invQuad (γi (spat p)) (grad ω (spat p)) (grad ω (spat p))))
    (htw : ∀ᶠ z in 𝓝 (spat p), ∀ i j,
      pd i (fun w => α w j) z - pd j (fun w => α w i) z = twistComp γ γi V ω z i j)
    (μ ν : Fin 4) : ricci (stat4 V α γ) (stat4Inv V α γi) μ ν p = 0 := by
  set y := spat p with hy
  have hN := hγ.metricNear
  have hγi1 : γi y = 1 := by
    have := hN.inv_mul; rw [hγ1, Matrix.mul_one] at this; exact this
  have hV0 : V y ≠ 0 := by rw [hV1]; norm_num
  have hC := metricC3_stat4 hV hV0 hα hγ
  -- the jets
  set V1 : Fin 3 → ℝ := fun k => pd k V y
  set V2 : Fin 3 → Fin 3 → ℝ := fun l k => pd l (pd k V) y
  set w1 : Fin 3 → ℝ := fun k => pd k ω y
  set w2 : Fin 3 → Fin 3 → ℝ := fun l k => pd l (pd k ω) y
  set a : Fin 3 → Fin 3 → ℝ := fun k i => pd k (fun z => α z i) y
  set b : Fin 3 → Fin 3 → Fin 3 → ℝ := fun l k i => pd l (pd k (fun z => α z i)) y
  set d1 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k => pd k (fun z => γ z i j) y
  set c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j l k => pd l (pd k (fun z => γ z i j)) y
  set T := twT V1 w1 w2 d1
  set S : Fin 3 → Fin 3 → Fin 3 → ℝ := fun m i j => (1 / 3) * (b m i j + b i j m + b j m i)
  have hα2 : ∀ i, ContDiffAt ℝ 2 (fun z => α z i) y := fun i => (hα i).of_le (by norm_num)
  have hγ2 : ∀ i j, ContDiffAt ℝ 2 (fun z => γ z i j) y := fun i j =>
    (hγ.smooth i j).of_le (by norm_num)
  -- symmetries of the jets
  have hbs : ∀ m i j, b m i j = b i m j := fun m i j => pd_comm (hα2 j) m i
  have hV2s : ∀ k l, V2 k l = V2 l k := fun k l => pd_comm (hV.of_le (by norm_num)) k l
  have hw2s : ∀ k l, w2 k l = w2 l k := fun k l => pd_comm hω k l
  have hsymev : ∀ i j, (fun z => γ z i j) =ᶠ[𝓝 y] fun z => γ z j i := fun i j =>
    hγ.symm.mono fun z hz => symm_apply_of_transpose hz i j
  have hd1s : ∀ i j k, d1 i j k = d1 j i k := fun i j k => pd_congr (hsymev i j) k
  have hc1s : ∀ i j l k, c i j l k = c j i l k := fun i j l k => by
    have hev : pd k (fun z => γ z i j) =ᶠ[𝓝 y] pd k (fun z => γ z j i) :=
      (hsymev i j).eventuallyEq_nhds.mono fun z hz => pd_congr hz k
    exact pd_congr hev l
  have hc2s : ∀ i j l k, c i j l k = c i j k l := fun i j l k => pd_comm (hγ2 i j) l k
  have hS1 : ∀ m i j, S m i j = S i m j := fun m i j => by
    simp only [S]; rw [hbs m i j, hbs j m i, hbs i j m]; ring
  have hS2 : ∀ m i j, S m i j = S m j i := fun m i j => by
    simp only [S]; rw [hbs m j i, hbs j i m, hbs i m j]; ring
  -- the twist relation and its derivative
  have ha : ∀ k i, a k i - a i k = ∑ j, levi k i j * w1 j := fun k i => by
    have := htw.self_of_nhds k i
    rw [twistComp_normal hγ1 hγi1 hV1] at this
    exact this
  have hpd : ∀ i j, DifferentiableAt ℝ (pd i (fun z => α z j)) y := fun i j =>
    differentiableAt_pd_of_c2 (hα2 j) i
  have hbA : ∀ m i j, b m i j - b m j i = twA T m i j := fun m i j => by
    have hev : (fun z => pd i (fun w => α w j) z - pd j (fun w => α w i) z) =ᶠ[𝓝 y]
        fun z => twistComp γ γi V ω z i j := htw.mono fun z hz => hz i j
    have e := pd_congr hev m
    rw [pd_sub (hpd i j) (hpd j i), pd_twistComp_normal hN hγ1 hV1
      (hV.differentiableAt (by norm_num)) hω] at e
    rw [e]
    simp only [twA, T, twT, Matrix.trace, Matrix.diag, dMat, Matrix.of_apply]
    rfl
  have hbJ : b = bJet S T := by
    funext m i j
    simp only [bJet]
    linear_combination (1 / 3 : ℝ) * hbA m i j + (1 / 3 : ℝ) * hbA i m j +
      (1 / 3 : ℝ) * hbs m i j + (1 / 3 : ℝ) * hbs m j i
  -- the three-dimensional equations at the point
  have hdG3 : (fun l => dMat γ l y) = dG3 d1 := by funext l; ext i j; rfl
  have hd2G3 : (fun l k => d2Mat γ l k y) = d2G3 c := by funext l k; ext i j; rfl
  have hE : ∀ i j, ricJet 1 (dG3 d1) (d2G3 c) i j = (1 / 2) * (V1 i * V1 j + w1 i * w1 j) := by
    intro i j
    have := hRic i j
    rw [ricci_eq_ricJet hγ, hγi1, hdG3, hd2G3, hV1] at this
    rw [this]; ring
  have hEV : ∑ i, (V2 i i - ∑ k, chrAt 1 (dG3 d1) k i i * V1 k) =
      ∑ i, V1 i ^ 2 - ∑ i, w1 i ^ 2 := by
    have := hLap
    simp only [covLap, covLapAt, covHessAt, hγi1, hdG3, hV1, inv_one, one_mul, invQuad_one,
      grad, Matrix.one_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at this
    rw [← this]
  -- the four-dimensional jets
  rw [ricci_eq_ricJet hC, show stat4Inv V α γi p = eta4 by
    rw [stat4Inv, hV1, hα0, hγi1, stationaryMetric4DInv_normal],
    dMat_stat4_normal hV hα hγ.smooth hV1 hα0 hγ1,
    d2Mat_stat4_normal hV hα hγ.smooth hV1 hα0 hγ1]
  change ricJet eta4 (dG4 V1 a d1) (d2G4 V1 V2 a b d1 c) μ ν = 0
  rw [hbJ]
  exact kk_ricJet_normal V1 w1 V2 w2 a d1 S c hV2s hw2s hd1s hc1s hc2s hS1 hS2 ha hE hEV μ ν

end NormalVacuum

/-! ### Linear algebra for the reduction to a normal point -/

section FrameAlgebra

/-- A frame from `G`-orthogonal vectors `u k` with `uₖᵀ G uₖ = q k > 0`. -/
theorem frame_of_orth (G : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ)
    (hq : ∀ k, 0 < q k) (horth : ∀ k l, u k ⬝ᵥ (G *ᵥ u l) = if k = l then q k else 0) :
    (Matrix.of fun i k => u k i / √(q k))ᵀ * G * (Matrix.of fun i k => u k i / √(q k)) = 1 := by
  ext k l
  have e : ((Matrix.of fun i k => u k i / √(q k))ᵀ * G *
      (Matrix.of fun i k => u k i / √(q k))) k l = u k ⬝ᵥ (G *ᵥ u l) / (√(q k) * √(q l)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, horth, Matrix.one_apply]
  split_ifs with h
  · subst h; rw [← sq, Real.sq_sqrt (hq k).le, div_self (hq k).ne']
  · rw [zero_div]

/-- The vectors `e₁`, `-G₁₂ e₁ + G₁₁ e₂` and `adj(G) e₃` of the upper-triangular frame. -/
def frameU (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-G 0 1, G 0 0, 0], ![G 0 1 * G 1 2 - G 0 2 * G 1 1,
    G 0 2 * G 1 0 - G 0 0 * G 1 2, G 0 0 * G 1 1 - G 0 1 * G 1 0]]

/-- Their squared `G`-lengths `G₁₁`, `G₁₁ m`, `m det G` with `m = G₁₁G₂₂ - G₁₂²`. -/
noncomputable def frameQ (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![G 0 0, G 0 0 * (G 0 0 * G 1 1 - G 0 1 * G 1 0), (G 0 0 * G 1 1 - G 0 1 * G 1 0) * G.det]

/-- The upper-triangular `G`-orthonormal frame of a positive-definite `3 × 3` matrix. -/
noncomputable def frameMat (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => frameU G k i / √(frameQ G k)

theorem frameMat_spec {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    (frameMat G)ᵀ * G * frameMat G = 1 ∧ 0 < (frameMat G).det := by
  have hsym : Gᵀ = G := hG.1
  have h10 : G 1 0 = G 0 1 := symm_apply_of_transpose hsym 1 0
  have h20 : G 2 0 = G 0 2 := symm_apply_of_transpose hsym 2 0
  have h21 : G 2 1 = G 1 2 := symm_apply_of_transpose hsym 2 1
  have hqf : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v) := fun v hv => by
    simpa using hG.dotProduct_mulVec_pos hv
  have h00 : 0 < G 0 0 := by
    have := hqf ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using this
  have hm0 : 0 < G 0 0 * G 1 1 - G 0 1 * G 1 0 := by
    have := hqf ![-G 0 1, G 0 0, 0] (by intro h; have := congrFun h 1; simp at this; linarith)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
    have e : G 0 0 * (G 0 0 * G 1 1 - G 0 1 * G 1 0) = -G 0 1 * (G 0 0 * -G 0 1 + G 0 1 * G 0 0 +
        G 0 2 * 0) + G 0 0 * (G 1 0 * -G 0 1 + G 1 1 * G 0 0 + G 1 2 * 0) +
        0 * (G 2 0 * -G 0 1 + G 2 1 * G 0 0 + G 2 2 * 0) := by rw [h10]; ring
    nlinarith
  have hd0 : 0 < G.det := hG.det_pos
  have hq : ∀ k, 0 < frameQ G k := fun k => by
    fin_cases k
    · exact h00
    · exact mul_pos h00 hm0
    · exact mul_pos hm0 hd0
  have horth : ∀ k l, frameU G k ⬝ᵥ (G *ᵥ frameU G l) = if k = l then frameQ G k else 0 := by
    intro k l
    fin_cases k <;> fin_cases l <;>
      simp [frameU, frameQ, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.det_fin_three,
        h10, h20, h21] <;> ring
  refine ⟨frame_of_orth G _ _ hq horth, ?_⟩
  have hdet : (frameMat G).det = (1 / √(frameQ G 0)) * (G 0 0 / √(frameQ G 1)) *
      ((G 0 0 * G 1 1 - G 0 1 * G 1 0) / √(frameQ G 2)) := by
    rw [Matrix.det_fin_three]
    simp [frameMat, frameU]
  rw [hdet]
  have p0 := Real.sqrt_pos.2 (hq 0)
  have p1 := Real.sqrt_pos.2 (hq 1)
  have p2 := Real.sqrt_pos.2 (hq 2)
  exact mul_pos (mul_pos (div_pos one_pos p0) (div_pos h00 p1)) (div_pos hm0 p2)

/-- The **cofactor identity** `ε_{mnq} Mₘᵢ Mₙⱼ (M v)_q = det M ε_{ijk} v_k`. -/
theorem levi_cofactor (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i j : Fin 3) :
    ∑ m, ∑ n, M m i * M n j * ∑ q, levi m n q * (M *ᵥ v) q =
      M.det * ∑ k, levi i j k * v k := by
  rw [levi_eq, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct] <;> ring

/-- The affine frame change `[[λ, cᵀ], [0, M]]` of `ℝ × ℝ³`. -/
def affA (l : ℝ) (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![l, c 0, c 1, c 2; 0, M 0 0, M 0 1, M 0 2; 0, M 1 0, M 1 1, M 1 2; 0, M 2 0, M 2 1, M 2 2]

theorem affA_succ_zero (l : ℝ) (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    affA l c M i.succ 0 = 0 := by
  fin_cases i <;> rfl

theorem affA_succ_succ (l : ℝ) (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    affA l c M i.succ j.succ = M i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem det_affA (l : ℝ) (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (affA l c M).det = l * M.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [affA, Fin.sum_univ_three, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]

/-- The frame change carries the stationary metric to the stationary metric of the rescaled data
`(λ² V, λ⁻¹ (c + Mᵀ α), λ² Mᵀ γ M)`. -/
theorem affA_conj {l v : ℝ} (hl : l ≠ 0) (hv : v ≠ 0) (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (a : Fin 3 → ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    (affA l c M)ᵀ * stationaryMetric4D v a g * affA l c M =
      stationaryMetric4D (l ^ 2 * v) (l⁻¹ • (c + Mᵀ *ᵥ a)) (l ^ 2 • (Mᵀ * g * M)) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [stationaryMetric4D, affA, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.mulVec, dotProduct] <;>
    field_simp <;> ring

/-- `uᵀ H v` as a dot product. -/
theorem invQuad_eq_dotProduct {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    invQuad H u v = u ⬝ᵥ (H *ᵥ v) := by
  simp only [invQuad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem invQuad_smul_mat {n : ℕ} (s : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    invQuad (s • H) u v = s * invQuad H u v := by
  simp only [invQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem invQuad_conj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (H : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    invQuad (M⁻¹ * H * M⁻¹ᵀ) (Mᵀ *ᵥ u) (Mᵀ *ᵥ v) = invQuad H u v := by
  rw [invQuad_eq_dotProduct, invQuad_eq_dotProduct, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hM,
    Matrix.transpose_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM,
    Matrix.one_mul]

theorem eq_zero_of_transpose_mul_mul {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    (h : Aᵀ * R * A = 0) : R = 0 := by
  have e : R = A⁻¹ᵀ * (Aᵀ * R * A) * A⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hA,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA,
      Matrix.mul_one]
  rw [e, h, Matrix.mul_zero, Matrix.zero_mul]

end FrameAlgebra

/-! ### Constant rescaling and affine changes of coordinates -/

section ScalingAffine

variable {n : ℕ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {s : ℝ}

theorem pd_smul_const {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hs : s ≠ 0) (i : Fin n) :
    pd i (fun y => s * f y) x = s * pd i f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact pd_const_mul hf s i
  · have hsf : ¬ DifferentiableAt ℝ (fun y => s * f y) x := fun h => hf (by
      have := h.const_mul s⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hs] using this)
    simp only [pd, fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hsf, _root_.zero_apply, mul_zero]

theorem christoffel_smul (hs : s ≠ 0) (k i j : Fin n) :
    christoffel (fun y => s • g y) (fun y => s⁻¹ • gi y) k i j = christoffel g gi k i j := by
  rw [christoffel_eq, christoffel_eq]
  funext y
  simp only [Matrix.smul_apply, smul_eq_mul, pd_smul_const hs]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

theorem chrArr_smul (hs : s ≠ 0) (x : Fin n → ℝ) :
    chrArr (fun y => s • g y) (fun y => s⁻¹ • gi y) x = chrArr g gi x := by
  funext k i j
  exact congrFun (christoffel_smul hs k i j) x

theorem dchrArr_smul (hs : s ≠ 0) (x : Fin n → ℝ) :
    dchrArr (fun y => s • g y) (fun y => s⁻¹ • gi y) x = dchrArr g gi x := by
  funext a k i j
  show pd a (christoffel _ _ k i j) x = pd a (christoffel g gi k i j) x
  rw [christoffel_smul hs]

/-- The Ricci tensor is invariant under constant rescalings of the metric. -/
theorem ricci_smul (hs : s ≠ 0) :
    ricci (fun y => s • g y) (fun y => s⁻¹ • gi y) = ricci g gi := by
  funext l j x
  simp only [ricci, riemann_eq_riemAt, chrArr_smul hs, dchrArr_smul hs]

theorem covLap_smul (hs : s ≠ 0) (Y : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    covLap (fun y => s • g y) (fun y => s⁻¹ • gi y) Y x = s⁻¹ * covLap g gi Y x := by
  have hc : ∀ k i j, chrAt (s⁻¹ • gi x) (fun l => dMat (fun y => s • g y) l x) k i j =
      chrAt (gi x) (fun l => dMat g l x) k i j := fun k i j =>
    congrFun (christoffel_smul hs k i j) x
  simp only [covLap, covLapAt, covHessAt, hc, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem covLap_const_mul (hs : s ≠ 0) (Y : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    covLap g gi (fun z => s * Y z) x = s * covLap g gi Y x := by
  have h1 : ∀ k, pd k (fun z => s * Y z) = fun z => s * pd k Y z := fun k =>
    funext fun z => pd_smul_const hs k
  simp only [covLap, covLapAt, covHessAt, h1, pd_smul_const hs, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j * (s * pd k Y x) =
      s * ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j * pd k Y x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]; ring

theorem MetricC3.smul_metric (hs : s ≠ 0) {x : Fin n → ℝ} (h : MetricC3 g gi x) :
    MetricC3 (fun y => s • g y) (fun y => s⁻¹ • gi y) x where
  smooth a b := by
    simp only [Matrix.smul_apply, smul_eq_mul]; exact contDiffAt_const.mul (h.smooth a b)
  smoothInv a b := by
    simp only [Matrix.smul_apply, smul_eq_mul]; exact contDiffAt_const.mul (h.smoothInv a b)
  inv := h.inv.mono fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, hy, smul_smul, mul_inv_cancel₀ hs, one_smul]
  symm := h.symm.mono fun y hy => by rw [Matrix.transpose_smul, hy]

/-- The affine map `z ↦ x₀ + A z`. -/
def affMap (x0 : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  x0 + A *ᵥ z

theorem affMap_apply (x0 : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    affMap x0 A z i = x0 i + ∑ j, A i j * z j := rfl

theorem affMap_zero (x0 : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : affMap x0 A 0 = x0 := by
  simp [affMap]

theorem contDiff_affMap {k : WithTop ℕ∞} (x0 : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ k (affMap x0 A) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [affMap_apply]
  fun_prop

theorem jacMat_affMap (x0 : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    jacMat (affMap x0 A) z = A := by
  ext i a
  have hd : ∀ j, DifferentiableAt ℝ (fun w : Fin n → ℝ => A i j * w j) z := fun j => by fun_prop
  have e : ∀ j, pd a (fun w : Fin n → ℝ => A i j * w j) z = A i j * (if j = a then 1 else 0) :=
    fun j => by
      rw [pd_const_mul (f := fun w : Fin n → ℝ => w j) (by fun_prop), pd_coord]
  simp only [jacMat, Matrix.of_apply, affMap_apply]
  rw [pd_add (differentiableAt_const _) (DifferentiableAt.fun_sum fun j _ => hd j),
    pd_eventually_const (Filter.Eventually.of_forall fun _ => rfl), pd_sum _ fun j _ => hd j]
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    zero_add]

theorem pullMetric_affMap (x0 : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    pullMetric (affMap x0 A) g = fun z => Aᵀ * g (affMap x0 A z) * A := by
  funext z; simp only [pullMetric, jacMat_affMap]

theorem pd_comp_affMap {f : (Fin n → ℝ) → ℝ} {x0 : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin n → ℝ} (hf : DifferentiableAt ℝ f (affMap x0 A z)) (b : Fin n) :
    pd b (fun w => f (affMap x0 A w)) z = (Aᵀ *ᵥ grad f (affMap x0 A z)) b := by
  rw [pd_comp hf ((contDiff_affMap x0 A (k := 1)).differentiable one_ne_zero z), jacMat_affMap]
  simp only [smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, grad]

theorem tendsto_affMap (x0 : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    Tendsto (affMap x0 A) (𝓝 z) (𝓝 (affMap x0 A z)) :=
  ((contDiff_affMap x0 A (k := 0)).continuous).tendsto z

theorem MetricC3.pull_affMap {x0 : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    {z : Fin n → ℝ} (h : MetricC3 g gi (affMap x0 A z)) :
    MetricC3 (pullMetric (affMap x0 A) g) (fun y => A⁻¹ * gi (affMap x0 A y) * A⁻¹ᵀ) z where
  smooth a b := by
    rw [pullMetric_affMap]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ => contDiffAt_const.mul
      ((h.smooth i j).comp z (contDiff_affMap x0 A).contDiffAt)).mul contDiffAt_const
  smoothInv a b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ => contDiffAt_const.mul
      ((h.smoothInv i j).comp z (contDiff_affMap x0 A).contDiffAt)).mul contDiffAt_const
  inv := by
    filter_upwards [(tendsto_affMap x0 A z).eventually h.inv] with y hy
    rw [pullMetric_affMap]
    show Aᵀ * g (affMap x0 A y) * A * (A⁻¹ * gi (affMap x0 A y) * A⁻¹ᵀ) = 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A⁻¹, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul,
      ← Matrix.mul_assoc (g _), hy, Matrix.one_mul, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hA, Matrix.transpose_one]
  symm := by
    filter_upwards [(tendsto_affMap x0 A z).eventually h.symm] with y hy
    rw [pullMetric_affMap]
    show (Aᵀ * g (affMap x0 A y) * A)ᵀ = Aᵀ * g (affMap x0 A y) * A
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hy,
      ← Matrix.mul_assoc]

end ScalingAffine

/-! ### The twist form under an affine change of coordinates -/

section TwistAffine

variable {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {V ω : (Fin 3 → ℝ) → ℝ}
  {y0 : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} {l : ℝ}

/-- Under `y = y₀ + M y'` and the rescaling `(γ, V, ω) ↦ (λ² Mᵀγ M, λ² V, λ² ω)`, the twist form
transforms as `F' = λ⁻¹ Mᵀ F M` (for `λ > 0`, `det M > 0`). -/
theorem twistComp_aff (hl : 0 < l) (hM : 0 < M.det) {z : Fin 3 → ℝ}
    (hωd : DifferentiableAt ℝ ω (affMap y0 M z)) (i j : Fin 3) :
    twistComp (fun y => l ^ 2 • pullMetric (affMap y0 M) γ y)
        (fun y => (l ^ 2)⁻¹ • (M⁻¹ * γi (affMap y0 M y) * M⁻¹ᵀ))
        (fun y => l ^ 2 * V (affMap y0 M y)) (fun y => l ^ 2 * ω (affMap y0 M y)) z i j =
      l⁻¹ * ∑ m, ∑ n, M m i * M n j * twistComp γ γi V ω (affMap y0 M z) m n := by
  set y := affMap y0 M z with hy
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hM.ne'
  have hl2 : l ^ 2 ≠ 0 := by positivity
  set w : Fin 3 → ℝ := grad ω y with hw
  set u : Fin 3 → ℝ := γi y *ᵥ w with hu
  have hpω : ∀ r, pd r (fun x => l ^ 2 * ω (affMap y0 M x)) z = l ^ 2 * (Mᵀ *ᵥ w) r := fun r => by
    rw [pd_const_mul (f := fun x => ω (affMap y0 M x))
      (hωd.comp z ((contDiff_affMap y0 M (k := 1)).differentiable one_ne_zero z)),
      pd_comp_affMap hωd]
  have e1 : (M⁻¹ * γi y * M⁻¹ᵀ) *ᵥ (Mᵀ *ᵥ w) = M⁻¹ *ᵥ u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hMu, Matrix.transpose_one, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hinner : ∀ k, ∑ r, ((l ^ 2)⁻¹ • (M⁻¹ * γi y * M⁻¹ᵀ)) k r *
      pd r (fun x => l ^ 2 * ω (affMap y0 M x)) z = (M⁻¹ *ᵥ u) k := by
    intro k
    rw [← e1]
    simp only [hpω, Matrix.smul_apply, smul_eq_mul]
    conv_rhs => rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    field_simp
  have hcof : ∑ k, levi i j k * (M⁻¹ *ᵥ u) k =
      (M.det)⁻¹ * ∑ m, ∑ n, M m i * M n j * ∑ q, levi m n q * u q := by
    have := levi_cofactor M (M⁻¹ *ᵥ u) i j
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec] at this
    rw [this]; field_simp
  have hdet : √((l ^ 2 • pullMetric (affMap y0 M) γ z).det) = l ^ 3 * M.det * √((γ y).det) := by
    rw [pullMetric_affMap]
    show √((l ^ 2 • (Mᵀ * γ y * M)).det) = _
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin]
    have e : (l ^ 2) ^ 3 * (M.det * (γ y).det * M.det) = (l ^ 3 * M.det) ^ 2 * (γ y).det := by ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hR : ∀ m n, twistComp γ γi V ω y m n =
      √((γ y).det) * (V y ^ 2)⁻¹ * ∑ q, levi m n q * u q := by
    intro m n
    simp only [twistComp]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hu, hw, Matrix.mulVec, dotProduct, grad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hL : twistComp (fun y => l ^ 2 • pullMetric (affMap y0 M) γ y)
      (fun y => (l ^ 2)⁻¹ • (M⁻¹ * γi (affMap y0 M y) * M⁻¹ᵀ))
      (fun y => l ^ 2 * V (affMap y0 M y)) (fun y => l ^ 2 * ω (affMap y0 M y)) z i j =
      √((l ^ 2 • pullMetric (affMap y0 M) γ z).det) * ((l ^ 2 * V y) ^ 2)⁻¹ *
        ∑ k, levi i j k * (M⁻¹ *ᵥ u) k := by
    simp only [twistComp]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hinner k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hL, hdet, hcof]
  simp only [hR]
  have hpull : ∀ C : ℝ, ∑ m, ∑ n, M m i * M n j * (C * ∑ q, levi m n q * u q) =
      C * ∑ m, ∑ n, M m i * M n j * ∑ q, levi m n q * u q := fun C => by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull]
  field_simp

end TwistAffine

/-! ### The Kaluza–Klein vacuum identity at an arbitrary point -/

section GeneralVacuum

theorem spat_affMap (p q : Fin 4 → ℝ) (l : ℝ) (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    spat (affMap p (affA l c M) q) = affMap (spat p) M (spat q) := by
  funext i
  simp only [spat, affMap_apply, Fin.sum_univ_succ, affA_succ_zero, affA_succ_succ, zero_mul,
    zero_add]

theorem spat_zero : spat (0 : Fin 4 → ℝ) = 0 := rfl

variable {V ω : (Fin 3 → ℝ) → ℝ} {α : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}

set_option maxHeartbeats 1000000 in
/-- **The four-dimensional Kaluza–Klein vacuum identity.** Let `V > 0`, `α`, `γ` (positive
definite, with inverse field `γi`) be `C³` and `ω` be `C²` near `y`. If at `y` the
three-dimensional Einstein–Ernst equations
`Ric(γ)_{bd} = (∂_bV ∂_dV + ∂_bω ∂_dω)/(2V²)` and `Δ_γ V = V⁻¹(|dV|²_γ - |dω|²_γ)` hold, and near
`y` the shift satisfies `∂ᵢαⱼ - ∂ⱼαᵢ = F_{ij}` (the twist form of `ω`), then the Lorentzian metric
`g₄ = -V (dt + α)² + V⁻¹ γ` is Ricci flat at every point `(t, y)`: `Ric₄(g₄)_{μν} = 0`. -/
theorem ricci4D_stationaryMetric_eq_zero {p : Fin 4 → ℝ} (hV : ContDiffAt ℝ 3 V (spat p))
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p)) (hγ : MetricC3 γ γi (spat p))
    (hω : ContDiffAt ℝ 2 ω (spat p)) (hVpos : 0 < V (spat p)) (hγpos : (γ (spat p)).PosDef)
    (hRic : ∀ b d, ricci γ γi b d (spat p) = (pd b V (spat p) * pd d V (spat p) +
      pd b ω (spat p) * pd d ω (spat p)) / (2 * V (spat p) ^ 2))
    (hLap : covLap γ γi V (spat p) = (V (spat p))⁻¹ * (invQuad (γi (spat p)) (grad V (spat p))
      (grad V (spat p)) - invQuad (γi (spat p)) (grad ω (spat p)) (grad ω (spat p))))
    (htw : ∀ᶠ z in 𝓝 (spat p), ∀ i j,
      pd i (fun w => α w j) z - pd j (fun w => α w i) z = twistComp γ γi V ω z i j)
    (μ ν : Fin 4) : ricci (stat4 V α γ) (stat4Inv V α γi) μ ν p = 0 := by
  set y0 := spat p with hy0
  -- the normalizing frame
  set l : ℝ := (√(V y0))⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (Real.sqrt_pos.2 hVpos)
  have hl2 : l ^ 2 ≠ 0 := by positivity
  have hVl : V y0 = (l ^ 2)⁻¹ := by
    rw [hl, inv_pow, Real.sq_sqrt hVpos.le, inv_inv]
  obtain ⟨hL, hLdet⟩ := frameMat_spec hγpos
  set M : Matrix (Fin 3) (Fin 3) ℝ := l⁻¹ • frameMat (γ y0) with hM
  have hMdet : 0 < M.det := by
    rw [hM, Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos (inv_pos.2 hl0) 3) hLdet
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hMdet.ne'
  set c : Fin 3 → ℝ := -(Mᵀ *ᵥ α y0) with hc
  set Ψ := affMap y0 M with hΨ
  have hΨ0 : Ψ 0 = y0 := affMap_zero y0 M
  have hΨd : ∀ z, DifferentiableAt ℝ Ψ z := fun z =>
    (contDiff_affMap y0 M (k := 1)).differentiable one_ne_zero z
  have hT : Tendsto Ψ (𝓝 0) (𝓝 y0) := by
    have := tendsto_affMap y0 M 0; rwa [affMap_zero] at this
  -- the normalized data
  set V' : (Fin 3 → ℝ) → ℝ := fun y => l ^ 2 * V (Ψ y) with hV'
  set α' : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => l⁻¹ • (c + Mᵀ *ᵥ α (Ψ y)) with hα'
  set γP : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => M⁻¹ * γi (Ψ y) * M⁻¹ᵀ with hγP
  set γ' : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => l ^ 2 • pullMetric Ψ γ y with hγ'
  set γi' : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => (l ^ 2)⁻¹ • γP y with hγi'
  set ω' : (Fin 3 → ℝ) → ℝ := fun y => l ^ 2 * ω (Ψ y) with hω'
  have hγ0 : MetricC3 γ γi (Ψ 0) := by rw [hΨ0]; exact hγ
  have hCP : MetricC3 (pullMetric Ψ γ) γP 0 := MetricC3.pull_affMap hMu hγ0
  have hC' : MetricC3 γ' γi' 0 := hCP.smul_metric hl2
  have hV0' : ContDiffAt ℝ 3 V (Ψ 0) := by rw [hΨ0]; exact hV
  have hω0' : ContDiffAt ℝ 2 ω (Ψ 0) := by rw [hΨ0]; exact hω
  have hVc : ContDiffAt ℝ 3 V' 0 :=
    contDiffAt_const.mul (hV0'.comp 0 (contDiff_affMap y0 M).contDiffAt)
  have hωc : ContDiffAt ℝ 2 ω' 0 :=
    contDiffAt_const.mul (hω0'.comp 0 (contDiff_affMap y0 M).contDiffAt)
  have hαfun : ∀ i, (fun z => α' z i) = fun z => l⁻¹ * (c i + ∑ k, M k i * α (Ψ z) k) :=
    fun i => funext fun z => by
      simp only [hα', Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
  have hαc : ∀ i, ContDiffAt ℝ 3 (fun z => α' z i) 0 := fun i => by
    rw [hαfun i]
    refine contDiffAt_const.mul (contDiffAt_const.add (ContDiffAt.sum fun k _ =>
      contDiffAt_const.mul ?_))
    have : ContDiffAt ℝ 3 (fun z => α z k) (Ψ 0) := by rw [hΨ0]; exact hα k
    exact this.comp 0 (contDiff_affMap y0 M).contDiffAt
  have hV1' : V' 0 = 1 := by
    simp only [hV', hΨ0, hVl]; field_simp
  have hα0' : α' 0 = 0 := by
    simp only [hα', hΨ0, hc, neg_add_cancel, smul_zero]
  have hγ1' : γ' 0 = 1 := by
    show l ^ 2 • pullMetric (affMap y0 M) γ 0 = 1
    rw [pullMetric_affMap]
    show l ^ 2 • (Mᵀ * γ (affMap y0 M 0) * M) = 1
    rw [affMap_zero, hM, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hL, smul_smul, smul_smul]
    rw [show l ^ 2 * l⁻¹ * l⁻¹ = 1 by field_simp, one_smul]
  -- gradients of the normalized data
  have hgradV : grad V' 0 = l ^ 2 • (Mᵀ *ᵥ grad V y0) := by
    funext b
    simp only [grad, Pi.smul_apply, smul_eq_mul, hV']
    rw [pd_const_mul (f := fun x => V (Ψ x)) ((hV0'.differentiableAt (by norm_num)).comp 0
      (hΨd 0)), pd_comp_affMap (hV0'.differentiableAt (by norm_num)), affMap_zero]
  have hgradω : grad ω' 0 = l ^ 2 • (Mᵀ *ᵥ grad ω y0) := by
    funext b
    simp only [grad, Pi.smul_apply, smul_eq_mul, hω']
    rw [pd_const_mul (f := fun x => ω (Ψ x)) ((hω0'.differentiableAt (by norm_num)).comp 0
      (hΨd 0)), pd_comp_affMap (hω0'.differentiableAt (by norm_num)), affMap_zero]
  -- the three-dimensional equations for the normalized data
  have hPinv : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℝ), γP z * pullMetric Ψ γ z = 1 :=
    hCP.inv.mono fun z hz => mul_eq_one_comm.mp hz
  have hRic' : ∀ b d, ricci γ' γi' b d 0 = (pd b V' 0 * pd d V' 0 + pd b ω' 0 * pd d ω' 0) /
      (2 * V' 0 ^ 2) := by
    intro b d
    have hb : ∀ e, pd e V' 0 = l ^ 2 * (Mᵀ *ᵥ grad V y0) e := fun e => by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← hgradV]; rfl
    have hbω : ∀ e, pd e ω' 0 = l ^ 2 * (Mᵀ *ᵥ grad ω y0) e := fun e => by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← hgradω]; rfl
    rw [show ricci γ' γi' = ricci (pullMetric Ψ γ) γP from ricci_smul hl2,
      ricci_pull hγ0 (contDiff_affMap y0 M).contDiffAt
        (fun r s => (hCP.smoothInv r s).differentiableAt (by norm_num)) hPinv b d,
      jacMat_affMap, hΨ0, hb, hb, hbω, hbω, hV1']
    simp only [hRic, hVl, Matrix.mulVec, dotProduct, Matrix.transpose_apply, grad,
      Fin.sum_univ_three]
    field_simp
    ring
  have hLap' : covLap γ' γi' V' 0 = (V' 0)⁻¹ * (invQuad (γi' 0) (grad V' 0) (grad V' 0) -
      invQuad (γi' 0) (grad ω' 0) (grad ω' 0)) := by
    rw [show covLap γ' γi' V' 0 = (l ^ 2)⁻¹ * covLap (pullMetric Ψ γ) γP V' 0 from
      covLap_smul hl2 V' 0,
      show covLap (pullMetric Ψ γ) γP V' 0 = l ^ 2 * covLap (pullMetric Ψ γ) γP (fun x => V (Ψ x)) 0
        from covLap_const_mul hl2 (fun x => V (Ψ x)) 0,
      covLap_pull hγ0.metricNear (contDiff_affMap y0 M).contDiffAt
        (hV0'.of_le (by norm_num)) hPinv.self_of_nhds, hΨ0, hLap, hgradV, hgradω, hV1']
    simp only [hγi', hγP, hΨ0, invQuad_smul_mat, invQuad_smul_left, invQuad_smul_right,
      invQuad_conj hMu, hVl]
    field_simp
  have htw' : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℝ), ∀ i j,
      pd i (fun w => α' w j) z - pd j (fun w => α' w i) z = twistComp γ' γi' V' ω' z i j := by
    have hαev : ∀ᶠ y in 𝓝 y0, ∀ k, DifferentiableAt ℝ (fun w => α w k) y :=
      Filter.eventually_all.2 fun k => eventually_differentiableAt_of_c2 ((hα k).of_le
        (by norm_num))
    have hωev : ∀ᶠ y in 𝓝 y0, DifferentiableAt ℝ ω y := eventually_differentiableAt_of_c2 hω
    filter_upwards [hT.eventually htw, hT.eventually hαev, hT.eventually hωev] with z h1 h2 h3
    intro i j
    have hpα : ∀ a b, pd a (fun w => α' w b) z =
        l⁻¹ * ∑ k, M k b * (Mᵀ *ᵥ grad (fun w => α w k) (Ψ z)) a := fun a b => by
      have hd : ∀ k, DifferentiableAt ℝ (fun w => M k b * α (Ψ w) k) z := fun k =>
        ((h2 k).comp z (hΨd z)).const_mul _
      rw [hαfun b, pd_const_mul (DifferentiableAt.fun_add (differentiableAt_const _)
        (DifferentiableAt.fun_sum fun k _ => hd k)), pd_add (differentiableAt_const _)
        (DifferentiableAt.fun_sum fun k _ => hd k),
        pd_eventually_const (Filter.Eventually.of_forall fun _ => rfl), pd_sum _ fun k _ => hd k,
        zero_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pd_const_mul (f := fun w => α (Ψ w) k) ((h2 k).comp z (hΨd z)),
        pd_comp_affMap (f := fun w => α w k) (h2 k)]
    rw [hpα, hpα, show twistComp γ' γi' V' ω' z i j = l⁻¹ * ∑ m, ∑ n, M m i * M n j *
      twistComp γ γi V ω (Ψ z) m n from twistComp_aff hl0 hMdet h3 i j]
    simp only [← h1, Matrix.mulVec, dotProduct, Matrix.transpose_apply, grad, Fin.sum_univ_three]
    ring
  -- the four-dimensional reduction
  have hC4 : MetricC3 (stat4 V α γ) (stat4Inv V α γi) p := metricC3_stat4 hV hVpos.ne' hα hγ
  have hC4' : MetricC3 (stat4 V' α' γ') (stat4Inv V' α' γi') 0 :=
    metricC3_stat4 hVc (by rw [spat_zero, hV1']; norm_num) hαc hC'
  have hnorm : ∀ b d, ricci (stat4 V' α' γ') (stat4Inv V' α' γi') b d 0 = 0 := fun b d =>
    ricci4D_normal hVc hαc hC' hωc hV1' hα0' hγ1' hRic' hLap' htw' b d
  set A := affA l c M with hA
  set Φ := affMap p A with hΦ
  have hΦ0 : Φ 0 = p := affMap_zero p A
  have hAu : IsUnit A.det := by
    rw [hA, det_affA]; exact isUnit_iff_ne_zero.2 (mul_pos hl0 hMdet).ne'
  have hVne : ∀ᶠ q in 𝓝 (0 : Fin 4 → ℝ), V (Ψ (spat q)) ≠ 0 := by
    have h1 : ∀ᶠ y in 𝓝 y0, V y ≠ 0 :=
      hV.continuousAt.eventually (isOpen_ne.mem_nhds hVpos.ne')
    exact eventually_spat (p := 0) (by rw [spat_zero]; exact hT.eventually h1)
  have hpullΨ : ∀ y, pullMetric Ψ γ y = Mᵀ * γ (Ψ y) * M := fun y => by
    simp only [pullMetric, hΨ, jacMat_affMap]
  have hpull : pullMetric Φ (stat4 V α γ) =ᶠ[𝓝 0] stat4 V' α' γ' := by
    filter_upwards [hVne] with q hq
    rw [pullMetric_affMap]
    show Aᵀ * stat4 V α γ (affMap p A q) * A = stat4 V' α' γ' q
    have e1 : stat4 V α γ (affMap p A q) =
        stationaryMetric4D (V (Ψ (spat q))) (α (Ψ (spat q))) (γ (Ψ (spat q))) := by
      rw [stat4, hA, spat_affMap]
    rw [e1, hA, affA_conj hl0.ne' hq]
    show _ = stationaryMetric4D (l ^ 2 * V (Ψ (spat q))) (l⁻¹ • (c + Mᵀ *ᵥ α (Ψ (spat q))))
      (l ^ 2 • pullMetric Ψ γ (spat q))
    rw [hpullΨ]
  have hpr := fun b d => ricci_pull (hΦ0 ▸ hC4) (contDiff_affMap p A).contDiffAt
    (fun r s => (hC4'.smoothInv r s).differentiableAt (by norm_num))
    (by filter_upwards [hpull, hC4'.inv] with z h1 h2; rw [h1]; exact mul_eq_one_comm.mp h2) b d
  have hR : Aᵀ * (Matrix.of fun a e => ricci (stat4 V α γ) (stat4Inv V α γi) a e p) * A = 0 := by
    ext b d
    have e := hpr b d
    rw [ricci_congr hpull (Filter.EventuallyEq.refl _ _), hnorm, jacMat_affMap, affMap_zero] at e
    rw [Matrix.zero_apply, e]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have := congrFun (congrFun (eq_zero_of_transpose_mul_mul hAu hR) μ) ν
  simpa using this

end GeneralVacuum

/-! ### Closedness of the twist form -/

section TwistClosed

/-- The coordinate exterior derivative `(dF)₀₁₂ = ∂₀F₁₂ + ∂₁F₂₀ + ∂₂F₀₁` of the twist form. -/
noncomputable def twistCurl (γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (V ω : (Fin 3 → ℝ) → ℝ)
    (y : Fin 3 → ℝ) : ℝ :=
  pd 0 (fun z => twistComp γ γi V ω z 1 2) y + pd 1 (fun z => twistComp γ γi V ω z 2 0) y +
    pd 2 (fun z => twistComp γ γi V ω z 0 1) y

variable {γ γi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {V ω : (Fin 3 → ℝ) → ℝ}
  {y : Fin 3 → ℝ}

set_option linter.unusedSimpArgs false in
/-- At a normal point, `dF = Δ_γ ω - 2 V⁻¹ ⟨dV, dω⟩_γ`. -/
theorem twistCurl_normal (hN : MetricNear γ γi y) (hγ : γ y = 1) (hV : V y = 1)
    (hVd : DifferentiableAt ℝ V y) (hω : ContDiffAt ℝ 2 ω y) :
    twistCurl γ γi V ω y = covLap γ γi ω y - 2 * (V y)⁻¹ * invQuad (γi y) (grad V y) (grad ω y) := by
  have hγi : γi y = 1 := by
    have := hN.inv_mul; rw [hγ, Matrix.mul_one] at this; exact this
  have hs : ∀ a b c, dMat γ a y b c = dMat γ a y c b := fun a b c =>
    symm_apply_of_transpose (hN.dMat_symm a) b c
  simp only [twistCurl, pd_twistComp_normal hN hγ hV hVd hω, covLap, covLapAt, covHessAt, hγi,
    invQuad, grad, hV, levi_eq, Fin.sum_univ_three, Matrix.trace, Matrix.diag, chrAt,
    Matrix.one_apply, smul_eq_mul]
  norm_num
  simp only [hs 0 1 0, hs 0 2 0, hs 0 2 1, hs 1 1 0, hs 1 2 0, hs 1 2 1, hs 2 1 0, hs 2 2 0, hs 2 2 1]
  ring

/-- The cyclic sum of `∂ₖF_{mn}` transforms with `det M` under `y = y₀ + M y'`. -/
theorem cyclic_transform (M : Matrix (Fin 3) (Fin 3) ℝ) (X : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hX : ∀ k m n, X k m n = -X k n m) :
    (∑ k, ∑ m, ∑ n, M k 0 * M m 1 * M n 2 * X k m n) +
      (∑ k, ∑ m, ∑ n, M k 1 * M m 2 * M n 0 * X k m n) +
      (∑ k, ∑ m, ∑ n, M k 2 * M m 0 * M n 1 * X k m n) =
      M.det * (X 0 1 2 + X 1 2 0 + X 2 0 1) := by
  have hX0 : ∀ k m, X k m m = 0 := fun k m => by linarith [hX k m m]
  rw [Matrix.det_fin_three]
  simp only [Fin.sum_univ_three, hX0 0 0, hX0 0 1, hX0 0 2, hX0 1 0, hX0 1 1, hX0 1 2, hX0 2 0, hX0 2 1, hX0 2 2]
  simp only [hX 0 1 0, hX 0 2 0, hX 0 2 1, hX 1 1 0, hX 1 2 0, hX 1 2 1, hX 2 1 0, hX 2 2 0, hX 2 2 1]
  ring

theorem differentiableAt_twistComp (hγ : MetricC3 γ γi y) (hdet : 0 < (γ y).det)
    (hV : DifferentiableAt ℝ V y) (hV0 : V y ≠ 0) (hω : ContDiffAt ℝ 2 ω y) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => twistComp γ γi V ω z i j) y := by
  have hE : DifferentiableAt ℝ (fun z => fun p q => γ z p q) y :=
    differentiableAt_pi.2 fun p => differentiableAt_pi.2 fun q =>
      (hγ.smooth p q).differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fun z => (γ z).det) y :=
    (differentiable_detArr _).comp y hE
  have hsq : DifferentiableAt ℝ (fun z => √((γ z).det)) y := hD.sqrt hdet.ne'
  have hVi : DifferentiableAt ℝ (fun z => (V z ^ 2)⁻¹) y := (hV.pow 2).inv (pow_ne_zero 2 hV0)
  have hS : DifferentiableAt ℝ (fun z => ∑ k, ∑ l, levi i j k * γi z k l * pd l ω z) y :=
    DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ =>
      ((hγ.smoothInv k l).differentiableAt (by norm_num)).const_mul (levi i j k) |>.fun_mul
        (differentiableAt_pd_of_c2 hω l)
  exact (hsq.fun_mul hVi).fun_mul hS

set_option maxHeartbeats 1000000 in
/-- **Closedness of the twist form**: wherever `Δ_γ ω = 2 V⁻¹ ⟨dV, dω⟩_γ` (with `V > 0`, `γ`
positive definite, `γ, γ⁻¹, V` of class `C³` and `ω` of class `C²`), the twist form
`F = √(det γ) V⁻² ε γ⁻¹ dω` is closed: `∂₀F₁₂ + ∂₁F₂₀ + ∂₂F₀₁ = 0`. -/
theorem twistForm_closed (hγ : MetricC3 γ γi y) (hV : ContDiffAt ℝ 3 V y)
    (hω : ContDiffAt ℝ 2 ω y) (hVpos : 0 < V y) (hγpos : (γ y).PosDef)
    (hωeq : covLap γ γi ω y = 2 * (V y)⁻¹ * invQuad (γi y) (grad V y) (grad ω y)) :
    twistCurl γ γi V ω y = 0 := by
  set y0 := y with hy0
  set l : ℝ := (√(V y0))⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (Real.sqrt_pos.2 hVpos)
  have hl2 : l ^ 2 ≠ 0 := by positivity
  have hVl : V y0 = (l ^ 2)⁻¹ := by
    rw [hl, inv_pow, Real.sq_sqrt hVpos.le, inv_inv]
  obtain ⟨hL, hLdet⟩ := frameMat_spec hγpos
  set M : Matrix (Fin 3) (Fin 3) ℝ := l⁻¹ • frameMat (γ y0) with hM
  have hMdet : 0 < M.det := by
    rw [hM, Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos (inv_pos.2 hl0) 3) hLdet
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hMdet.ne'
  set Ψ := affMap y0 M with hΨ
  have hΨ0 : Ψ 0 = y0 := affMap_zero y0 M
  have hΨd : ∀ z, DifferentiableAt ℝ Ψ z := fun z =>
    (contDiff_affMap y0 M (k := 1)).differentiable one_ne_zero z
  have hT : Tendsto Ψ (𝓝 0) (𝓝 y0) := by
    have := tendsto_affMap y0 M 0; rwa [affMap_zero] at this
  set V' : (Fin 3 → ℝ) → ℝ := fun y => l ^ 2 * V (Ψ y) with hV'
  set γP : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => M⁻¹ * γi (Ψ y) * M⁻¹ᵀ with hγP
  set γ' : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => l ^ 2 • pullMetric Ψ γ y with hγ'
  set γi' : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => (l ^ 2)⁻¹ • γP y with hγi'
  set ω' : (Fin 3 → ℝ) → ℝ := fun y => l ^ 2 * ω (Ψ y) with hω'
  have hγ0 : MetricC3 γ γi (Ψ 0) := by rw [hΨ0]; exact hγ
  have hCP : MetricC3 (pullMetric Ψ γ) γP 0 := MetricC3.pull_affMap hMu hγ0
  have hC' : MetricC3 γ' γi' 0 := hCP.smul_metric hl2
  have hV0' : ContDiffAt ℝ 3 V (Ψ 0) := by rw [hΨ0]; exact hV
  have hω0' : ContDiffAt ℝ 2 ω (Ψ 0) := by rw [hΨ0]; exact hω
  have hVd' : DifferentiableAt ℝ V' 0 :=
    ((hV0'.differentiableAt (by norm_num)).comp 0 (hΨd 0)).const_mul _
  have hωc : ContDiffAt ℝ 2 ω' 0 :=
    contDiffAt_const.mul (hω0'.comp 0 (contDiff_affMap y0 M).contDiffAt)
  have hV1' : V' 0 = 1 := by
    simp only [hV', hΨ0, hVl]; field_simp
  have hγ1' : γ' 0 = 1 := by
    show l ^ 2 • pullMetric (affMap y0 M) γ 0 = 1
    rw [pullMetric_affMap]
    show l ^ 2 • (Mᵀ * γ (affMap y0 M 0) * M) = 1
    rw [affMap_zero, hM, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hL, smul_smul, smul_smul]
    rw [show l ^ 2 * l⁻¹ * l⁻¹ = 1 by field_simp, one_smul]
  have hgradV : grad V' 0 = l ^ 2 • (Mᵀ *ᵥ grad V y0) := by
    funext b
    simp only [grad, Pi.smul_apply, smul_eq_mul, hV']
    rw [pd_const_mul (f := fun x => V (Ψ x)) ((hV0'.differentiableAt (by norm_num)).comp 0
      (hΨd 0)), pd_comp_affMap (hV0'.differentiableAt (by norm_num)), affMap_zero]
  have hgradω : grad ω' 0 = l ^ 2 • (Mᵀ *ᵥ grad ω y0) := by
    funext b
    simp only [grad, Pi.smul_apply, smul_eq_mul, hω']
    rw [pd_const_mul (f := fun x => ω (Ψ x)) ((hω0'.differentiableAt (by norm_num)).comp 0
      (hΨd 0)), pd_comp_affMap (hω0'.differentiableAt (by norm_num)), affMap_zero]
  have hPinv : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℝ), γP z * pullMetric Ψ γ z = 1 :=
    hCP.inv.mono fun z hz => mul_eq_one_comm.mp hz
  -- the ω-equation in normalized form
  have hE' : covLap γ' γi' ω' 0 - 2 * (V' 0)⁻¹ * invQuad (γi' 0) (grad V' 0) (grad ω' 0) = 0 := by
    rw [show covLap γ' γi' ω' 0 = (l ^ 2)⁻¹ * covLap (pullMetric Ψ γ) γP ω' 0 from
      covLap_smul hl2 ω' 0,
      show covLap (pullMetric Ψ γ) γP ω' 0 = l ^ 2 * covLap (pullMetric Ψ γ) γP (fun x => ω (Ψ x)) 0
        from covLap_const_mul hl2 (fun x => ω (Ψ x)) 0,
      covLap_pull hγ0.metricNear (contDiff_affMap y0 M).contDiffAt hω0' hPinv.self_of_nhds, hΨ0,
      hωeq, hgradV, hgradω, hV1']
    simp only [hγi', hγP, hΨ0, invQuad_smul_mat, invQuad_smul_left, invQuad_smul_right,
      invQuad_conj hMu, hVl]
    field_simp
    ring
  have hnorm := twistCurl_normal hC'.metricNear hγ1' hV1' hVd' hωc
  rw [hE'] at hnorm
  -- the transformation of the curl
  have hdetγ : 0 < (γ y0).det := hγpos.det_pos
  have hF0 : ∀ m n, DifferentiableAt ℝ (fun z => twistComp γ γi V ω z m n) y0 := fun m n =>
    differentiableAt_twistComp hγ hdetγ (hV.differentiableAt (by norm_num)) hVpos.ne' hω m n
  have hF : ∀ m n, DifferentiableAt ℝ (fun z => twistComp γ γi V ω z m n) (Ψ 0) := fun m n => by
    rw [hΨ0]; exact hF0 m n
  have hωev : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℝ), DifferentiableAt ℝ ω (Ψ z) :=
    hT.eventually (eventually_differentiableAt_of_c2 hω)
  set X : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k m n => pd k (fun z => twistComp γ γi V ω z m n) y0
    with hXdef
  have hpd : ∀ c i j, pd c (fun z => twistComp γ' γi' V' ω' z i j) 0 =
      l⁻¹ * ∑ m, ∑ n, M m i * M n j * ∑ k, M k c * X k m n := by
    intro c i j
    have hev : (fun z => twistComp γ' γi' V' ω' z i j) =ᶠ[𝓝 0]
        fun z => l⁻¹ * ∑ m, ∑ n, M m i * M n j * twistComp γ γi V ω (Ψ z) m n :=
      hωev.mono fun z hz => twistComp_aff hl0 hMdet hz i j
    have hdc : ∀ m n, DifferentiableAt ℝ (fun z => twistComp γ γi V ω (Ψ z) m n) 0 := fun m n =>
      (hF m n).comp 0 (hΨd 0)
    rw [pd_congr hev c, pd_const_mul (DifferentiableAt.fun_sum fun m _ =>
      DifferentiableAt.fun_sum fun n _ => (hdc m n).const_mul _),
      pd_sum _ fun m _ => DifferentiableAt.fun_sum fun n _ => (hdc m n).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pd_sum _ fun n _ => (hdc m n).const_mul _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pd_const_mul (hdc m n), pd_comp_affMap (f := fun z => twistComp γ γi V ω z m n) (hF m n),
      affMap_zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, grad, hXdef]
  have hXa : ∀ k m n, X k m n = -X k n m := fun k m n => by
    have e : (fun z => twistComp γ γi V ω z m n) = fun z => -twistComp γ γi V ω z n m :=
      funext fun z => twistComp_antisymm γ γi V ω z n m
    simp only [hXdef]
    rw [e, pd_neg (hF0 n m)]
  have hre : ∀ c i j, ∑ m, ∑ n, M m i * M n j * ∑ k, M k c * X k m n =
      ∑ k, ∑ m, ∑ n, M k c * M m i * M n j * X k m n := fun c i j => by
    simp only [Fin.sum_univ_three]; ring
  have hcurl : twistCurl γ' γi' V' ω' 0 = l⁻¹ * (M.det * (X 0 1 2 + X 1 2 0 + X 2 0 1)) := by
    simp only [twistCurl, hpd, hre]
    rw [← cyclic_transform M X hXa]; ring
  have h1 : twistCurl γ γi V ω y0 = X 0 1 2 + X 1 2 0 + X 2 0 1 := rfl
  rw [hcurl] at hnorm
  rw [h1]
  have hne : l⁻¹ * M.det ≠ 0 := mul_ne_zero (inv_ne_zero hl0.ne') hMdet.ne'
  have := mul_eq_zero.1 (show l⁻¹ * M.det * (X 0 1 2 + X 1 2 0 + X 2 0 1) = 0 by
    rw [mul_assoc]; exact hnorm)
  exact this.resolve_left hne

end TwistClosed

/-! ### The physical exterior -/

section PhysicalExterior

open XSpace

theorem contDiffAt_ernstY_of {k : WithTop ℕ∞} {uM uJ : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hz : z ≠ 0) (hM : ContDiffAt ℝ k uM z) (hJ : ContDiffAt ℝ k uJ z) :
    ContDiffAt ℝ k (ernstY uM uJ) z := by
  have hr : ContDiffAt ℝ k (fun y => √(sqR y)) z := contDiffAt_rad hz
  have hs : ContDiffAt ℝ k sqR z := (analyticAt_sqR z).contDiffAt
  have hp : ContDiffAt ℝ k (fun y => 1 + 4 * sqR y * ernstPF uM uJ y) z := by
    show ContDiffAt ℝ k (fun y => 1 + 4 * sqR y * (uM y ^ 2 + uJ y ^ 2)) z
    fun_prop
  have hsq : ContDiffAt ℝ k (fun x : ℝ => √x) (1 + 4 * sqR z * ernstPF uM uJ z) :=
    Real.contDiffAt_sqrt (ernstD_pos (uM := uM) (uJ := uJ) z).ne'
  have hχ : ContDiffAt ℝ k (fun y => √(1 + 4 * sqR y * ernstPF uM uJ y) / 2) z :=
    (hsq.comp z hp).div_const 2
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [ernstY] using hr.mul hM
  · simpa [ernstY] using hr.mul hJ
  · simpa [ernstY] using hχ

theorem contDiffAt_ernstVf {k : WithTop ℕ∞} {Y : (Fin 3 → ℝ) → Fin 3 → ℝ} {y : Fin 3 → ℝ}
    (hY : ContDiffAt ℝ k Y y) :
    ContDiffAt ℝ k (ernstVf Y) y ∧ ContDiffAt ℝ k (ernstOmegaf Y) y := by
  have h0 : ContDiffAt ℝ k (fun z => Y z 0) y := contDiffAt_pi.1 hY 0
  have h1 : ContDiffAt ℝ k (fun z => Y z 1) y := contDiffAt_pi.1 hY 1
  have hq : ContDiffAt ℝ k (fun z => 1 / 4 + Y z 0 ^ 2 + Y z 1 ^ 2) y := by fun_prop
  have hpos : 0 < 1 / 4 + Y y 0 ^ 2 + Y y 1 ^ 2 := by positivity
  have hχ : ContDiffAt ℝ k (fun z => ernstChi (Y z 0) (Y z 1)) y :=
    (Real.contDiffAt_sqrt hpos.ne').comp y hq
  have hden : 2 * (ernstChi (Y y 0) (Y y 1) + Y y 0) ≠ 0 := by
    have := ernstV_pos (Y y 0) (Y y 1)
    rw [ernstV] at this
    exact (inv_pos.1 this).ne'
  have hV : ContDiffAt ℝ k (ernstVf Y) y := (contDiffAt_const.mul (hχ.add h0)).inv hden
  exact ⟨hV, (contDiffAt_const.mul hV).mul h1⟩

theorem contDiffAt_reflMat {k : WithTop ℕ∞} {y : Fin 3 → ℝ} (hy : radS y ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ k (fun z => reflMat z i j) y := by
  simp only [reflMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_radS_inv hy)).mul
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).contDiffAt.mul
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).contDiffAt))

theorem eventually_four_lt_eucR {y : Fin 3 → ℝ} (hy : 4 < eucR y) : ∀ᶠ z in 𝓝 y, 4 < eucR z := by
  have hc : Continuous eucR := by
    have e : eucR = fun z => √(sqR z) := funext fun z => by rw [eucR, radS_eq_sqR]
    rw [e]; exact Real.continuous_sqrt.comp contDiff_sqR.continuous
  exact hc.continuousAt.eventually (lt_mem_nhds hy)

variable {U : Pot2} {y : Fin 3 → ℝ}

/-- The physical exterior metric `γ = Σ g(x) Σ` is a `C³` metric field on `|y| > 4`. -/
theorem metricC3_kelvin_gEv (hU : ‖U‖ ≤ delta0) (hy : 4 < eucR y) :
    MetricC3 (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹) y where
  smooth a b := by
    have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
    have hx := (kelvin_mem_punctCube hy).1
    simp only [kelvinMetric, Matrix.mul_apply]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ => (contDiffAt_reflMat hy0 a i).mul
      (((analyticAt_gEv hx i j).contDiffAt).comp y (contDiffAt_kelvin hy0))).mul
        (contDiffAt_reflMat hy0 j b)
  smoothInv a b := by
    have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
    have hx := (kelvin_mem_punctCube hy).1
    simp only [kelvinInv, Matrix.mul_apply]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ => (contDiffAt_reflMat hy0 a i).mul
      (((analyticAt_gEv_inv hU hx i j).contDiffAt).comp y (contDiffAt_kelvin hy0))).mul
        (contDiffAt_reflMat hy0 j b)
  inv := by
    filter_upwards [eventually_four_lt_eucR hy] with z hz
    have hz0 : radS z ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
    have hb := inBox_of_mem_openCube (kelvin_mem_punctCube hz).1
    have h1 : (gEv U (kelvin z))⁻¹ * gEv U (kelvin z) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gEv hU hb))
    exact mul_eq_one_comm.mp (kelvinInv_mul_kelvinMetric hz0 h1)
  symm := Filter.Eventually.of_forall fun z => kelvinMetric_transpose (gEv_transpose hU _)

/-- **Four-dimensional vacuum on the physical exterior.** For the evaluated prescribed-moment
solution, at every `p = (t, y)` with `|y| > 4` where the exterior metric is positive definite, any
`C³` shift one-form with `dα = F` near `y` makes `-V (dt + α)² + V⁻¹ γ` Ricci flat at `p`. -/
theorem exterior_ricci4D_eq_zero (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) {p : Fin 4 → ℝ} (hy : 4 < eucR (spat p))
    (hpos : (kelvinMetric (gEv U) (spat p)).PosDef) {α : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hα : ∀ i, ContDiffAt ℝ 3 (fun z => α z i) (spat p))
    (htw : ∀ᶠ z in 𝓝 (spat p), ∀ i j, pd i (fun w => α w j) z - pd j (fun w => α w i) z =
      twistComp (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹)
        (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)))
        (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) z i j)
    (μ ν : Fin 4) :
    ricci (stat4 (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) α (kelvinMetric (gEv U)))
      (stat4Inv (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) α
        (kelvinInv fun x => (gEv U x)⁻¹)) μ ν p = 0 := by
  have hy0 : radS (spat p) ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
  have hk := kelvin_mem_punctCube hy
  have hY : ContDiffAt ℝ 3 (kelvinErnstY (evalX U.1) (evalX U.2)) (spat p) :=
    (contDiffAt_ernstY_of hk.2 ((analyticAt_evalX U.1 hk.1).contDiffAt)
      ((analyticAt_evalX U.2 hk.1).contDiffAt)).comp (spat p) (contDiffAt_kelvin hy0)
  obtain ⟨hV, hω⟩ := contDiffAt_ernstVf hY
  obtain ⟨hRic, hLap, -⟩ := exterior_einstein_ernst hU hlap hy
  exact ricci4D_stationaryMetric_eq_zero hV hα (metricC3_kelvin_gEv hU hy)
    (hω.of_le (by norm_num)) (ernstV_pos _ _) hpos hRic hLap htw μ ν

/-- **Closedness of the physical twist form** on `|y| > 4` (where the exterior metric is
positive definite): the integrability condition `dF = 0` for the shift one-form. -/
theorem exterior_twistForm_closed (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hy : 4 < eucR y) (hpos : (kelvinMetric (gEv U) y).PosDef) :
    twistCurl (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹)
      (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)))
      (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) y = 0 := by
  have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
  have hk := kelvin_mem_punctCube hy
  have hY : ContDiffAt ℝ 3 (kelvinErnstY (evalX U.1) (evalX U.2)) y :=
    (contDiffAt_ernstY_of hk.2 ((analyticAt_evalX U.1 hk.1).contDiffAt)
      ((analyticAt_evalX U.2 hk.1).contDiffAt)).comp y (contDiffAt_kelvin hy0)
  obtain ⟨hV, hω⟩ := contDiffAt_ernstVf hY
  obtain ⟨-, -, hωeq⟩ := exterior_einstein_ernst hU hlap hy
  exact twistForm_closed (metricC3_kelvin_gEv hU hy) hV (hω.of_le (by norm_num))
    (ernstV_pos _ _) hpos hωeq

end PhysicalExterior

end StationaryEnds
