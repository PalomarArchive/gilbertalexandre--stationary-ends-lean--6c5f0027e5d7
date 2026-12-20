module

public import StationaryEnds.FourDRicci

/-!
# The twist form in scaled Kelvin variables

On the physical exterior every field is built from compact data `(u_M, u_J, g, g⁻¹)` at the
inverted point `x = y / |y|²`. Writing `y = μ⁻¹ z` with `μ > 0`, the inverted point is `μ x(z)`, so
all fields become functions of `(μ, z)` that are smooth up to and across `μ = 0`:

* `kq (μ, z) = μ x(z)`, `zSc u (μ, z) = μ |x(z)| u(μ x(z))` (the Ernst potentials `Z = |x| u(x)`),
  `vSc = V(Z_M, Z_J)`, `gamSc g (μ, z) = Σ(z) g(μ x(z)) Σ(z)`, and the twist potential
  `ω = μ · w1Sc`;
* `twistComp_scale`: if `ω(μ⁻¹ z') = c W(μ, z')` near `z`, then
  `F_{ij}(μ⁻¹ z) = μ c · twSc W (μ, z)_{ij}`, where `twSc W` is the twist form built from
  `∂_z W` (`ernstOmegaf_scale`, `kelvinMetric_scale`, `ernstVf_scale`);
* `contDiffAt_twSc`: `twSc W` is jointly smooth in `(μ, z)` on the scaled domain
  `|μ| < r₀ |z|` whenever `W` is;
* `divQuot`: for `u(0) = 0`, `u(x) = h(x) x` with `h(x) = ∫₀¹ Du(r x) dr` smooth, giving the
  extra factor `μ` of the twist potential when `J₀ = 0`.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Set MeasureTheory
open scoped ContDiff

/-! ### Scaling of the Kelvin inversion -/

section KelvinScaling

theorem sqR_smul (c : ℝ) (x : Fin 3 → ℝ) : sqR (c • x) = c ^ 2 * sqR x := by
  simp only [sqR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sqrt_sqR_smul {c : ℝ} (hc : 0 ≤ c) (x : Fin 3 → ℝ) : √(sqR (c • x)) = c * √(sqR x) := by
  rw [sqR_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem eucR_smul (c : ℝ) (y : Fin 3 → ℝ) : eucR (c • y) = |c| * eucR y := by
  rw [eucR, radS_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, eucR]

theorem kelvin_smul (c : ℝ) (y : Fin 3 → ℝ) : kelvin (c • y) = c⁻¹ • kelvin y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [kelvin]
  · rw [kelvin, kelvin, radS_smul, smul_smul, smul_smul]
    congr 1
    rcases eq_or_ne (radS y) 0 with h | h
    · simp [h]
    · field_simp

theorem reflMat_smul {c : ℝ} (hc : c ≠ 0) (y : Fin 3 → ℝ) : reflMat (c • y) = reflMat y := by
  rw [reflMat, reflMat, radS_smul]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (radS y) 0 with h | h
  · simp [h]
  · field_simp

theorem eucR_pos_iff {y : Fin 3 → ℝ} : 0 < eucR y ↔ y ≠ 0 := by
  constructor
  · intro h h0; rw [h0, eucR, show radS (0 : Fin 3 → ℝ) = 0 by simp [radS],
      Real.sqrt_zero] at h; exact lt_irrefl _ h
  · intro h
    rw [eucR, radS_eq_sqR]
    exact Real.sqrt_pos.2 (sqR_pos h)

theorem kelvin_ne_zero {z : Fin 3 → ℝ} (hz : z ≠ 0) : kelvin z ≠ 0 := by
  rw [← eucR_pos_iff, eucR_kelvin]
  exact inv_pos.2 (eucR_pos_iff.2 hz)

theorem sqrt_sqR_kelvin (z : Fin 3 → ℝ) : √(sqR (kelvin z)) = (eucR z)⁻¹ := by
  rw [← radS_eq_sqR, ← eucR, eucR_kelvin]

theorem continuous_eucR : Continuous eucR := by
  have e : eucR = fun z => √(sqR z) := funext fun z => by rw [eucR, radS_eq_sqR]
  rw [e]; exact Real.continuous_sqrt.comp contDiff_sqR.continuous

theorem abs_le_eucR' (y : Fin 3 → ℝ) (i : Fin 3) : |y i| ≤ eucR y := abs_le_eucR y i

end KelvinScaling

/-! ### The scaled fields -/

section ScaledFields

/-- The scaled inverted point `μ x(z)`, `x(z) = z / |z|²`. -/
noncomputable def kq (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ := q.1 • kelvin q.2

/-- The scaled Ernst potential `μ |x(z)| u(μ x(z))`. -/
noncomputable def zSc (u : (Fin 3 → ℝ) → ℝ) (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  q.1 * (√(sqR (kelvin q.2)) * u (kq q))

/-- The scaled Kaluza–Klein norm. -/
noncomputable def vSc (uM uJ : (Fin 3 → ℝ) → ℝ) (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  ernstV (zSc uM q) (zSc uJ q)

/-- The scaled twist potential divided by `μ`: `ω = μ w₁`. -/
noncomputable def w1Sc (uM uJ : (Fin 3 → ℝ) → ℝ) (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  2 * vSc uM uJ q * (√(sqR (kelvin q.2)) * uJ (kq q))

/-- The scaled physical metric `Σ(z) g(μ x(z)) Σ(z)`. -/
noncomputable def gamSc (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × (Fin 3 → ℝ)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  reflMat q.2 * g (kq q) * reflMat q.2

/-- **The scaled twist form** built from a scaled potential `W`:
`√det γ̃ Ṽ⁻² ε_{ijk} γ̃^{kl} ∂_{z_l} W`. -/
noncomputable def twSc (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (uM uJ : (Fin 3 → ℝ) → ℝ) (W : ℝ × (Fin 3 → ℝ) → ℝ) (q : ℝ × (Fin 3 → ℝ)) (i j : Fin 3) :
    ℝ :=
  √((gamSc g q).det) * (vSc uM uJ q ^ 2)⁻¹ *
    ∑ k, ∑ l, levi i j k * gamSc gi q k l * pd l (fun z => W (q.1, z)) q.2

variable {uM uJ : (Fin 3 → ℝ) → ℝ} {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
  {μ : ℝ} {z : Fin 3 → ℝ}

theorem kelvin_inv_smul (μ : ℝ) (z : Fin 3 → ℝ) : kelvin (μ⁻¹ • z) = kq (μ, z) := by
  rw [kelvin_smul, inv_inv]; rfl

theorem kelvinErnstY_scale (hμ : 0 < μ) (z : Fin 3 → ℝ) :
    kelvinErnstY uM uJ (μ⁻¹ • z) 0 = zSc uM (μ, z) ∧
      kelvinErnstY uM uJ (μ⁻¹ • z) 1 = zSc uJ (μ, z) := by
  have hk := kelvin_inv_smul μ z
  simp only [kelvinErnstY, ernstY, hk, kq, sqrt_sqR_smul hμ.le, zSc]
  constructor <;> simp <;> ring

theorem ernstVf_scale (hμ : 0 < μ) (z : Fin 3 → ℝ) :
    ernstVf (kelvinErnstY uM uJ) (μ⁻¹ • z) = vSc uM uJ (μ, z) := by
  obtain ⟨h0, h1⟩ := kelvinErnstY_scale (uM := uM) (uJ := uJ) hμ z
  rw [ernstVf, h0, h1, vSc]

theorem ernstOmegaf_scale (hμ : 0 < μ) (z : Fin 3 → ℝ) :
    ernstOmegaf (kelvinErnstY uM uJ) (μ⁻¹ • z) = μ * w1Sc uM uJ (μ, z) := by
  obtain ⟨h0, h1⟩ := kelvinErnstY_scale (uM := uM) (uJ := uJ) hμ z
  rw [ernstOmegaf, h0, h1, ernstOmega, w1Sc, vSc]
  simp only [zSc]
  ring

theorem kelvinMetric_scale (hμ : μ ≠ 0) (z : Fin 3 → ℝ) :
    kelvinMetric g (μ⁻¹ • z) = gamSc g (μ, z) := by
  rw [kelvinMetric, reflMat_smul (inv_ne_zero hμ), kelvin_inv_smul μ]; rfl

theorem kelvinInv_scale (hμ : μ ≠ 0) (z : Fin 3 → ℝ) :
    kelvinInv gi (μ⁻¹ • z) = gamSc gi (μ, z) := by
  rw [kelvinInv, reflMat_smul (inv_ne_zero hμ), kelvin_inv_smul μ]; rfl

/-- The coordinate derivative of `f ∘ (c⁻¹ •)` at the dilated point. -/
theorem pd_dilate {f : (Fin 3 → ℝ) → ℝ} {c : ℝ} (hc : c ≠ 0) {z : Fin 3 → ℝ}
    (hd : DifferentiableAt ℝ (fun z' => f (c⁻¹ • z')) z) (l : Fin 3) :
    pd l f (c⁻¹ • z) = c * pd l (fun z' => f (c⁻¹ • z')) z := by
  set H := fun z' => f (c⁻¹ • z') with hH
  have hf : f = fun w => H (c • w) := funext fun w => by
    simp only [hH, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hzc : c • c⁻¹ • z = z := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hd' : DifferentiableAt ℝ H (c • c⁻¹ • z) := by rw [hzc]; exact hd
  have h1 : HasFDerivAt (fun w => H (c • w))
      ((fderiv ℝ H (c • c⁻¹ • z)).comp (c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) (c⁻¹ • z) :=
    hd'.hasFDerivAt.comp (c⁻¹ • z) ((hasFDerivAt_id _).const_smul c)
  rw [hf, pd_of_hasFDerivAt h1, hzc, pd]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

/-- **Scaling of the twist form**: if the twist potential satisfies `ω(μ⁻¹ z') = c W(μ, z')` near
`z`, then `F_{ij}(μ⁻¹ z) = μ c · twSc W (μ, z)_{ij}`. -/
theorem twistComp_scale {W : ℝ × (Fin 3 → ℝ) → ℝ} {c : ℝ} (hμ : 0 < μ)
    (hW : ∀ᶠ z' in 𝓝 z, ernstOmegaf (kelvinErnstY uM uJ) (μ⁻¹ • z') = c * W (μ, z'))
    (hWd : DifferentiableAt ℝ (fun z' => W (μ, z')) z) (i j : Fin 3) :
    twistComp (kelvinMetric g) (kelvinInv gi) (ernstVf (kelvinErnstY uM uJ))
      (ernstOmegaf (kelvinErnstY uM uJ)) (μ⁻¹ • z) i j = μ * c * twSc g gi uM uJ W (μ, z) i j := by
  have hd : DifferentiableAt ℝ (fun z' => ernstOmegaf (kelvinErnstY uM uJ) (μ⁻¹ • z')) z :=
    (hWd.const_mul c).congr_of_eventuallyEq hW
  have hpd : ∀ l, pd l (ernstOmegaf (kelvinErnstY uM uJ)) (μ⁻¹ • z) =
      μ * (c * pd l (fun z' => W (μ, z')) z) := fun l => by
    rw [pd_dilate hμ.ne' hd l, pd_congr hW l, pd_const_mul hWd c l]
  simp only [twistComp, kelvinMetric_scale hμ.ne', kelvinInv_scale hμ.ne', ernstVf_scale hμ, hpd,
    twSc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end ScaledFields

/-! ### Joint smoothness on the scaled domain -/

section Smoothness

/-- The scaled domain `|μ| < r₀ |z|`: there `μ x(z)` lies in the ball `|x| < r₀`. -/
def scDom (r₀ : ℝ) : Set (ℝ × (Fin 3 → ℝ)) := {q | |q.1| < r₀ * eucR q.2}

theorem isOpen_scDom (r₀ : ℝ) : IsOpen (scDom r₀) :=
  isOpen_lt (continuous_abs.comp continuous_fst)
    (continuous_const.mul (continuous_eucR.comp continuous_snd))

/-- Hypotheses on the compact data on the ball `|x| < r₀`: smoothness of the potentials, of the
metric and of its inverse, and positivity of the determinant. -/
structure CompactData (uM uJ : (Fin 3 → ℝ) → ℝ) (g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (r₀ : ℝ) : Prop where
  pos : 0 < r₀
  smoothM : ∀ x, eucR x < r₀ → ContDiffAt ℝ ∞ uM x
  smoothJ : ∀ x, eucR x < r₀ → ContDiffAt ℝ ∞ uJ x
  smoothG : ∀ x, eucR x < r₀ → ∀ a b, ContDiffAt ℝ ∞ (fun y => g y a b) x
  smoothGi : ∀ x, eucR x < r₀ → ∀ a b, ContDiffAt ℝ ∞ (fun y => gi y a b) x
  detpos : ∀ x, eucR x < r₀ → 0 < (g x).det

variable {r₀ : ℝ} {uM uJ : (Fin 3 → ℝ) → ℝ} {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}

theorem scDom_ne_zero (hr : 0 < r₀) {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) : q.2 ≠ 0 := by
  have : 0 < r₀ * eucR q.2 := lt_of_le_of_lt (abs_nonneg _) hq
  exact eucR_pos_iff.1 (pos_of_mul_pos_right this hr.le)

theorem scDom_eucR_kq (hr : 0 < r₀) {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) :
    eucR (kq q) < r₀ := by
  have hz := eucR_pos_iff.2 (scDom_ne_zero hr hq)
  rw [kq, eucR_smul, eucR_kelvin, ← div_eq_mul_inv, div_lt_iff₀ hz]
  exact hq

theorem radS_ne_zero_of_ne {z : Fin 3 → ℝ} (hz : z ≠ 0) : radS z ≠ 0 :=
  radS_ne_zero_of_eucR_pos (eucR_pos_iff.2 hz)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffAt_ernstV_comp {k : WithTop ℕ∞} {a b : X → ℝ} {x : X} (ha : ContDiffAt ℝ k a x)
    (hb : ContDiffAt ℝ k b x) : ContDiffAt ℝ k (fun x => ernstV (a x) (b x)) x := by
  have hq : ContDiffAt ℝ k (fun x => 1 / 4 + a x ^ 2 + b x ^ 2) x := by fun_prop
  have hpos : 0 < 1 / 4 + a x ^ 2 + b x ^ 2 := by positivity
  have hχ : ContDiffAt ℝ k (fun x => ernstChi (a x) (b x)) x :=
    (Real.contDiffAt_sqrt hpos.ne').comp x hq
  have hden : 2 * (ernstChi (a x) (b x) + a x) ≠ 0 := by
    have := ernstChi_add_pos (a x) (b x); positivity
  exact (contDiffAt_const.mul (hχ.add ha)).inv hden

theorem contDiffAt_det3 {k : WithTop ℕ∞} {M : X → Matrix (Fin 3) (Fin 3) ℝ} {x : X}
    (h : ∀ a b, ContDiffAt ℝ k (fun x => M x a b) x) :
    ContDiffAt ℝ k (fun x => (M x).det) x := by
  simp only [Matrix.det_fin_three]
  have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
  have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
  have h20 := h 2 0; have h21 := h 2 1; have h22 := h 2 2
  fun_prop

theorem contDiffAt_kq {k : WithTop ℕ∞} {q : ℝ × (Fin 3 → ℝ)} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ k kq q :=
  contDiffAt_fst.smul ((contDiffAt_kelvin (radS_ne_zero_of_ne hq)).comp q contDiffAt_snd)

theorem contDiffAt_rkel {k : WithTop ℕ∞} {q : ℝ × (Fin 3 → ℝ)} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ k (fun q : ℝ × (Fin 3 → ℝ) => √(sqR (kelvin q.2))) q :=
  ((contDiffAt_rad (kelvin_ne_zero hq)).comp q.2
    (contDiffAt_kelvin (radS_ne_zero_of_ne hq))).comp q contDiffAt_snd

theorem contDiffAt_zSc {k : WithTop ℕ∞} {u : (Fin 3 → ℝ) → ℝ} {q : ℝ × (Fin 3 → ℝ)}
    (hq : q.2 ≠ 0) (hu : ContDiffAt ℝ k u (kq q)) : ContDiffAt ℝ k (zSc u) q :=
  contDiffAt_fst.mul ((contDiffAt_rkel hq).mul (hu.comp q (contDiffAt_kq hq)))

theorem contDiffAt_vSc {k : WithTop ℕ∞} {q : ℝ × (Fin 3 → ℝ)} (hq : q.2 ≠ 0)
    (hM : ContDiffAt ℝ k uM (kq q)) (hJ : ContDiffAt ℝ k uJ (kq q)) :
    ContDiffAt ℝ k (vSc uM uJ) q :=
  contDiffAt_ernstV_comp (contDiffAt_zSc hq hM) (contDiffAt_zSc hq hJ)

theorem contDiffAt_w1Sc {k : WithTop ℕ∞} {q : ℝ × (Fin 3 → ℝ)} (hq : q.2 ≠ 0)
    (hM : ContDiffAt ℝ k uM (kq q)) (hJ : ContDiffAt ℝ k uJ (kq q)) :
    ContDiffAt ℝ k (w1Sc uM uJ) q :=
  (contDiffAt_const.mul (contDiffAt_vSc hq hM hJ)).mul
    ((contDiffAt_rkel hq).mul (hJ.comp q (contDiffAt_kq hq)))

theorem contDiffAt_gamSc {k : WithTop ℕ∞} {q : ℝ × (Fin 3 → ℝ)} (hq : q.2 ≠ 0)
    (hg : ∀ a b, ContDiffAt ℝ k (fun x => g x a b) (kq q)) (a b : Fin 3) :
    ContDiffAt ℝ k (fun q => gamSc g q a b) q := by
  have hy0 := radS_ne_zero_of_ne hq
  simp only [gamSc, Matrix.mul_apply]
  exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ =>
    ((contDiffAt_reflMat hy0 a i).comp q contDiffAt_snd).mul
      ((hg i j).comp q (contDiffAt_kq hq))).mul ((contDiffAt_reflMat hy0 j b).comp q contDiffAt_snd)

theorem det_gamSc {q : ℝ × (Fin 3 → ℝ)} (hq : q.2 ≠ 0) :
    (gamSc g q).det = (g (kq q)).det := by
  have hS := reflMat_mul_self (radS_ne_zero_of_ne hq)
  have h1 : (reflMat q.2).det * (reflMat q.2).det = 1 := by
    rw [← Matrix.det_mul, hS, Matrix.det_one]
  rw [gamSc, Matrix.det_mul, Matrix.det_mul]
  calc (reflMat q.2).det * (g (kq q)).det * (reflMat q.2).det =
      (reflMat q.2).det * (reflMat q.2).det * (g (kq q)).det := by ring
    _ = (g (kq q)).det := by rw [h1, one_mul]

theorem top_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact le_of_eq (by norm_cast)

/-- **The partial derivative `∂_{z_l} W(μ, z)` is jointly smooth.** -/
theorem contDiffAt_pd_param {W : ℝ × (Fin 3 → ℝ) → ℝ} {q : ℝ × (Fin 3 → ℝ)}
    (hW : ContDiffAt ℝ ∞ W q) (l : Fin 3) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => pd l (fun z => W (q.1, z)) q.2) q := by
  have h1 : ContDiffAt ℝ ∞
      (Function.uncurry fun (q : ℝ × (Fin 3 → ℝ)) (z : Fin 3 → ℝ) => W (q.1, z)) (q, q.2) :=
    hW.comp (q, q.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h2 := ContDiffAt.fderiv (f := fun (q : ℝ × (Fin 3 → ℝ)) (z : Fin 3 → ℝ) => W (q.1, z))
    (g := Prod.snd) h1 contDiffAt_snd top_add_one_le
  exact h2.clm_apply contDiffAt_const

/-- **Joint smoothness of the scaled twist form** on the scaled domain. -/
theorem contDiffAt_twSc (hD : CompactData uM uJ g gi r₀) {W : ℝ × (Fin 3 → ℝ) → ℝ}
    {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) (hW : ContDiffAt ℝ ∞ W q) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun q => twSc g gi uM uJ W q i j) q := by
  have hz := scDom_ne_zero hD.pos hq
  have hx := scDom_eucR_kq hD.pos hq
  have hdet : ContDiffAt ℝ ∞ (fun q => √((gamSc g q).det)) q := by
    have hpos : 0 < (gamSc g q).det := by rw [det_gamSc hz]; exact hD.detpos _ hx
    exact (Real.contDiffAt_sqrt hpos.ne').comp q
      (contDiffAt_det3 (contDiffAt_gamSc hz (hD.smoothG _ hx)))
  have hV : ContDiffAt ℝ ∞ (fun q => (vSc uM uJ q ^ 2)⁻¹) q :=
    ((contDiffAt_vSc hz (hD.smoothM _ hx) (hD.smoothJ _ hx)).pow 2).inv
      (pow_pos (ernstV_pos _ _) 2).ne'
  have hS : ContDiffAt ℝ ∞ (fun q => ∑ k, ∑ l, levi i j k * gamSc gi q k l *
      pd l (fun z => W (q.1, z)) q.2) q :=
    ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
      (contDiffAt_const.mul (contDiffAt_gamSc hz (hD.smoothGi _ hx) k l)).mul
        (contDiffAt_pd_param hW l)
  exact (hdet.mul hV).mul hS

end Smoothness

/-! ### The integral factorization through the origin -/

section DivQuot

/-- `h(x) = ∫₀¹ Du(r x) dr`, so that `u(x) = u(0) + h(x) x`. -/
noncomputable def divQuot (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∫ r in Ioc (0 : ℝ) 1, fderiv ℝ u (r • x)

variable {r₀ : ℝ} {u : (Fin 3 → ℝ) → ℝ}

theorem eucR_smul_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (x : Fin 3 → ℝ) : eucR (r • x) ≤ eucR x := by
  rw [eucR_smul, abs_of_nonneg hr.1]
  exact mul_le_of_le_one_left (eucR_nonneg x) hr.2

theorem contDiffAt_fderiv_of {x : Fin 3 → ℝ} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fderiv ℝ u) x :=
  hu.fderiv_right top_add_one_le

/-- **First-order integral Taylor formula**: `u(x) = u(0) + h(x) x` on the ball `|x| < r₀`. -/
theorem divQuot_spec (hu : ∀ x, eucR x < r₀ → ContDiffAt ℝ ∞ u x) {x : Fin 3 → ℝ}
    (hx : eucR x < r₀) : u x = u 0 + divQuot u x x := by
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, eucR (r • x) < r₀ := fun r hr =>
    (eucR_smul_le hr x).trans_lt hx
  have hcont : ContinuousOn (fun r : ℝ => fderiv ℝ u (r • x)) (Icc 0 1) := fun r hr =>
    ((contDiffAt_fderiv_of (hu _ (hmem r hr))).continuousAt.comp (g := fderiv ℝ u)
      (f := fun r : ℝ => r • x) (by fun_prop)).continuousWithinAt
  have hint : IntegrableOn (fun r : ℝ => fderiv ℝ u (r • x)) (Ioc 0 1) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => u (r • x))
      (fderiv ℝ u (r • x) x) r := fun r hr => by
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hd := ((hu _ (hmem r hr)).differentiableAt (by simp)).hasFDerivAt
    have h0 : HasDerivAt (fun r : ℝ => r • x) x r := by
      simpa using (hasDerivAt_id r).smul_const x
    exact hd.comp_hasDerivAt r h0
  have hcont' : ContinuousOn (fun r : ℝ => fderiv ℝ u (r • x) x) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont'.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  rw [divQuot, ContinuousLinearMap.integral_apply hint, hftc]
  simp

/-- **Smoothness of the integral quotient** on the ball. -/
theorem contDiffAt_divQuot (hu : ∀ x, eucR x < r₀ → ContDiffAt ℝ ∞ u x)
    {x : Fin 3 → ℝ} (hx : eucR x < r₀) : ContDiffAt ℝ ∞ (divQuot u) x := by
  set B : Set (Fin 3 → ℝ) := {x | eucR x < r₀}
  have hB : IsOpen B := isOpen_lt continuous_eucR continuous_const
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun (x : Fin 3 → ℝ) (r : ℝ) => fderiv ℝ u (r • x)) (B ×ˢ Set.Icc 0 1) := by
    intro p hp
    have hp' : eucR (p.2 • p.1) < r₀ := (eucR_smul_le hp.2 p.1).trans_lt hp.1
    have hs : ContDiffAt ℝ ∞ (fun p : (Fin 3 → ℝ) × ℝ => p.2 • p.1) p :=
      contDiffAt_snd.smul contDiffAt_fst
    exact ((contDiffAt_fderiv_of (hu _ hp')).comp p hs).contDiffWithinAt
  have h := ContDiffOn.parametric_integral (μ := volume) hB isCompact_Icc Ioc_subset_Icc_self hf
    (by simp)
  exact (h x hx).contDiffAt (hB.mem_nhds hx)

end DivQuot

end StationaryEnds
