module

public import StationaryEnds.NullDataBijection

/-!
# The orbit equations along the rays (Sections 3–5)

Algebraic and one-dimensional analytic content of Section 5 (`sec:rays`) of `Stationary-Ends.tex`.

* **The radial operator** `𝒦(D) = sD + D(X,X) g - b ⊗ D(X,·) - D(X,·) ⊗ b - ½ tr_g D (sg - bb)`
  (`KopR`, from `InnerContraction`) in the gauge `g x = x`, `xᵀx = s`: `𝒦(D) X = 0`,
  `tr_g 𝒦(D) = D(X,X)`, linearity, `𝒦(bb) = ½ s (sg - bb)`, `𝒦(bv + vb) = v(X) (sg - bb)`,
  the regular expression `𝒦(T) = Π (sg - bb) + 2s 𝒦(H)` of `eq:KT` with `τ = 2(Π + s tr_g H)`, and
  `𝒦((W + Σ g)/s) = W` used to pass from the conformal Ricci formula to `eq:metric`.
* **The closure step of Proposition 8** (`prop:rays`): `𝒦(D) = 0` forces `D(X,X) = 0` and makes `D`
  pure trace on the angular planes; the radial transport laws `∂_R(𝒥 D_RA) = 0`, `∂_R(𝒥 v₀) = 0`
  with decay force `D_RA = 0` and `v₀ = 0`.
* **The Ernst tangency** `⟨Y, Y'⟩₂,₁ = 0` along any curve on the hyperboloid `⟨Y,Y⟩₂,₁ = -1/4`.
* **The mod-`s` collapse of Lemma 9** (`lem:highest`): modulo the trace ideal `(s)`,
  `𝒦(T) ≡ -Π bb`, products `W₁ g⁻¹ W₂` of radial multiples of `bb` vanish, and `tr_g W ≡ 0`; and
  every curvature term of the Hansen recursion is annihilated by evaluation at `i` as soon as
  evaluation annihilates all `{C, D}`-words after a curvature insertion (`hansen_collapse`), so the
  moments reduce to the iterated trace-free derivatives `(C ∘ D)ⁿ φ`; `s`-divisible parts do not
  contribute to `STF ∂ⁿ U(0)`.

The four-dimensional curvature computation (Koszul formula, the conformal Ricci formula) and the
polar-coordinate divergence computation producing the radial transport laws are not formalized;
the module isolates their algebraic and one-dimensional cores. The radial Jacobi identity is in
`CurvedConservation`.
-/

@[expose] public section

namespace StationaryEnds

open Matrix

/-! ### The radial operator `𝒦` -/

section RadialOperator

theorem trace_mul_vecMulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (M * vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u) := by
  simp [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, mul_comm, mul_left_comm]

/-- **`𝒦(D) X = 0`** in the radial gauge `g x = x`, `xᵀx = s`. -/
theorem KopR_mulVec_radial {s : ℝ} {x : Fin 3 → ℝ} {g : Matrix (Fin 3) (Fin 3) ℝ}
    (ginv D : Matrix (Fin 3) (Fin 3) ℝ) (hxx : x ⬝ᵥ x = s) (hg : g *ᵥ x = x) :
    KopR s x g ginv D *ᵥ x = 0 := by
  rw [KopR_mulVec s x g ginv D hxx 0 (by rw [smul_zero, add_zero, hg])]
  simp

/-- **`tr_g 𝒦(D) = D(X, X)`** in the radial gauge. -/
theorem trace_KopR {s : ℝ} {x : Fin 3 → ℝ} {g ginv : Matrix (Fin 3) (Fin 3) ℝ}
    (D : Matrix (Fin 3) (Fin 3) ℝ) (hxx : x ⬝ᵥ x = s) (hgi : ginv *ᵥ x = x)
    (hxg : x ᵥ* ginv = x) (hgg : ginv * g = 1) :
    (ginv * KopR s x g ginv D).trace = x ⬝ᵥ (D *ᵥ x) := by
  have h3 : (ginv * g).trace = 3 := by rw [hgg, Matrix.trace_one]; simp
  have h1 : (ginv * vecMulVec x (D *ᵥ x)).trace = x ⬝ᵥ (D *ᵥ x) := by
    rw [trace_mul_vecMulVec, hgi, dotProduct_comm]
  have h2 : (ginv * vecMulVec (D *ᵥ x) x).trace = x ⬝ᵥ (D *ᵥ x) := by
    rw [trace_mul_vecMulVec, dotProduct_mulVec, hxg]
  have h4 : (ginv * vecMulVec x x).trace = s := by rw [trace_mul_vecMulVec, hgi, hxx]
  simp only [KopR, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, h1, h2, h3, h4, smul_eq_mul]
  ring

theorem dotProduct_mulVec_add (D D' : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (D + D') *ᵥ x = D *ᵥ x + D' *ᵥ x := Matrix.add_mulVec _ _ _

/-- `𝒦` is additive. -/
theorem KopR_add (s : ℝ) (x : Fin 3 → ℝ) (g ginv D D' : Matrix (Fin 3) (Fin 3) ℝ) :
    KopR s x g ginv (D + D') = KopR s x g ginv D + KopR s x g ginv D' := by
  ext i j
  simp only [KopR, Matrix.add_mulVec, dotProduct_add, Matrix.trace_add,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply,
    smul_eq_mul, smul_add, add_mul, mul_add]
  ring

/-- `𝒦` is `K`-homogeneous. -/
theorem KopR_smul (s c : ℝ) (x : Fin 3 → ℝ) (g ginv D : Matrix (Fin 3) (Fin 3) ℝ) :
    KopR s x g ginv (c • D) = c • KopR s x g ginv D := by
  ext i j
  simp only [KopR, Matrix.smul_mulVec, dotProduct_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **`𝒦(bb) = ½ s (sg - bb)`**. -/
theorem KopR_xx {s : ℝ} {x : Fin 3 → ℝ} (g : Matrix (Fin 3) (Fin 3) ℝ) {ginv : Matrix (Fin 3) (Fin 3) ℝ}
    (hxx : x ⬝ᵥ x = s) (hgi : ginv *ᵥ x = x) :
    KopR s x g ginv (vecMulVec x x) = ((1 / 2 : ℝ) • s) • (s • g - vecMulVec x x) := by
  have hD : vecMulVec x x *ᵥ x = s • x := by rw [vecMulVec_mulVec, op_smul_eq_smul, hxx]
  have ht : (ginv * vecMulVec x x).trace = s := by rw [trace_mul_vecMulVec, hgi, hxx]
  rw [KopR, hD, ht]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct_smul, hxx]
  ring

/-- **`𝒦(bv + vb) = v(X) (sg - bb)`**. -/
theorem KopR_xv {s : ℝ} {x : Fin 3 → ℝ} (g : Matrix (Fin 3) (Fin 3) ℝ) {ginv : Matrix (Fin 3) (Fin 3) ℝ}
    (v : Fin 3 → ℝ) (hxx : x ⬝ᵥ x = s) (hgi : ginv *ᵥ x = x) (hxg : x ᵥ* ginv = x) :
    KopR s x g ginv (vecMulVec x v + vecMulVec v x) = (v ⬝ᵥ x) • (s • g - vecMulVec x x) := by
  have hD : (vecMulVec x v + vecMulVec v x) *ᵥ x = (v ⬝ᵥ x) • x + s • v := by
    rw [Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul,
      hxx]
  have ht : (ginv * (vecMulVec x v + vecMulVec v x)).trace = 2 * (v ⬝ᵥ x) := by
    rw [Matrix.mul_add, Matrix.trace_add, trace_mul_vecMulVec, trace_mul_vecMulVec, hgi,
      dotProduct_mulVec, hxg, dotProduct_comm x v]
    ring
  rw [KopR, hD, ht]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, dotProduct_add, dotProduct_smul, hxx, dotProduct_comm x v]
  ring

end RadialOperator

/-! ### The regular expression `eq:KT` and the conformal step -/

section RadialT

variable {s d p : ℝ} {x v : Fin 3 → ℝ} {g ginv H : Matrix (Fin 3) (Fin 3) ℝ}

/-- The radial stress `T = 2 (p/(sd) bb + (bv + vb)/d + s H)` of `eq:radialT`. -/
noncomputable def radialT (s d p : ℝ) (x v : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • ((p / (s * d)) • vecMulVec x x + (1 / d) • (vecMulVec x v + vecMulVec v x) + s • H)

/-- **`eq:KT`**: `𝒦(T) = Π (sg - bb) + 2s 𝒦(H)` with `Π = (p + Ep)/d`, `Ep = 2 v(X)`. -/
theorem KopR_radialT (hs : s ≠ 0) (hxx : x ⬝ᵥ x = s) (hgi : ginv *ᵥ x = x) (hxg : x ᵥ* ginv = x) :
    KopR s x g ginv (radialT s d p x v H) =
      ((p + 2 * (v ⬝ᵥ x)) / d) • (s • g - vecMulVec x x) + (2 * s) • KopR s x g ginv H := by
  rw [radialT, KopR_smul, KopR_add, KopR_add, KopR_smul, KopR_smul, KopR_smul,
    KopR_xx g hxx hgi, KopR_xv g v hxx hgi hxg]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- **`τ = tr_g T = 2(Π + s tr_g H)`**. -/
theorem trace_radialT (hs : s ≠ 0) (hxx : x ⬝ᵥ x = s) (hgi : ginv *ᵥ x = x)
    (hxg : x ᵥ* ginv = x) :
    (ginv * radialT s d p x v H).trace = 2 * ((p + 2 * (v ⬝ᵥ x)) / d + s * (ginv * H).trace) := by
  rw [radialT]
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    trace_mul_vecMulVec, hgi, hxx, dotProduct_mulVec, hxg, smul_eq_mul, dotProduct_comm x v]
  field_simp
  ring

/-- **The conformal step**: `𝒦((W + Σ g)/s) = W` for `W X = 0`, `Σ = tr_g W`. -/
theorem KopR_conformal {W : Matrix (Fin 3) (Fin 3) ℝ} (hs : s ≠ 0) (hxx : x ⬝ᵥ x = s)
    (hg : g *ᵥ x = x) (hgg : ginv * g = 1) (hW : W *ᵥ x = 0) :
    KopR s x g ginv ((1 / s) • (W + (ginv * W).trace • g)) = W := by
  set Sg := (ginv * W).trace
  have hD : ((1 / s) • (W + Sg • g)) *ᵥ x = (Sg / s) • x := by
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, hW, Matrix.smul_mulVec, hg, zero_add, smul_smul]
    ring_nf
  have ht : (ginv * ((1 / s) • (W + Sg • g))).trace = 4 * Sg / s := by
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, hgg, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]
    field_simp
    ring
  rw [KopR, hD, ht]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct_smul, hxx]
  field_simp
  ring

/-- **Closure step of Proposition 8**: `𝒦(D) = 0` forces `D(X,X) = 0` and
`D = s⁻¹(b ⊗ D(X,·) + D(X,·) ⊗ b) + v₀ (g - s⁻¹ bb)`, `v₀ = ½ tr_g D`: `D` is pure trace on the
angular planes. -/
theorem KopR_eq_zero_decomp {D : Matrix (Fin 3) (Fin 3) ℝ} (hs : s ≠ 0) (hxx : x ⬝ᵥ x = s)
    (hgi : ginv *ᵥ x = x) (hxg : x ᵥ* ginv = x) (hgg : ginv * g = 1)
    (hK : KopR s x g ginv D = 0) :
    x ⬝ᵥ (D *ᵥ x) = 0 ∧
      D = (1 / s) • (vecMulVec x (D *ᵥ x) + vecMulVec (D *ᵥ x) x) +
        ((1 / 2) * (ginv * D).trace) • (g - (1 / s) • vecMulVec x x) := by
  have hXX : x ⬝ᵥ (D *ᵥ x) = 0 := by
    rw [← trace_KopR D hxx hgi hxg hgg, hK, Matrix.mul_zero, Matrix.trace_zero]
  refine ⟨hXX, ?_⟩
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => (1 / s) • M) hK
  simp only [smul_zero] at h
  rw [KopR, hXX, zero_smul, add_zero] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply,
    smul_eq_mul, Matrix.zero_apply] at hij ⊢
  field_simp at hij ⊢
  linear_combination hij

/-- On angular vectors (`u ⟂ x`), a solution of `𝒦(D) = 0` is `v₀ g`. -/
theorem KopR_eq_zero_angular {D : Matrix (Fin 3) (Fin 3) ℝ} (hs : s ≠ 0) (hxx : x ⬝ᵥ x = s)
    (hgi : ginv *ᵥ x = x) (hxg : x ᵥ* ginv = x) (hgg : ginv * g = 1)
    (hK : KopR s x g ginv D = 0) {u u' : Fin 3 → ℝ} (hu : x ⬝ᵥ u = 0) (hu' : x ⬝ᵥ u' = 0) :
    u ⬝ᵥ (D *ᵥ u') = ((1 / 2) * (ginv * D).trace) * (u ⬝ᵥ (g *ᵥ u')) := by
  obtain ⟨-, hD⟩ := KopR_eq_zero_decomp hs hxx hgi hxg hgg hK
  conv_lhs => rw [hD]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_add, dotProduct_smul, dotProduct_sub, hu', smul_eq_mul]
  rw [dotProduct_comm (D *ᵥ x) u', dotProduct_comm x u'] at *
  simp [hu, dotProduct_comm u x]

/-- The angular trace part `g - s⁻¹ bb` solves `𝒦(D) = 0`. -/
theorem KopR_angular (hxx : x ⬝ᵥ x = s) (hg : g *ᵥ x = x) (hgi : ginv *ᵥ x = x)
    (hgg : ginv * g = 1) (hs : s ≠ 0) : KopR s x g ginv (g - (1 / s) • vecMulVec x x) = 0 := by
  have hD : (g - (1 / s) • vecMulVec x x) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, hg, Matrix.smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hxx,
      smul_smul, one_div_mul_cancel hs, one_smul, sub_self]
  have ht : (ginv * (g - (1 / s) • vecMulVec x x)).trace = 2 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hgg, Matrix.mul_smul, Matrix.trace_smul,
      trace_mul_vecMulVec, hgi, hxx, Matrix.trace_one, smul_eq_mul, one_div_mul_cancel hs]
    norm_num
  rw [KopR, hD, ht]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, dotProduct_zero, Pi.zero_apply, mul_zero, zero_mul, Matrix.zero_apply]
  field_simp
  ring

/-! ### The mod-`s` collapse of Lemma 9 -/

/-- **`𝒦(T) ≡ -Π bb (mod s)`**: `𝒦(T) = -Π bb + s (Π g + 2 𝒦(H))`. -/
theorem KopR_radialT_mod_s (hs : s ≠ 0) (hxx : x ⬝ᵥ x = s) (hgi : ginv *ᵥ x = x)
    (hxg : x ᵥ* ginv = x) :
    KopR s x g ginv (radialT s d p x v H) =
      -((p + 2 * (v ⬝ᵥ x)) / d) • vecMulVec x x +
        s • (((p + 2 * (v ⬝ᵥ x)) / d) • g + (2 : ℝ) • KopR s x g ginv H) := by
  rw [KopR_radialT hs hxx hgi hxg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
  ring

/-- **Radial multiples of `bb` multiply to `0` modulo `s`**: if `Wₖ = aₖ bb + s Mₖ`, then
`W₁ g⁻¹ W₂ = s N` for an explicit `N`. -/
theorem radial_product_mod_s {a₁ a₂ : ℝ} {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ} (hxx : x ⬝ᵥ x = s)
    (hxg : x ᵥ* ginv = x) :
    (a₁ • vecMulVec x x + s • M₁) * ginv * (a₂ • vecMulVec x x + s • M₂) =
      s • ((a₁ * a₂) • vecMulVec x x + a₁ • (vecMulVec x x * ginv * M₂) +
        a₂ • (M₁ * ginv * vecMulVec x x) + s • (M₁ * ginv * M₂)) := by
  have hq : vecMulVec x x * ginv * vecMulVec x x = s • vecMulVec x x := by
    rw [vecMulVec_mul, hxg, vecMulVec_mul_vecMulVec, hxx]
    ext i j
    simp [vecMulVec_apply, mul_left_comm]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hq]
  module

/-- **`tr_g W ≡ 0 (mod s)`** for `W = a bb + s M`. -/
theorem trace_radial_mod_s {a : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} (hxx : x ⬝ᵥ x = s)
    (hgi : ginv *ᵥ x = x) :
    (ginv * (a • vecMulVec x x + s • M)).trace = s * (a + (ginv * M).trace) := by
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, trace_mul_vecMulVec, hgi, hxx, smul_eq_mul, smul_eq_mul]
  ring

end RadialT

/-! ### Radial closure along the rays -/

/-- **Radial closure**: a quantity transported by `∂_R h = 0` on `R > R₀` and decaying at infinity
vanishes identically. -/
theorem radial_closure {h : ℝ → ℝ} {R₀ : ℝ} (hd : ∀ R, R₀ < R → HasDerivAt h 0 R)
    (hlim : Filter.Tendsto h Filter.atTop (nhds 0)) : ∀ R, R₀ < R → h R = 0 := by
  have hconst : ∀ a b, R₀ < a → a < b → h b = h a := fun a b ha hab => by
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hab
      (fun y hy => (hd y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (ha.trans hy.1))
    have := hcd.symm
    rw [div_eq_zero_iff, sub_eq_zero] at this
    exact this.resolve_right (sub_ne_zero.mpr hab.ne')
  intro R hR
  have hev : ∀ᶠ y in Filter.atTop, h y = h R :=
    Filter.eventually_atTop.mpr ⟨R + 1, fun y hy => hconst R y hR (by linarith)⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)) hlim

/-- **Closure of Proposition 8** along one ray: with `𝒥 > 0`, the transport laws
`∂_R(𝒥 D_RA) = 0` and `∂_R(𝒥 v₀) = 0` and the decay `𝒥 D_RA, 𝒥 v₀ → 0` force `D_RA = v₀ = 0`. -/
theorem rays_closure {J DRA v0 : ℝ → ℝ} {R₀ : ℝ} (hJ : ∀ R, R₀ < R → J R ≠ 0)
    (h1 : ∀ R, R₀ < R → HasDerivAt (fun R => J R * DRA R) 0 R)
    (h1lim : Filter.Tendsto (fun R => J R * DRA R) Filter.atTop (nhds 0))
    (h2 : ∀ R, R₀ < R → HasDerivAt (fun R => J R * v0 R) 0 R)
    (h2lim : Filter.Tendsto (fun R => J R * v0 R) Filter.atTop (nhds 0)) :
    ∀ R, R₀ < R → DRA R = 0 ∧ v0 R = 0 := fun R hR =>
  ⟨(mul_eq_zero.mp (radial_closure h1 h1lim R hR)).resolve_left (hJ R hR),
    (mul_eq_zero.mp (radial_closure h2 h2lim R hR)).resolve_left (hJ R hR)⟩

/-! ### The Ernst hyperboloid along curves -/

/-- The Minkowski form of signature `(+, +, -)` on `Y = (Z_M, Z_J, χ)`. -/
def minkowski21 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 - a 2 * b 2

/-- **Tangency to the hyperboloid**: along any differentiable curve with `⟨Y, Y⟩₂,₁ = -1/4`,
`⟨Y, Y'⟩₂,₁ = 0`. -/
theorem minkowski_tangent {Y Y' : Fin 3 → ℝ → ℝ} {t : ℝ}
    (hY : ∀ k, HasDerivAt (Y k) (Y' k t) t)
    (hconst : ∀ τ, minkowski21 (fun k => Y k τ) (fun k => Y k τ) = -1 / 4) :
    minkowski21 (fun k => Y k t) (fun k => Y' k t) = 0 := by
  have hd : HasDerivAt (fun τ => minkowski21 (fun k => Y k τ) (fun k => Y k τ))
      (2 * minkowski21 (fun k => Y k t) (fun k => Y' k t)) t := by
    have := (((hY 0).mul (hY 0)).add ((hY 1).mul (hY 1))).sub ((hY 2).mul (hY 2))
    convert this using 1
    · funext τ; simp only [minkowski21, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    · simp only [minkowski21]; ring
  have h0 : HasDerivAt (fun τ => minkowski21 (fun k => Y k τ) (fun k => Y k τ)) 0 t := by
    simp only [hconst]; exact hasDerivAt_const t _
  have := hd.unique h0
  linarith

/-- **The Ernst stress along curves**: with `B = 2(χ + Z_M) ≠ 0`, `V = 1/B` and `ω = 2Z_J/B` on the
hyperboloid, the stress `(V'² + ω'²)/(2V²)` of `eq:ernstric` equals `T(Y', Y') = 2⟨Y', Y'⟩₂,₁`. -/
theorem ernst_stress_along_curve {Y Y' : Fin 3 → ℝ → ℝ} {t : ℝ}
    (hY : ∀ k, HasDerivAt (Y k) (Y' k t) t)
    (hconst : ∀ τ, minkowski21 (fun k => Y k τ) (fun k => Y k τ) = -1 / 4)
    (hB : 2 * (Y 2 t + Y 0 t) ≠ 0) :
    let B := 2 * (Y 2 t + Y 0 t)
    let dB := 2 * (Y' 2 t + Y' 0 t)
    ((-dB / B ^ 2) ^ 2 + ((2 * Y' 1 t * B - 2 * Y 1 t * dB) / B ^ 2) ^ 2) / (2 * (1 / B) ^ 2) =
      2 * minkowski21 (fun k => Y' k t) (fun k => Y' k t) := by
  have hhyp : Y 0 t ^ 2 + Y 1 t ^ 2 - Y 2 t ^ 2 = -1 / 4 := by
    have := hconst t; simp only [minkowski21] at this; linear_combination this
  have htan : Y 0 t * Y' 0 t + Y 1 t * Y' 1 t - Y 2 t * Y' 2 t = 0 := by
    have := minkowski_tangent hY hconst; simp only [minkowski21] at this; exact this
  have := ernst_hyperboloid_metric_pullback hhyp htan hB
  simp only [minkowski21]
  convert this using 2; ring

/-! ### The Hansen collapse of Lemma 9 -/

section HansenCollapse

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The span of all `{C, D}`-words applied after a curvature insertion `C ∘ Rm`. -/
def curvSpan (C D Rm : V →ₗ[ℚ] V) : Submodule ℚ V :=
  Submodule.span ℚ {y | ∃ k v, y = ((C ∘ₗ D) ^ k) (C (Rm v))}

theorem curvSpan_stable (C D Rm : V →ₗ[ℚ] V) {y : V} (hy : y ∈ curvSpan C D Rm) :
    C (D y) ∈ curvSpan C D Rm := by
  have : curvSpan C D Rm ≤ (curvSpan C D Rm).comap (C ∘ₗ D) := by
    refine Submodule.span_le.mpr fun z ⟨k, v, hz⟩ => ?_
    refine Submodule.subset_span ⟨k + 1, v, ?_⟩
    rw [hz, pow_succ', mul_apply_eq_comp]
  exact this hy

/-- Every Hansen moment differs from the iterated trace-free derivative `(C ∘ D)ⁿ φ` by curvature
terms. -/
theorem hansenSeq_sub_mem (C D Rm : V →ₗ[ℚ] V) (φ : V) (n : ℕ) :
    hansenSeq C D Rm φ n - ((C ∘ₗ D) ^ n) φ ∈ curvSpan C D Rm := by
  have key : ∀ m, hansenSeq C D Rm φ m - ((C ∘ₗ D) ^ m) φ ∈ curvSpan C D Rm ∧
      hansenSeq C D Rm φ (m + 1) - ((C ∘ₗ D) ^ (m + 1)) φ ∈ curvSpan C D Rm := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [hansenSeq], ?_⟩
      show C (D φ) - ((C ∘ₗ D) ^ 1) φ ∈ _
      rw [pow_one, LinearMap.comp_apply, sub_self]
      exact zero_mem _
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have e : hansenSeq C D Rm φ (m + 1 + 1) - ((C ∘ₗ D) ^ (m + 1 + 1)) φ =
          C (D (hansenSeq C D Rm φ (m + 1) - ((C ∘ₗ D) ^ (m + 1)) φ)) -
            ((1 / 2 : ℚ) * ((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) - 1)) •
              C (Rm (hansenSeq C D Rm φ m)) := by
        show C (D (hansenSeq C D Rm φ (m + 1)) - _ • Rm (hansenSeq C D Rm φ m)) - _ = _
        rw [map_sub, map_smul, map_sub, map_sub, pow_succ' (C ∘ₗ D) (m + 1), mul_apply_eq_comp]
        simp only [LinearMap.comp_apply]
        abel
      rw [e]
      refine sub_mem (curvSpan_stable C D Rm ih.2) (Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨0, _, by rw [pow_zero, one_apply_eq_self]⟩
  exact (key n).1

/-- **The Hansen collapse of Lemma 9**: if evaluation at `i` annihilates every `{C, D}`-word after
a curvature insertion (all symmetrized covariant derivatives of the curvature vanish at `i`), then
every Hansen moment at `i` is the iterated trace-free derivative: `ev Pₙ = ev ((C ∘ D)ⁿ φ)`. -/
theorem hansen_collapse (C D Rm : V →ₗ[ℚ] V) (ev : V →ₗ[ℚ] W)
    (hev : ∀ k v, ev (((C ∘ₗ D) ^ k) (C (Rm v))) = 0) (φ : V) (n : ℕ) :
    ev (hansenSeq C D Rm φ n) = ev (((C ∘ₗ D) ^ n) φ) := by
  have hker : curvSpan C D Rm ≤ LinearMap.ker ev :=
    Submodule.span_le.mpr fun y ⟨k, v, hy⟩ => by rw [SetLike.mem_coe, LinearMap.mem_ker, hy, hev]
  have := hker (hansenSeq_sub_mem C D Rm φ n)
  rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at this

end HansenCollapse

/-- **`s`-divisible parts do not contribute to `STF ∂ⁿ U(0)`** (the radial Taylor step of
Lemma 9): `stfProj n (jetAtZero n (U + V)) = stfProj n (jetAtZero n U)` for `V` divisible by `s`. -/
theorem stfProj_jetAtZero_add_sDivisible {p : ℕ} (U : XSpace p) {V : XSpace p}
    (hV : XSpace.IsSDivisible V) (n : ℕ) :
    stfProj n (jetAtZero n (U + V)) = stfProj n (jetAtZero n U) := by
  rw [show jetAtZero n (U + V) = jetAtZero n U + jetAtZero n V from map_add (jetL p n) U V,
    map_add, stfProj_jetAtZero_of_isSDivisible hV n, add_zero]

/-! ### Non-vacuity witnesses -/

/-- The unit radial vector `e₀`, with `s = 1` and `g = g⁻¹ = I`. -/
def eRad : Fin 3 → ℝ := ![1, 0, 0]

theorem eRad_dot : eRad ⬝ᵥ eRad = 1 := by simp [eRad, dotProduct, Fin.sum_univ_three]

/-- A nonzero radial operator in a radial gauge, with `𝒦(D)X = 0` and `tr_g 𝒦(D) = D(X,X)`. -/
theorem radial_gauge_witness :
    ∃ (x : Fin 3 → ℝ) (g ginv D : Matrix (Fin 3) (Fin 3) ℝ), x ⬝ᵥ x = 1 ∧ g *ᵥ x = x ∧
      ginv * g = 1 ∧ ginv *ᵥ x = x ∧ x ᵥ* ginv = x ∧ KopR 1 x g ginv D ≠ 0 ∧
      KopR 1 x g ginv D *ᵥ x = 0 ∧ (ginv * KopR 1 x g ginv D).trace = x ⬝ᵥ (D *ᵥ x) := by
  refine ⟨eRad, 1, 1, 1, eRad_dot, by simp, by simp, by simp, by simp, fun h => ?_,
    KopR_mulVec_radial _ _ eRad_dot (by simp),
    trace_KopR _ eRad_dot (by simp) (by simp) (by simp)⟩
  have := congrFun (congrFun h 1) 1
  simp [KopR, eRad, Matrix.trace, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Fin.sum_univ_three] at this
  norm_num at this

/-- A nonzero solution of `𝒦(D) = 0`: the angular trace part `D = g - s⁻¹ bb`. -/
theorem KopR_eq_zero_witness :
    ∃ D : Matrix (Fin 3) (Fin 3) ℝ, D ≠ 0 ∧ KopR 1 eRad 1 1 D = 0 := by
  refine ⟨1 - (1 / 1 : ℝ) • vecMulVec eRad eRad, fun h => ?_,
    KopR_angular eRad_dot (by simp) (by simp) (by simp) one_ne_zero⟩
  have := congrFun (congrFun h 1) 1
  simp [eRad] at this

/-- The radial closure hypotheses are met with a nonvanishing area element `𝒥 = R²`. -/
theorem rays_closure_witness :
    ∃ J DRA v0 : ℝ → ℝ, (∀ R, 0 < R → J R ≠ 0) ∧
      (∀ R, 0 < R → HasDerivAt (fun R => J R * DRA R) 0 R) ∧
      Filter.Tendsto (fun R => J R * DRA R) Filter.atTop (nhds 0) ∧
      (∀ R, 0 < R → HasDerivAt (fun R => J R * v0 R) 0 R) ∧
      Filter.Tendsto (fun R => J R * v0 R) Filter.atTop (nhds 0) :=
  ⟨fun R => R ^ 2, fun _ => 0, fun _ => 0, fun R hR => pow_ne_zero 2 hR.ne',
    fun R _ => by simp only [mul_zero]; exact hasDerivAt_const R 0, by simp,
    fun R _ => by simp only [mul_zero]; exact hasDerivAt_const R 0, by simp⟩

/-- A nonconstant curve on the Ernst hyperboloid: `Y = (½ sinh τ, 0, ½ cosh τ)`. -/
theorem minkowski_tangent_witness :
    ∃ Y Y' : Fin 3 → ℝ → ℝ, (∀ k, HasDerivAt (Y k) (Y' k 0) 0) ∧
      (∀ τ, minkowski21 (fun k => Y k τ) (fun k => Y k τ) = -1 / 4) ∧ Y' 0 0 ≠ 0 := by
  refine ⟨![fun τ => Real.sinh τ / 2, fun _ => 0, fun τ => Real.cosh τ / 2],
    ![fun τ => Real.cosh τ / 2, fun _ => 0, fun τ => Real.sinh τ / 2], fun k => ?_, fun τ => ?_,
    by simp⟩
  · fin_cases k
    · exact (Real.hasDerivAt_sinh 0).div_const 2
    · exact hasDerivAt_const 0 (0 : ℝ)
    · exact (Real.hasDerivAt_cosh 0).div_const 2
  · simp only [minkowski21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have := Real.cosh_sq_sub_sinh_sq τ
    linear_combination (-1 / 4 : ℝ) * this

/-- A nondegenerate Hansen recursion whose curvature terms are invisible to evaluation. -/
theorem hansen_collapse_witness :
    ∃ (C D Rm : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) (ev : (ℚ × ℚ) →ₗ[ℚ] ℚ) (φ : ℚ × ℚ),
      (∀ k v, ev (((C ∘ₗ D) ^ k) (C (Rm v))) = 0) ∧
      hansenSeq C D Rm φ 2 ≠ ((C ∘ₗ D) ^ 2) φ ∧
      ev (hansenSeq C D Rm φ 2) = ev (((C ∘ₗ D) ^ 2) φ) := by
  have hid : ∀ k (w : ℚ × ℚ),
      ((LinearMap.id ∘ₗ LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) ^ k) w = w := by
    intro k w
    rw [LinearMap.id_comp]
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, LinearMap.id_apply, ih]
  have hev : ∀ k (v : ℚ × ℚ), LinearMap.fst ℚ ℚ ℚ
      (((LinearMap.id ∘ₗ LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) ^ k)
        ((LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) ((LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) v))) =
      0 := by
    intro k v
    rw [hid]
    simp
  refine ⟨LinearMap.id, LinearMap.id, LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ,
    LinearMap.fst ℚ ℚ ℚ, (1, 0), hev, ?_, hansen_collapse _ _ _ _ hev _ 2⟩
  rw [hid]
  intro h
  have := congrArg Prod.snd h
  norm_num [hansenSeq] at this

/-- A nonzero `s`-divisible series, which does not affect trace-free jets. -/
theorem sDivisible_witness :
    ∃ V : XSpace 0, V ≠ 0 ∧ XSpace.IsSDivisible V ∧
      ∀ (U : XSpace 0) (n : ℕ), stfProj n (jetAtZero n (U + V)) = stfProj n (jetAtZero n U) := by
  refine ⟨XSpace.mulS 0 1, fun h => ?_, XSpace.isSDivisible_mulS 1,
    fun U n => stfProj_jetAtZero_add_sDivisible U (XSpace.isSDivisible_mulS 1) n⟩
  have h1 : XSpace.coeff (XSpace.mulS 0 (1 : XSpace 0)) ((0 : Fin 3 → ℕ), 0 + 1) = 1 := by
    rw [XSpace.coeff_mulS_succ, XSpace.one_def]
    exact XSpace.coeff_single_self _ _
  rw [h, XSpace.coeff_zero] at h1
  exact zero_ne_one h1

end StationaryEnds
