module

public import StationaryEnds.VacuumEnd.CompactPrimitive
public import StationaryEnds.VacuumEnd.ScaledTwist

/-!
# The physical twist two-form on Euclidean `ℝ³`

For the evaluated prescribed-moment solution `U`, `twistFormE3 U` is the twist two-form
`F(y)(u, v) = Σ F_{ij}(y) uᵢ vⱼ` on Euclidean `ℝ³` (`F_{ij}` = `twistComp` of the exterior fields).

* `posDef_gEv`, `exists_radius`: on a ball `|x| < r₀` the compact metric is within `1/6` of the
  identity, hence positive definite; `compactData_U` packages the compact data there;
* `twistMat_scale_w1`, `twistMat_scale_w2`: `F(μ⁻¹ z) = μ² F̂₁(μ, z)` always, and
  `F(μ⁻¹ z) = μ³ F̂₂(μ, z)` when `u_J(0) = 0` (integral quotient `divQuot`), with `F̂` jointly
  smooth;
* `matBil_cyclic`: `dF = 0` in the coordinate-free cyclic form from the coordinate curl;
* `scaledClosedForm_twist`: for `u_J(0) = 0`, the twist form with its rescaling satisfies
  `ScaledClosedForm` on `{‖y‖ > R}` (closedness from `exterior_twistForm_closed`, decay
  `‖F‖ ≤ K ‖y‖⁻³` from compactness of `[0, r₀/2] × S²`).
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix Set MeasureTheory XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-! ### Bilinear forms of matrices -/

section MatBil

/-- The elementary bilinear form `(u, v) ↦ uᵢ vⱼ`. -/
noncomputable def eij (i j : Fin 3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)

theorem eij_apply (i j : Fin 3) (u v : E3) : eij i j u v = u i * v j := by
  simp [eij]

/-- The bilinear form `(u, v) ↦ Σ Aᵢⱼ uᵢ vⱼ` of a matrix. -/
noncomputable def matBil (A : Matrix (Fin 3) (Fin 3) ℝ) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ∑ i, ∑ j, A i j • eij i j

theorem matBil_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) :
    matBil A u v = ∑ i, ∑ j, A i j * (u i * v j) := by
  simp [matBil, eij_apply]

theorem matBil_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : matBil (c • A) = c • matBil A := by
  simp only [matBil, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem matBil_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) : matBil (A - B) = matBil A - matBil B := by
  simp only [matBil, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem contDiffAt_matBil {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : WithTop ℕ∞} {M : X → Matrix (Fin 3) (Fin 3) ℝ} {x : X}
    (h : ∀ i j, ContDiffAt ℝ k (fun x => M x i j) x) : ContDiffAt ℝ k (fun x => matBil (M x)) x := by
  simp only [matBil]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (h i j).smul contDiffAt_const

/-- The coordinate map `E3 → ℝ³`. -/
noncomputable def ofLpL : E3 →L[ℝ] (Fin 3 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap

theorem ofLpL_apply (y : E3) : ofLpL y = WithLp.ofLp y := rfl

theorem fderiv_apply_eq_sum_pd {f : (Fin 3 → ℝ) → ℝ} (x d : Fin 3 → ℝ) :
    fderiv ℝ f x d = ∑ a, d a * pd a f x := by
  have hd : d = ∑ a, d a • (Pi.single a (1 : ℝ) : Fin 3 → ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hd]
  simp only [map_sum, map_smul, smul_eq_mul, pd]

theorem hasFDerivAt_matBil_comp {M : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : E3}
    (hM : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) (WithLp.ofLp y)) :
    HasFDerivAt (fun y : E3 => matBil (M (WithLp.ofLp y)))
      (∑ i, ∑ j, ((fderiv ℝ (fun x => M x i j) (WithLp.ofLp y)).comp ofLpL).smulRight
        (eij i j)) y := by
  simp only [matBil]
  refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
  exact ((hM i j).hasFDerivAt.comp y ofLpL.hasFDerivAt).smul_const (eij i j)

theorem fderiv_matBil_comp_apply {M : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) x) (w u v : E3) :
    fderiv ℝ (fun y : E3 => matBil (M (WithLp.ofLp y))) (WithLp.toLp 2 x) w u v =
      ∑ i, ∑ j, (∑ a, w a * pd a (fun x => M x i j) x) * (u i * v j) := by
  have h := hasFDerivAt_matBil_comp (M := M) (y := WithLp.toLp 2 x) (by simpa using hM)
  rw [h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ofLpL_apply,
    _root_.smul_apply, eij_apply, smul_eq_mul, fderiv_apply_eq_sum_pd]

/-- **Closedness in cyclic form**: for an antisymmetric matrix field with vanishing coordinate curl
`∂₀F₁₂ + ∂₁F₂₀ + ∂₂F₀₁ = 0`, the bilinear-form field satisfies
`DF(u)(v, w) + DF(v)(w, u) + DF(w)(u, v) = 0`. -/
theorem matBil_cyclic {M : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) x) (hanti : ∀ y i j, M y j i = -M y i j)
    (hcurl : pd 0 (fun x => M x 1 2) x + pd 1 (fun x => M x 2 0) x +
      pd 2 (fun x => M x 0 1) x = 0) (u v w : E3) :
    fderiv ℝ (fun y : E3 => matBil (M (WithLp.ofLp y))) (WithLp.toLp 2 x) u v w +
      fderiv ℝ (fun y : E3 => matBil (M (WithLp.ofLp y))) (WithLp.toLp 2 x) v w u +
      fderiv ℝ (fun y : E3 => matBil (M (WithLp.ofLp y))) (WithLp.toLp 2 x) w u v = 0 := by
  have hP : ∀ a i j, pd a (fun x => M x j i) x = -pd a (fun x => M x i j) x := fun a i j => by
    have : (fun x => M x j i) = fun x => -M x i j := funext fun y => hanti y i j
    rw [this]; exact pd_neg (hM i j) a
  have hD : ∀ a i, pd a (fun x => M x i i) x = 0 := fun a i => by have := hP a i i; linarith
  have h01 : ∀ a, pd a (fun x => M x 1 0) x = -pd a (fun x => M x 0 1) x := fun a => hP a 0 1
  have h02 : ∀ a, pd a (fun x => M x 2 0) x = -pd a (fun x => M x 0 2) x := fun a => hP a 0 2
  have h12 : ∀ a, pd a (fun x => M x 2 1) x = -pd a (fun x => M x 1 2) x := fun a => hP a 1 2
  rw [h02] at hcurl
  simp only [fderiv_matBil_comp_apply hM, Fin.sum_univ_three, h01, h02, h12, hD]
  linear_combination (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)) * hcurl

theorem matBil_anti {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, A j i = -A i j) (u v : E3) :
    matBil A u v = -matBil A v u := by
  simp only [matBil_apply, Fin.sum_univ_three, hA 1 0, hA 2 0, hA 2 1]
  have h0 := hA 0 0; have h1 := hA 1 1; have h2 := hA 2 2
  have e0 : A 0 0 = 0 := by linarith
  have e1 : A 1 1 = 0 := by linarith
  have e2 : A 2 2 = 0 := by linarith
  rw [e0, e1, e2]
  ring

end MatBil

/-! ### The compact data of the prescribed-moment solution -/

section CompactDataU

variable {U : Pot2}

theorem posDef_of_near_one {G : Matrix (Fin 3) (Fin 3) ℝ} (hs : Gᵀ = G)
    (h : ∀ i j, |G i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6) : G.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun w hw => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs
  · have h1 := quad_ge_of_near_one h w
    have h2 : 0 < w ⬝ᵥ w := by
      have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rcases hnn.lt_or_eq with h | h
      · exact h
      · exact absurd (dotProduct_self_eq_zero.mp h.symm) hw
    simp only [star_trivial]
    linarith

/-- A ball `|x| < r₀` (inside the quarter-cube) on which the compact metric is within `1/6` of the
identity. -/
theorem exists_radius (U : Pot2) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∀ x, eucR x < r₀ → ∀ i j,
    |gEv U x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6 := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (compactMetric_near_one U)
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_right _ _, fun x hx => ?_⟩
  have hd : dist x 0 < ε := by
    rw [dist_zero_right]; exact (norm_le_eucR x).trans_lt (hx.trans_le (min_le_left _ _))
  exact h hd

theorem mem_openCube_of_eucR {x : Fin 3 → ℝ} (hx : eucR x < 1 / 4) : x ∈ openCube := fun i =>
  (abs_le_eucR x i).trans_lt hx

/-- **The compact data** of the prescribed-moment solution on the ball `|x| < r₀`. -/
theorem compactData_U (hU : ‖U‖ ≤ delta0) {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1 / 4)
    (hnear : ∀ x, eucR x < r₀ → ∀ i j, |gEv U x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6) :
    CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r₀ where
  pos := hr0
  smoothM _ hx := (analyticAt_evalX U.1 (mem_openCube_of_eucR (hx.trans_le hr1))).contDiffAt
  smoothJ _ hx := (analyticAt_evalX U.2 (mem_openCube_of_eucR (hx.trans_le hr1))).contDiffAt
  smoothG _ hx a b := (analyticAt_gEv (mem_openCube_of_eucR (hx.trans_le hr1)) a b).contDiffAt
  smoothGi _ hx a b :=
    (analyticAt_gEv_inv hU (mem_openCube_of_eucR (hx.trans_le hr1)) a b).contDiffAt
  detpos x hx := (posDef_of_near_one (gEv_transpose hU x) (hnear x hx)).det_pos

/-- **Positive definiteness of the exterior metric** `γ = Σ g(x) Σ` for `|y| > 1/r₀`. -/
theorem kelvinMetric_posDef_of (hU : ‖U‖ ≤ delta0) {r₀ : ℝ} (hr0 : 0 < r₀)
    (hnear : ∀ x, eucR x < r₀ → ∀ i j, |gEv U x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 / 6)
    {y : Fin 3 → ℝ} (hy : r₀⁻¹ < eucR y) : (kelvinMetric (gEv U) y).PosDef := by
  have hy0 : 0 < eucR y := (inv_pos.2 hr0).trans hy
  have hk : eucR (kelvin y) < r₀ := by
    rw [eucR_kelvin]; exact (inv_lt_comm₀ hr0 hy0).1 hy
  exact kelvinMetric_posDef (radS_ne_zero_of_eucR_pos hy0) (gEv_transpose hU _)
    (quad_ge_of_near_one (hnear _ hk))

end CompactDataU

/-! ### The physical twist form and its rescalings -/

section PhysicalTwist

/-- The physical twist matrix `F_{ij}(y)` of the prescribed-moment solution. -/
noncomputable def twistMat (U : Pot2) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => twistComp (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹)
    (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)))
    (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) y i j

/-- **The physical twist two-form** `F(y)(u, v) = Σ F_{ij}(y) uᵢ vⱼ` on Euclidean `ℝ³`. -/
noncomputable def twistFormE3 (U : Pot2) (y : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  matBil (twistMat U (WithLp.ofLp y))

/-- The scaled twist matrix built from a scaled potential `W`. -/
noncomputable def twMatSc (U : Pot2) (W : ℝ × (Fin 3 → ℝ) → ℝ) (q : ℝ × (Fin 3 → ℝ)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => twSc (gEv U) (fun x => (gEv U x)⁻¹) (evalX U.1) (evalX U.2) W q i j

/-- The scaled twist potential divided by `μ²` when `u_J(0) = 0` (integral quotient
`divQuot`). -/
noncomputable def w2Sc (uM uJ : (Fin 3 → ℝ) → ℝ) (q : ℝ × (Fin 3 → ℝ)) : ℝ :=
  2 * vSc uM uJ q * (√(sqR (kelvin q.2)) * divQuot uJ (kq q) (kelvin q.2))

/-- **The rescaled twist two-form** `G(y, s) = s⁻³ F(y/s)` for `J₀ = 0`, smooth down to `s = 0`. -/
noncomputable def twistScE3 (U : Pot2) (p : E3 × ℝ) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  matBil (twMatSc U (w2Sc (evalX U.1) (evalX U.2)) (p.2, WithLp.ofLp p.1))

variable {U : Pot2} {r₀ : ℝ}

theorem norm_eq_eucR_ofLp (y : E3) : ‖y‖ = eucR (WithLp.ofLp y) := by
  rw [← norm_toLp_eq_eucR, WithLp.toLp_ofLp]

theorem twistMat_anti (U : Pot2) (y : Fin 3 → ℝ) (i j : Fin 3) :
    twistMat U y j i = -twistMat U y i j := by
  simp only [twistMat, Matrix.of_apply]
  exact twistComp_antisymm _ _ _ _ _ _ _

theorem twistFormE3_anti (U : Pot2) (y u v : E3) : twistFormE3 U y u v = -twistFormE3 U y v u :=
  matBil_anti (twistMat_anti U _) u v

theorem eventually_scDom {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) :
    ∀ᶠ z' in 𝓝 q.2, (q.1, z') ∈ scDom r₀ :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_scDom r₀).mem_nhds hq)

theorem contDiffAt_slice {W : ℝ × (Fin 3 → ℝ) → ℝ} {q : ℝ × (Fin 3 → ℝ)}
    (hW : ContDiffAt ℝ ∞ W q) : DifferentiableAt ℝ (fun z' => W (q.1, z')) q.2 :=
  (hW.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

theorem contDiffAt_w2Sc (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) :
    ContDiffAt ℝ ∞ (w2Sc (evalX U.1) (evalX U.2)) q := by
  have hz := scDom_ne_zero hD.pos hq
  have hx := scDom_eucR_kq hD.pos hq
  have hh : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => divQuot (evalX U.2) (kq q) (kelvin q.2)) q :=
    ((contDiffAt_divQuot hD.smoothJ hx).comp q (contDiffAt_kq hz)).clm_apply
      ((contDiffAt_kelvin (radS_ne_zero_of_ne hz)).comp q contDiffAt_snd)
  exact (contDiffAt_const.mul (contDiffAt_vSc hz (hD.smoothM _ hx) (hD.smoothJ _ hx))).mul
    ((contDiffAt_rkel hz).mul hh)

theorem contDiffAt_w1Sc_U (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) :
    ContDiffAt ℝ ∞ (w1Sc (evalX U.1) (evalX U.2)) q := by
  have hx := scDom_eucR_kq hD.pos hq
  exact contDiffAt_w1Sc (scDom_ne_zero hD.pos hq) (hD.smoothM _ hx) (hD.smoothJ _ hx)

theorem contDiffAt_twMatSc (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) {W : ℝ × (Fin 3 → ℝ) → ℝ} {q : ℝ × (Fin 3 → ℝ)}
    (hq : q ∈ scDom r₀) (hW : ContDiffAt ℝ ∞ W q) :
    ContDiffAt ℝ ∞ (fun q => matBil (twMatSc U W q)) q :=
  contDiffAt_matBil fun i j => contDiffAt_twSc hD hq hW i j

/-- **The twist form in scaled variables**: `F(μ⁻¹ z) = μ² F̂₁(μ, z)`. -/
theorem twistMat_scale_w1 (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) {q : ℝ × (Fin 3 → ℝ)} (hq : q ∈ scDom r₀) (hμ : 0 < q.1) :
    twistMat U (q.1⁻¹ • q.2) = (q.1 * q.1) • twMatSc U (w1Sc (evalX U.1) (evalX U.2)) q := by
  ext i j
  have hW : ∀ᶠ z' in 𝓝 q.2, ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2)) (q.1⁻¹ • z') =
      q.1 * w1Sc (evalX U.1) (evalX U.2) (q.1, z') :=
    Eventually.of_forall fun z' => ernstOmegaf_scale hμ z'
  have h := twistComp_scale (g := gEv U) (gi := fun x => (gEv U x)⁻¹) hμ hW
    (contDiffAt_slice (contDiffAt_w1Sc_U hD hq)) i j
  simp only [twistMat, twMatSc, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact h

/-- **The extra decay for `J₀ = 0`**: `F(μ⁻¹ z) = μ³ F̂₂(μ, z)`. -/
theorem twistMat_scale_w2 (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) (hJ0 : evalX U.2 0 = 0) {q : ℝ × (Fin 3 → ℝ)}
    (hq : q ∈ scDom r₀) (hμ : 0 < q.1) :
    twistMat U (q.1⁻¹ • q.2) =
      (q.1 * q.1 ^ 2) • twMatSc U (w2Sc (evalX U.1) (evalX U.2)) q := by
  ext i j
  have hW : ∀ᶠ z' in 𝓝 q.2, ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2)) (q.1⁻¹ • z') =
      q.1 ^ 2 * w2Sc (evalX U.1) (evalX U.2) (q.1, z') := by
    filter_upwards [eventually_scDom hq] with z' hz'
    have hx := scDom_eucR_kq hD.pos hz'
    have hh := divQuot_spec hD.smoothJ hx
    rw [hJ0, zero_add] at hh
    rw [ernstOmegaf_scale hμ z', w1Sc, w2Sc, hh]
    simp only [kq, map_smul, smul_eq_mul]
    ring
  have h := twistComp_scale (g := gEv U) (gi := fun x => (gEv U x)⁻¹) hμ hW
    (contDiffAt_slice (contDiffAt_w2Sc hD hq)) i j
  simp only [twistMat, twMatSc, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact h

/-- The twist form agrees near each exterior point with the smooth scaled form at `μ = 1`. -/
theorem twistMat_eventually (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) {x : Fin 3 → ℝ} (hx : r₀⁻¹ < eucR x) :
    twistMat U =ᶠ[𝓝 x] fun x => twMatSc U (w1Sc (evalX U.1) (evalX U.2)) (1, x) := by
  have hq : ((1 : ℝ), x) ∈ scDom r₀ := by
    show |(1 : ℝ)| < r₀ * eucR x
    rw [abs_one, mul_comm]; rwa [inv_lt_iff_one_lt_mul₀ hD.pos] at hx
  filter_upwards [eventually_scDom hq] with z hz
  have := twistMat_scale_w1 hD hz one_pos
  simpa using this

theorem contDiffAt_twistMat (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) {x : Fin 3 → ℝ} (hx : r₀⁻¹ < eucR x) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => twistMat U x i j) x := by
  have hq : ((1 : ℝ), x) ∈ scDom r₀ := by
    show |(1 : ℝ)| < r₀ * eucR x
    rw [abs_one, mul_comm]; rwa [inv_lt_iff_one_lt_mul₀ hD.pos] at hx
  have h : ContDiffAt ℝ ∞ (fun x => twMatSc U (w1Sc (evalX U.1) (evalX U.2)) (1, x) i j) x :=
    (contDiffAt_twSc hD hq (contDiffAt_w1Sc_U hD hq) i j).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  exact h.congr_of_eventuallyEq ((twistMat_eventually hD hx).mono fun z hz =>
    congrFun (congrFun hz i) j)

theorem contDiffAt_twistFormE3 (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r₀) {y : E3} (hy : r₀⁻¹ < ‖y‖) :
    ContDiffAt ℝ ∞ (twistFormE3 U) y := by
  rw [norm_eq_eucR_ofLp] at hy
  exact contDiffAt_matBil fun i j => (contDiffAt_twistMat hD hy i j).comp y
    ofLpL.contDiff.contDiffAt

end PhysicalTwist

end StationaryEnds
