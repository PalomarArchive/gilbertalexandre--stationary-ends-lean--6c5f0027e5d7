module

public import StationaryEnds.Completion.HolderSpaces
public import StationaryEnds.Completion.RemovableSingularity

/-!
# Potential theory and interior Schauder estimates on balls of `ℝ³`

Sections 7–8 of `Stationary-Ends.tex` (lines 547–556 and 575–578).

The interior Schauder estimate is proved by a self-contained regularized-kernel argument (no
principal values, no divergence theorem on spheres):

* **Regularized fundamental solution.** With `qs ε y = |y|² + ε²` and `Γ_ε = qs^{-1/2}`, the second
  directional derivatives `k2 v ε = ∂_v²Γ_ε = 3 qs^{-5/2} ⟨y, v⟩² - qs^{-3/2} |v|²`, their
  `y`-derivatives `k3` (odd in `y`) and `ε`-derivatives `kε = ∂_ε k2` are explicit, and
  `ΔΓ_ε = -3 ε² qs^{-5/2}` (`laplacian_gam`).
* **Representation.** For `w ∈ C_c^∞` and `f = Δw`, Green's identity and two integrations by parts
  give `∫ qs(x - y)^{-5/2} ∂_v²w(y) dy = -(3ε²)⁻¹ ∫ k2 v ε (x - y) f(y) dy`, and the peak-function
  lemma turns the left side (suitably normalized) into `∂_v²w(x)` as `ε → 0`.
* **Littlewood–Paley in `ε`.** `∫ kε = 0` (an exact derivative) and `∫ k3 = 0` (oddness) give
  `|∂_ε A_ε(x)| ≤ C [f]_μ ε^{μ-1}` and `|∇_x A_d| ≤ C [f]_μ d^{μ-1}`, whence the global estimates
  `[∂_v² w]_μ ≤ C |v|² [Δw]_μ` (`global_schauder_d2`) and the matching sup bound
  (`global_sup_d2`) for `w ∈ C_c^∞`.
* **Interior scaled estimate** (`interior_schauder`, Gilbarg–Trudinger Theorem 4.6 form): for `w`
  smooth on `B(x₀, h)`,
  `[∂ᵢ∂ⱼ w]_{μ, B(x₀,h/2)} + h^{-μ} sup_{B(x₀,h/2)} |∂ᵢ∂ⱼ w| ≤ C (h⁻¹ [Dw]_{μ,B(x₀,h)} + [Δw]_{μ,B(x₀,h)})`,
  by subtracting the affine Taylor polynomial at `x₀`, cutting off at scale `h`, and bounding
  `Δw(x₀)` by a test-function average.
* **Poisson kernel.** `P(x, ω) = (1 - |x|²)/|x - ω|³` is harmonic in `x ≠ ω` for `|ω| = 1`
  (`lapl_poissonKernel`).
-/

@[expose] public section

namespace StationaryEnds.Completion

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace

/-! ### The regularized kernels -/

section Kernel

/-- `qs ε y = |y|² + ε²`. -/
noncomputable def qs (ε : ℝ) (y : R3) : ℝ := ‖y‖ ^ 2 + ε ^ 2

theorem qs_pos {ε : ℝ} (hε : ε ≠ 0) (y : R3) : 0 < qs ε y := by
  unfold qs; positivity

theorem sq_le_qs (ε : ℝ) (y : R3) : ε ^ 2 ≤ qs ε y := by
  unfold qs; nlinarith [sq_nonneg ‖y‖]

theorem norm_sq_le_qs (ε : ℝ) (y : R3) : ‖y‖ ^ 2 ≤ qs ε y := by
  unfold qs; nlinarith [sq_nonneg ε]

theorem qs_neg (ε : ℝ) (y : R3) : qs ε (-y) = qs ε y := by simp [qs]

theorem hasFDerivAt_qs (ε : ℝ) (y : R3) : HasFDerivAt (qs ε) ((2 : ℝ) • innerSL ℝ y) y := by
  have h := ((hasFDerivAt_id y).norm_sq).add_const (ε ^ 2)
  refine h.congr_fderiv ?_
  ext v
  simp

theorem hasDerivAt_qs_eps (y : R3) (ε : ℝ) : HasDerivAt (fun e => qs e y) (2 * ε) ε := by
  have h := (hasDerivAt_pow 2 ε).const_add (‖y‖ ^ 2)
  simpa [qs, mul_comm] using h

/-- Derivative of a power of `qs`. -/
theorem hasFDerivAt_qs_rpow {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) (y : R3) :
    HasFDerivAt (fun z => qs ε z ^ p) ((2 * p * qs ε y ^ (p - 1)) • innerSL ℝ y) y := by
  refine ((hasFDerivAt_qs ε y).rpow_const (Or.inl (qs_pos hε y).ne')).congr_fderiv ?_
  rw [smul_smul]
  ring_nf

theorem hasDerivAt_qs_rpow_eps (y : R3) {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) :
    HasDerivAt (fun e => qs e y ^ p) (2 * p * ε * qs ε y ^ (p - 1)) ε := by
  refine ((hasDerivAt_qs_eps y ε).rpow_const (Or.inl (qs_pos hε y).ne')).congr_deriv ?_
  ring

theorem contDiff_qs (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (qs ε) :=
  (contDiff_norm_sq ℝ).add contDiff_const

theorem contDiff_qs_rpow {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => qs ε z ^ p) :=
  (contDiff_qs ε).rpow_const_of_ne fun z => (qs_pos hε z).ne'

/-- The regularized Newtonian kernel `Γ_ε = qs^{-1/2}` (up to the factor `-1/(4π)`). -/
noncomputable def gam (ε : ℝ) (y : R3) : ℝ := qs ε y ^ (-(1 / 2 : ℝ))

/-- `∂_v Γ_ε = -qs^{-3/2} ⟨y, v⟩`. -/
noncomputable def g1 (v : R3) (ε : ℝ) (y : R3) : ℝ := -(qs ε y ^ (-(3 / 2 : ℝ)) * inner ℝ y v)

/-- `∂_v² Γ_ε = 3 qs^{-5/2} ⟨y, v⟩² - qs^{-3/2} |v|²`. -/
noncomputable def k2 (v : R3) (ε : ℝ) (y : R3) : ℝ :=
  3 * qs ε y ^ (-(5 / 2 : ℝ)) * inner ℝ y v ^ 2 - qs ε y ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2

/-- The scalar coefficient `-15 qs^{-7/2} ⟨y, v⟩² + 3 qs^{-5/2} |v|²`. -/
noncomputable def c3 (v : R3) (ε : ℝ) (y : R3) : ℝ :=
  -15 * qs ε y ^ (-(7 / 2 : ℝ)) * inner ℝ y v ^ 2 + 3 * qs ε y ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2

/-- `D_y (∂_v² Γ_ε) = c3 ⟨y, ·⟩ + 6 qs^{-5/2} ⟨y, v⟩ ⟨v, ·⟩`, odd in `y`. -/
noncomputable def k3 (v : R3) (ε : ℝ) (y : R3) : R3 →L[ℝ] ℝ :=
  c3 v ε y • innerSL ℝ y + (6 * qs ε y ^ (-(5 / 2 : ℝ)) * inner ℝ y v) • innerSL ℝ v

/-- `∂_ε (∂_v² Γ_ε) = ε c3`. -/
noncomputable def kε (v : R3) (ε : ℝ) (y : R3) : ℝ := ε * c3 v ε y

/-- `φ₁ = 3 ε qs^{-5/2} ⟨y, v⟩`, with `∂_v φ₁ = kε`. -/
noncomputable def phi1 (v : R3) (ε : ℝ) (y : R3) : ℝ := 3 * ε * qs ε y ^ (-(5 / 2 : ℝ)) * inner ℝ y v

theorem hasFDerivAt_gam {ε : ℝ} (hε : ε ≠ 0) (y : R3) :
    HasFDerivAt (gam ε) ((-(qs ε y ^ (-(3 / 2 : ℝ)))) • innerSL ℝ y) y := by
  refine (hasFDerivAt_qs_rpow hε (-(1 / 2 : ℝ)) y).congr_fderiv ?_
  congr 1
  norm_num

theorem hasFDerivAt_inner_left (v : R3) (y : R3) :
    HasFDerivAt (fun z : R3 => inner ℝ z v) (innerSL ℝ v) y := by
  have h := (innerSL ℝ v).hasFDerivAt (x := y)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [real_inner_comm]

theorem hasFDerivAt_g1 {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    HasFDerivAt (g1 v ε) ((3 * qs ε y ^ (-(5 / 2 : ℝ)) * inner ℝ y v) • innerSL ℝ y -
      qs ε y ^ (-(3 / 2 : ℝ)) • innerSL ℝ v) y := by
  have h := ((hasFDerivAt_qs_rpow hε (-(3 / 2 : ℝ)) y).mul (hasFDerivAt_inner_left v y)).neg
  refine h.congr_fderiv ?_
  ext u
  simp only [neg_apply, add_apply,
    smul_apply, sub_apply, innerSL_apply_apply,
    smul_eq_mul]
  norm_num
  rw [real_inner_comm u v]
  ring

theorem hasFDerivAt_k2 {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    HasFDerivAt (k2 v ε) (k3 v ε y) y := by
  have h1 := ((hasFDerivAt_qs_rpow hε (-(5 / 2 : ℝ)) y).const_mul 3).mul
    ((hasFDerivAt_inner_left v y).pow 2)
  have h2 := (hasFDerivAt_qs_rpow hε (-(3 / 2 : ℝ)) y).mul_const (‖v‖ ^ 2)
  refine (h1.sub h2).congr_fderiv ?_
  ext u
  simp only [k3, c3, add_apply, sub_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  norm_num
  rw [real_inner_comm u v]
  ring

theorem hasDerivAt_k2_eps (v y : R3) {ε : ℝ} (hε : ε ≠ 0) :
    HasDerivAt (fun e => k2 v e y) (kε v ε y) ε := by
  have h1 := ((hasDerivAt_qs_rpow_eps y hε (-(5 / 2 : ℝ))).const_mul 3).mul_const
    (inner ℝ y v ^ 2)
  have h2 := (hasDerivAt_qs_rpow_eps y hε (-(3 / 2 : ℝ))).mul_const (‖v‖ ^ 2)
  refine (h1.sub h2).congr_deriv ?_
  simp only [kε, c3]
  norm_num
  ring

theorem hasFDerivAt_phi1 {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    HasFDerivAt (phi1 v ε) ((-15 * ε * qs ε y ^ (-(7 / 2 : ℝ)) * inner ℝ y v) • innerSL ℝ y +
      (3 * ε * qs ε y ^ (-(5 / 2 : ℝ))) • innerSL ℝ v) y := by
  have h := ((hasFDerivAt_qs_rpow hε (-(5 / 2 : ℝ)) y).const_mul (3 * ε)).mul
    (hasFDerivAt_inner_left v y)
  refine h.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  norm_num
  rw [real_inner_comm u v]
  ring

theorem fderiv_phi1_apply {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    fderiv ℝ (phi1 v ε) y v = kε v ε y := by
  rw [(hasFDerivAt_phi1 hε v y).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, kε, c3, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v y]
  ring

/-- `k3` is odd. -/
theorem k3_neg (v : R3) (ε : ℝ) (y : R3) : k3 v ε (-y) = -k3 v ε y := by
  ext u
  simp only [k3, c3, qs_neg, add_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, inner_neg_left, neg_apply, map_neg]
  ring

end Kernel

/-! ### Directional derivatives -/

section Directional

/-- The directional derivative `∂_v g`. -/
noncomputable def dir (v : R3) (g : R3 → ℝ) (y : R3) : ℝ := fderiv ℝ g y v

/-- The second directional derivative `∂_v² g`. -/
noncomputable def d2 (v : R3) (g : R3 → ℝ) : R3 → ℝ := dir v (dir v g)

/-- The orthonormal basis used for Laplacians. -/
noncomputable abbrev bON : OrthonormalBasis (Fin (Module.finrank ℝ R3)) ℝ R3 :=
  stdOrthonormalBasis ℝ R3

theorem contDiff_dir {g : R3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (dir v g) :=
  (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem contDiff_d2 {g : R3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (d2 v g) :=
  contDiff_dir (contDiff_dir hg v) v

theorem differentiable_smooth {g : R3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : Differentiable ℝ g :=
  hg.differentiable (by simp)

theorem dir_dir_eq {g : R3 → ℝ} {x : R3} (hg : ContDiffAt ℝ 2 g x) (a b : R3) :
    dir a (dir b g) x = fderiv ℝ (fderiv ℝ g) x a b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const b)]
  simp

theorem dir_comm {g : R3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : R3) :
    dir a (dir b g) = dir b (dir a g) := by
  funext x
  have h2 : ContDiffAt ℝ 2 g x := hg.contDiffAt.of_le (by simp)
  rw [dir_dir_eq h2, dir_dir_eq h2]
  exact h2.isSymmSndFDerivAt (by simp) a b

theorem d2_comm {g : R3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : R3) :
    d2 a (d2 b g) = d2 b (d2 a g) := by
  have h1 := contDiff_dir hg
  have h2 : ∀ u v, ContDiff ℝ (⊤ : ℕ∞) (dir u (dir v g)) := fun u v => contDiff_dir (h1 v) u
  unfold d2
  calc dir a (dir a (dir b (dir b g))) = dir a (dir b (dir a (dir b g))) := by
        rw [dir_comm (h1 b) a b]
    _ = dir b (dir a (dir a (dir b g))) := dir_comm (h2 a b) a b
    _ = dir b (dir a (dir b (dir a g))) := by rw [dir_comm hg a b]
    _ = dir b (dir b (dir a (dir a g))) := by rw [dir_comm (h1 a) a b]

theorem dir_finset_sum {ι : Type*} (s : Finset ι) {h : ι → R3 → ℝ}
    (hh : ∀ i, Differentiable ℝ (h i)) (v : R3) :
    dir v (fun y => ∑ i ∈ s, h i y) = fun y => ∑ i ∈ s, dir v (h i) y := by
  funext y
  unfold dir
  rw [(HasFDerivAt.fun_sum (u := s) fun i _ => (hh i y).hasFDerivAt).fderiv]
  simp

theorem lap_eq_sum_d2 {g : R3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Δ g = fun x => ∑ i, d2 (bON i) g x := by
  funext x
  rw [laplacian_eq_sum_fderiv (hg.contDiffAt.of_le (by simp))]
  rfl

theorem contDiff_lap {g : R3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (Δ g) := by
  rw [lap_eq_sum_d2 hg]
  exact ContDiff.sum fun i _ => contDiff_d2 hg _

/-- `Δ ∂_v² = ∂_v² Δ` on smooth functions. -/
theorem lap_d2_comm {g : R3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : R3) :
    Δ (d2 v g) = d2 v (Δ g) := by
  rw [lap_eq_sum_d2 (contDiff_d2 hg v), lap_eq_sum_d2 hg]
  have hd : ∀ i, Differentiable ℝ (d2 (bON i) g) := fun i =>
    differentiable_smooth (contDiff_d2 hg _)
  have hd' : ∀ i, Differentiable ℝ (dir v (d2 (bON i) g)) := fun i =>
    differentiable_smooth (contDiff_dir (contDiff_d2 hg _) v)
  show (fun x => ∑ i, d2 (bON i) (d2 v g) x) = dir v (dir v (fun x => ∑ i, d2 (bON i) g x))
  rw [dir_finset_sum _ hd v, dir_finset_sum _ hd' v]
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrFun (d2_comm hg (bON i) v) x

theorem dir_neg (v : R3) (H : R3 → ℝ) : dir v (fun y => -H y) = fun y => -dir v H y := by
  funext y
  unfold dir
  rw [show (fun y => -H y) = -H from rfl, fderiv_neg]
  rfl

theorem dir_reflect {G : R3 → ℝ} (hG : Differentiable ℝ G) (x v : R3) :
    dir v (fun y => G (x - y)) = fun y => -dir v G (x - y) := by
  funext y
  unfold dir
  have h2 : HasFDerivAt (fun y => G (x - y))
      ((fderiv ℝ G (x - y)).comp (-ContinuousLinearMap.id ℝ R3)) y :=
    (hG (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  rw [h2.fderiv]
  simp

theorem d2_reflect {G : R3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (x v : R3) :
    d2 v (fun y => G (x - y)) = fun y => d2 v G (x - y) := by
  unfold d2
  rw [dir_reflect (differentiable_smooth hG) x v, dir_neg,
    dir_reflect (differentiable_smooth (contDiff_dir hG v)) x v]
  funext y
  simp

theorem lap_reflect {G : R3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (x : R3) :
    Δ (fun y => G (x - y)) = fun y => Δ G (x - y) := by
  have hR : ContDiff ℝ (⊤ : ℕ∞) (fun y => G (x - y)) := hG.comp (contDiff_const.sub contDiff_id)
  rw [lap_eq_sum_d2 hR, lap_eq_sum_d2 hG]
  funext y
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d2_reflect hG x]

theorem dir_gam {ε : ℝ} (hε : ε ≠ 0) (v : R3) : dir v (gam ε) = g1 v ε := by
  funext y
  simp [dir, (hasFDerivAt_gam hε y).fderiv, g1, real_inner_comm]

theorem d2_gam {ε : ℝ} (hε : ε ≠ 0) (v : R3) : d2 v (gam ε) = k2 v ε := by
  funext y
  unfold d2
  rw [dir_gam hε]
  simp only [dir, (hasFDerivAt_g1 hε v y).fderiv, sub_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, k2, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v y]
  ring

theorem contDiff_gam {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (gam ε) :=
  contDiff_qs_rpow hε _

theorem sum_inner_bON_sq (y : R3) : ∑ i, inner ℝ y (bON i) ^ 2 = ‖y‖ ^ 2 := by
  have h := (bON).sum_inner_mul_inner y y
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, real_inner_comm (bON i) y]

theorem finrank_R3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin

/-- **The Laplacian of the regularized kernel**: `ΔΓ_ε = -3 ε² qs^{-5/2}`. -/
theorem laplacian_gam {ε : ℝ} (hε : ε ≠ 0) :
    Δ (gam ε) = fun y => -3 * ε ^ 2 * qs ε y ^ (-(5 / 2 : ℝ)) := by
  rw [lap_eq_sum_d2 (contDiff_gam hε)]
  funext y
  simp only [d2_gam hε, k2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_inner_bON_sq]
  have hb : ∀ i, ‖bON i‖ ^ 2 = 1 := fun i => by rw [(bON).orthonormal.1 i]; norm_num
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_R3, nsmul_eq_mul]
  have hq := qs_pos hε y
  have e : qs ε y ^ (-(3 / 2 : ℝ)) = qs ε y ^ (-(5 / 2 : ℝ)) * qs ε y := by
    rw [← Real.rpow_add_one hq.ne']; norm_num
  rw [e]
  unfold qs
  push_cast
  ring

end Directional

/-! ### Integrability and scaling of the kernels -/

section Integrals

theorem min_mul_le_qs {ε : ℝ} (z : R3) : min (ε ^ 2) 1 * (1 + ‖z‖ ^ 2) ≤ qs ε z := by
  have h1 : min (ε ^ 2) 1 ≤ ε ^ 2 := min_le_left _ _
  have h2 : min (ε ^ 2) 1 ≤ 1 := min_le_right _ _
  have h0 : 0 ≤ min (ε ^ 2) 1 := le_min (sq_nonneg ε) zero_le_one
  unfold qs
  nlinarith [sq_nonneg ‖z‖, mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖z‖)]

theorem continuous_qs (ε : ℝ) : Continuous (qs ε) := (contDiff_qs ε).continuous

theorem continuous_qs_rpow {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) : Continuous fun z => qs ε z ^ p :=
  (contDiff_qs_rpow hε p).continuous

/-- `qs^{-q}` is integrable on `ℝ³` for `q > 3/2`. -/
theorem integrable_qs_rpow_neg {ε : ℝ} (hε : ε ≠ 0) {q : ℝ} (hq : 3 / 2 < q) :
    Integrable (fun z : R3 => qs ε z ^ (-q)) := by
  set m := min (ε ^ 2) 1 with hm
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  have hI : Integrable (fun z : R3 => (1 + ‖z‖ ^ 2) ^ (-(2 * q) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [finrank_R3]; push_cast; linarith)
  refine (hI.const_mul (m ^ (-q))).mono' (continuous_qs_rpow hε _).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (qs_pos hε z).le _),
    show -(2 * q) / 2 = -q by ring, ← Real.mul_rpow hm0.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (min_mul_le_qs z) (by linarith)

theorem norm_rpow_le_qs {ε μ : ℝ} (hμ : 0 ≤ μ) (z : R3) : ‖z‖ ^ μ ≤ qs ε z ^ (μ / 2) := by
  have h1 : ‖z‖ ≤ qs ε z ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (norm_sq_le_qs ε z)
  calc ‖z‖ ^ μ ≤ (qs ε z ^ (1 / 2 : ℝ)) ^ μ := Real.rpow_le_rpow (norm_nonneg z) h1 hμ
    _ = qs ε z ^ (μ / 2) := by
        rw [← Real.rpow_mul (sq_nonneg _ |>.trans (sq_le_qs ε z))]; ring_nf

theorem norm_le_qs_rpow (ε : ℝ) (z : R3) : ‖z‖ ≤ qs ε z ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_le_sqrt (norm_sq_le_qs ε z)

/-- `qs^{-q} |z|^μ` is integrable for `q - μ/2 > 3/2`. -/
theorem integrable_qs_rpow_neg_mul {ε : ℝ} (hε : ε ≠ 0) {q μ : ℝ} (hμ : 0 ≤ μ)
    (hq : 3 / 2 < q - μ / 2) : Integrable (fun z : R3 => qs ε z ^ (-q) * ‖z‖ ^ μ) := by
  refine (integrable_qs_rpow_neg hε (q := q - μ / 2) hq).mono'
    ((continuous_qs_rpow hε _).mul (continuous_norm.rpow_const fun _ => Or.inr hμ)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have hq0 := qs_pos hε z
  rw [Real.norm_of_nonneg (by positivity)]
  calc qs ε z ^ (-q) * ‖z‖ ^ μ ≤ qs ε z ^ (-q) * qs ε z ^ (μ / 2) :=
        mul_le_mul_of_nonneg_left (norm_rpow_le_qs hμ z) (by positivity)
    _ = qs ε z ^ (-(q - μ / 2)) := by rw [← Real.rpow_add hq0]; ring_nf

theorem qs_smul {ε : ℝ} (hε : 0 < ε) (z : R3) : qs ε z = ε ^ 2 * qs 1 (ε⁻¹ • z) := by
  unfold qs
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
  field_simp

/-- **Scaling of the kernel integrals**:
`∫ qs_ε^{-q} |z|^μ = ε^{3 - 2q + μ} ∫ qs_1^{-q} |z|^μ`. -/
theorem integral_qs_scale {ε : ℝ} (hε : 0 < ε) (q μ : ℝ) :
    ∫ z : R3, qs ε z ^ (-q) * ‖z‖ ^ μ =
      ε ^ (3 - 2 * q + μ) * ∫ z : R3, qs 1 z ^ (-q) * ‖z‖ ^ μ := by
  have hpt : ∀ z : R3, qs ε z ^ (-q) * ‖z‖ ^ μ =
      ε ^ (-(2 * q) + μ) * (qs 1 (ε⁻¹ • z) ^ (-q) * ‖ε⁻¹ • z‖ ^ μ) := by
    intro z
    have h1 : (0 : ℝ) < qs 1 (ε⁻¹ • z) := qs_pos one_ne_zero _
    rw [qs_smul hε z, Real.mul_rpow (by positivity) h1.le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hε.le), Real.mul_rpow (inv_nonneg.2 hε.le) (norm_nonneg _),
      Real.inv_rpow hε.le, Real.rpow_add hε]
    have e2 : (ε ^ 2) ^ (-q) = ε ^ (-(2 * q)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
    rw [e2]
    have hεμ : 0 < ε ^ μ := Real.rpow_pos_of_pos hε μ
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_inv_smul (μ := volume) (fun z : R3 => qs 1 z ^ (-q) *
    ‖z‖ ^ μ) ε, finrank_R3, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_add hε]
  congr 1
  push_cast
  ring

/-- The normalizing constant `I₀ = ∫ qs_1^{-5/2} > 0`. -/
noncomputable def I0 : ℝ := ∫ z : R3, qs 1 z ^ (-(5 / 2 : ℝ))

theorem integrable_qs52 {ε : ℝ} (hε : ε ≠ 0) : Integrable (fun z : R3 => qs ε z ^ (-(5 / 2 : ℝ))) :=
  integrable_qs_rpow_neg hε (by norm_num)

theorem I0_pos : 0 < I0 := by
  unfold I0
  rw [integral_pos_iff_support_of_nonneg (fun z => Real.rpow_nonneg (qs_pos one_ne_zero z).le _)
    (integrable_qs52 one_ne_zero)]
  have hs : Function.support (fun z : R3 => qs 1 z ^ (-(5 / 2 : ℝ))) = univ := by
    ext z
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (Real.rpow_pos_of_pos (qs_pos one_ne_zero z) _).ne'
  rw [hs]
  simp

end Integrals

/-! ### Pointwise kernel bounds -/

section KernelBounds

theorem inner_sq_le_qs (ε : ℝ) (y v : R3) : inner ℝ y v ^ 2 ≤ qs ε y * ‖v‖ ^ 2 := by
  have h1 : |inner ℝ y v| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
  have h2 : inner ℝ y v ^ 2 ≤ (‖y‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc inner ℝ y v ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by rw [← mul_pow]; exact h2
    _ ≤ qs ε y * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (norm_sq_le_qs ε y) (sq_nonneg _)

theorem abs_inner_le_qs (ε : ℝ) (y v : R3) : |inner ℝ y v| ≤ qs ε y ^ (1 / 2 : ℝ) * ‖v‖ :=
  (abs_real_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right (norm_le_qs_rpow ε y)
    (norm_nonneg v))

theorem rpow_mul_self {a : ℝ} (ha : 0 < a) (p : ℝ) : a ^ p * a = a ^ (p + 1) :=
  (Real.rpow_add_one ha.ne' p).symm

theorem rpow_mul_rpow {a : ℝ} (ha : 0 < a) (p r : ℝ) : a ^ p * a ^ r = a ^ (p + r) :=
  (Real.rpow_add ha p r).symm

theorem abs_c3_le {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    |c3 v ε y| ≤ 18 * qs ε y ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2 := by
  have hq := qs_pos hε y
  have h1 := inner_sq_le_qs ε y v
  have e : qs ε y ^ (-(7 / 2 : ℝ)) * qs ε y = qs ε y ^ (-(5 / 2 : ℝ)) := by
    rw [rpow_mul_self hq]; norm_num
  have ha : 0 ≤ qs ε y ^ (-(7 / 2 : ℝ)) := by positivity
  have hb : 0 ≤ qs ε y ^ (-(5 / 2 : ℝ)) := by positivity
  unfold c3
  have h2 : qs ε y ^ (-(7 / 2 : ℝ)) * inner ℝ y v ^ 2 ≤ qs ε y ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2 := by
    calc qs ε y ^ (-(7 / 2 : ℝ)) * inner ℝ y v ^ 2
        ≤ qs ε y ^ (-(7 / 2 : ℝ)) * (qs ε y * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h1 ha
      _ = qs ε y ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2 := by rw [← mul_assoc, e]
  have h3 : 0 ≤ qs ε y ^ (-(7 / 2 : ℝ)) * inner ℝ y v ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖v‖, mul_nonneg hb (sq_nonneg ‖v‖)]

theorem abs_kε_le {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    |kε v ε y| ≤ 18 * |ε| * qs ε y ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2 := by
  unfold kε
  rw [abs_mul]
  calc |ε| * |c3 v ε y| ≤ |ε| * (18 * qs ε y ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_c3_le hε v y) (abs_nonneg _)
    _ = _ := by ring

theorem abs_k2_le {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    |k2 v ε y| ≤ 4 * qs ε y ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2 := by
  have hq := qs_pos hε y
  have h1 := inner_sq_le_qs ε y v
  have e : qs ε y ^ (-(5 / 2 : ℝ)) * qs ε y = qs ε y ^ (-(3 / 2 : ℝ)) := by
    rw [rpow_mul_self hq]; norm_num
  have ha : 0 ≤ qs ε y ^ (-(5 / 2 : ℝ)) := by positivity
  have hb : 0 ≤ qs ε y ^ (-(3 / 2 : ℝ)) := by positivity
  have h2 : qs ε y ^ (-(5 / 2 : ℝ)) * inner ℝ y v ^ 2 ≤ qs ε y ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2 := by
    calc qs ε y ^ (-(5 / 2 : ℝ)) * inner ℝ y v ^ 2
        ≤ qs ε y ^ (-(5 / 2 : ℝ)) * (qs ε y * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h1 ha
      _ = qs ε y ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2 := by rw [← mul_assoc, e]
  have h3 : 0 ≤ qs ε y ^ (-(5 / 2 : ℝ)) * inner ℝ y v ^ 2 := by positivity
  unfold k2
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hb (sq_nonneg ‖v‖)]

theorem norm_k3_le {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    ‖k3 v ε y‖ ≤ 24 * qs ε y ^ (-(2 : ℝ)) * ‖v‖ ^ 2 := by
  have hq := qs_pos hε y
  have e1 : qs ε y ^ (-(5 / 2 : ℝ)) * qs ε y ^ (1 / 2 : ℝ) = qs ε y ^ (-(2 : ℝ)) := by
    rw [rpow_mul_rpow hq]; norm_num
  have hy := norm_le_qs_rpow ε y
  have hb : 0 ≤ qs ε y ^ (-(5 / 2 : ℝ)) := by positivity
  unfold k3
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, innerSL_apply_norm, innerSL_apply_norm, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have t1 : |c3 v ε y| * ‖y‖ ≤ 18 * qs ε y ^ (-(2 : ℝ)) * ‖v‖ ^ 2 := by
    calc |c3 v ε y| * ‖y‖ ≤ (18 * qs ε y ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2) * qs ε y ^ (1 / 2 : ℝ) :=
          mul_le_mul (abs_c3_le hε v y) hy (norm_nonneg _) (by positivity)
      _ = 18 * (qs ε y ^ (-(5 / 2 : ℝ)) * qs ε y ^ (1 / 2 : ℝ)) * ‖v‖ ^ 2 := by ring
      _ = _ := by rw [e1]
  have t2 : |6 * qs ε y ^ (-(5 / 2 : ℝ)) * inner ℝ y v| * ‖v‖ ≤
      6 * qs ε y ^ (-(2 : ℝ)) * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hb]
    calc 6 * qs ε y ^ (-(5 / 2 : ℝ)) * |inner ℝ y v| * ‖v‖
        ≤ 6 * qs ε y ^ (-(5 / 2 : ℝ)) * (qs ε y ^ (1 / 2 : ℝ) * ‖v‖) * ‖v‖ := by
          gcongr; exact abs_inner_le_qs ε y v
      _ = 6 * (qs ε y ^ (-(5 / 2 : ℝ)) * qs ε y ^ (1 / 2 : ℝ)) * ‖v‖ ^ 2 := by ring
      _ = _ := by rw [e1]
  linarith

theorem abs_phi1_le {ε : ℝ} (hε : ε ≠ 0) (v y : R3) :
    |phi1 v ε y| ≤ 3 * |ε| * qs ε y ^ (-(2 : ℝ)) * ‖v‖ := by
  have hq := qs_pos hε y
  have e1 : qs ε y ^ (-(5 / 2 : ℝ)) * qs ε y ^ (1 / 2 : ℝ) = qs ε y ^ (-(2 : ℝ)) := by
    rw [rpow_mul_rpow hq]; norm_num
  have hb : 0 ≤ qs ε y ^ (-(5 / 2 : ℝ)) := by positivity
  unfold phi1
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hb]
  calc 3 * |ε| * qs ε y ^ (-(5 / 2 : ℝ)) * |inner ℝ y v|
      ≤ 3 * |ε| * qs ε y ^ (-(5 / 2 : ℝ)) * (qs ε y ^ (1 / 2 : ℝ) * ‖v‖) := by
        gcongr; exact abs_inner_le_qs ε y v
    _ = 3 * |ε| * (qs ε y ^ (-(5 / 2 : ℝ)) * qs ε y ^ (1 / 2 : ℝ)) * ‖v‖ := by ring
    _ = _ := by rw [e1]

theorem continuous_k2 {ε : ℝ} (hε : ε ≠ 0) (v : R3) : Continuous (k2 v ε) :=
  continuous_iff_continuousAt.2 fun y => (hasFDerivAt_k2 hε v y).continuousAt

theorem continuous_c3 {ε : ℝ} (hε : ε ≠ 0) (v : R3) : Continuous (c3 v ε) := by
  unfold c3
  exact ((continuous_const.mul (continuous_qs_rpow hε _)).mul
    ((continuous_id.inner continuous_const).pow 2)).add
    ((continuous_const.mul (continuous_qs_rpow hε _)).mul continuous_const)

theorem continuous_kε {ε : ℝ} (hε : ε ≠ 0) (v : R3) : Continuous (kε v ε) :=
  continuous_const.mul (continuous_c3 hε v)

theorem continuous_k3 {ε : ℝ} (hε : ε ≠ 0) (v : R3) : Continuous (k3 v ε) := by
  unfold k3
  exact ((continuous_c3 hε v).smul (innerSL ℝ).continuous).add
    (((continuous_const.mul (continuous_qs_rpow hε _)).mul
      (continuous_id.inner continuous_const)).smul continuous_const)

theorem integrable_kε {ε : ℝ} (hε : ε ≠ 0) (v : R3) : Integrable (kε v ε) :=
  ((integrable_qs52 hε).const_mul (18 * |ε| * ‖v‖ ^ 2)).mono'
    (continuous_kε hε v).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      refine (abs_kε_le hε v y).trans (le_of_eq ?_)
      ring)

theorem integrable_phi1 {ε : ℝ} (hε : ε ≠ 0) (v : R3) : Integrable (phi1 v ε) := by
  have hc : Continuous (phi1 v ε) := by
    unfold phi1
    exact (continuous_const.mul (continuous_qs_rpow hε _)).mul
      (continuous_id.inner continuous_const)
  refine ((integrable_qs_rpow_neg hε (q := 2) (by norm_num)).const_mul (3 * |ε| * ‖v‖)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_phi1_le hε v y).trans (le_of_eq ?_)
  ring

/-- **Cancellation of the `ε`-derivative kernel**: `∫ kε = 0`, since `kε = ∂_v φ₁` is an exact
derivative of an integrable function. -/
theorem integral_kε {ε : ℝ} (hε : ε ≠ 0) (v : R3) : ∫ y, kε v ε y = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : R3 => (1 : ℝ)) (g := phi1 v ε) (v := v)
    (by simp) (by simpa [fderiv_phi1_apply hε] using integrable_kε hε v)
    (by simpa using integrable_phi1 hε v) (fun _ _ => differentiableAt_const _)
    (fun y _ => (hasFDerivAt_phi1 hε v y).differentiableAt)
  simpa [fderiv_phi1_apply hε] using h

/-- **Cancellation of the third-derivative kernel by oddness**: `∫ k3 u = 0`. -/
theorem integral_k3 (v : R3) (ε : ℝ) (u : R3) : ∫ y, k3 v ε y u = 0 := by
  have h := integral_neg_eq_self (fun y => k3 v ε y u) (volume : Measure R3)
  simp only [k3_neg, neg_apply] at h
  rw [integral_neg] at h
  linarith

theorem integrable_k3_apply {ε : ℝ} (hε : ε ≠ 0) (v u : R3) :
    Integrable (fun y => k3 v ε y u) := by
  refine ((integrable_qs_rpow_neg hε (q := 2) (by norm_num)).const_mul
    (24 * ‖v‖ ^ 2 * ‖u‖)).mono' ((continuous_k3 hε v).clm_apply continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  calc ‖k3 v ε y u‖ ≤ ‖k3 v ε y‖ * ‖u‖ := (k3 v ε y).le_opNorm u
    _ ≤ 24 * qs ε y ^ (-(2 : ℝ)) * ‖v‖ ^ 2 * ‖u‖ :=
        mul_le_mul_of_nonneg_right (norm_k3_le hε v y) (norm_nonneg _)
    _ = _ := by ring

end KernelBounds

/-! ### The representation formula -/

section Representation

variable {w : R3 → ℝ}

/-- `A_ε(x) = ∫ ∂_v²Γ_ε(x - y) f(y) dy`. -/
noncomputable def Arep (v : R3) (f : R3 → ℝ) (ε : ℝ) (x : R3) : ℝ := ∫ y, k2 v ε (x - y) * f y

theorem hasCompactSupport_d2 (hwc : HasCompactSupport w) (v : R3) : HasCompactSupport (d2 v w) :=
  (hwc.fderiv_apply (𝕜 := ℝ) v).fderiv_apply (𝕜 := ℝ) v

theorem hasCompactSupport_lap (hwc : HasCompactSupport w) : HasCompactSupport (Δ w) :=
  hwc.mono' fun x hx => by
    by_contra h
    exact hx (laplacian_eq_zero_of_notMem_tsupport h)

/-- **The Green representation**: for `w ∈ C_c^∞`,
`∫ qs_ε(x - y)^{-5/2} ∂_v²w(y) dy = -(3 ε²)⁻¹ ∫ ∂_v²Γ_ε(x - y) Δw(y) dy`. -/
theorem rep_identity (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w) {ε : ℝ}
    (hε : ε ≠ 0) (v x : R3) :
    ∫ y, qs ε (x - y) ^ (-(5 / 2 : ℝ)) * d2 v w y = -(3 * ε ^ 2)⁻¹ * Arep v (Δ w) ε x := by
  have hG := contDiff_gam hε
  have hU : ContDiff ℝ (⊤ : ℕ∞) (fun y => gam ε (x - y)) := hG.comp (contDiff_const.sub contDiff_id)
  have hΔU : Δ (fun y => gam ε (x - y)) = fun y => -3 * ε ^ 2 * qs ε (x - y) ^ (-(5 / 2 : ℝ)) := by
    rw [lap_reflect hG x, laplacian_gam hε]
  have hd2U : d2 v (fun y => gam ε (x - y)) = fun y => k2 v ε (x - y) := by
    rw [d2_reflect hG x v, d2_gam hε]
  -- Green's identity, commutation, double integration by parts
  have green := integral_laplacian_smul_eq (O := univ) isOpen_univ ((contDiff_d2 hw v).of_le
    (by simp)) (hasCompactSupport_d2 hwc v) (subset_univ _) (hU.contDiffOn.of_le (by simp))
    (μ := volume)
  rw [lap_d2_comm hw v, hΔU] at green
  have ibp := integral_second_deriv_smul_eq (O := univ) isOpen_univ ((contDiff_lap hw).of_le
    (by simp)) (hasCompactSupport_lap hwc) (subset_univ _) (hU.contDiffOn.of_le (by simp)) v
    (μ := volume)
  have e1 : ∫ y, d2 v (Δ w) y • gam ε (x - y) = ∫ y, Δ w y • k2 v ε (x - y) := by
    have ibp' : ∫ y, d2 v (Δ w) y • gam ε (x - y) =
        ∫ y, Δ w y • d2 v (fun y => gam ε (x - y)) y := ibp
    rw [hd2U] at ibp'
    exact ibp'
  rw [e1] at green
  have e2 : ∫ y, d2 v w y • (-3 * ε ^ 2 * qs ε (x - y) ^ (-(5 / 2 : ℝ))) =
      -3 * ε ^ 2 * ∫ y, qs ε (x - y) ^ (-(5 / 2 : ℝ)) * d2 v w y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    ring
  rw [e2] at green
  have hε2 : (3 * ε ^ 2) ≠ 0 := by positivity
  unfold Arep
  have e3 : ∫ y, Δ w y • k2 v ε (x - y) = ∫ y, k2 v ε (x - y) * Δ w y :=
    integral_congr_ae (Eventually.of_forall fun y => by simp [mul_comm])
  rw [e3] at green
  field_simp
  linarith

/-- The peak profile `φ₀ = I₀⁻¹ qs_1^{-5/2}`. -/
noncomputable def phi0 (z : R3) : ℝ := I0⁻¹ * qs 1 z ^ (-(5 / 2 : ℝ))

theorem qs1_smul_rpow {ε : ℝ} (hε : 0 < ε) (z : R3) :
    qs 1 (ε⁻¹ • z) ^ (-(5 / 2 : ℝ)) = ε ^ 5 * qs ε z ^ (-(5 / 2 : ℝ)) := by
  rw [qs_smul hε z, Real.mul_rpow (by positivity) (qs_pos one_ne_zero _).le]
  have e : (ε ^ 2) ^ (-(5 / 2 : ℝ)) = (ε ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_natCast, ← Real.rpow_neg hε.le]
    norm_num
  rw [e]
  field_simp

theorem tendsto_phi0 :
    Tendsto (fun z : R3 => ‖z‖ ^ Module.finrank ℝ R3 * phi0 z) (Bornology.cobounded R3) (𝓝 0) := by
  have hlim : Tendsto (fun z : R3 => I0⁻¹ * (1 + ‖z‖ ^ 2)⁻¹) (Bornology.cobounded R3) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    simpa using (h1.comp tendsto_norm_cobounded_atTop).const_mul I0⁻¹
  refine squeeze_zero (fun z => mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 I0_pos.le)
    (Real.rpow_nonneg (qs_pos one_ne_zero _).le _))) (fun z => ?_) hlim
  rw [finrank_R3]
  have hq := qs_pos one_ne_zero z
  have h3 : ‖z‖ ^ 3 ≤ qs 1 z ^ (3 / 2 : ℝ) := by
    calc ‖z‖ ^ 3 ≤ (qs 1 z ^ (1 / 2 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg z) (norm_le_qs_rpow 1 z) 3
      _ = qs 1 z ^ (3 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  have e : qs 1 z ^ (3 / 2 : ℝ) * qs 1 z ^ (-(5 / 2 : ℝ)) = (1 + ‖z‖ ^ 2)⁻¹ := by
    rw [rpow_mul_rpow hq, show (3 / 2 : ℝ) + -(5 / 2) = -1 by norm_num, Real.rpow_neg_one]
    simp [qs, add_comm]
  unfold phi0
  have hI := I0_pos
  calc ‖z‖ ^ 3 * (I0⁻¹ * qs 1 z ^ (-(5 / 2 : ℝ)))
      ≤ qs 1 z ^ (3 / 2 : ℝ) * (I0⁻¹ * qs 1 z ^ (-(5 / 2 : ℝ))) := by gcongr
    _ = I0⁻¹ * (qs 1 z ^ (3 / 2 : ℝ) * qs 1 z ^ (-(5 / 2 : ℝ))) := by ring
    _ = I0⁻¹ * (1 + ‖z‖ ^ 2)⁻¹ := by rw [e]

/-- **The peak-function limit**: `I₀⁻¹ ε² ∫ qs_ε(x - y)^{-5/2} g(y) dy → g(x)` as `ε → 0⁺`. -/
theorem tendsto_peak {g : R3 → ℝ} (hg : Integrable g) {x : R3} (hgx : ContinuousAt g x) :
    Tendsto (fun ε => I0⁻¹ * ε ^ 2 * ∫ y, qs ε (x - y) ^ (-(5 / 2 : ℝ)) * g y) (𝓝[>] 0)
      (𝓝 (g x)) := by
  have h1 : ∫ z, phi0 z = 1 := by
    unfold phi0
    rw [integral_const_mul]
    exact inv_mul_cancel₀ I0_pos.ne'
  have hpk := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume)
    (fun z => mul_nonneg (inv_nonneg.2 I0_pos.le) (Real.rpow_nonneg (qs_pos one_ne_zero _).le _))
    h1 tendsto_phi0 hg hgx
  have hcomp := hpk.comp tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_apply, finrank_R3, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [qs1_smul_rpow hε]
  field_simp

/-- **Recovery of `∂_v² w`**: `-(3 I₀)⁻¹ A_ε(x) → ∂_v² w(x)` as `ε → 0⁺`. -/
theorem tendsto_Arep (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w) (v x : R3) :
    Tendsto (fun ε => -(3 * I0)⁻¹ * Arep v (Δ w) ε x) (𝓝[>] 0) (𝓝 (d2 v w x)) := by
  have hc : Continuous (d2 v w) := (contDiff_d2 hw v).continuous
  have h := tendsto_peak (hc.integrable_of_hasCompactSupport (hasCompactSupport_d2 hwc v))
    hc.continuousAt (x := x)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [rep_identity hw hwc hε.ne' v x]
  have h0 : I0 ≠ 0 := I0_pos.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp

end Representation

/-! ### Littlewood–Paley estimates in `ε` and the global Hölder estimate -/

section Global

variable {f : R3 → ℝ}

/-- `J₁ = ∫ qs_1^{-5/2} |z|^μ`. -/
noncomputable def J1 (μ : ℝ) : ℝ := ∫ z : R3, qs 1 z ^ (-(5 / 2 : ℝ)) * ‖z‖ ^ μ

/-- `J₂ = ∫ qs_1^{-2} |z|^μ`. -/
noncomputable def J2 (μ : ℝ) : ℝ := ∫ z : R3, qs 1 z ^ (-(2 : ℝ)) * ‖z‖ ^ μ

theorem J1_nonneg (μ : ℝ) : 0 ≤ J1 μ :=
  integral_nonneg fun z => mul_nonneg (Real.rpow_nonneg (qs_pos one_ne_zero z).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem J2_nonneg (μ : ℝ) : 0 ≤ J2 μ :=
  integral_nonneg fun z => mul_nonneg (Real.rpow_nonneg (qs_pos one_ne_zero z).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem qs_rpow_le_of_le {e m q : ℝ} (hm : 0 < m) (hme : m ≤ e ^ 2) (hq : 0 ≤ q) (z : R3) :
    qs e z ^ (-q) ≤ m ^ (-q) :=
  Real.rpow_le_rpow_of_nonpos hm (hme.trans (sq_le_qs e z)) (neg_nonpos.2 hq)

theorem integrable_kernel_mul {k : R3 → ℝ} (hk : Continuous k) {K : ℝ} (hK : ∀ z, |k z| ≤ K)
    (hf : Continuous f) (hfc : HasCompactSupport f) (x : R3) :
    Integrable (fun y => k (x - y) * f y) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  refine (hfi.abs.const_mul K).mono' ((hk.comp (continuous_const.sub continuous_id)).mul
    hf).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)

/-- **Differentiation of `A_ε` in `ε`**: `∂_ε A_ε(x) = ∫ kε(x - y) f(y) dy`. -/
theorem hasDerivAt_Arep (hf : Continuous f) (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε)
    (v x : R3) : HasDerivAt (fun e => Arep v f e x) (∫ y, kε v ε (x - y) * f y) ε := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hs : Ioo (ε / 2) (2 * ε) ∈ 𝓝 ε := Ioo_mem_nhds (by linarith) (by linarith)
  have hm : (0 : ℝ) < (ε / 2) ^ 2 := by positivity
  set C : ℝ := 18 * (2 * ε) * ((ε / 2) ^ 2) ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2 with hC
  have hbd : ∀ e ∈ Ioo (ε / 2) (2 * ε), ∀ z, |kε v e z| ≤ C := by
    intro e he z
    have he0 : 0 < e := by linarith [he.1]
    refine (abs_kε_le he0.ne' v z).trans ?_
    rw [abs_of_pos he0, hC]
    have h1 := qs_rpow_le_of_le hm (by nlinarith [he.1]) (by norm_num : (0 : ℝ) ≤ 5 / 2) z (e := e)
    have h2 : 0 ≤ qs e z ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (qs_pos he0.ne' z).le _
    gcongr
    · exact he.2.le
  have k2b : ∀ z, |k2 v ε z| ≤ 4 * (ε ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2 := fun z =>
    (abs_k2_le hε.ne' v z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (qs_rpow_le_of_le (by positivity) le_rfl (by norm_num) z) (by norm_num)) (sq_nonneg _))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun e y => k2 v e (x - y) * f y) (F' := fun e y => kε v e (x - y) * f y)
    (bound := fun y => C * |f y|) hs ?_ (integrable_kernel_mul (continuous_k2 hε.ne' v) k2b hf hfc x)
    ((((continuous_kε hε.ne' v).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable)
    ?_ (hfi.abs.const_mul C) ?_
  · exact key.2
  · filter_upwards [hs] with e he
    have he0 : 0 < e := by linarith [he.1]
    exact (((continuous_k2 he0.ne' v).comp (continuous_const.sub continuous_id)).mul
      hf).aestronglyMeasurable
  · refine Eventually.of_forall fun y e he => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd e he _) (abs_nonneg _)
  · refine Eventually.of_forall fun y e he => ?_
    have he0 : 0 < e := by linarith [he.1]
    exact (hasDerivAt_k2_eps v (x - y) he0.ne').mul_const (f y)

/-- **The `ε`-derivative bound**: `|∂_ε A_ε(x)| ≤ 18 |v|² H J₁ ε^{μ-1}` for `f` `μ`-Hölder with
constant `H`, using the cancellation `∫ kε = 0`. -/
theorem abs_deriv_Arep_le (hf : Continuous f) (hfc : HasCompactSupport f) {μ H : ℝ} (hμ0 : 0 ≤ μ)
    (hμ2 : μ < 2) (hH : HolderOn μ H univ f) {ε : ℝ} (hε : 0 < ε) (v x : R3) :
    |∫ y, kε v ε (x - y) * f y| ≤ 18 * ‖v‖ ^ 2 * H * J1 μ * ε ^ (μ - 1) := by
  have hk : Integrable (fun y => kε v ε (x - y)) := (integrable_kε hε.ne' v).comp_sub_left x
  have hk0 : ∫ y, kε v ε (x - y) = 0 := by
    rw [integral_sub_left_eq_self (kε v ε) volume x]
    exact integral_kε hε.ne' v
  have hkb : ∀ z, |kε v ε z| ≤ 18 * |ε| * (ε ^ 2) ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2 := fun z =>
    (abs_kε_le hε.ne' v z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (qs_rpow_le_of_le (by positivity) le_rfl (by norm_num) z) (by positivity)) (sq_nonneg _))
  have hi1 := integrable_kernel_mul (continuous_kε hε.ne' v) hkb hf hfc x
  have hsplit : ∫ y, kε v ε (x - y) * f y = ∫ y, kε v ε (x - y) * (f y - f x) := by
    have e : (fun y => kε v ε (x - y) * (f y - f x)) =
        fun y => kε v ε (x - y) * f y - kε v ε (x - y) * f x := by
      funext y; ring
    rw [e, integral_sub hi1 (hk.mul_const _), integral_mul_const, hk0]
    ring
  rw [hsplit]
  set g : R3 → ℝ := fun y => 18 * ε * ‖v‖ ^ 2 * H * (qs ε (x - y) ^ (-(5 / 2 : ℝ)) * ‖x - y‖ ^ μ)
    with hg
  have hgi : Integrable g :=
    ((integrable_qs_rpow_neg_mul hε.ne' hμ0 (by linarith)).comp_sub_left x).const_mul _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, hg]
    have h1 := abs_kε_le hε.ne' v (x - y)
    have h2 : |f y - f x| ≤ H * ‖x - y‖ ^ μ := by
      have := hH y (mem_univ _) x (mem_univ _)
      rwa [dist_eq_norm, ← norm_neg, neg_sub] at this
    rw [abs_of_pos hε] at h1
    calc |kε v ε (x - y)| * |f y - f x|
        ≤ (18 * ε * qs ε (x - y) ^ (-(5 / 2 : ℝ)) * ‖v‖ ^ 2) * (H * ‖x - y‖ ^ μ) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg (qs_pos hε.ne' _).le _)) (sq_nonneg _))
      _ = _ := by ring
  · rw [hg, integral_const_mul,
      integral_sub_left_eq_self (fun z => qs ε z ^ (-(5 / 2 : ℝ)) * ‖z‖ ^ μ) volume x,
      integral_qs_scale hε, J1]
    have e : ε * ε ^ (3 - 2 * (5 / 2 : ℝ) + μ) = ε ^ (μ - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hε.ne']; ring_nf
    calc 18 * ε * ‖v‖ ^ 2 * H * (ε ^ (3 - 2 * (5 / 2 : ℝ) + μ) *
          ∫ z : R3, qs 1 z ^ (-(5 / 2 : ℝ)) * ‖z‖ ^ μ)
        = 18 * ‖v‖ ^ 2 * H * (∫ z : R3, qs 1 z ^ (-(5 / 2 : ℝ)) * ‖z‖ ^ μ) *
            (ε * ε ^ (3 - 2 * (5 / 2 : ℝ) + μ)) := by ring
      _ = _ := by rw [e]

theorem dist_zero_ev (i : Fin 3) : dist (0 : R3) (ev i) = 1 := by
  rw [dist_comm, dist_zero_right]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i

theorem holderOn_univ_nonneg {μ H : ℝ} {g : R3 → ℝ} (h : HolderOn μ H univ g) : 0 ≤ H := by
  have := h 0 (mem_univ _) (ev 0) (mem_univ _)
  rw [dist_zero_ev, Real.one_rpow, mul_one] at this
  exact (abs_nonneg _).trans this

/-- Integrability of the gradient kernel against a compactly supported continuous function. -/
theorem integrable_k3_smul (hf : Continuous f) (hfc : HasCompactSupport f) {d : ℝ} (hd : 0 < d)
    (v x : R3) : Integrable (fun y => f y • k3 v d (x - y)) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  refine (hfi.abs.const_mul (24 * (d ^ 2) ^ (-(2 : ℝ)) * ‖v‖ ^ 2)).mono'
    (hf.smul ((continuous_k3 hd.ne' v).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |f y| * ‖k3 v d (x - y)‖ ≤ |f y| * (24 * (d ^ 2) ^ (-(2 : ℝ)) * ‖v‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((norm_k3_le hd.ne' v _).trans ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (qs_rpow_le_of_le (by positivity) le_rfl (by norm_num) _) (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

/-- **Differentiation of `A_d` in `x`**: `D_x A_d(x) = ∫ f(y) D³Γ_d(x - y) dy`. -/
theorem hasFDerivAt_Arep_x (hf : Continuous f) (hfc : HasCompactSupport f) {d : ℝ} (hd : 0 < d)
    (v x : R3) : HasFDerivAt (Arep v f d) (∫ y, f y • k3 v d (x - y)) x := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have k2b : ∀ z, |k2 v d z| ≤ 4 * (d ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2 := fun z =>
    (abs_k2_le hd.ne' v z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (qs_rpow_le_of_le (by positivity) le_rfl (by norm_num) z) (by norm_num)) (sq_nonneg _))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := univ)
    (F := fun x' y => k2 v d (x' - y) * f y) (F' := fun x' y => f y • k3 v d (x' - y))
    (bound := fun y => 24 * (d ^ 2) ^ (-(2 : ℝ)) * ‖v‖ ^ 2 * |f y|) univ_mem
    (Eventually.of_forall fun x' => (((continuous_k2 hd.ne' v).comp
      (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable)
    (integrable_kernel_mul (continuous_k2 hd.ne' v) k2b hf hfc x)
    (integrable_k3_smul hf hfc hd v x).aestronglyMeasurable ?_ (hfi.abs.const_mul _) ?_
  · exact key
  · refine Eventually.of_forall fun y x' _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |f y| * ‖k3 v d (x' - y)‖ ≤ |f y| * (24 * (d ^ 2) ^ (-(2 : ℝ)) * ‖v‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((norm_k3_le hd.ne' v _).trans ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (qs_rpow_le_of_le (by positivity) le_rfl (by norm_num) _) (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
  · refine Eventually.of_forall fun y x' _ => ?_
    have h := ((hasFDerivAt_k2 hd.ne' v (x' - y)).comp x' ((hasFDerivAt_id x').sub_const y)).mul_const
      (f y)
    refine h.congr_fderiv ?_
    ext u
    simp

/-- **The gradient bound**: `|D_x A_d(x)| ≤ 24 |v|² H J₂ d^{μ-1}`, by oddness of `D³Γ_d`. -/
theorem norm_fderiv_Arep_le (hf : Continuous f) (hfc : HasCompactSupport f) {μ H : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hH : HolderOn μ H univ f) {d : ℝ} (hd : 0 < d) (v x : R3) :
    ‖fderiv ℝ (Arep v f d) x‖ ≤ 24 * ‖v‖ ^ 2 * H * J2 μ * d ^ (μ - 1) := by
  have hH0 := holderOn_univ_nonneg hH
  rw [(hasFDerivAt_Arep_x hf hfc hd v x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (by have := J2_nonneg μ; positivity) fun u => ?_
  rw [ContinuousLinearMap.integral_apply (integrable_k3_smul hf hfc hd v x) u]
  simp only [smul_apply, smul_eq_mul]
  have hk : Integrable (fun y => k3 v d (x - y) u) := (integrable_k3_apply hd.ne' v u).comp_sub_left x
  have hk0 : ∫ y, k3 v d (x - y) u = 0 := by
    rw [integral_sub_left_eq_self (fun z => k3 v d z u) volume x]
    exact integral_k3 v d u
  have hi1 : Integrable (fun y => f y * k3 v d (x - y) u) := by
    have := (integrable_k3_smul hf hfc hd v x).apply_continuousLinearMap u
    simpa using this
  have hsplit : ∫ y, f y * k3 v d (x - y) u = ∫ y, (f y - f x) * k3 v d (x - y) u := by
    have e : (fun y => (f y - f x) * k3 v d (x - y) u) =
        fun y => f y * k3 v d (x - y) u - f x * k3 v d (x - y) u := by
      funext y; ring
    rw [e, integral_sub hi1 (hk.const_mul _), integral_const_mul, hk0]
    ring
  rw [hsplit]
  set g : R3 → ℝ := fun y => 24 * ‖v‖ ^ 2 * ‖u‖ * H * (qs d (x - y) ^ (-(2 : ℝ)) * ‖x - y‖ ^ μ)
    with hg
  have hgi : Integrable g :=
    ((integrable_qs_rpow_neg_mul hd.ne' hμ0 (by linarith)).comp_sub_left x).const_mul _
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, hg]
    have h1 : |k3 v d (x - y) u| ≤ 24 * qs d (x - y) ^ (-(2 : ℝ)) * ‖v‖ ^ 2 * ‖u‖ :=
      ((k3 v d (x - y)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (norm_k3_le hd.ne' v _) (norm_nonneg _))
    have h2 : |f y - f x| ≤ H * ‖x - y‖ ^ μ := by
      have := hH y (mem_univ _) x (mem_univ _)
      rwa [dist_eq_norm, ← norm_neg, neg_sub] at this
    calc |f y - f x| * |k3 v d (x - y) u|
        ≤ (H * ‖x - y‖ ^ μ) * (24 * qs d (x - y) ^ (-(2 : ℝ)) * ‖v‖ ^ 2 * ‖u‖) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [hg, integral_const_mul,
      integral_sub_left_eq_self (fun z => qs d z ^ (-(2 : ℝ)) * ‖z‖ ^ μ) volume x,
      integral_qs_scale hd, J2]
    ring_nf

/-- A real function whose derivative is bounded by `K t^{μ-1}` on `[a, b] ⊆ (0, ∞)` varies by at
most `K/μ (b^μ - a^μ)`. -/
theorem abs_sub_le_of_deriv_rpow {g g' : ℝ → ℝ} {a b K μ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hμ : 0 < μ) (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Icc a b, |g' t| ≤ K * t ^ (μ - 1)) :
    |g b - g a| ≤ K / μ * (b ^ μ - a ^ μ) := by
  have hB : ∀ t ∈ Icc a b, HasDerivAt (fun t => K / μ * (t ^ μ - a ^ μ)) (K * t ^ (μ - 1)) t := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have h := ((Real.hasDerivAt_rpow_const (x := t) (p := μ) (Or.inl ht0.ne')).sub_const
      (a ^ μ)).const_mul (K / μ)
    refine h.congr_deriv ?_
    field_simp
  have hcont : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hBc : ContinuousOn (fun t => K / μ * (t ^ μ - a ^ μ)) (Icc a b) := fun t ht =>
    (hB t ht).continuousAt.continuousWithinAt
  have hIco : ∀ t ∈ Ico a b, t ∈ Icc a b := fun t ht => Ico_subset_Icc_self ht
  have h1 := image_le_of_deriv_right_le_deriv_boundary (f := fun t => g t - g a)
    (f' := g') (hcont.sub continuousOn_const)
    (fun t ht => ((hg t (hIco t ht)).sub_const (g a)).hasDerivWithinAt) (by simp) hBc
    (fun t ht => (hB t (hIco t ht)).hasDerivWithinAt)
    (fun t ht => (le_abs_self _).trans (hb t (hIco t ht))) (right_mem_Icc.2 hab)
  have h2 := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -(g t - g a))
    (f' := fun t => -g' t) (hcont.sub continuousOn_const).neg
    (fun t ht => ((hg t (hIco t ht)).sub_const (g a)).neg.hasDerivWithinAt) (by simp) hBc
    (fun t ht => (hB t (hIco t ht)).hasDerivWithinAt)
    (fun t ht => (neg_le_abs _).trans (hb t (hIco t ht))) (right_mem_Icc.2 hab)
  rw [abs_le]
  constructor <;> linarith

/-- **Comparison with the scale-`d` average**:
`|∂_v² w(x) + (3 I₀)⁻¹ A_d(x)| ≤ (3 I₀)⁻¹ 18 |v|² H J₁ d^μ / μ`. -/
theorem abs_d2_add_Arep_le {w : R3 → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w)
    {μ H : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hH : HolderOn μ H univ (Δ w)) {d : ℝ} (hd : 0 < d)
    (v x : R3) :
    |d2 v w x + (3 * I0)⁻¹ * Arep v (Δ w) d x| ≤
      (3 * I0)⁻¹ * (18 * ‖v‖ ^ 2 * H * J1 μ / μ * d ^ μ) := by
  have hf : Continuous (Δ w) := (contDiff_lap hw).continuous
  have hfc := hasCompactSupport_lap hwc
  have hH0 := holderOn_univ_nonneg hH
  have hI := I0_pos
  set K := 18 * ‖v‖ ^ 2 * H * J1 μ with hK
  have hstep : ∀ ε, 0 < ε → ε ≤ d → |Arep v (Δ w) d x - Arep v (Δ w) ε x| ≤ K / μ * d ^ μ := by
    intro ε hε hεd
    have h := abs_sub_le_of_deriv_rpow (g := fun e => Arep v (Δ w) e x)
      (g' := fun e => ∫ y, kε v e (x - y) * Δ w y) hε hεd hμ0
      (fun t ht => hasDerivAt_Arep hf hfc (hε.trans_le ht.1) v x)
      (fun t ht => abs_deriv_Arep_le hf hfc hμ0.le (by linarith) hH (hε.trans_le ht.1) v x)
    refine h.trans ?_
    have hK0 : 0 ≤ K / μ := by have := J1_nonneg μ; positivity
    have : 0 ≤ ε ^ μ := Real.rpow_nonneg hε.le μ
    nlinarith
  have hlim := (tendsto_Arep hw hwc v x).add_const ((3 * I0)⁻¹ * Arep v (Δ w) d x)
  have hlim' := hlim.abs
  refine le_of_tendsto hlim' ?_
  filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
  have h := hstep ε hε.1 hε.2.le
  rw [show -(3 * I0)⁻¹ * Arep v (Δ w) ε x + (3 * I0)⁻¹ * Arep v (Δ w) d x =
    (3 * I0)⁻¹ * (Arep v (Δ w) d x - Arep v (Δ w) ε x) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (3 * I0)⁻¹)]
  calc (3 * I0)⁻¹ * |Arep v (Δ w) d x - Arep v (Δ w) ε x| ≤ (3 * I0)⁻¹ * (K / μ * d ^ μ) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [hK]

/-- The global Schauder constant. -/
noncomputable def Cg (μ : ℝ) : ℝ := (3 * I0)⁻¹ * (36 * J1 μ / μ + 24 * J2 μ)

theorem Cg_nonneg {μ : ℝ} (hμ : 0 < μ) : 0 ≤ Cg μ := by
  unfold Cg
  have := I0_pos; have := J1_nonneg μ; have := J2_nonneg μ
  positivity

/-- **The global Schauder estimate for the flat Laplacian** (`C_c^∞` form): if `Δw` is
`μ`-Hölder with constant `H` on `ℝ³`, then every second directional derivative satisfies
`|∂_v²w(x) - ∂_v²w(x')| ≤ C_g |v|² H |x - x'|^μ`. -/
theorem global_schauder_d2 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {w : R3 → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w) {H : ℝ}
    (hH : HolderOn μ H univ (Δ w)) (v x x' : R3) :
    |d2 v w x - d2 v w x'| ≤ Cg μ * ‖v‖ ^ 2 * H * dist x x' ^ μ := by
  have hH0 := holderOn_univ_nonneg hH
  have hf : Continuous (Δ w) := (contDiff_lap hw).continuous
  have hfc := hasCompactSupport_lap hwc
  have hI := I0_pos
  by_cases hxx : x = x'
  · subst hxx
    simp only [sub_self, abs_zero]
    have := Cg_nonneg hμ0
    positivity
  set d := dist x x' with hd_def
  have hd : 0 < d := dist_pos.2 hxx
  have h1 := abs_d2_add_Arep_le hw hwc hμ0 hμ1 hH hd v x
  have h2 := abs_d2_add_Arep_le hw hwc hμ0 hμ1 hH hd v x'
  have hmvt : ‖Arep v (Δ w) d x - Arep v (Δ w) d x'‖ ≤
      24 * ‖v‖ ^ 2 * H * J2 μ * d ^ (μ - 1) * ‖x - x'‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hasFDerivAt_Arep_x hf hfc hd v z).differentiableAt)
      (fun z _ => norm_fderiv_Arep_le hf hfc hμ0.le hμ1 hH hd v z) (mem_univ x') (mem_univ x)
  rw [Real.norm_eq_abs, ← dist_eq_norm, ← hd_def] at hmvt
  have hdd : d ^ (μ - 1) * d = d ^ μ := by rw [← Real.rpow_add_one hd.ne']; ring_nf
  have hm2 : (3 * I0)⁻¹ * |Arep v (Δ w) d x - Arep v (Δ w) d x'| ≤
      (3 * I0)⁻¹ * (24 * ‖v‖ ^ 2 * H * J2 μ * d ^ μ) := by
    refine mul_le_mul_of_nonneg_left (hmvt.trans (le_of_eq ?_)) (by positivity)
    rw [mul_assoc (24 * ‖v‖ ^ 2 * H * J2 μ), hdd]
  have hc : 0 < (3 * I0)⁻¹ := by positivity
  set c := (3 * I0)⁻¹ with hc_def
  have key : d2 v w x - d2 v w x' = (d2 v w x + c * Arep v (Δ w) d x) -
      (d2 v w x' + c * Arep v (Δ w) d x') + c * (Arep v (Δ w) d x' - Arep v (Δ w) d x) := by
    ring
  have htri : |d2 v w x - d2 v w x'| ≤ |d2 v w x + c * Arep v (Δ w) d x| +
      |d2 v w x' + c * Arep v (Δ w) d x'| + c * |Arep v (Δ w) d x - Arep v (Δ w) d x'| := by
    rw [key]
    refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (le_of_eq ?_))
    rw [abs_mul, abs_of_pos hc, abs_sub_comm]
  refine htri.trans ?_
  unfold Cg
  rw [← hc_def]
  have e : c * (36 * J1 μ / μ + 24 * J2 μ) * ‖v‖ ^ 2 * H * d ^ μ =
      c * (18 * ‖v‖ ^ 2 * H * J1 μ / μ * d ^ μ) +
      c * (18 * ‖v‖ ^ 2 * H * J1 μ / μ * d ^ μ) +
      c * (24 * ‖v‖ ^ 2 * H * J2 μ * d ^ μ) := by ring
  rw [e]
  linarith

/-- The volume of the unit ball. -/
noncomputable def V1 : ℝ := volume.real (ball (0 : R3) 1)

theorem V1_nonneg : 0 ≤ V1 := measureReal_nonneg

/-- The global sup constant. -/
noncomputable def Cs (μ : ℝ) : ℝ := (3 * I0)⁻¹ * (4 * V1 + 18 * J1 μ / μ)

theorem Cs_nonneg {μ : ℝ} (hμ : 0 < μ) : 0 ≤ Cs μ := by
  unfold Cs
  have := I0_pos; have := J1_nonneg μ; have := V1_nonneg
  positivity

theorem integral_abs_le_of_supp {g : R3 → ℝ} {M ρ : ℝ} {x₀ : R3} (hρ : 0 ≤ ρ)
    (hM : ∀ y, |g y| ≤ M) (hs : ∀ y, y ∉ closedBall x₀ ρ → g y = 0) :
    ∫ y, |g y| ≤ M * (ρ ^ 3 * V1) := by
  have hb : ∀ y, |g y| ≤ (closedBall x₀ ρ).indicator (fun _ => M) y := by
    intro y
    by_cases hy : y ∈ closedBall x₀ ρ
    · rw [Set.indicator_of_mem hy]; exact hM y
    · rw [Set.indicator_of_notMem hy, hs y hy, abs_zero]
  have hint : Integrable ((closedBall x₀ ρ).indicator (fun _ : R3 => M)) :=
    (integrableOn_const (isCompact_closedBall x₀ ρ).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) hint
    (Eventually.of_forall hb)).trans (le_of_eq ?_)
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
    Measure.addHaar_closedBall _ _ hρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    finrank_R3, V1, measureReal_def]
  ring

/-- **The global sup estimate**: if moreover `Δw` vanishes off `B̄(x₀, ρ)` and `|Δw| ≤ M`, then
`|∂_v² w| ≤ C_s |v|² (M + H ρ^μ)`. -/
theorem global_sup_d2 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {w : R3 → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w) {H M ρ : ℝ} {x₀ : R3} (hρ : 0 < ρ)
    (hH : HolderOn μ H univ (Δ w)) (hM : ∀ y, |Δ w y| ≤ M)
    (hs : ∀ y, y ∉ closedBall x₀ ρ → Δ w y = 0) (v x : R3) :
    |d2 v w x| ≤ Cs μ * ‖v‖ ^ 2 * (M + H * ρ ^ μ) := by
  have hH0 := holderOn_univ_nonneg hH
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hf : Continuous (Δ w) := (contDiff_lap hw).continuous
  have hfc := hasCompactSupport_lap hwc
  have hfi : Integrable (Δ w) := hf.integrable_of_hasCompactSupport hfc
  have hI := I0_pos
  have h1 := abs_d2_add_Arep_le hw hwc hμ0 hμ1 hH hρ v x
  have hA : |Arep v (Δ w) ρ x| ≤ 4 * ‖v‖ ^ 2 * M * V1 := by
    unfold Arep
    rw [← Real.norm_eq_abs]
    have hgi : Integrable (fun y => 4 * (ρ ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2 * |Δ w y|) :=
      hfi.abs.const_mul _
    refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_k2_le hρ.ne' v _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (qs_rpow_le_of_le (by positivity) le_rfl (by norm_num) _) (by norm_num)) (sq_nonneg _)))
        (abs_nonneg _)
    · rw [integral_const_mul]
      have hint := integral_abs_le_of_supp (le_of_lt hρ) hM hs
      have e : (ρ ^ 2) ^ (-(3 / 2 : ℝ)) * ρ ^ 3 = 1 := by
        rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le, ← Real.rpow_natCast ρ 3,
          ← Real.rpow_add hρ]
        norm_num
      calc 4 * (ρ ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2 * ∫ y, |Δ w y|
          ≤ 4 * (ρ ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖ ^ 2 * (M * (ρ ^ 3 * V1)) := by
            gcongr
        _ = 4 * ‖v‖ ^ 2 * M * V1 * ((ρ ^ 2) ^ (-(3 / 2 : ℝ)) * ρ ^ 3) := by ring
        _ = _ := by rw [e, mul_one]
  have hc : 0 < (3 * I0)⁻¹ := by positivity
  have htri : |d2 v w x| ≤ |d2 v w x + (3 * I0)⁻¹ * Arep v (Δ w) ρ x| +
      (3 * I0)⁻¹ * |Arep v (Δ w) ρ x| := by
    calc |d2 v w x| = |(d2 v w x + (3 * I0)⁻¹ * Arep v (Δ w) ρ x) -
          (3 * I0)⁻¹ * Arep v (Δ w) ρ x| := by ring_nf
      _ ≤ _ := by
          refine (abs_sub _ _).trans (add_le_add le_rfl (le_of_eq ?_))
          rw [abs_mul, abs_of_pos hc]
  refine htri.trans ?_
  have hJ := J1_nonneg μ
  have hV := V1_nonneg
  unfold Cs
  have e : (3 * I0)⁻¹ * (4 * V1 + 18 * J1 μ / μ) * ‖v‖ ^ 2 * (M + H * ρ ^ μ) =
      (3 * I0)⁻¹ * (4 * ‖v‖ ^ 2 * M * V1) + (3 * I0)⁻¹ * (18 * ‖v‖ ^ 2 * H * J1 μ / μ * ρ ^ μ) +
      (3 * I0)⁻¹ * (4 * V1 * ‖v‖ ^ 2 * H * ρ ^ μ + 18 * J1 μ / μ * ‖v‖ ^ 2 * M) := by ring
  rw [e]
  have hpos : 0 ≤ (3 * I0)⁻¹ * (4 * V1 * ‖v‖ ^ 2 * H * ρ ^ μ + 18 * J1 μ / μ * ‖v‖ ^ 2 * M) := by
    have := Real.rpow_nonneg hρ.le μ
    positivity
  have h2 : (3 * I0)⁻¹ * |Arep v (Δ w) ρ x| ≤ (3 * I0)⁻¹ * (4 * ‖v‖ ^ 2 * M * V1) :=
    mul_le_mul_of_nonneg_left hA hc.le
  linarith

end Global

/-! ### Real Hölder bounds -/

section HolderTools

variable {μ : ℝ} {S : Set R3} {u v : R3 → ℝ}

theorem HolderOn.weaken {H H' : ℝ} {T : Set R3} (h : HolderOn μ H S u) (hTS : T ⊆ S)
    (hHH : H ≤ H') : HolderOn μ H' T u := fun x hx y hy =>
  (h x (hTS hx) y (hTS hy)).trans (mul_le_mul_of_nonneg_right hHH (Real.rpow_nonneg dist_nonneg _))

theorem HolderOn.add {Hu Hv : ℝ} (hu : HolderOn μ Hu S u) (hv : HolderOn μ Hv S v) :
    HolderOn μ (Hu + Hv) S (fun x => u x + v x) := fun x hx y hy => by
  calc |u x + v x - (u y + v y)| = |(u x - u y) + (v x - v y)| := by ring_nf
    _ ≤ |u x - u y| + |v x - v y| := abs_add_le _ _
    _ ≤ Hu * dist x y ^ μ + Hv * dist x y ^ μ := add_le_add (hu x hx y hy) (hv x hx y hy)
    _ = (Hu + Hv) * dist x y ^ μ := by ring

theorem HolderOn.const_mul {H : ℝ} (c : ℝ) (hu : HolderOn μ H S u) :
    HolderOn μ (|c| * H) S (fun x => c * u x) := fun x hx y hy => by
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu x hx y hy) (abs_nonneg _)

theorem HolderOn.sub_const {H : ℝ} (c : ℝ) (hu : HolderOn μ H S u) :
    HolderOn μ H S (fun x => u x - c) := fun x hx y hy => by
  simpa using hu x hx y hy

theorem HolderOn.mul {Hu Hv Mu Mv : ℝ} (hu : HolderOn μ Hu S u) (hv : HolderOn μ Hv S v)
    (hMu : ∀ x ∈ S, |u x| ≤ Mu) (hMv : ∀ x ∈ S, |v x| ≤ Mv) :
    HolderOn μ (Mu * Hv + Hu * Mv) S (fun x => u x * v x) := fun x hx y hy => by
  have h1 := hu x hx y hy
  have h2 := hv x hx y hy
  calc |u x * v x - u y * v y| = |u x * (v x - v y) + (u x - u y) * v y| := by ring_nf
    _ ≤ |u x| * |v x - v y| + |u x - u y| * |v y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Mu * (Hv * dist x y ^ μ) + (Hu * dist x y ^ μ) * Mv :=
        add_le_add (mul_le_mul (hMu x hx) h2 (abs_nonneg _) ((abs_nonneg _).trans (hMu x hx)))
          (mul_le_mul h1 (hMv y hy) (abs_nonneg _) ((abs_nonneg _).trans h1))
    _ = (Mu * Hv + Hu * Mv) * dist x y ^ μ := by ring

theorem dist_eq_rpow_mul {d μ : ℝ} (hd : 0 ≤ d) : d = d ^ (1 - μ) * d ^ μ := by
  rcases hd.eq_or_lt with h | h
  · subst h
    by_cases hμ : μ = 0
    · simp [hμ]
    · rw [Real.zero_rpow hμ, mul_zero]
  · rw [← Real.rpow_add h]; simp

/-- Lipschitz bounds on a set of diameter at most `D` give Hölder bounds. -/
theorem holderOn_of_lipschitz {L D : ℝ} (hL0 : 0 ≤ L) (hμ1 : μ ≤ 1)
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (hL : ∀ x ∈ S, ∀ y ∈ S, |u x - u y| ≤ L * dist x y) :
    HolderOn μ (L * D ^ (1 - μ)) S u := fun x hx y hy => by
  have hd := dist_eq_rpow_mul (μ := μ) (dist_nonneg (x := x) (y := y))
  calc |u x - u y| ≤ L * dist x y := hL x hx y hy
    _ = L * dist x y ^ (1 - μ) * dist x y ^ μ := by rw [mul_assoc, ← hd]
    _ ≤ L * D ^ (1 - μ) * dist x y ^ μ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (hD x hx y hy) (by linarith)) hL0)
          (Real.rpow_nonneg dist_nonneg _)

/-- A bounded globally Lipschitz function is globally Hölder at every scale `r`. -/
theorem holderOn_univ_of_bound_lip {M L r : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hL0 : 0 ≤ L)
    (hr : 0 < r) (hM : ∀ y, |u y| ≤ M) (hL : ∀ y z, |u y - u z| ≤ L * dist y z) :
    HolderOn μ (L * r ^ (1 - μ) + 2 * M * r ^ (-μ)) univ u := fun x _ y _ => by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hA : 0 ≤ L * r ^ (1 - μ) := by positivity
  have hB : 0 ≤ 2 * M * r ^ (-μ) := by positivity
  have hdμ : 0 ≤ dist x y ^ μ := Real.rpow_nonneg dist_nonneg _
  rcases le_or_gt (dist x y) r with hd | hd
  · have h1 : |u x - u y| ≤ L * r ^ (1 - μ) * dist x y ^ μ := by
      have hdd := dist_eq_rpow_mul (μ := μ) (dist_nonneg (x := x) (y := y))
      calc |u x - u y| ≤ L * dist x y := hL x y
        _ = L * dist x y ^ (1 - μ) * dist x y ^ μ := by rw [mul_assoc, ← hdd]
        _ ≤ L * r ^ (1 - μ) * dist x y ^ μ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg hd (by linarith)) hL0) hdμ
    nlinarith
  · have h1 : |u x - u y| ≤ 2 * M * r ^ (-μ) * dist x y ^ μ := by
      have h2 : |u x - u y| ≤ 2 * M := by
        calc |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM x) (hM y)
          _ = 2 * M := by ring
      have h3 : 1 ≤ r ^ (-μ) * dist x y ^ μ := by
        rw [Real.rpow_neg hr.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hr μ), one_mul]
        exact Real.rpow_le_rpow hr.le hd.le hμ0
      calc |u x - u y| ≤ 2 * M * 1 := by rw [mul_one]; exact h2
        _ ≤ 2 * M * (r ^ (-μ) * dist x y ^ μ) := by gcongr
        _ = 2 * M * r ^ (-μ) * dist x y ^ μ := by ring
    nlinarith

/-- **Local-to-global Hölder bounds** for a function supported in `B̄(x₀, 3h/4)`. -/
theorem holderOn_univ_of_local {H M h : ℝ} {x₀ : R3} (hh : 0 < h) (hμ0 : 0 ≤ μ) (hH0 : 0 ≤ H)
    (hloc : HolderOn μ H (ball x₀ h) u) (hM : ∀ y, |u y| ≤ M)
    (hs : ∀ y, y ∉ closedBall x₀ (3 / 4 * h) → u y = 0) :
    HolderOn μ (H + M * (4 / h) ^ μ) univ u := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀)
  have hsub : closedBall x₀ (3 / 4 * h) ⊆ ball x₀ h := closedBall_subset_ball (by linarith)
  have hfar : ∀ x y, y ∉ ball x₀ h → |u x| ≤ M * (4 / h) ^ μ * dist x y ^ μ := by
    intro x y hy
    by_cases hx : x ∈ closedBall x₀ (3 / 4 * h)
    · rw [mem_closedBall] at hx
      rw [mem_ball, not_lt] at hy
      have hd : h / 4 ≤ dist x y := by
        have := dist_triangle y x x₀
        rw [dist_comm y x] at this
        linarith
      have h1 : 1 ≤ (4 / h) ^ μ * dist x y ^ μ := by
        rw [← Real.mul_rpow (by positivity) dist_nonneg]
        refine Real.one_le_rpow ?_ hμ0
        rw [div_mul_eq_mul_div, le_div_iff₀ hh]
        linarith
      calc |u x| ≤ M * 1 := by rw [mul_one]; exact hM x
        _ ≤ M * ((4 / h) ^ μ * dist x y ^ μ) := by gcongr
        _ = _ := by ring
    · rw [hs x hx, abs_zero]
      have := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) μ
      positivity
  have hdμ : ∀ x y : R3, 0 ≤ dist x y ^ μ := fun x y => Real.rpow_nonneg dist_nonneg _
  have hc : 0 ≤ M * (4 / h) ^ μ := by positivity
  intro x _ y _
  by_cases hx : x ∈ ball x₀ h <;> by_cases hy : y ∈ ball x₀ h
  · have := hloc x hx y hy
    nlinarith [hdμ x y]
  · rw [hs y fun h' => hy (hsub h'), sub_zero]
    have := hfar x y hy
    nlinarith [hdμ x y]
  · rw [hs x fun h' => hx (hsub h'), zero_sub, abs_neg]
    have := hfar y x hx
    rw [dist_comm] at this
    nlinarith [hdμ x y]
  · rw [hs x fun h' => hx (hsub h'), hs y fun h' => hy (hsub h'), sub_zero, abs_zero]
    nlinarith [hdμ x y]

/-- Lipschitz bounds from bounds on the coordinate derivatives on an open convex set. -/
theorem lip_of_dd_bound {U : Set R3} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) {M1 : ℝ} (hM : ∀ y ∈ U, ∀ i, |dd i u y| ≤ M1) :
    ∀ y ∈ U, ∀ z ∈ U, |u y - u z| ≤ 3 * M1 * dist y z := by
  intro y hy z hz
  have hb : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 3 * M1 := by
    intro x hx
    rw [clm_expand (fderiv ℝ u x)]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖fderiv ℝ u x (ev i) • cproj i‖ ≤ ∑ _i : Fin 3, M1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          calc ‖fderiv ℝ u x (ev i)‖ * ‖cproj i‖ ≤ M1 * 1 :=
                mul_le_mul (hM x hx i) (norm_cproj_le i) (norm_nonneg _)
                  ((abs_nonneg _).trans (hM x hx i))
            _ = M1 := mul_one _
      _ = 3 * M1 := by simp
  have h := hUc.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => differentiableAt_of_contDiffOn hU hu hx) hb hz hy
  rw [Real.norm_eq_abs, ← dist_eq_norm] at h
  exact h

end HolderTools

/-! ### The rescaled cutoff and coordinate bridges -/

section Cutoff

/-- The fixed bump `b`, equal to `1` on `B̄(0, 1/2)` and supported in `B(0, 3/4)`. -/
noncomputable def bumpB : ContDiffBump (0 : R3) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- The rescaled cutoff `χ(y) = b((y - x₀)/h)`. -/
noncomputable def cut (x₀ : R3) (h : ℝ) (y : R3) : ℝ := bumpB (h⁻¹ • (y - x₀))

theorem contDiff_bumpB : ContDiff ℝ (⊤ : ℕ∞) (⇑bumpB) := bumpB.contDiff

theorem contDiff_cut (x₀ : R3) (h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cut x₀ h) :=
  contDiff_bumpB.comp ((contDiff_id.sub contDiff_const).const_smul h⁻¹)

theorem cut_nonneg (x₀ : R3) (h : ℝ) (y : R3) : 0 ≤ cut x₀ h y := bumpB.nonneg

theorem cut_le_one (x₀ : R3) (h : ℝ) (y : R3) : cut x₀ h y ≤ 1 := bumpB.le_one

theorem norm_smul_sub {h : ℝ} (hh : 0 < h) (x₀ y : R3) :
    ‖h⁻¹ • (y - x₀)‖ = dist y x₀ / h := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), dist_eq_norm, inv_mul_eq_div]

theorem cut_eq_one {h : ℝ} (hh : 0 < h) {x₀ y : R3} (hy : y ∈ closedBall x₀ (h / 2)) :
    cut x₀ h y = 1 := by
  refine bumpB.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul_sub hh, div_le_iff₀ hh]
  rw [mem_closedBall] at hy
  show dist y x₀ ≤ 1 / 2 * h
  linarith

theorem cut_eq_zero {h : ℝ} (hh : 0 < h) {x₀ y : R3} (hy : y ∉ ball x₀ (3 / 4 * h)) :
    cut x₀ h y = 0 := by
  have hns : h⁻¹ • (y - x₀) ∉ Function.support (⇑bumpB) := by
    rw [bumpB.support_eq, mem_ball, dist_zero_right, norm_smul_sub hh, div_lt_iff₀ hh]
    rw [mem_ball, not_lt] at hy
    show ¬ dist y x₀ < 3 / 4 * h
    linarith
  exact Function.notMem_support.1 hns

theorem support_cut_subset {h : ℝ} (hh : 0 < h) (x₀ : R3) :
    Function.support (cut x₀ h) ⊆ ball x₀ (3 / 4 * h) := fun y hy => by
  by_contra h'
  exact hy (cut_eq_zero hh h')

theorem tsupport_cut_subset {h : ℝ} (hh : 0 < h) (x₀ : R3) :
    tsupport (cut x₀ h) ⊆ closedBall x₀ (3 / 4 * h) :=
  (closure_mono (support_cut_subset hh x₀)).trans closure_ball_subset_closedBall

theorem tsupport_cut_subset_ball {h : ℝ} (hh : 0 < h) (x₀ : R3) :
    tsupport (cut x₀ h) ⊆ ball x₀ h :=
  (tsupport_cut_subset hh x₀).trans (closedBall_subset_ball (by linarith))

theorem hasCompactSupport_cut {h : ℝ} (hh : 0 < h) (x₀ : R3) : HasCompactSupport (cut x₀ h) :=
  (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_cut_subset hh x₀)

theorem cut_eventually_one {h : ℝ} (hh : 0 < h) {x₀ y : R3} (hy : y ∈ ball x₀ (h / 2)) :
    cut x₀ h =ᶠ[𝓝 y] fun _ => 1 :=
  eventually_of_mem (isOpen_ball.mem_nhds hy) fun _ hz => cut_eq_one hh (ball_subset_closedBall hz)

theorem dd_rescale {g : R3 → ℝ} (hg : Differentiable ℝ g) (x₀ : R3) (h c : ℝ) (i : Fin 3) :
    dd i (fun y => c * g (h⁻¹ • (y - x₀))) = fun y => c * h⁻¹ * dd i g (h⁻¹ • (y - x₀)) := by
  funext y
  have hL : HasFDerivAt (fun y : R3 => h⁻¹ • (y - x₀)) (h⁻¹ • ContinuousLinearMap.id ℝ R3) y :=
    ((hasFDerivAt_id y).sub_const x₀).const_smul h⁻¹
  have hc : HasFDerivAt (fun y => c * g (h⁻¹ • (y - x₀)))
      (c • (fderiv ℝ g (h⁻¹ • (y - x₀))).comp (h⁻¹ • ContinuousLinearMap.id ℝ R3)) y :=
    ((hg (h⁻¹ • (y - x₀))).hasFDerivAt.comp y hL).const_mul c
  unfold dd
  rw [hc.fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, map_smul,
    smul_eq_mul, ContinuousLinearMap.id_apply]
  ring

/-- `∂_l χ(y) = h^{-|l|} (∂_l b)((y - x₀)/h)`. -/
theorem ddl_cut (x₀ : R3) (h : ℝ) : ∀ l : List (Fin 3),
    ddl l (cut x₀ h) = fun y => (h⁻¹) ^ l.length * ddl l (⇑bumpB) (h⁻¹ • (y - x₀))
  | [] => by funext y; simp [cut]
  | i :: l => by
    rw [ddl_cons, ddl_cut x₀ h l,
      dd_rescale ((contDiff_ddl contDiff_bumpB l).differentiable (by simp))]
    funext y
    simp only [List.length_cons, pow_succ, ddl_cons]

theorem norm_ev (i : Fin 3) : ‖ev i‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i

/-- Uniform bounds on the derivatives of order at most three of the fixed bump. -/
theorem exists_bumpB_bound : ∃ K : ℝ, 1 ≤ K ∧
    ∀ l : List (Fin 3), l.length ≤ 3 → ∀ y, |ddl l (⇑bumpB) y| ≤ K := by
  have hb : ∀ n : ℕ, ∃ K, ∀ y, ‖iteratedFDeriv ℝ n (⇑bumpB) y‖ ≤ K := fun n =>
    (contDiff_bumpB.continuous_iteratedFDeriv (m := n) (by simp)).bounded_above_of_compact_support
      (bumpB.hasCompactSupport.iteratedFDeriv n)
  choose Kn hKn using hb
  refine ⟨max (max (Kn 0) (Kn 1)) (max (Kn 2) (Kn 3)) ⊔ 1, le_sup_right, fun l hl y => ?_⟩
  have hlist : l = List.ofFn (fun k : Fin l.length => l.get k) := (List.ofFn_get l).symm
  have hd : ddl l (⇑bumpB) y = iteratedFDeriv ℝ l.length (⇑bumpB) y (fun k => ev (l.get k)) := by
    rw [iteratedFDeriv_ev_eq_ddl contDiff_bumpB, ← hlist]
  rw [hd]
  have h1 : |iteratedFDeriv ℝ l.length (⇑bumpB) y (fun k => ev (l.get k))| ≤ Kn l.length := by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ l.length (⇑bumpB) y).le_opNorm _).trans ?_
    simp only [norm_ev, Finset.prod_const_one, mul_one]
    exact hKn _ y
  have hK : ∀ n ≤ 3, Kn n ≤ max (max (Kn 0) (Kn 1)) (max (Kn 2) (Kn 3)) := by
    intro n hn
    interval_cases n <;> simp
  exact h1.trans (le_sup_of_le_left (hK _ hl))

/-- The integral `I_b = ∫ b > 0`. -/
noncomputable def Ib : ℝ := ∫ y, bumpB y

theorem Ib_pos : 0 < Ib := bumpB.integral_pos

theorem integral_cut {h : ℝ} (hh : 0 < h) (x₀ : R3) : ∫ y, cut x₀ h y = h ^ 3 * Ib := by
  unfold cut Ib
  rw [integral_sub_right_eq_self (fun y => bumpB (h⁻¹ • y)) x₀,
    Measure.integral_comp_inv_smul (μ := volume) (fun y : R3 => bumpB y) h, finrank_R3,
    smul_eq_mul, abs_of_pos (by positivity)]

/-- `Δ g = lapl g` for `C²` functions. -/
theorem laplacian_eq_lapl {g : R3 → ℝ} {x : R3} (hg : ContDiffAt ℝ 2 g x) : Δ g x = lapl g x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 3) ℝ)]
  unfold lapl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, dd_dd_eq hg]
  simp [ev]

/-- **Polarization**: `∂ᵢ∂ⱼ g = (∂²_{eᵢ+eⱼ} g - ∂²_{eᵢ-eⱼ} g)/4`. -/
theorem dd_dd_polar {g : R3 → ℝ} {x : R3} (hg : ContDiffAt ℝ 2 g x) (i j : Fin 3) :
    dd i (dd j g) x = (d2 (ev i + ev j) g x - d2 (ev i - ev j) g x) / 4 := by
  unfold d2
  rw [dd_dd_eq hg, dir_dir_eq hg, dir_dir_eq hg]
  have hs := hg.isSymmSndFDerivAt (by simp) (ev i) (ev j)
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [hs]
  ring

theorem norm_ev_add_sq_le (i j : Fin 3) : ‖ev i + ev j‖ ^ 2 ≤ 4 := by
  have h := norm_add_le (ev i) (ev j)
  rw [norm_ev, norm_ev] at h
  nlinarith [norm_nonneg (ev i + ev j)]

theorem norm_ev_sub_sq_le (i j : Fin 3) : ‖ev i - ev j‖ ^ 2 ≤ 4 := by
  have h := norm_sub_le (ev i) (ev j)
  rw [norm_ev, norm_ev] at h
  nlinarith [norm_nonneg (ev i - ev j)]

end Cutoff

/-! ### Subtracting the affine Taylor polynomial -/

section Affine

variable {w : R3 → ℝ} {x₀ : R3} {h : ℝ}

/-- `g = w - (w(x₀) + Dw(x₀)(· - x₀))`. -/
noncomputable def gsub (w : R3 → ℝ) (x₀ : R3) (y : R3) : ℝ := w y - (w x₀ + fderiv ℝ w x₀ (y - x₀))

theorem contDiff_affine (w : R3 → ℝ) (x₀ : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => w x₀ + fderiv ℝ w x₀ (y - x₀)) :=
  contDiff_const.add ((fderiv ℝ w x₀).contDiff.comp (contDiff_id.sub contDiff_const))

theorem contDiffOn_gsub (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gsub w x₀) (ball x₀ h) :=
  hw.sub (contDiff_affine w x₀).contDiffOn

theorem hasFDerivAt_affine (w : R3 → ℝ) (x₀ y : R3) :
    HasFDerivAt (fun y => w x₀ + fderiv ℝ w x₀ (y - x₀)) (fderiv ℝ w x₀) y := by
  have h := ((fderiv ℝ w x₀).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).const_add (w x₀)
  refine h.congr_fderiv ?_
  ext v; simp

theorem dd_gsub (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h)) {y : R3} (hy : y ∈ ball x₀ h)
    (i : Fin 3) : dd i (gsub w x₀) y = dd i w y - dd i w x₀ := by
  have hwd := differentiableAt_of_contDiffOn isOpen_ball hw hy
  have h : HasFDerivAt (gsub w x₀) (fderiv ℝ w y - fderiv ℝ w x₀) y :=
    hwd.hasFDerivAt.sub (hasFDerivAt_affine w x₀ y)
  unfold dd
  rw [h.fderiv]
  simp

theorem ddl_two_gsub (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h)) (i j : Fin 3) :
    EqOn (dd i (dd j (gsub w x₀))) (dd i (dd j w)) (ball x₀ h) := by
  intro y hy
  have heq : EqOn (dd j (gsub w x₀)) (fun z => dd j w z - dd j w x₀) (ball x₀ h) :=
    fun z hz => dd_gsub hw hz j
  rw [dd_eqOn isOpen_ball heq i hy]
  unfold dd
  rw [fderiv_sub_const]

theorem lapl_gsub (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h)) :
    EqOn (lapl (gsub w x₀)) (lapl w) (ball x₀ h) := fun y hy => by
  unfold lapl
  exact Finset.sum_congr rfl fun i _ => ddl_two_gsub hw i i hy

theorem gsub_center : gsub w x₀ x₀ = 0 := by simp [gsub]

variable {μ A : ℝ}

theorem abs_dd_gsub_le (hh : 0 < h) (hμ : 0 ≤ μ) (hA0 : 0 ≤ A)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h))
    (hA : ∀ i, HolderOn μ A (ball x₀ h) (dd i w)) {y : R3} (hy : y ∈ ball x₀ h) (i : Fin 3) :
    |dd i (gsub w x₀) y| ≤ A * h ^ μ := by
  rw [dd_gsub hw hy]
  refine (hA i y hy x₀ (mem_ball_self hh)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.1 hy).le hμ) hA0

theorem holderOn_dd_gsub (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h))
    (hA : ∀ i, HolderOn μ A (ball x₀ h) (dd i w)) (i : Fin 3) :
    HolderOn μ A (ball x₀ h) (dd i (gsub w x₀)) := fun y hy z hz => by
  rw [dd_gsub hw hy, dd_gsub hw hz]
  simpa using hA i y hy z hz

theorem lip_gsub (hh : 0 < h) (hμ : 0 ≤ μ) (hA0 : 0 ≤ A) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h))
    (hA : ∀ i, HolderOn μ A (ball x₀ h) (dd i w)) :
    ∀ y ∈ ball x₀ h, ∀ z ∈ ball x₀ h, |gsub w x₀ y - gsub w x₀ z| ≤ 3 * (A * h ^ μ) * dist y z :=
  lip_of_dd_bound isOpen_ball (convex_ball x₀ h) (contDiffOn_gsub hw)
    fun _ hy i => abs_dd_gsub_le hh hμ hA0 hw hA hy i

theorem abs_gsub_le (hh : 0 < h) (hμ : 0 ≤ μ) (hA0 : 0 ≤ A) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h))
    (hA : ∀ i, HolderOn μ A (ball x₀ h) (dd i w)) {y : R3} (hy : y ∈ ball x₀ h) :
    |gsub w x₀ y| ≤ 3 * A * h ^ μ * h := by
  have h1 := lip_gsub hh hμ hA0 hw hA y hy x₀ (mem_ball_self hh)
  rw [gsub_center, sub_zero] at h1
  refine h1.trans ?_
  have := Real.rpow_nonneg hh.le μ
  calc 3 * (A * h ^ μ) * dist y x₀ ≤ 3 * (A * h ^ μ) * h := by
        gcongr; exact (mem_ball.1 hy).le
    _ = 3 * A * h ^ μ * h := by ring

theorem rpow_one_sub_eq {h : ℝ} (hh : 0 < h) (μ : ℝ) : h ^ (1 - μ) = h * h ^ (-μ) := by
  rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_one]

theorem rpow_mul_rpow_neg {h : ℝ} (hh : 0 < h) (μ : ℝ) : h ^ μ * h ^ (-μ) = 1 := by
  rw [← Real.rpow_add hh]; simp

theorem holderOn_gsub (hh : 0 < h) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hA0 : 0 ≤ A)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h)) (hA : ∀ i, HolderOn μ A (ball x₀ h) (dd i w)) :
    HolderOn μ (6 * A * h) (ball x₀ h) (gsub w x₀) := by
  have hD : ∀ y ∈ ball x₀ h, ∀ z ∈ ball x₀ h, dist y z ≤ 2 * h := fun y hy z hz => by
    have := dist_triangle y x₀ z
    rw [mem_ball] at hy hz
    rw [dist_comm x₀ z] at this
    linarith
  have h1 := holderOn_of_lipschitz (μ := μ) (by positivity) hμ1 hD (lip_gsub hh hμ0 hA0 hw hA)
  refine h1.weaken subset_rfl ?_
  have h2 : (2 * h) ^ (1 - μ) ≤ 2 * h ^ (1 - μ) := by
    rw [Real.mul_rpow (by norm_num) hh.le]
    gcongr
    calc (2 : ℝ) ^ (1 - μ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h3 : h ^ μ * h ^ (1 - μ) = h := by rw [← Real.rpow_add hh]; simp
  calc 3 * (A * h ^ μ) * (2 * h) ^ (1 - μ) ≤ 3 * (A * h ^ μ) * (2 * h ^ (1 - μ)) := by
        gcongr
    _ = 6 * A * (h ^ μ * h ^ (1 - μ)) := by ring
    _ = 6 * A * h := by rw [h3]

end Affine

/-! ### Bounds for the rescaled cutoff -/

section CutoffBounds

variable {K h : ℝ} {x₀ : R3}

theorem abs_ddl_cut_le (hK : ∀ l : List (Fin 3), l.length ≤ 3 → ∀ y, |ddl l (⇑bumpB) y| ≤ K)
    (hh : 0 < h) {l : List (Fin 3)} (hl : l.length ≤ 3) (y : R3) :
    |ddl l (cut x₀ h) y| ≤ K * (h⁻¹) ^ l.length := by
  rw [ddl_cut, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (hK l hl _) (by positivity)

theorem abs_lapl_cut_le (hK : ∀ l : List (Fin 3), l.length ≤ 3 → ∀ y, |ddl l (⇑bumpB) y| ≤ K)
    (hh : 0 < h) (y : R3) : |lapl (cut x₀ h) y| ≤ 3 * K * (h⁻¹) ^ 2 := by
  unfold lapl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |dd i (dd i (cut x₀ h)) y| ≤ ∑ _i : Fin 3, K * (h⁻¹) ^ 2 :=
        Finset.sum_le_sum fun i _ => abs_ddl_cut_le hK hh (l := [i, i]) (by simp) y
    _ = 3 * K * (h⁻¹) ^ 2 := by simp; ring

/-- Global Hölder bounds for the derivatives of order at most two of the cutoff. -/
theorem holderOn_ddl_cut {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hK : ∀ l : List (Fin 3), l.length ≤ 3 → ∀ y, |ddl l (⇑bumpB) y| ≤ K) (hK0 : 0 ≤ K)
    (hh : 0 < h) {l : List (Fin 3)} (hl : l.length ≤ 2) :
    HolderOn μ (5 * K * (h⁻¹) ^ l.length * h ^ (-μ)) univ (ddl l (cut x₀ h)) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (ddl l (cut x₀ h)) := contDiff_ddl (contDiff_cut x₀ h) l
  have hlip := lip_of_dd_bound isOpen_univ convex_univ hu.contDiffOn (M1 := K * (h⁻¹) ^ (l.length + 1))
    (fun y _ i => by
      have := abs_ddl_cut_le (x₀ := x₀) hK hh (l := i :: l) (by simp; omega) y
      simpa using this)
  have h1 := holderOn_univ_of_bound_lip (u := ddl l (cut x₀ h)) hμ0 hμ1 (by positivity) hh
    (M := K * (h⁻¹) ^ l.length) (L := 3 * (K * (h⁻¹) ^ (l.length + 1)))
    (fun y => abs_ddl_cut_le hK hh (by omega) y) (fun y z => hlip y (mem_univ _) z (mem_univ _))
  refine h1.weaken subset_rfl (le_of_eq ?_)
  rw [rpow_one_sub_eq hh, pow_succ]
  field_simp
  ring

theorem holderOn_lapl_cut {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hK : ∀ l : List (Fin 3), l.length ≤ 3 → ∀ y, |ddl l (⇑bumpB) y| ≤ K) (hK0 : 0 ≤ K)
    (hh : 0 < h) : HolderOn μ (15 * K * (h⁻¹) ^ 2 * h ^ (-μ)) univ (lapl (cut x₀ h)) := by
  have hi : ∀ i : Fin 3, HolderOn μ (5 * K * (h⁻¹) ^ 2 * h ^ (-μ)) univ (dd i (dd i (cut x₀ h))) :=
    fun i => by
      have := holderOn_ddl_cut (x₀ := x₀) hμ0 hμ1 hK hK0 hh (l := [i, i]) (by simp)
      simpa using this
  have h3 := ((hi 0).add (hi 1)).add (hi 2)
  have e : lapl (cut x₀ h) = fun y => dd 0 (dd 0 (cut x₀ h)) y + dd 1 (dd 1 (cut x₀ h)) y +
      dd 2 (dd 2 (cut x₀ h)) y := funext (lapl_eq_three _)
  rw [e]
  refine h3.weaken subset_rfl (le_of_eq ?_)
  ring

end CutoffBounds

/-! ### The Laplacian at the centre -/

section Center

variable {μ K A B h : ℝ} {w : R3 → ℝ} {x₀ : R3}

theorem continuousOn_lapl {U : Set R3} (hU : IsOpen U) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) :
    ContinuousOn (lapl w) U := by
  have e : lapl w = fun y => dd 0 (dd 0 w) y + dd 1 (dd 1 w) y + dd 2 (dd 2 w) y :=
    funext (lapl_eq_three w)
  rw [e]
  exact (((contDiffOn_ddl hU hw [0, 0]).continuousOn.add
    (contDiffOn_ddl hU hw [1, 1]).continuousOn).add (contDiffOn_ddl hU hw [2, 2]).continuousOn)

/-- **The Laplacian at the centre** (test-function average): with `χ` the cutoff at scale `h`,
`|Δw(x₀)| ≤ 9 K |B₁| / I_b · A h^{μ-1} + B h^μ`. -/
theorem abs_lapl_center_le (hμ0 : 0 ≤ μ)
    (hK : ∀ l : List (Fin 3), l.length ≤ 3 → ∀ y, |ddl l (⇑bumpB) y| ≤ K) (hK0 : 0 ≤ K)
    (hh : 0 < h) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h))
    (hA : ∀ i, HolderOn μ A (ball x₀ h) (dd i w)) (hB : HolderOn μ B (ball x₀ h) (lapl w)) :
    |lapl w x₀| ≤ 9 * K * V1 / Ib * (A * h ^ μ / h) + B * h ^ μ := by
  set χ := cut x₀ h with hχdef
  have hχ := contDiff_cut x₀ h
  have hχc := hasCompactSupport_cut hh x₀
  have hsub := tsupport_cut_subset_ball hh x₀
  have hU : IsOpen (ball x₀ h) := isOpen_ball
  have hg := contDiffOn_gsub (x₀ := x₀) hw
  have hIb := Ib_pos
  have hV := V1_nonneg
  have hhμ := Real.rpow_nonneg hh.le μ
  -- Green's identity
  have green := integral_laplacian_smul_eq (O := ball x₀ h) hU (hχ.of_le (by simp)) hχc hsub
    (hg.of_le (by simp)) (μ := volume)
  have hout : ∀ y, y ∉ ball x₀ h → χ y = 0 := fun y hy =>
    cut_eq_zero hh fun h' => hy (ball_subset_ball (by linarith) h')
  have e1 : ∀ y, χ y • Δ (gsub w x₀) y = χ y * lapl w y := by
    intro y
    by_cases hy : y ∈ ball x₀ h
    · rw [laplacian_eq_lapl ((contDiffAt_of_contDiffOn hU hg hy).of_le (by simp)),
        lapl_gsub hw hy, smul_eq_mul]
    · rw [hout y hy, zero_smul, zero_mul]
  have e2 : ∀ y, Δ χ y • gsub w x₀ y = lapl χ y * gsub w x₀ y := fun y => by
    rw [laplacian_eq_lapl (hχ.contDiffAt.of_le (by simp)), smul_eq_mul]
  have green' : ∫ y, lapl χ y * gsub w x₀ y = ∫ y, χ y * lapl w y := by
    rw [show (fun y => lapl χ y * gsub w x₀ y) = fun y => Δ χ y • gsub w x₀ y from
      funext fun y => (e2 y).symm, show (fun y => χ y * lapl w y) =
        fun y => χ y • Δ (gsub w x₀) y from funext fun y => (e1 y).symm]
    exact green
  -- bound on `∫ Δχ g`
  have hM : ∀ y, |lapl χ y * gsub w x₀ y| ≤ 9 * K * A * h ^ μ * h⁻¹ := by
    intro y
    by_cases hy : y ∈ ball x₀ h
    · rw [abs_mul]
      have h1 := abs_lapl_cut_le (x₀ := x₀) hK hh y
      have h2 := abs_gsub_le hh hμ0 hA0 hw hA hy
      calc |lapl χ y| * |gsub w x₀ y| ≤ (3 * K * (h⁻¹) ^ 2) * (3 * A * h ^ μ * h) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 9 * K * A * h ^ μ * h⁻¹ := by field_simp; ring
    · have hlz : lapl χ y = 0 := by
        unfold lapl
        refine Finset.sum_eq_zero fun i _ => dd_dd_eq_zero_of_notMem_tsupport ?_ i i
        exact fun h' => hy (hsub h')
      rw [hlz, zero_mul, abs_zero]; positivity
  have hsupp : ∀ y, y ∉ closedBall x₀ h → lapl χ y * gsub w x₀ y = 0 := by
    intro y hy
    have hy' : y ∉ ball x₀ h := fun h' => hy (ball_subset_closedBall h')
    have hlz : lapl χ y = 0 := by
      unfold lapl
      exact Finset.sum_eq_zero fun i _ => dd_dd_eq_zero_of_notMem_tsupport (fun h' => hy' (hsub h')) i i
    rw [hlz, zero_mul]
  have hint1 := integral_abs_le_of_supp hh.le hM hsupp
  have hI1 : |∫ y, χ y * lapl w y| ≤ 9 * K * A * h ^ μ * h⁻¹ * (h ^ 3 * V1) := by
    rw [← green']
    exact (abs_integral_le_integral_abs).trans hint1
  -- the average of `Δw(x₀) - Δw`
  have hcont : Continuous fun y => χ y * lapl w y := by
    have := continuous_smul_of_tsupport hU hχ.continuous hsub (continuousOn_lapl hU hw)
    simpa only [smul_eq_mul] using this
  have hintχl : Integrable fun y => χ y * lapl w y :=
    hcont.integrable_of_hasCompactSupport (hχc.mul_right)
  have hintχ : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have hdiff : ∫ y, χ y * (lapl w x₀ - lapl w y) = lapl w x₀ * (h ^ 3 * Ib) -
      ∫ y, χ y * lapl w y := by
    have e : (fun y => χ y * (lapl w x₀ - lapl w y)) = fun y => χ y * lapl w x₀ - χ y * lapl w y := by
      funext y; ring
    rw [e, integral_sub (hintχ.mul_const _) hintχl, integral_mul_const, integral_cut hh]
    ring
  have hbd : |∫ y, χ y * (lapl w x₀ - lapl w y)| ≤ B * h ^ μ * (h ^ 3 * Ib) := by
    have hpt : ∀ y, |χ y * (lapl w x₀ - lapl w y)| ≤ χ y * (B * h ^ μ) := by
      intro y
      by_cases hy : y ∈ ball x₀ h
      · rw [abs_mul, abs_of_nonneg (cut_nonneg _ _ _)]
        refine mul_le_mul_of_nonneg_left ?_ (cut_nonneg _ _ _)
        refine (hB x₀ (mem_ball_self hh) y hy).trans ?_
        rw [dist_comm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.1 hy).le hμ0) hB0
      · rw [hout y hy]; simp
    calc |∫ y, χ y * (lapl w x₀ - lapl w y)| ≤ ∫ y, |χ y * (lapl w x₀ - lapl w y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, χ y * (B * h ^ μ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
            (hintχ.mul_const _) (Eventually.of_forall hpt)
      _ = B * h ^ μ * (h ^ 3 * Ib) := by rw [integral_mul_const, integral_cut hh]; ring
  rw [hdiff] at hbd
  have hpos : 0 < h ^ 3 * Ib := by positivity
  have key : |lapl w x₀| * (h ^ 3 * Ib) ≤
      B * h ^ μ * (h ^ 3 * Ib) + 9 * K * A * h ^ μ * h⁻¹ * (h ^ 3 * V1) := by
    rw [← abs_of_pos hpos, ← abs_mul]
    calc |lapl w x₀ * (h ^ 3 * Ib)| ≤ |lapl w x₀ * (h ^ 3 * Ib) - ∫ y, χ y * lapl w y| +
          |∫ y, χ y * lapl w y| := by
          have := abs_sub_abs_le_abs_sub (lapl w x₀ * (h ^ 3 * Ib)) (∫ y, χ y * lapl w y)
          linarith [abs_nonneg (∫ y, χ y * lapl w y)]
      _ ≤ _ := add_le_add (by rw [abs_of_pos hpos]; exact hbd) hI1
  have e : B * h ^ μ * (h ^ 3 * Ib) + 9 * K * A * h ^ μ * h⁻¹ * (h ^ 3 * V1) =
      (9 * K * V1 / Ib * (A * h ^ μ / h) + B * h ^ μ) * (h ^ 3 * Ib) := by
    field_simp
    ring
  rw [e] at key
  exact le_of_mul_le_mul_right key hpos

end Center

/-! ### The interior Schauder estimate -/

section Interior

theorem HolderOn.congr {μ H : ℝ} {S : Set R3} {u v : R3 → ℝ} (h : HolderOn μ H S u)
    (heq : EqOn u v S) : HolderOn μ H S v := fun x hx y hy => by
  rw [← heq hx, ← heq hy]; exact h x hx y hy

theorem ddl_zero' : ∀ l : List (Fin 3), ddl l (fun _ : R3 => (0 : ℝ)) = fun _ => 0
  | [] => rfl
  | a :: l => by
    rw [ddl_cons, ddl_zero' l]
    funext y
    simp [dd]

/-- The product rule for the Laplacian on an open set. -/
theorem lapl_mul_on {U : Set R3} (hU : IsOpen U) {f g : R3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    EqOn (lapl (fun y => f y * g y))
      (fun y => f y * lapl g y + 2 * ∑ i, dd i f y * dd i g y + g y * lapl f y) U := by
  intro y hy
  have hi : ∀ i : Fin 3, dd i (dd i (fun y => f y * g y)) y =
      dd i (dd i f) y * g y + 2 * (dd i f y * dd i g y) + f y * dd i (dd i g) y := by
    intro i
    have := ddl_mul_on hU hf hg [i, i] hy
    simp only [ddl_cons, ddl_nil] at this
    rw [this]
    simp [splits]
    ring
  unfold lapl
  simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

variable {x₀ : R3} {h : ℝ}

theorem contDiff_cut_mul (hh : 0 < h) {g : R3 → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (ball x₀ h)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => cut x₀ h y * g y) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ ball x₀ h
  · exact (contDiff_cut x₀ h).contDiffAt.mul (hg.contDiffAt (isOpen_ball.mem_nhds hy))
  · have hy' : y ∉ tsupport (cut x₀ h) := fun h' => hy (tsupport_cut_subset_ball hh x₀ h')
    have hev : cut x₀ h =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy'
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    simp [hz]

theorem hasCompactSupport_cut_mul (hh : 0 < h) (g : R3 → ℝ) :
    HasCompactSupport (fun y => cut x₀ h y * g y) :=
  (hasCompactSupport_cut hh x₀).mul_right

theorem ddl_cut_mul_eq_zero (hh : 0 < h) (g : R3 → ℝ) (l : List (Fin 3)) {y : R3}
    (hy : y ∉ closedBall x₀ (3 / 4 * h)) : ddl l (fun y => cut x₀ h y * g y) y = 0 := by
  have hO : IsOpen (closedBall x₀ (3 / 4 * h))ᶜ := isClosed_closedBall.isOpen_compl
  have heq : EqOn (fun y => cut x₀ h y * g y) (fun _ => 0) (closedBall x₀ (3 / 4 * h))ᶜ := by
    intro z hz
    simp only
    rw [cut_eq_zero hh fun h' => hz (ball_subset_closedBall h'), zero_mul]
  rw [ddl_eqOn hO heq l hy, ddl_zero']

theorem lapl_cut_mul_eq_zero (hh : 0 < h) (g : R3 → ℝ) {y : R3}
    (hy : y ∉ closedBall x₀ (3 / 4 * h)) : lapl (fun y => cut x₀ h y * g y) y = 0 := by
  unfold lapl
  refine Finset.sum_eq_zero fun i _ => ?_
  have := ddl_cut_mul_eq_zero hh g [i, i] hy
  simpa using this

variable {μ K A B : ℝ} {w : R3 → ℝ}

/-- **Bounds for the Laplacian of the cut-off function** `χ (w - P)`: global Hölder and sup bounds
of order `Q = A/h + B`, and support in `B̄(x₀, 3h/4)`. -/
theorem lapl_cutoff_bounds (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hK : ∀ l : List (Fin 3), l.length ≤ 3 → ∀ y, |ddl l (⇑bumpB) y| ≤ K) (hK1 : 1 ≤ K)
    (hh : 0 < h) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h))
    (hA : ∀ i, HolderOn μ A (ball x₀ h) (dd i w)) (hB : HolderOn μ B (ball x₀ h) (lapl w)) :
    HolderOn μ ((1 + 5 * K * (9 * K * V1 / Ib + 2) + 99 * K +
        4 * ((9 * K * V1 / Ib + 2) + 15 * K)) * (A / h + B)) univ
        (lapl (fun y => cut x₀ h y * gsub w x₀ y)) ∧
      (∀ y, |lapl (fun y => cut x₀ h y * gsub w x₀ y) y| ≤
        ((9 * K * V1 / Ib + 2) + 15 * K) * h ^ μ * (A / h + B)) ∧
      ∀ y, y ∉ closedBall x₀ (3 / 4 * h) → lapl (fun y => cut x₀ h y * gsub w x₀ y) y = 0 := by
  set c₁ := 9 * K * V1 / Ib + 2 with hc₁def
  set Q := A / h + B with hQdef
  have hK0 : 0 ≤ K := by linarith
  have hIb := Ib_pos
  have hV := V1_nonneg
  have hc₁ : 0 ≤ c₁ := by positivity
  have hhμ : 0 < h ^ μ := Real.rpow_pos_of_pos hh μ
  have hhμ' : 0 < h ^ (-μ) := Real.rpow_pos_of_pos hh _
  have hμμ : h ^ μ * h ^ (-μ) = 1 := rpow_mul_rpow_neg hh μ
  have hAh : 0 ≤ A / h := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hAQ : A / h ≤ Q := le_add_of_nonneg_right hB0
  have hBQ : B ≤ Q := le_add_of_nonneg_left hAh
  set χ := cut x₀ h with hχ
  set g := gsub w x₀ with hgdef
  have hU : IsOpen (ball x₀ h) := isOpen_ball
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (ball x₀ h) := contDiffOn_gsub hw
  have hχs : ContDiffOn ℝ (⊤ : ℕ∞) χ (ball x₀ h) := (contDiff_cut x₀ h).contDiffOn
  -- sup of `Δw` on the ball
  have hcen := abs_lapl_center_le hμ0.le hK hK0 hh hA0 hB0 hw hA hB
  set LΔ := 9 * K * V1 / Ib * (A * h ^ μ / h) + B * h ^ μ + B * h ^ μ with hLΔ
  have hLw : ∀ y ∈ ball x₀ h, |lapl w y| ≤ LΔ := by
    intro y hy
    have h1 := hB y hy x₀ (mem_ball_self hh)
    have h2 : B * dist y x₀ ^ μ ≤ B * h ^ μ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.1 hy).le hμ0.le) hB0
    have := abs_sub_abs_le_abs_sub (lapl w y) (lapl w x₀)
    rw [hLΔ]; linarith
  have hLΔQ : LΔ ≤ c₁ * h ^ μ * Q := by
    have e : LΔ = h ^ μ * (9 * K * V1 / Ib * (A / h) + 2 * B) := by rw [hLΔ]; ring
    rw [e]
    have h1 : 9 * K * V1 / Ib * (A / h) ≤ 9 * K * V1 / Ib * Q :=
      mul_le_mul_of_nonneg_left hAQ (by positivity)
    have h2 : 9 * K * V1 / Ib * (A / h) + 2 * B ≤ c₁ * Q := by rw [hc₁def]; nlinarith
    calc h ^ μ * (9 * K * V1 / Ib * (A / h) + 2 * B) ≤ h ^ μ * (c₁ * Q) :=
          mul_le_mul_of_nonneg_left h2 hhμ.le
      _ = c₁ * h ^ μ * Q := by ring
  -- Hölder and sup data for the pieces
  have hχH : HolderOn μ (5 * K * h ^ (-μ)) (ball x₀ h) χ := by
    have := holderOn_ddl_cut (x₀ := x₀) hμ0.le hμ1.le hK hK0 hh (l := []) (by simp)
    refine (this.weaken (subset_univ _) (le_of_eq ?_)).congr fun _ _ => rfl
    simp
  have hdχH : ∀ i, HolderOn μ (5 * K * h⁻¹ * h ^ (-μ)) (ball x₀ h) (dd i χ) := by
    intro i
    have := holderOn_ddl_cut (x₀ := x₀) hμ0.le hμ1.le hK hK0 hh (l := [i]) (by simp)
    refine (this.weaken (subset_univ _) (le_of_eq ?_)).congr fun _ _ => rfl
    simp
  have hdχM : ∀ i y, |dd i χ y| ≤ K * h⁻¹ := by
    intro i y
    have := abs_ddl_cut_le (x₀ := x₀) hK hh (l := [i]) (by simp) y
    simpa using this
  have hT1 : HolderOn μ (B + 5 * K * h ^ (-μ) * LΔ) (ball x₀ h) (fun y => χ y * lapl g y) := by
    have := HolderOn.mul (Mu := 1) (Mv := LΔ) hχH (hB.congr fun y hy => (lapl_gsub hw hy).symm)
      (fun y _ => by rw [abs_of_nonneg (cut_nonneg _ _ _)]; exact cut_le_one _ _ _)
      (fun y hy => by rw [lapl_gsub hw hy]; exact hLw y hy)
    exact this.weaken subset_rfl (le_of_eq (by ring))
  have hT2 : ∀ i : Fin 3, HolderOn μ (6 * K * (A / h)) (ball x₀ h)
      (fun y => dd i χ y * dd i g y) := by
    intro i
    have := HolderOn.mul (hdχH i) (holderOn_dd_gsub hw hA i) (Mu := K * h⁻¹) (Mv := A * h ^ μ)
      (fun y _ => hdχM i y) (fun y hy => abs_dd_gsub_le hh hμ0.le hA0 hw hA hy i)
    refine this.weaken subset_rfl (le_of_eq ?_)
    have e : K * h⁻¹ * A + 5 * K * h⁻¹ * h ^ (-μ) * (A * h ^ μ) =
        K * h⁻¹ * A + 5 * K * h⁻¹ * A * (h ^ μ * h ^ (-μ)) := by ring
    rw [e, hμμ]
    field_simp
    ring
  have hT3 : HolderOn μ (63 * K * (A / h)) (ball x₀ h) (fun y => g y * lapl χ y) := by
    have := HolderOn.mul (holderOn_gsub hh hμ0.le hμ1.le hA0 hw hA)
      ((holderOn_lapl_cut (x₀ := x₀) hμ0.le hμ1.le hK hK0 hh).weaken (subset_univ _) le_rfl)
      (fun y hy => abs_gsub_le hh hμ0.le hA0 hw hA hy) (fun y _ => abs_lapl_cut_le hK hh y)
    refine this.weaken subset_rfl (le_of_eq ?_)
    have e : 3 * A * h ^ μ * h * (15 * K * h⁻¹ ^ 2 * h ^ (-μ)) + 6 * A * h * (3 * K * h⁻¹ ^ 2) =
        45 * K * A * h * h⁻¹ ^ 2 * (h ^ μ * h ^ (-μ)) + 18 * K * A * h * h⁻¹ ^ 2 := by ring
    rw [e, hμμ]
    field_simp
    ring
  have hT2s := ((hT2 0).add (hT2 1)).add (hT2 2)
  have hloc := (hT1.add (hT2s.const_mul 2)).add hT3
  set F := lapl (fun y => χ y * g y) with hF
  have heqF : EqOn (fun y => χ y * lapl g y + 2 * (dd 0 χ y * dd 0 g y + dd 1 χ y * dd 1 g y +
      dd 2 χ y * dd 2 g y) + g y * lapl χ y) F (ball x₀ h) := by
    intro y hy
    rw [hF, lapl_mul_on hU hχs hg hy]
    simp only [Fin.sum_univ_three]
  have hlocF := hloc.congr heqF
  set Hloc := B + 5 * K * h ^ (-μ) * LΔ + |(2 : ℝ)| * (6 * K * (A / h) + 6 * K * (A / h) +
    6 * K * (A / h)) + 63 * K * (A / h) with hHloc
  have hHloc0 : 0 ≤ Hloc := by rw [hHloc]; positivity
  have hHlocQ : Hloc ≤ (1 + 5 * K * c₁ + 99 * K) * Q := by
    have e : Hloc = B + 5 * K * h ^ (-μ) * LΔ + 99 * K * (A / h) := by
      rw [hHloc, abs_two]; ring
    rw [e]
    have h1 : 5 * K * h ^ (-μ) * LΔ ≤ 5 * K * h ^ (-μ) * (c₁ * h ^ μ * Q) :=
      mul_le_mul_of_nonneg_left hLΔQ (by positivity)
    have e2 : 5 * K * h ^ (-μ) * (c₁ * h ^ μ * Q) = 5 * K * c₁ * Q := by
      have : 5 * K * h ^ (-μ) * (c₁ * h ^ μ * Q) = 5 * K * c₁ * Q * (h ^ μ * h ^ (-μ)) := by ring
      rw [this, hμμ, mul_one]
    have h3 : 99 * K * (A / h) ≤ 99 * K * Q := mul_le_mul_of_nonneg_left hAQ (by positivity)
    nlinarith
  -- support
  have hsF : ∀ y, y ∉ closedBall x₀ (3 / 4 * h) → F y = 0 := fun y hy =>
    lapl_cut_mul_eq_zero hh g hy
  -- sup bound
  have hsupb : ∀ y, |F y| ≤ (c₁ + 15 * K) * h ^ μ * Q := by
    intro y
    have hMs : 0 ≤ (c₁ + 15 * K) * h ^ μ * Q := by positivity
    by_cases hy : y ∈ ball x₀ h
    · rw [← heqF hy]
      have h1 : |χ y * lapl g y| ≤ LΔ := by
        rw [abs_mul, abs_of_nonneg (cut_nonneg _ _ _), lapl_gsub hw hy]
        calc χ y * |lapl w y| ≤ 1 * LΔ :=
              mul_le_mul (cut_le_one _ _ _) (hLw y hy) (abs_nonneg _) zero_le_one
          _ = LΔ := one_mul _
      have h2 : ∀ i : Fin 3, |dd i χ y * dd i g y| ≤ K * h ^ μ * (A / h) := by
        intro i
        rw [abs_mul]
        calc |dd i χ y| * |dd i g y| ≤ K * h⁻¹ * (A * h ^ μ) :=
              mul_le_mul (hdχM i y) (abs_dd_gsub_le hh hμ0.le hA0 hw hA hy i) (abs_nonneg _)
                (by positivity)
          _ = K * h ^ μ * (A / h) := by field_simp
      have h3 : |g y * lapl χ y| ≤ 9 * K * h ^ μ * (A / h) := by
        rw [abs_mul]
        calc |g y| * |lapl χ y| ≤ 3 * A * h ^ μ * h * (3 * K * (h⁻¹) ^ 2) :=
              mul_le_mul (abs_gsub_le hh hμ0.le hA0 hw hA hy) (abs_lapl_cut_le hK hh y)
                (abs_nonneg _) (by positivity)
          _ = 9 * K * h ^ μ * (A / h) := by field_simp; ring
      have hsum : |χ y * lapl g y + 2 * (dd 0 χ y * dd 0 g y + dd 1 χ y * dd 1 g y +
          dd 2 χ y * dd 2 g y) + g y * lapl χ y| ≤
          LΔ + 2 * (3 * (K * h ^ μ * (A / h))) + 9 * K * h ^ μ * (A / h) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 ?_)) h3)
        rw [abs_mul, abs_two]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have := (abs_add_le (dd 0 χ y * dd 0 g y) (dd 1 χ y * dd 1 g y)).trans
          (add_le_add (h2 0) (h2 1))
        have := abs_add_le (dd 0 χ y * dd 0 g y + dd 1 χ y * dd 1 g y) (dd 2 χ y * dd 2 g y)
        linarith [h2 2]
      refine hsum.trans ?_
      have hAQ' : K * h ^ μ * (A / h) ≤ K * h ^ μ * Q :=
        mul_le_mul_of_nonneg_left hAQ (by positivity)
      nlinarith
    · have : y ∉ closedBall x₀ (3 / 4 * h) := fun h' =>
        hy (closedBall_subset_ball (by linarith) h')
      rw [hsF y this, abs_zero]
      exact hMs
  refine ⟨?_, hsupb, hsF⟩
  have hglob := holderOn_univ_of_local hh hμ0.le hHloc0 hlocF hsupb hsF
  refine hglob.weaken subset_rfl ?_
  have h4 : h ^ μ * (4 / h) ^ μ ≤ 4 := by
    rw [← Real.mul_rpow hh.le (by positivity), mul_div_cancel₀ _ hh.ne']
    calc (4 : ℝ) ^ μ ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hμ1.le
      _ = 4 := Real.rpow_one 4
  have e : (c₁ + 15 * K) * h ^ μ * Q * (4 / h) ^ μ = (c₁ + 15 * K) * Q * (h ^ μ * (4 / h) ^ μ) := by
    ring
  have h5 : (c₁ + 15 * K) * Q * (h ^ μ * (4 / h) ^ μ) ≤ (c₁ + 15 * K) * Q * 4 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith

/-- **Scaled interior Schauder estimate** (the estimate of Gilbarg–Trudinger Thm. 4.6 used in the
nested-ball iteration): if `w` is smooth on `B(x₀, h)`, its gradient is `μ`-Hölder there with
constant `A` and its Laplacian is `μ`-Hölder with constant `B`, then on `B(x₀, h/2)`
`[D²w]_μ ≤ C (A/h + B)` and `sup |D²w| ≤ C h^μ (A/h + B)`, with `C` depending only on `μ`. -/
theorem interior_schauder (hμ0 : 0 < μ) (hμ1 : μ < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ (w : R3 → ℝ) (x₀ : R3) (h A B : ℝ), 0 < h → 0 ≤ A → 0 ≤ B →
      ContDiffOn ℝ (⊤ : ℕ∞) w (ball x₀ h) → (∀ i, HolderOn μ A (ball x₀ h) (dd i w)) →
      HolderOn μ B (ball x₀ h) (lapl w) → ∀ i j,
        HolderOn μ (C * (A / h + B)) (ball x₀ (h / 2)) (dd i (dd j w)) ∧
        ∀ x ∈ ball x₀ (h / 2), |dd i (dd j w) x| ≤ C * h ^ μ * (A / h + B) := by
  obtain ⟨K, hK1, hK⟩ := exists_bumpB_bound
  have hK0 : 0 ≤ K := by linarith
  have hIb := Ib_pos
  have hV := V1_nonneg
  set c₁ := 9 * K * V1 / Ib + 2 with hc₁def
  set CF := 1 + 5 * K * c₁ + 99 * K + 4 * (c₁ + 15 * K) with hCFdef
  have hc₁ : 0 ≤ c₁ := by positivity
  have hCF : 0 ≤ CF := by positivity
  have hCg := Cg_nonneg hμ0
  have hCs := Cs_nonneg hμ0
  have hc₂ : 0 ≤ c₁ + 15 * K + CF := by positivity
  set C := 2 * Cg μ * CF + 2 * Cs μ * (c₁ + 15 * K + CF) + 1 with hCdef
  have hCpos : 0 < C := by
    have := mul_nonneg (mul_nonneg zero_le_two hCg) hCF
    have := mul_nonneg (mul_nonneg zero_le_two hCs) hc₂
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro w x₀ h A B hh hA0 hB0 hw hA hB i j
  obtain ⟨hHF, hsupF, hsF⟩ := lapl_cutoff_bounds hμ0 hμ1 hK hK1 hh hA0 hB0 hw hA hB
  set Q := A / h + B with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  have hhμ : 0 < h ^ μ := Real.rpow_pos_of_pos hh μ
  set wt := fun y => cut x₀ h y * gsub w x₀ y with hwtdef
  have hwt : ContDiff ℝ (⊤ : ℕ∞) wt := contDiff_cut_mul hh (contDiffOn_gsub hw)
  have hwtc : HasCompactSupport wt := hasCompactSupport_cut_mul hh _
  have hc2 : ∀ x, ContDiffAt ℝ 2 wt x := fun x => hwt.contDiffAt.of_le (by simp)
  have hΔ : Δ wt = lapl wt := funext fun y => laplacian_eq_lapl (hc2 y)
  rw [← hΔ] at hHF hsupF hsF
  have hloc : ∀ x ∈ ball x₀ (h / 2), dd i (dd j w) x = dd i (dd j wt) x := by
    intro x hx
    have hsub : ball x₀ (h / 2) ⊆ ball x₀ h := ball_subset_ball (by linarith)
    have heq : EqOn wt (gsub w x₀) (ball x₀ (h / 2)) := fun z hz => by
      simp only [hwtdef]
      rw [cut_eq_one hh (ball_subset_closedBall hz), one_mul]
    have := ddl_eqOn isOpen_ball heq [i, j] hx
    simp only [ddl_cons, ddl_nil] at this
    rw [this, ddl_two_gsub hw i j (hsub hx)]
  have hHF0 : 0 ≤ CF * Q := mul_nonneg hCF hQ0
  constructor
  · intro x hx x' hx'
    rw [hloc x hx, hloc x' hx', dd_dd_polar (hc2 x) i j, dd_dd_polar (hc2 x') i j]
    have h1 := global_schauder_d2 hμ0 hμ1 hwt hwtc hHF (ev i + ev j) x x'
    have h2 := global_schauder_d2 hμ0 hμ1 hwt hwtc hHF (ev i - ev j) x x'
    have hD : 0 ≤ dist x x' ^ μ := Real.rpow_nonneg dist_nonneg _
    have e1 : Cg μ * ‖ev i + ev j‖ ^ 2 * (CF * Q) * dist x x' ^ μ ≤
        Cg μ * 4 * (CF * Q) * dist x x' ^ μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_ev_add_sq_le i j) hCg) hHF0) hD
    have e2 : Cg μ * ‖ev i - ev j‖ ^ 2 * (CF * Q) * dist x x' ^ μ ≤
        Cg μ * 4 * (CF * Q) * dist x x' ^ μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_ev_sub_sq_le i j) hCg) hHF0) hD
    have hle : 2 * Cg μ * CF * (Q * dist x x' ^ μ) ≤ C * (Q * dist x x' ^ μ) :=
      mul_le_mul_of_nonneg_right (by
        have := mul_nonneg (mul_nonneg zero_le_two hCs) hc₂
        linarith) (mul_nonneg hQ0 hD)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro x hx
    rw [hloc x hx, dd_dd_polar (hc2 x) i j]
    have hs' : ∀ y, y ∉ closedBall x₀ h → Δ wt y = 0 := fun y hy =>
      hsF y fun h' => hy (closedBall_subset_closedBall (by linarith) h')
    have h1 := global_sup_d2 hμ0 hμ1 hwt hwtc hh hHF hsupF hs' (ev i + ev j) x
    have h2 := global_sup_d2 hμ0 hμ1 hwt hwtc hh hHF hsupF hs' (ev i - ev j) x
    have hM0 : 0 ≤ (c₁ + 15 * K) * h ^ μ * Q + CF * Q * h ^ μ := by positivity
    have e1 : Cs μ * ‖ev i + ev j‖ ^ 2 * ((c₁ + 15 * K) * h ^ μ * Q + CF * Q * h ^ μ) ≤
        Cs μ * 4 * ((c₁ + 15 * K) * h ^ μ * Q + CF * Q * h ^ μ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_ev_add_sq_le i j) hCs) hM0
    have e2 : Cs μ * ‖ev i - ev j‖ ^ 2 * ((c₁ + 15 * K) * h ^ μ * Q + CF * Q * h ^ μ) ≤
        Cs μ * 4 * ((c₁ + 15 * K) * h ^ μ * Q + CF * Q * h ^ μ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_ev_sub_sq_le i j) hCs) hM0
    have hle : 2 * Cs μ * (c₁ + 15 * K + CF) * (h ^ μ * Q) ≤ C * (h ^ μ * Q) :=
      mul_le_mul_of_nonneg_right (by
        have := mul_nonneg (mul_nonneg zero_le_two hCg) hCF
        linarith) (mul_nonneg hhμ.le hQ0)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Interior

/-! ### The Poisson kernel of the unit ball -/

section PoissonKernel

/-- The Poisson kernel of `B₁ ⊂ ℝ³`, `P(x, ω) = (1 - |x|²) / |x - ω|³`. -/
noncomputable def poissonKernel (ω x : R3) : ℝ := (1 - ‖x‖ ^ 2) * (‖x - ω‖ ^ 2) ^ (-(3 / 2 : ℝ))

theorem dd_of_hasFDerivAt {f : R3 → ℝ} {f' : R3 →L[ℝ] ℝ} {x : R3} (h : HasFDerivAt f f' x)
    (i : Fin 3) : dd i f x = f' (ev i) := by
  unfold dd; rw [h.fderiv]

theorem inner_ev_right (y : R3) (i : Fin 3) : inner ℝ y (ev i) = y i := by
  simp [ev, EuclideanSpace.inner_single_right]

theorem dd_const_mul_at {c : ℝ} {h : R3 → ℝ} {x : R3} (hh : DifferentiableAt ℝ h x) (i : Fin 3) :
    dd i (fun y => c * h y) x = c * dd i h x := by
  simp [dd, fderiv_const_mul hh]

theorem hasFDerivAt_sqdist (ω y : R3) :
    HasFDerivAt (fun y => ‖y - ω‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - ω)) y := by
  have h := ((hasFDerivAt_id y).sub_const ω).norm_sq
  refine h.congr_fderiv ?_
  ext v; simp

theorem hasFDerivAt_sqdist_rpow {ω y : R3} (hy : y ≠ ω) (p : ℝ) :
    HasFDerivAt (fun y => (‖y - ω‖ ^ 2) ^ p)
      ((p * (‖y - ω‖ ^ 2) ^ (p - 1)) • ((2 : ℝ) • innerSL ℝ (y - ω))) y :=
  (hasFDerivAt_sqdist ω y).rpow_const (Or.inl (by
    have : 0 < ‖y - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    positivity))

theorem dd_sqdist_rpow {ω y : R3} (hy : y ≠ ω) (p : ℝ) (i : Fin 3) :
    dd i (fun y => (‖y - ω‖ ^ 2) ^ p) y = p * (‖y - ω‖ ^ 2) ^ (p - 1) * (2 * (y i - ω i)) := by
  rw [dd_of_hasFDerivAt (hasFDerivAt_sqdist_rpow hy p) i]
  simp [inner_ev_right]

theorem dd_coord_sub (ω : R3) (i k : Fin 3) (y : R3) :
    dd i (fun y : R3 => y k - ω k) y = if i = k then 1 else 0 := by
  have h : HasFDerivAt (fun y : R3 => y k - ω k) (cproj k) y :=
    ((cproj k).hasFDerivAt (x := y)).sub_const (ω k)
  rw [dd_of_hasFDerivAt h, cproj_ev]

theorem dd_one_sub_normsq (i : Fin 3) : dd i (fun y : R3 => 1 - ‖y‖ ^ 2) = fun y => -(2 * y i) := by
  funext y
  have h : HasFDerivAt (fun y : R3 => 1 - ‖y‖ ^ 2) _ y := ((hasFDerivAt_id y).norm_sq).const_sub 1
  rw [dd_of_hasFDerivAt h]
  simp [inner_ev_right]

theorem lapl_one_sub_normsq (x : R3) : lapl (fun y : R3 => 1 - ‖y‖ ^ 2) x = -6 := by
  unfold lapl
  have hi : ∀ i : Fin 3, dd i (dd i (fun y : R3 => 1 - ‖y‖ ^ 2)) x = -2 := by
    intro i
    rw [dd_one_sub_normsq]
    have h : HasFDerivAt (fun y : R3 => -(2 * y i)) (-((2 : ℝ) • cproj i)) x :=
      (((cproj i).hasFDerivAt (x := x)).const_smul (2 : ℝ)).neg
    rw [dd_of_hasFDerivAt h]
    simpa using cproj_ev i i
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem norm_sq_sub_eq (x ω : R3) : ‖x - ω‖ ^ 2 = ∑ i, (x i - ω i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq_sum (x : R3) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- `Δ_x |x - ω|^{-3} = 6 |x - ω|^{-5}` away from `ω`. -/
theorem lapl_sqdist_rpow {ω x : R3} (hx : x ≠ ω) :
    lapl (fun y => (‖y - ω‖ ^ 2) ^ (-(3 / 2 : ℝ))) x = 6 * (‖x - ω‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
  have hU : IsOpen ({ω}ᶜ : Set R3) := isOpen_compl_singleton
  set s := ‖x - ω‖ ^ 2 with hsdef
  have hs : 0 < s := by
    have : 0 < ‖x - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    positivity
  have hi : ∀ i : Fin 3, dd i (dd i (fun y => (‖y - ω‖ ^ 2) ^ (-(3 / 2 : ℝ)))) x =
      -3 * s ^ (-(5 / 2 : ℝ)) + 15 * (x i - ω i) ^ 2 * s ^ (-(7 / 2 : ℝ)) := by
    intro i
    have heq : EqOn (dd i (fun y => (‖y - ω‖ ^ 2) ^ (-(3 / 2 : ℝ))))
        (fun y => -3 * ((y i - ω i) * (‖y - ω‖ ^ 2) ^ (-(5 / 2 : ℝ)))) {ω}ᶜ := by
      intro y hy
      rw [dd_sqdist_rpow hy]
      norm_num
      ring
    rw [dd_eqOn hU heq i (by simpa using hx)]
    have hd1 : DifferentiableAt ℝ (fun y : R3 => y i - ω i) x :=
      ((cproj i).differentiableAt (x := x)).sub_const _
    have hd2 : DifferentiableAt ℝ (fun y => (‖y - ω‖ ^ 2) ^ (-(5 / 2 : ℝ))) x :=
      (hasFDerivAt_sqdist_rpow hx _).differentiableAt
    have hc1 : dd i (fun y : R3 => y i - ω i) x = 1 := by rw [dd_coord_sub]; simp
    rw [dd_const_mul_at (hd1.fun_mul hd2), dd_mul hd1 hd2, dd_sqdist_rpow hx, hc1]
    have e : s ^ (-(5 / 2 : ℝ) - 1) = s ^ (-(7 / 2 : ℝ)) := by norm_num
    rw [← hsdef, e]
    ring
  have h75 : s * s ^ (-(7 / 2 : ℝ)) = s ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hs.le (by norm_num)]; norm_num
  unfold lapl
  simp only [hi, Fin.sum_univ_three]
  have hsum : s = (x 0 - ω 0) ^ 2 + (x 1 - ω 1) ^ 2 + (x 2 - ω 2) ^ 2 := by
    rw [hsdef, norm_sq_sub_eq, Fin.sum_univ_three]
  have : 15 * (x 0 - ω 0) ^ 2 * s ^ (-(7 / 2 : ℝ)) + 15 * (x 1 - ω 1) ^ 2 * s ^ (-(7 / 2 : ℝ)) +
      15 * (x 2 - ω 2) ^ 2 * s ^ (-(7 / 2 : ℝ)) = 15 * s ^ (-(5 / 2 : ℝ)) := by
    rw [← h75, hsum]; ring
  linarith

/-- **The Poisson kernel is harmonic**: for `|ω| = 1` and `x ≠ ω`,
`Δ_x [(1 - |x|²)/|x - ω|³] = 0`. -/
theorem lapl_poissonKernel {ω x : R3} (hω : ‖ω‖ = 1) (hx : x ≠ ω) :
    lapl (poissonKernel ω) x = 0 := by
  have hU : IsOpen ({ω}ᶜ : Set R3) := isOpen_compl_singleton
  have hxU : x ∈ ({ω}ᶜ : Set R3) := by simpa using hx
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : R3 => 1 - ‖y‖ ^ 2) {ω}ᶜ :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (‖y - ω‖ ^ 2) ^ (-(3 / 2 : ℝ))) {ω}ᶜ := by
    intro y hy
    refine (ContDiffAt.rpow_const_of_ne ?_ ?_).contDiffWithinAt
    · exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    · have : 0 < ‖y - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 (by simpa using hy))
      positivity
  have hP : poissonKernel ω = fun y => (1 - ‖y‖ ^ 2) * (‖y - ω‖ ^ 2) ^ (-(3 / 2 : ℝ)) := rfl
  rw [hP, lapl_mul_on hU hf hg hxU]
  simp only [dd_one_sub_normsq, lapl_one_sub_normsq, dd_sqdist_rpow hx, lapl_sqdist_rpow hx,
    Fin.sum_univ_three]
  set s := ‖x - ω‖ ^ 2 with hsdef
  have hs : 0 < s := by
    have : 0 < ‖x - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    positivity
  have e1 : s ^ (-(3 / 2 : ℝ) - 1) = s ^ (-(5 / 2 : ℝ)) := by norm_num
  have e2 : s ^ (-(3 / 2 : ℝ)) = s * s ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hs.le (by norm_num)]; norm_num
  rw [e1, e2]
  have hsum : s = (x 0 - ω 0) ^ 2 + (x 1 - ω 1) ^ 2 + (x 2 - ω 2) ^ 2 := by
    rw [hsdef, norm_sq_sub_eq, Fin.sum_univ_three]
  have hx2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_three]
  have hω2 : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
    rw [← Fin.sum_univ_three (fun i => ω i ^ 2), ← norm_sq_eq_sum, hω, one_pow]
  linear_combination (-6 * s ^ (-(5 / 2 : ℝ))) * hsum + (-6 * s ^ (-(5 / 2 : ℝ))) * hx2 +
    (-6 * s ^ (-(5 / 2 : ℝ))) * hω2

end PoissonKernel

end StationaryEnds.Completion
