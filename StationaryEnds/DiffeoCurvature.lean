module

public import StationaryEnds.BianchiAndClosure
public import StationaryEnds.CurvedSpacetimeLift

/-!
# Diffeomorphism covariance of the coordinate curvature, and the Kelvin inversion

For a map `Φ : ℝⁿ → ℝⁿ` with Jacobian `J = DΦ` (`jacMat`) and a metric field `g` with inverse
`g⁻¹`, the pullback `Φ^* g = Jᵀ g(Φ) J` (`pullMetric`), with any inverse field `g'⁻¹` near a point:

* `christoffel_pull`: `Γ'ᵏ_bc = Kᵏₚ (Γᵖᵢⱼ(Φ) Jⁱ_b Jʲ_c + ∂_b∂_cΦᵖ)` with `K = g'⁻¹ Jᵀ g(Φ) = J⁻¹`;
* `ricci_pull`: `Ric(Φ^* g)_{bd} = Jˡ_b Jʲ_d Ric(g)_{lj}(Φ)` (the curvature is a tensor), from the
  gauge covariance `F' = K (Jⁱ_c Jʲ_d Fᵢⱼ(Φ)) J` of the curvature matrices;
* `covLap_pull`: `Δ_{Φ^* g}(Y ∘ Φ) = (Δ_g Y) ∘ Φ`; `stressT_pull`: `T(Y ∘ Φ) = Φ^* T(Y)`.

These hold for any `C³` map `Φ` whose pullback is inverted near the point (a local
diffeomorphism) and any `C³` metric field `g` with `C³` inverse near `Φ(y)`, in any dimension.
-/

@[expose] public section

namespace StationaryEnds

open Finset Filter Topology Matrix

section PullbackCalculus

variable {n : ℕ}

/-- The Jacobian matrix `J i a = ∂ₐ Φⁱ` of a map `Φ : ℝⁿ → ℝⁿ`. -/
noncomputable def jacMat (Φ : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i a => pd a (fun z => Φ z i) y

theorem jacMat_apply_eq {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ y) (i a : Fin n) :
    jacMat Φ y i a = fderiv ℝ Φ y (Pi.single a 1) i := by
  have h : HasFDerivAt (fun z => Φ z i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (fderiv ℝ Φ y)) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp y
      hΦ.hasFDerivAt
  simp only [jacMat, Matrix.of_apply]
  rw [pd_of_hasFDerivAt h]
  rfl

theorem fderiv_single_eq_sum {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ y) (b : Fin n) :
    fderiv ℝ Φ y (Pi.single b 1) = ∑ m, jacMat Φ y m b • (Pi.single m 1 : Fin n → ℝ) := by
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [jacMat_apply_eq hΦ]

/-- **The chain rule in coordinates**: `∂_b (f ∘ Φ) = Σₘ (∂_b Φᵐ) (∂ₘ f) ∘ Φ`. -/
theorem pd_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (Φ y)) (hΦ : DifferentiableAt ℝ Φ y) (b : Fin n) :
    pd b (fun z => f (Φ z)) y = ∑ m, jacMat Φ y m b • pd m f (Φ y) := by
  rw [pd, fderiv_fun_comp y hf hΦ, ContinuousLinearMap.comp_apply, fderiv_single_eq_sum hΦ,
    map_sum]
  simp only [map_smul, pd]

theorem differentiableAt_comp_entry {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y)) (hΦ : DifferentiableAt ℝ Φ y)
    (a b : Fin n) : DifferentiableAt ℝ (fun z => g (Φ z) a b) y :=
  (hg a b).comp y hΦ

/-- The derivative of a matrix field composed with `Φ`: `∂_l (g ∘ Φ) = Σₘ Jᵐ_l (∂ₘ g) ∘ Φ`. -/
theorem dMat_comp {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y)) (hΦ : DifferentiableAt ℝ Φ y)
    (l : Fin n) : dMat (fun z => g (Φ z)) l y = ∑ m, jacMat Φ y m l • dMat g m (Φ y) := by
  ext a b
  simp only [dMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact pd_comp (f := fun z => g z a b) (hg a b) hΦ l

theorem differentiableAt_mul_entry {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hA : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x)
    (hB : ∀ p q, DifferentiableAt ℝ (fun y => B y p q) x) (p q : Fin n) :
    DifferentiableAt ℝ (fun y => (A y * B y) p q) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hA p k).fun_mul (hB k q)

/-- **The product rule for matrix fields**: `∂ₐ (A B) = (∂ₐ A) B + A ∂ₐ B`. -/
theorem dMat_mul {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x)
    (hB : ∀ p q, DifferentiableAt ℝ (fun y => B y p q) x) (a : Fin n) :
    dMat (fun y => A y * B y) a x = dMat A a x * B x + A x * dMat B a x := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [pd_sum _ (fun k _ => (hA p k).fun_mul (hB k q))]
  simp only [pd_mul (hA _ _) (hB _ _), Finset.sum_add_distrib]

theorem dMat_add {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x)
    (hB : ∀ p q, DifferentiableAt ℝ (fun y => B y p q) x) (a : Fin n) :
    dMat (fun y => A y + B y) a x = dMat A a x + dMat B a x := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.add_apply]
  exact pd_add (hA p q) (hB p q) a

theorem dMat_transpose (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : Fin n) :
    dMat (fun y => (A y)ᵀ) a x = (dMat A a x)ᵀ := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.transpose_apply]

theorem dMat_congr {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : A =ᶠ[𝓝 x] B) (a : Fin n) : dMat A a x = dMat B a x := by
  ext p q
  simp only [dMat, Matrix.of_apply]
  exact pd_congr (h.mono fun y hy => by rw [hy]) a

theorem dMat_eventually_const {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (h : A =ᶠ[𝓝 x] fun _ => C) (a : Fin n) : dMat A a x = 0 := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.zero_apply]
  exact pd_eventually_const (h.mono fun y hy => by rw [hy]) a

/-- The second derivatives of `Φ`: `hessMat Φ b y p c = ∂_b ∂_c Φᵖ = ∂_b J p c`. -/
noncomputable def hessMat (Φ : (Fin n → ℝ) → Fin n → ℝ) (b : Fin n) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  dMat (jacMat Φ) b y

theorem contDiffAt_jacMat {m k : WithTop ℕ∞} {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΦ : ContDiffAt ℝ k Φ y) (hmk : m + 1 ≤ k) (i a : Fin n) :
    ContDiffAt ℝ m (fun z => jacMat Φ z i a) y :=
  contDiffAt_pd (contDiffAt_pi.1 hΦ i) hmk a

theorem hessMat_symm {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ} (hΦ : ContDiffAt ℝ 2 Φ y)
    (b p c : Fin n) : hessMat Φ b y p c = hessMat Φ c y p b := by
  simp only [hessMat, dMat, jacMat, Matrix.of_apply]
  exact pd_comm (contDiffAt_pi.1 hΦ p) b c

/-! #### Point algebra of the Christoffel transformation law -/

/-- The derivative `∂_l (Jᵀ G J)_{pq}` of a pulled-back metric in point form, with `T l = ∂_l J`
and `dG m = (∂ₘ g) ∘ Φ`. -/
noncomputable def pullDAt (J G : Matrix (Fin n) (Fin n) ℝ) (T dG : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (l p q : Fin n) : ℝ :=
  ∑ i, ∑ j, (T l i p * G i j * J j q + J i p * G i j * T l j q) +
    ∑ i, ∑ m, ∑ j, J i p * J m l * dG m i j * J j q

/-- `Σᵢ Σₘ Σⱼ f = Σₘ Σⱼ Σᵢ f`. -/
theorem sum3_rotate' {β : Type*} [AddCommMonoid β] (f : Fin n → Fin n → Fin n → β) :
    ∑ i, ∑ m, ∑ j, f i m j = ∑ m, ∑ j, ∑ i, f i m j := by
  calc ∑ i, ∑ m, ∑ j, f i m j = ∑ m, ∑ i, ∑ j, f i m j := Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ i, f i m j := Finset.sum_congr rfl fun m _ => Finset.sum_comm

/-- The combination `∂_b g'_{lc} + ∂_c g'_{lb} - ∂_l g'_{bc}` of a pulled-back metric is
`2 Jⁱ_l G_{ip} (Γᵖₘⱼ Jᵐ_b Jʲ_c + ∂_b ∂_c Φᵖ)`. -/
theorem pullDAt_comb {J G H : Matrix (Fin n) (Fin n) ℝ} {T dG : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (hH : Hᵀ = H) (hHG : H * G = 1) (hT : ∀ b p c, T b p c = T c p b)
    (l b c : Fin n) :
    pullDAt J G T dG b l c + pullDAt J G T dG c l b - pullDAt J G T dG l b c =
      2 * ∑ i, J i l * ∑ p, G i p *
        (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) := by
  have hGs : ∀ i j, G i j = G j i := symm_apply_of_transpose hG
  -- the second-derivative part
  have hT1 : ∑ i, ∑ j, T b i l * G i j * J j c = ∑ i, ∑ j, T l i b * G i j * J j c :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hT b i l]
  have hT2 : ∑ i, ∑ j, T c i l * G i j * J j b = ∑ i, ∑ j, J i b * G i j * T l j c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [hT c i l, hGs i j]; ring
  have hT3 : ∑ i, ∑ j, J i l * G i j * T c j b = ∑ i, ∑ j, J i l * G i j * T b j c :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hT c j b]
  -- the first-derivative part, reindexed to `Σᵢ Σₘ Σⱼ Jⁱ_l Jᵐ_b Jʲ_c (·)`
  have hD2 : ∑ i, ∑ m, ∑ j, J i l * J m c * dG m i j * J j b =
      ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * dG j i m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  have hD3 : ∑ i, ∑ m, ∑ j, J i b * J m l * dG m i j * J j c =
      ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * dG i m j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hlow : ∀ i m j, ∑ p, G i p * chrAt H dG p m j =
      (1 / 2) * (dG m i j + dG j i m - dG i m j) := fun i m j => by
    rw [← chrAt_lower hH hHG m j i]
    exact Finset.sum_congr rfl fun p _ => by rw [hGs i p]; ring
  have hR : 2 * ∑ i, J i l * ∑ p, G i p *
      (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) =
      ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * (dG m i j + dG j i m - dG i m j) +
        2 * ∑ i, ∑ j, J i l * G i j * T b j c := by
    have e : ∀ i, J i l * ∑ p, G i p * (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) =
        (1 / 2) * ∑ m, ∑ j, J i l * J m b * J j c * (dG m i j + dG j i m - dG i m j) +
          ∑ j, J i l * G i j * T b j c := fun i => by
      have e1 : ∑ p, G i p * (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) =
          ∑ m, ∑ j, J m b * J j c * ∑ p, G i p * chrAt H dG p m j + ∑ p, G i p * T b p c := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [sum3_rotate']
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun p _ => by ring
      rw [e1]
      simp only [hlow, Finset.mul_sum, mul_add]
      congr 1
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hR]
  simp only [pullDAt, Finset.sum_add_distrib]
  rw [hT1, hT2, hT3, hD2, hD3]
  have hsplit : ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * (dG m i j + dG j i m - dG i m j) =
      ∑ i, ∑ m, ∑ j, J i l * J m b * dG m i j * J j c +
        ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * dG j i m -
        ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * dG i m j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have e2 : 2 * ∑ i, ∑ j, J i l * G i j * T b j c =
      ∑ i, ∑ j, J i l * G i j * T b j c + ∑ i, ∑ j, J i l * G i j * T b j c := by ring
  rw [e2]
  ring

/-- **The Christoffel transformation law, point form**: for `H' D = ` the inverse and derivative of
a pulled-back metric, `Γ'ᵏ_bc = Kᵏₚ (Γᵖₘⱼ Jᵐ_b Jʲ_c + Tₚ_bc)` with `K = H' Jᵀ G`. -/
theorem chrAt_pull {J G H H' : Matrix (Fin n) (Fin n) ℝ} {T dG : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (hH : Hᵀ = H) (hHG : H * G = 1) (hT : ∀ b p c, T b p c = T c p b)
    (k b c : Fin n) :
    chrAt H' (fun l => Matrix.of fun p q => pullDAt J G T dG l p q) k b c =
      ∑ p, (H' * Jᵀ * G) k p * (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) := by
  set W : Fin n → ℝ := fun p => ∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c with hW
  have hcomb := pullDAt_comb (J := J) (dG := dG) hG hH hHG hT
  show (1 / 2) * ∑ l, H' k l * (pullDAt J G T dG b l c + pullDAt J G T dG c l b -
    pullDAt J G T dG l b c) = ∑ p, (H' * Jᵀ * G) k p * W p
  have e1 : ∀ l, (1 / 2) * (H' k l * (pullDAt J G T dG b l c + pullDAt J G T dG c l b -
      pullDAt J G T dG l b c)) = ∑ i, ∑ p, H' k l * J i l * G i p * W p := fun l => by
    rw [hcomb l b c]
    calc (1 / 2) * (H' k l * (2 * ∑ i, J i l * ∑ p, G i p * W p)) =
        H' k l * ∑ i, J i l * ∑ p, G i p * W p := by ring
      _ = ∑ i, ∑ p, H' k l * J i l * G i p * W p := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ => e1 l, sum3_rotate]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

theorem dMat_smul {f : (Fin n → ℝ) → ℝ} {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hA : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x) (a : Fin n) :
    dMat (fun y => f y • A y) a x = pd a f x • A x + f x • dMat A a x := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact pd_mul hf (hA p q) a

theorem dMat_sum {ι : Type*} (s : Finset ι) {A : ι → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hA : ∀ i ∈ s, ∀ p q, DifferentiableAt ℝ (fun y => A i y p q) x) (a : Fin n) :
    dMat (fun y => ∑ i ∈ s, A i y) a x = ∑ i ∈ s, dMat (A i) a x := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.sum_apply]
  exact pd_sum s (fun i hi => hA i hi p q) a

/-! #### The pullback metric and the Christoffel transformation law -/

/-- The pullback metric `Φ^* g = Jᵀ g(Φ) J`. -/
noncomputable def pullMetric (Φ : (Fin n → ℝ) → Fin n → ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
  fun y => (jacMat Φ y)ᵀ * g (Φ y) * jacMat Φ y

/-- The transfer matrix `K = g'⁻¹ Jᵀ g(Φ)`; it is `J⁻¹` when `g'⁻¹` inverts the pullback. -/
noncomputable def pullK (Φ : (Fin n → ℝ) → Fin n → ℝ)
    (g gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  gi' y * (jacMat Φ y)ᵀ * g (Φ y)

theorem dMat_pullMetric {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y)) (hΦ : ContDiffAt ℝ 2 Φ y)
    (l : Fin n) :
    dMat (pullMetric Φ g) l y = Matrix.of fun p q => pullDAt (jacMat Φ y) (g (Φ y))
      (fun b => hessMat Φ b y) (fun m => dMat g m (Φ y)) l p q := by
  have hΦd : DifferentiableAt ℝ Φ y := hΦ.differentiableAt (by norm_num)
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hJt : ∀ p q, DifferentiableAt ℝ (fun z => (jacMat Φ z)ᵀ p q) y := fun p q => hJ q p
  have hgΦ := differentiableAt_comp_entry hg hΦd
  have h1 : ∀ p q, DifferentiableAt ℝ (fun z => ((jacMat Φ z)ᵀ * g (Φ z)) p q) y :=
    differentiableAt_mul_entry hJt hgΦ
  rw [show pullMetric Φ g = fun z => (jacMat Φ z)ᵀ * g (Φ z) * jacMat Φ z from rfl,
    dMat_mul h1 hJ, dMat_mul hJt hgΦ, dMat_transpose, dMat_comp hg hΦd]
  ext p q
  simp only [pullDAt, hessMat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ j, ∑ i, dMat (jacMat Φ) l y i p * g (Φ y) i j * jacMat Φ y j q =
      ∑ i, ∑ j, dMat (jacMat Φ) l y i p * g (Φ y) i j * jacMat Φ y j q := Finset.sum_comm
  have e2 : ∑ m, ∑ j, ∑ i, jacMat Φ y i p * (jacMat Φ y m l * dMat g m (Φ y) i j) *
      jacMat Φ y j q = ∑ i, ∑ m, ∑ j, jacMat Φ y i p * jacMat Φ y m l * dMat g m (Φ y) i j *
      jacMat Φ y j q := by
    rw [← sum3_rotate']
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ j, ∑ i, jacMat Φ y i p * g (Φ y) i j * dMat (jacMat Φ) l y j q =
      ∑ i, ∑ j, jacMat Φ y i p * g (Φ y) i j * dMat (jacMat Φ) l y j q := Finset.sum_comm
  rw [e1, e2, e3]
  ring

/-- **The Christoffel transformation law**: `Γ(Φ^* g)ᵏ_bc = Kᵏₚ (Γᵖₘⱼ(Φ) Jᵐ_b Jʲ_c + ∂_b∂_cΦᵖ)`
with `K = g'⁻¹ Jᵀ g(Φ)`, for any field `g'⁻¹` (the inverse of the pullback in applications). -/
theorem christoffel_pull {g gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ} (hgN : MetricNear g gi (Φ y))
    (hΦ : ContDiffAt ℝ 2 Φ y) (k b c : Fin n) :
    christoffel (pullMetric Φ g) gi' k b c y =
      ∑ p, pullK Φ g gi' y k p * (∑ m, ∑ j, christoffel g gi p m j (Φ y) * jacMat Φ y m b *
        jacMat Φ y j c + hessMat Φ b y p c) := by
  rw [christoffel, show (fun l => dMat (pullMetric Φ g) l y) = fun l => Matrix.of fun p q =>
    pullDAt (jacMat Φ y) (g (Φ y)) (fun b => hessMat Φ b y) (fun m => dMat g m (Φ y)) l p q
    from funext fun l => dMat_pullMetric hgN.diff hΦ l]
  exact chrAt_pull hgN.symm_at hgN.inv_symm hgN.inv_mul (hessMat_symm hΦ) k b c

/-- The pulled-back connection part `Â_c = Σᵢ Jⁱ_c Aᵢ(Φ)`. -/
noncomputable def pullConnHat (Φ : (Fin n → ℝ) → Fin n → ℝ)
    (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (c : Fin n) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, jacMat Φ y i c • connMat (chrArr g gi (Φ y)) i

/-- **The Christoffel law as a gauge transformation**: `A'_c = K Â_c J + K ∂_c J`. -/
theorem connMat_pull {g gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ} (hgN : MetricNear g gi (Φ y))
    (hΦ : ContDiffAt ℝ 2 Φ y) (c : Fin n) :
    connMat (chrArr (pullMetric Φ g) gi' y) c =
      pullK Φ g gi' y * pullConnHat Φ g gi c y * jacMat Φ y + pullK Φ g gi' y * hessMat Φ c y := by
  ext a b
  have hR : (pullK Φ g gi' y * pullConnHat Φ g gi c y * jacMat Φ y +
      pullK Φ g gi' y * hessMat Φ c y) a b =
      ∑ m, ∑ j, ∑ p, pullK Φ g gi' y a p * christoffel g gi p m j (Φ y) * jacMat Φ y m c *
        jacMat Φ y j b + ∑ p, pullK Φ g gi' y a p * hessMat Φ c y p b := by
    simp only [Matrix.add_apply, Matrix.mul_apply, pullConnHat, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, connMat, chrArr, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => by ring
  rw [hR]
  show christoffel (pullMetric Φ g) gi' a c b y = _
  rw [christoffel_pull hgN hΦ a c b]
  have e : ∀ p, pullK Φ g gi' y a p * (∑ m, ∑ j, christoffel g gi p m j (Φ y) * jacMat Φ y m c *
      jacMat Φ y j b + hessMat Φ c y p b) = ∑ m, ∑ j, pullK Φ g gi' y a p *
      christoffel g gi p m j (Φ y) * jacMat Φ y m c * jacMat Φ y j b +
      pullK Φ g gi' y a p * hessMat Φ c y p b := fun p => by
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib, sum3_rotate']

end PullbackCalculus

/-! ### Covariance of the curvature -/

section CurvatureCovariance

variable {n : ℕ}

/-- **Gauge covariance of the curvature, point form**: for `J K = 1`, the connection
`A'_c = K Âc J + K Tc` with derivative `∂ₐ A'_c = (∂ₐK) Âc J + K (∂ₐÂc) J + K Âc Tₐ + (∂ₐK) Tc +
K ∂ₐTc`, `∂ₐ K = -K Tₐ K`, has curvature `K (∂ₐÂc - ∂cÂₐ + [Âₐ, Âc]) J`. -/
theorem gauge_curv_point {K J : Matrix (Fin n) (Fin n) ℝ} (hJK : J * K = 1)
    (Ah T : Fin n → Matrix (Fin n) (Fin n) ℝ) (dAh dT : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hdT : ∀ a c, dT a c = dT c a) (a c : Fin n) :
    ((-(K * T a * K)) * Ah c * J + K * dAh a c * J + K * Ah c * T a + (-(K * T a * K)) * T c +
        K * dT a c) -
      ((-(K * T c * K)) * Ah a * J + K * dAh c a * J + K * Ah a * T c + (-(K * T c * K)) * T a +
        K * dT c a) +
      (K * Ah a * J + K * T a) * (K * Ah c * J + K * T c) -
      (K * Ah c * J + K * T c) * (K * Ah a * J + K * T a) =
    K * (dAh a c - dAh c a + Ah a * Ah c - Ah c * Ah a) * J := by
  have e1 : (K * Ah a * J + K * T a) * (K * Ah c * J + K * T c) =
      K * Ah a * (J * K) * Ah c * J + K * Ah a * (J * K) * T c + K * T a * K * Ah c * J +
        K * T a * K * T c := by noncomm_ring
  have e2 : (K * Ah c * J + K * T c) * (K * Ah a * J + K * T a) =
      K * Ah c * (J * K) * Ah a * J + K * Ah c * (J * K) * T a + K * T c * K * Ah a * J +
        K * T c * K * T a := by noncomm_ring
  rw [e1, e2, hJK, hdT c a]
  noncomm_ring

/-- **The pulled-back connection curvature**: for `Âc = Σᵢ Jⁱ_c Aᵢ` and
`∂ₐÂc = Σᵢ (∂ₐJⁱ_c) Aᵢ + Σᵢ Jⁱ_c Σₘ Jᵐₐ ∂ₘAᵢ` with `∂ₐJⁱ_c = ∂cJⁱₐ`,
`∂ₐÂc - ∂cÂₐ + [Âₐ, Âc] = Σₘ Σᵢ Jᵐₐ Jⁱ_c Fₘᵢ`. -/
theorem pullHat_curv {J : Matrix (Fin n) (Fin n) ℝ} (A hJ : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (dA : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ a i c, hJ a i c = hJ c i a)
    (a c : Fin n) :
    (∑ i, hJ a i c • A i + ∑ i, J i c • ∑ m, J m a • dA m i) -
      (∑ i, hJ c i a • A i + ∑ i, J i a • ∑ m, J m c • dA m i) +
      (∑ i, J i a • A i) * (∑ i, J i c • A i) - (∑ i, J i c • A i) * (∑ i, J i a • A i) =
    ∑ m, ∑ i, (J m a * J i c) • (dA m i - dA i m + A m * A i - A i * A m) := by
  have h1 : ∑ i, hJ a i c • A i = ∑ i, hJ c i a • A i :=
    Finset.sum_congr rfl fun i _ => by rw [hsym a i c]
  have h2 : ∑ i, J i c • ∑ m, J m a • dA m i = ∑ m, ∑ i, (J m a * J i c) • dA m i := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have h3 : ∑ i, J i a • ∑ m, J m c • dA m i = ∑ m, ∑ i, (J m a * J i c) • dA i m := by
    simp only [Finset.smul_sum, smul_smul]
  have h4 : (∑ i, J i a • A i) * (∑ i, J i c • A i) =
      ∑ m, ∑ i, (J m a * J i c) • (A m * A i) := by
    rw [Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have h5 : (∑ i, J i c • A i) * (∑ i, J i a • A i) =
      ∑ m, ∑ i, (J m a * J i c) • (A i * A m) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm (J i c)]
  rw [h1, h2, h3, h4, h5]
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

variable {g gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Φ : (Fin n → ℝ) → Fin n → ℝ}
  {y : Fin n → ℝ}

theorem differentiableAt_pullK (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y))
    (hΦ : ContDiffAt ℝ 2 Φ y) (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (p q : Fin n) : DifferentiableAt ℝ (fun z => pullK Φ g gi' z p q) y := by
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  exact differentiableAt_mul_entry (differentiableAt_mul_entry hgi' fun p q => hJ q p)
    (differentiableAt_comp_entry hg (hΦ.differentiableAt (by norm_num))) p q

/-- `K J = 1` near `y` when `g'⁻¹` inverts the pullback near `y`. -/
theorem pullK_mul_jacMat_eventually (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) :
    ∀ᶠ z in 𝓝 y, pullK Φ g gi' z * jacMat Φ z = 1 :=
  hinv.mono fun z hz => by
    have e : pullK Φ g gi' z * jacMat Φ z = gi' z * pullMetric Φ g z := by
      simp only [pullK, pullMetric, Matrix.mul_assoc]
    rw [e, hz]

/-- **The derivative of the inverse Jacobian** `∂ₐ K = -K (∂ₐ J) K`. -/
theorem dMat_pullK (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y))
    (hΦ : ContDiffAt ℝ 2 Φ y) (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) (a : Fin n) :
    dMat (pullK Φ g gi') a y = -(pullK Φ g gi' y * hessMat Φ a y * pullK Φ g gi' y) := by
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hKJ := pullK_mul_jacMat_eventually hinv
  have h0 := dMat_eventually_const hKJ a
  rw [dMat_mul (differentiableAt_pullK hg hΦ hgi') hJ] at h0
  have hJK : jacMat Φ y * pullK Φ g gi' y = 1 := mul_eq_one_comm.mp hKJ.self_of_nhds
  have hd : dMat (pullK Φ g gi') a y * jacMat Φ y = -(pullK Φ g gi' y * hessMat Φ a y) :=
    eq_neg_of_add_eq_zero_left h0
  calc dMat (pullK Φ g gi') a y = dMat (pullK Φ g gi') a y * (jacMat Φ y * pullK Φ g gi' y) := by
        rw [hJK, Matrix.mul_one]
    _ = -(pullK Φ g gi' y * hessMat Φ a y * pullK Φ g gi' y) := by
        rw [← Matrix.mul_assoc, hd, Matrix.neg_mul]

theorem dconnMat_eq_dMat (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (a c : Fin n) :
    dconnMat (dchrArr g gi x) a c = dMat (fun z => connMat (chrArr g gi z) c) a x := by
  ext k l; rfl

/-- **The chain rule for the pulled-back connection**:
`∂ₐ Âc = Σᵢ (∂ₐ∂cΦⁱ) Aᵢ(Φ) + Σᵢ Jⁱ_c Σₘ Jᵐₐ (∂ₘAᵢ)(Φ)`. -/
theorem dMat_pullConnHat (h : MetricC3 g gi (Φ y)) (hΦ : ContDiffAt ℝ 2 Φ y) (a c : Fin n) :
    dMat (pullConnHat Φ g gi c) a y =
      ∑ i, hessMat Φ a y i c • connMat (chrArr g gi (Φ y)) i +
        ∑ i, jacMat Φ y i c • ∑ m, jacMat Φ y m a • dconnMat (dchrArr g gi (Φ y)) m i := by
  have hΦd : DifferentiableAt ℝ Φ y := hΦ.differentiableAt (by norm_num)
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hA : ∀ i, ∀ k l, DifferentiableAt ℝ (fun z => connMat (chrArr g gi z) i k l) (Φ y) :=
    fun i k l => h.diff_christoffel k i l
  have hAΦ : ∀ i, ∀ k l, DifferentiableAt ℝ (fun z => connMat (chrArr g gi (Φ z)) i k l) y :=
    fun i => differentiableAt_comp_entry (hA i) hΦd
  rw [show pullConnHat Φ g gi c = fun z => ∑ i, jacMat Φ z i c • connMat (chrArr g gi (Φ z)) i
    from rfl, dMat_sum _ (fun i _ p q => by
      simp only [Matrix.smul_apply, smul_eq_mul]; exact (hJ i c).fun_mul (hAΦ i p q))]
  simp only [dMat_smul (hJ _ c) (hAΦ _), Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dMat_comp (hA i) hΦd]
  rfl

theorem MetricC3.eventually_comp (h : MetricC3 g gi (Φ y)) (hΦ : ContinuousAt Φ y) :
    ∀ᶠ z in 𝓝 y, MetricC3 g gi (Φ z) :=
  hΦ.eventually h.eventually

/-- **The derivative of the pulled-back connection** at `y`, from the gauge form near `y`. -/
theorem dconnMat_pull (h : MetricC3 g gi (Φ y)) (hΦ : ContDiffAt ℝ 3 Φ y)
    (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) (a c : Fin n) :
    dconnMat (dchrArr (pullMetric Φ g) gi' y) a c =
      (-(pullK Φ g gi' y * hessMat Φ a y * pullK Φ g gi' y)) * pullConnHat Φ g gi c y *
          jacMat Φ y +
        pullK Φ g gi' y * dMat (pullConnHat Φ g gi c) a y * jacMat Φ y +
        pullK Φ g gi' y * pullConnHat Φ g gi c y * hessMat Φ a y +
        (-(pullK Φ g gi' y * hessMat Φ a y * pullK Φ g gi' y)) * hessMat Φ c y +
        pullK Φ g gi' y * dMat (hessMat Φ c) a y := by
  have hΦ2 : ContDiffAt ℝ 2 Φ y := hΦ.of_le (by norm_num)
  have hΦd : DifferentiableAt ℝ Φ y := hΦ.differentiableAt (by norm_num)
  have hN := h.metricNear
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hH : ∀ p q, DifferentiableAt ℝ (fun z => hessMat Φ c z p q) y := fun p q =>
    (contDiffAt_pd (contDiffAt_jacMat (m := 2) hΦ (by norm_num) p q) (m := 1) (by norm_num)
      c).differentiableAt (by norm_num)
  have hK := differentiableAt_pullK hN.diff hΦ2 hgi'
  have hA : ∀ i, ∀ k l, DifferentiableAt ℝ (fun z => connMat (chrArr g gi z) i k l) (Φ y) :=
    fun i k l => h.diff_christoffel k i l
  have hAh : ∀ p q, DifferentiableAt ℝ (fun z => pullConnHat Φ g gi c z p q) y := fun p q => by
    simp only [pullConnHat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact DifferentiableAt.fun_sum fun i _ =>
      (hJ i c).fun_mul (differentiableAt_comp_entry (hA i) hΦd p q)
  have hev : (fun z => connMat (chrArr (pullMetric Φ g) gi' z) c) =ᶠ[𝓝 y]
      fun z => pullK Φ g gi' z * pullConnHat Φ g gi c z * jacMat Φ z +
        pullK Φ g gi' z * hessMat Φ c z := by
    filter_upwards [h.eventually_comp hΦd.continuousAt, hΦ.eventually (by simp)] with z hz hz'
    exact connMat_pull hz.metricNear (hz'.of_le (by norm_num)) c
  rw [dconnMat_eq_dMat, dMat_congr hev a,
    dMat_add (differentiableAt_mul_entry (differentiableAt_mul_entry hK hAh) hJ)
      (differentiableAt_mul_entry hK hH),
    dMat_mul (differentiableAt_mul_entry hK hAh) hJ, dMat_mul hK hAh, dMat_mul hK hH,
    dMat_pullK hN.diff hΦ2 hgi' hinv a]
  simp only [Matrix.add_mul, hessMat]
  abel

/-- `∂ₐ ∂c J` is symmetric in `a, c` for a `C³` map. -/
theorem dMat_hessMat_symm (hΦ : ContDiffAt ℝ 3 Φ y) (a c : Fin n) :
    dMat (hessMat Φ c) a y = dMat (hessMat Φ a) c y := by
  ext p q
  simp only [dMat, hessMat, Matrix.of_apply]
  exact pd_comm (contDiffAt_jacMat (m := 2) hΦ (by norm_num) p q) a c

/-- **The curvature transformation law**: `F(Φ^* g)ₐc = K (Σₘ Σᵢ Jᵐₐ Jⁱ_c Fₘᵢ(Φ)) J`. -/
theorem curvMat_pull (h : MetricC3 g gi (Φ y)) (hΦ : ContDiffAt ℝ 3 Φ y)
    (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) (a c : Fin n) :
    curvMat (chrArr (pullMetric Φ g) gi' y) (dchrArr (pullMetric Φ g) gi' y) a c =
      pullK Φ g gi' y * (∑ m, ∑ i, (jacMat Φ y m a * jacMat Φ y i c) •
        curvMat (chrArr g gi (Φ y)) (dchrArr g gi (Φ y)) m i) * jacMat Φ y := by
  have hΦ2 : ContDiffAt ℝ 2 Φ y := hΦ.of_le (by norm_num)
  have hN := h.metricNear
  have hJK : jacMat Φ y * pullK Φ g gi' y = 1 :=
    mul_eq_one_comm.mp (pullK_mul_jacMat_eventually hinv).self_of_nhds
  have hcurv := gauge_curv_point hJK (fun c => pullConnHat Φ g gi c y) (fun c => hessMat Φ c y)
    (fun a c => dMat (pullConnHat Φ g gi c) a y) (fun a c => dMat (hessMat Φ c) a y)
    (fun a c => dMat_hessMat_symm hΦ a c) a c
  rw [curvMat, dconnMat_pull h hΦ hgi' hinv a c, dconnMat_pull h hΦ hgi' hinv c a,
    connMat_pull hN hΦ2 a, connMat_pull hN hΦ2 c, hcurv, dMat_pullConnHat h hΦ2 a c,
    dMat_pullConnHat h hΦ2 c a]
  congr 2
  simp only [pullConnHat]
  rw [pullHat_curv (J := jacMat Φ y) (fun i => connMat (chrArr g gi (Φ y)) i)
    (fun b => hessMat Φ b y) (fun m i => dconnMat (dchrArr g gi (Φ y)) m i)
    (fun a i c => hessMat_symm hΦ2 a i c) a c]
  rfl

/-- **Diffeomorphism covariance of the Ricci tensor**: for a `C³` metric `g` with `C³` inverse near
`Φ(y)`, a `C³` map `Φ` and any differentiable field `g'⁻¹` inverting `Φ^* g = Jᵀ g(Φ) J` near `y`,
`Ric(Φ^* g)_{bd}(y) = Σₗ Σⱼ Jˡ_b Jʲ_d Ric(g)_{lj}(Φ(y))`. -/
theorem ricci_pull (h : MetricC3 g gi (Φ y)) (hΦ : ContDiffAt ℝ 3 Φ y)
    (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) (b d : Fin n) :
    ricci (pullMetric Φ g) gi' b d y =
      ∑ l, ∑ j, jacMat Φ y l b * jacMat Φ y j d * ricci g gi l j (Φ y) := by
  have hJK : jacMat Φ y * pullK Φ g gi' y = 1 :=
    mul_eq_one_comm.mp (pullK_mul_jacMat_eventually hinv).self_of_nhds
  have hδ : ∀ m p, ∑ k, jacMat Φ y m k * pullK Φ g gi' y k p = if m = p then 1 else 0 :=
    fun m p => by rw [← Matrix.mul_apply, hJK, Matrix.one_apply]
  have hcol : ∀ (Y : Fin n → Matrix (Fin n) (Fin n) ℝ) (q : Fin n),
      ∑ k, (pullK Φ g gi' y * ∑ m, jacMat Φ y m k • Y m) k q = ∑ m, Y m m q := fun Y q => by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k, ∑ p, pullK Φ g gi' y k p * ∑ m, jacMat Φ y m k * Y m p q =
        ∑ k, ∑ p, ∑ m, pullK Φ g gi' y k p * (jacMat Φ y m k * Y m p q) := by
          simp only [Finset.mul_sum]
      _ = ∑ m, ∑ k, ∑ p, pullK Φ g gi' y k p * (jacMat Φ y m k * Y m p q) := sum3_rotate _
      _ = ∑ m, ∑ p, (∑ k, jacMat Φ y m k * pullK Φ g gi' y k p) * Y m p q := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ m, Y m m q := by
          simp only [hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
  have hX : ∀ k, ∑ m, ∑ i, (jacMat Φ y m k * jacMat Φ y i d) •
      curvMat (chrArr g gi (Φ y)) (dchrArr g gi (Φ y)) m i =
      ∑ m, jacMat Φ y m k • ∑ i, jacMat Φ y i d •
        curvMat (chrArr g gi (Φ y)) (dchrArr g gi (Φ y)) m i := fun k => by
    simp only [Finset.smul_sum, smul_smul]
  rw [ricci_eq_ricAt, ricAt]
  simp only [riemAt_eq_curvMat]
  rw [Finset.sum_congr rfl fun k _ => by rw [curvMat_pull h hΦ hgi' hinv k d, hX k,
    Matrix.mul_apply], Finset.sum_comm]
  simp only [← Finset.sum_mul, hcol]
  simp only [ricci_eq_ricAt, ricAt, riemAt_eq_curvMat, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

end CurvatureCovariance

/-! ### Covariance of the Laplacian and of the stress -/

section LaplacianCovariance

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem contDiffAt_pd' {m k : WithTop ℕ∞} {f : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ k f x) (hmk : m + 1 ≤ k) (i : Fin n) : ContDiffAt ℝ m (pd i f) x :=
  (hf.fderiv_right hmk).clm_apply contDiffAt_const

theorem pd_smul_fun {f : (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) (b : Fin n) :
    pd b (fun z => f z • v z) x = pd b f x • v x + f x • pd b v x := by
  have h : HasFDerivAt (fun z => f z • v z)
      (f x • fderiv ℝ v x + (fderiv ℝ f x).smulRight (v x)) x :=
    hf.hasFDerivAt.smul hv.hasFDerivAt
  rw [pd_of_hasFDerivAt h, pd, pd]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply]
  rw [add_comm]

theorem pd_sum_fun {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    pd i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd i (f k) x := by
  rw [pd_of_hasFDerivAt (HasFDerivAt.fun_sum fun k hk => (hf k hk).hasFDerivAt)]
  simp only [FunLike.coe_sum, Finset.sum_apply, pd]

variable {g gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Φ : (Fin n → ℝ) → Fin n → ℝ}
  {y : Fin n → ℝ}

/-- **The pulled-back inverse metric**: `J g'⁻¹ Jᵀ = g⁻¹(Φ)` when `g'⁻¹` inverts the pullback. -/
theorem jacMat_mul_inv_transpose (hgN : MetricNear g gi (Φ y))
    (hinv : gi' y * pullMetric Φ g y = 1) :
    jacMat Φ y * gi' y * (jacMat Φ y)ᵀ = gi (Φ y) := by
  set J := jacMat Φ y
  set G := g (Φ y)
  have hKJ : gi' y * Jᵀ * G * J = 1 := by
    rw [← hinv]; simp only [pullMetric, J, G, Matrix.mul_assoc]
  have hJK : J * (gi' y * Jᵀ * G) = 1 := mul_eq_one_comm.mp (by rw [← hKJ, Matrix.mul_assoc])
  have hPG : J * gi' y * Jᵀ * G = 1 := by
    rw [← hJK]; simp only [Matrix.mul_assoc]
  have hGH : G * gi (Φ y) = 1 := mul_eq_one_comm.mp hgN.inv_mul
  calc J * gi' y * Jᵀ = J * gi' y * Jᵀ * (G * gi (Φ y)) := by rw [hGH, Matrix.mul_one]
    _ = gi (Φ y) := by rw [← Matrix.mul_assoc, hPG, Matrix.one_mul]

/-- **Diffeomorphism covariance of the covariant Laplacian**: `Δ_{Φ^* g} (Y ∘ Φ) = (Δ_g Y) ∘ Φ`. -/
theorem covLap_pull (hgN : MetricNear g gi (Φ y)) (hΦ : ContDiffAt ℝ 2 Φ y)
    {Y : (Fin n → ℝ) → W} (hY : ContDiffAt ℝ 2 Y (Φ y))
    (hinv : gi' y * pullMetric Φ g y = 1) :
    covLap (pullMetric Φ g) gi' (fun z => Y (Φ z)) y = covLap g gi Y (Φ y) := by
  have hΦd : DifferentiableAt ℝ Φ y := hΦ.differentiableAt (by norm_num)
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hYΦ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ Y (Φ z) ∧ DifferentiableAt ℝ Φ z :=
    (hΦd.continuousAt.eventually ((hY.eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by norm_num))).and
      ((hΦ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num))
  have hdY : ∀ m, DifferentiableAt ℝ (pd m Y) (Φ y) := fun m =>
    (contDiffAt_pd' (m := 1) hY (by norm_num) m).differentiableAt (by norm_num)
  have h1 : ∀ k, pd k (fun z => Y (Φ z)) y = ∑ m, jacMat Φ y m k • pd m Y (Φ y) := fun k =>
    pd_comp (hY.differentiableAt (by norm_num)) hΦd k
  have h2 : ∀ b c, pd b (pd c fun z => Y (Φ z)) y = ∑ m, hessMat Φ b y m c • pd m Y (Φ y) +
      ∑ m, jacMat Φ y m c • ∑ i, jacMat Φ y i b • pd i (pd m Y) (Φ y) := fun b c => by
    have hev : pd c (fun z => Y (Φ z)) =ᶠ[𝓝 y]
        fun z => ∑ m, jacMat Φ z m c • pd m Y (Φ z) :=
      hYΦ.mono fun z hz => pd_comp hz.1 hz.2 c
    rw [pd_congr hev b, pd_sum_fun (f := fun m z => jacMat Φ z m c • pd m Y (Φ z)) _
      (fun m _ => (hJ m c).smul ((hdY m).comp y hΦd))]
    rw [Finset.sum_congr rfl fun m _ => pd_smul_fun (f := fun z => jacMat Φ z m c)
      (v := fun z => pd m Y (Φ z)) (hJ m c) ((hdY m).comp y hΦd) b, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [pd_comp (hdY m) hΦd b]
  have hJK : jacMat Φ y * pullK Φ g gi' y = 1 := by
    refine mul_eq_one_comm.mp ?_
    rw [← hinv]; simp only [pullK, pullMetric, Matrix.mul_assoc]
  have hδ : ∀ i p, ∑ a, jacMat Φ y i a * pullK Φ g gi' y a p = if i = p then 1 else 0 :=
    fun i p => by rw [← Matrix.mul_apply, hJK, Matrix.one_apply]
  have hW : ∀ b c m, ∑ a, christoffel (pullMetric Φ g) gi' a b c y * jacMat Φ y m a =
      ∑ m', ∑ j, christoffel g gi m m' j (Φ y) * jacMat Φ y m' b * jacMat Φ y j c +
        hessMat Φ b y m c := fun b c m => by
    simp only [christoffel_pull hgN hΦ]
    calc ∑ a, (∑ p, pullK Φ g gi' y a p * (∑ m', ∑ j, christoffel g gi p m' j (Φ y) *
          jacMat Φ y m' b * jacMat Φ y j c + hessMat Φ b y p c)) * jacMat Φ y m a =
        ∑ p, (∑ a, jacMat Φ y m a * pullK Φ g gi' y a p) * (∑ m', ∑ j,
          christoffel g gi p m' j (Φ y) * jacMat Φ y m' b * jacMat Φ y j c +
            hessMat Φ b y p c) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
          simp only [hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
  have hchr : ∀ b c, ∑ a, christoffel (pullMetric Φ g) gi' a b c y •
      pd a (fun z => Y (Φ z)) y = ∑ p, (∑ m, ∑ j, christoffel g gi p m j (Φ y) *
        jacMat Φ y m b * jacMat Φ y j c + hessMat Φ b y p c) • pd p Y (Φ y) := fun b c => by
    simp only [h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul, hW b c m]
  have hhess : ∀ b c, covHessAt (gi' y) (fun l => dMat (pullMetric Φ g) l y)
      (fun k => pd k (fun z => Y (Φ z)) y) (fun i j => pd i (pd j fun z => Y (Φ z)) y) b c =
      ∑ i, ∑ m, (jacMat Φ y i b * jacMat Φ y m c) •
        covHessAt (gi (Φ y)) (fun l => dMat g l (Φ y)) (fun k => pd k Y (Φ y))
          (fun i j => pd i (pd j Y) (Φ y)) i m := fun b c => by
    have e : ∑ k, chrAt (gi' y) (fun l => dMat (pullMetric Φ g) l y) k b c •
        pd k (fun z => Y (Φ z)) y = ∑ a, christoffel (pullMetric Φ g) gi' a b c y •
          pd a (fun z => Y (Φ z)) y := rfl
    have e1 : ∑ m, jacMat Φ y m c • ∑ i, jacMat Φ y i b • pd i (pd m Y) (Φ y) =
        ∑ i, ∑ m, (jacMat Φ y i b * jacMat Φ y m c) • pd i (pd m Y) (Φ y) := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    have e2 : ∑ p, (∑ m, ∑ j, christoffel g gi p m j (Φ y) * jacMat Φ y m b *
        jacMat Φ y j c + hessMat Φ b y p c) • pd p Y (Φ y) =
        ∑ i, ∑ m, ∑ k, (jacMat Φ y i b * jacMat Φ y m c *
          chrAt (gi (Φ y)) (fun l => dMat g l (Φ y)) k i m) • pd k Y (Φ y) +
        ∑ p, hessMat Φ b y p c • pd p Y (Φ y) := by
      simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul, christoffel]
      congr 1
      rw [sum3_rotate']
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun k _ => by congr 1; ring
    simp only [covHessAt]
    rw [e, hchr b c, h2 b c, e1, e2]
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    abel
  rw [covLap, covLapAt, covLap, covLapAt]
  simp only [hhess, Finset.smul_sum, smul_smul]
  calc ∑ b, ∑ c, ∑ i, ∑ m, (gi' y b c * (jacMat Φ y i b * jacMat Φ y m c)) •
        covHessAt (gi (Φ y)) (fun l => dMat g l (Φ y)) (fun k => pd k Y (Φ y))
          (fun i j => pd i (pd j Y) (Φ y)) i m =
      ∑ i, ∑ m, (∑ b, ∑ c, gi' y b c * (jacMat Φ y i b * jacMat Φ y m c)) •
        covHessAt (gi (Φ y)) (fun l => dMat g l (Φ y)) (fun k => pd k Y (Φ y))
          (fun i j => pd i (pd j Y) (Φ y)) i m := by
        simp only [Finset.sum_smul]
        calc _ = ∑ b, ∑ i, ∑ m, ∑ c, (gi' y b c * (jacMat Φ y i b * jacMat Φ y m c)) •
              covHessAt (gi (Φ y)) (fun l => dMat g l (Φ y)) (fun k => pd k Y (Φ y))
                (fun i j => pd i (pd j Y) (Φ y)) i m :=
              Finset.sum_congr rfl fun b _ => sum3_rotate' _
          _ = _ := sum3_rotate' _
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
        congr 1
        rw [← jacMat_mul_inv_transpose hgN hinv]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- **Covariance of the stress** `T(Y ∘ Φ)_{ab} = Jᵐₐ Jⁱ_b T(Y)ₘᵢ(Φ)`. -/
theorem stressT_pull (B : W →L[ℝ] W →L[ℝ] ℝ) {Y : (Fin n → ℝ) → W}
    (hY : DifferentiableAt ℝ Y (Φ y)) (hΦ : DifferentiableAt ℝ Φ y) (a b : Fin n) :
    stressT B (fun z => Y (Φ z)) a b y =
      ∑ m, ∑ i, jacMat Φ y m a * jacMat Φ y i b * stressT B Y m i (Φ y) := by
  simp only [stressT, pd_comp hY hΦ, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Invariance of the trace** `g'^{ab} (Φ^* T)_{ab} = g^{mi} Tₘᵢ(Φ)`. -/
theorem trace_pull (hgN : MetricNear g gi (Φ y)) (hinv : gi' y * pullMetric Φ g y = 1)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, gi' y a b * ∑ m, ∑ i, jacMat Φ y m a * jacMat Φ y i b * T m i =
      ∑ m, ∑ i, gi (Φ y) m i * T m i := by
  rw [← jacMat_mul_inv_transpose hgN hinv]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ a, ∑ m, ∑ i, ∑ b, gi' y a b * (jacMat Φ y m a * jacMat Φ y i b * T m i) :=
        Finset.sum_congr rfl fun a _ => sum3_rotate' _
    _ = ∑ m, ∑ i, ∑ a, ∑ b, gi' y a b * (jacMat Φ y m a * jacMat Φ y i b * T m i) :=
        sum3_rotate' _
    _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

end LaplacianCovariance

/-! ### Germ congruence -/

section Congruence

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g g' gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

theorem christoffel_congr (hg : g =ᶠ[𝓝 x] g') (hgi : gi =ᶠ[𝓝 x] gi') (k i j : Fin n) :
    christoffel g gi k i j =ᶠ[𝓝 x] christoffel g' gi' k i j := by
  filter_upwards [hg.eventuallyEq_nhds, hgi] with z hz hz'
  have e : (fun l => dMat g l z) = fun l => dMat g' l z := funext fun l => dMat_congr hz l
  rw [christoffel, christoffel, hz', e]

theorem riemann_congr (hg : g =ᶠ[𝓝 x] g') (hgi : gi =ᶠ[𝓝 x] gi') (k l i j : Fin n) :
    riemann g gi k l i j x = riemann g' gi' k l i j x := by
  have hc := fun k i j => (christoffel_congr hg hgi k i j).self_of_nhds
  rw [riemann, riemann, pd_congr (christoffel_congr hg hgi k j l) i,
    pd_congr (christoffel_congr hg hgi k i l) j]
  simp only [hc]

/-- The Ricci tensor at `x` depends only on the germs of the metric and its inverse at `x`. -/
theorem ricci_congr (hg : g =ᶠ[𝓝 x] g') (hgi : gi =ᶠ[𝓝 x] gi') (l j : Fin n) :
    ricci g gi l j x = ricci g' gi' l j x := by
  simp only [ricci, riemann_congr hg hgi]

/-- The covariant Laplacian at `x` depends only on the germ of the metric and the value of the
inverse at `x`. -/
theorem covLap_congr (hg : g =ᶠ[𝓝 x] g') (hgi : gi x = gi' x) (Y : (Fin n → ℝ) → W) :
    covLap g gi Y x = covLap g' gi' Y x := by
  have e : (fun l => dMat g l x) = fun l => dMat g' l x := funext fun l => dMat_congr hg l
  rw [covLap, covLap, hgi, e]

theorem curvedTrace_pull (B : W →L[ℝ] W →L[ℝ] ℝ) {Φ : (Fin n → ℝ) → Fin n → ℝ}
    (hgN : MetricNear g gi (Φ x)) (hinv : gi' x * pullMetric Φ g x = 1) {Y : (Fin n → ℝ) → W}
    (hY : DifferentiableAt ℝ Y (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    curvedTrace gi' B (fun z => Y (Φ z)) x = curvedTrace gi B Y (Φ x) := by
  simp only [curvedTrace, stressT_pull B hY hΦ]
  exact trace_pull hgN hinv _

end Congruence

/-! ### The Kelvin inversion `x = y / |y|²` -/

section Kelvin

theorem radS_eq_sqR_fun : radS = sqR := funext radS_eq_sqR

theorem kelvin_apply (y : Fin 3 → ℝ) (i : Fin 3) : kelvin y i = (radS y)⁻¹ * y i := rfl

theorem contDiffAt_radS_inv {k : WithTop ℕ∞} {y : Fin 3 → ℝ} (hy : radS y ≠ 0) :
    ContDiffAt ℝ k (fun z => (radS z)⁻¹) y := by
  have h : ContDiffAt ℝ k radS y := by
    rw [radS_eq_sqR_fun]; exact (contDiff_sqR.contDiffAt).of_le le_top
  exact h.inv hy

theorem eventually_radS_ne_zero {y : Fin 3 → ℝ} (hy : radS y ≠ 0) :
    ∀ᶠ z in 𝓝 y, radS z ≠ 0 := by
  have h : ContinuousAt radS y := by
    rw [radS_eq_sqR_fun]; exact contDiff_sqR.continuous.continuousAt
  exact h.eventually_ne hy

/-- The Kelvin inversion is smooth away from the origin. -/
theorem contDiffAt_kelvin {k : WithTop ℕ∞} {y : Fin 3 → ℝ} (hy : radS y ≠ 0) :
    ContDiffAt ℝ k kelvin y :=
  contDiffAt_pi.2 fun i => (contDiffAt_radS_inv hy).mul
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).contDiffAt)

theorem pd_inv_fun {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hx : f x ≠ 0) (a : Fin n) : pd a (fun z => (f z)⁻¹) x = -(f x ^ 2)⁻¹ * pd a f x := by
  have h := (hasDerivAt_inv hx).comp_hasFDerivAt x hf.hasFDerivAt
  rw [pd_of_hasFDerivAt (f := fun z => (f z)⁻¹) h, pd]
  simp only [_root_.smul_apply, smul_eq_mul]

/-- **The Jacobian of the Kelvin inversion** `DΦ(y) = |y|⁻² Σ(y)`, `Σ = I - 2 ŷ ŷᵀ`. -/
theorem jacMat_kelvin {y : Fin 3 → ℝ} (hy : radS y ≠ 0) :
    jacMat kelvin y = (radS y)⁻¹ • reflMat y := by
  ext i a
  have hrd : DifferentiableAt ℝ radS y := by
    rw [radS_eq_sqR_fun]; exact contDiff_sqR.differentiable (by simp) y
  have hpd : pd a radS y = 2 * y a := by rw [radS_eq_sqR_fun, pd_sqR]
  have e : jacMat kelvin y i a = pd a (fun z => (radS z)⁻¹ * z i) y := rfl
  rw [e, pd_mul (f := fun z => (radS z)⁻¹) (hrd.inv hy) (differentiableAt_coord i y),
    pd_inv_fun hrd hy, hpd, pd_coord]
  simp only [reflMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply,
    smul_eq_mul]
  ring

theorem reflMat_mul_self {y : Fin 3 → ℝ} (hy : radS y ≠ 0) : reflMat y * reflMat y = 1 := by
  have hs : radS y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [radS_eq_sqR, sqR, Fin.sum_univ_three]
  ext i j
  simp only [reflMat, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> rw [hs] <;> ring

/-- `invSq` at the inverted point is `|y|⁴`. -/
theorem invSq_kelvin {y : Fin 3 → ℝ} (hy : radS y ≠ 0) : invSq (kelvin y) = radS y ^ 2 := by
  rw [invSq, ← radS_eq_sqR, radS_kelvin]
  field_simp

/-- **The physical metric is the Kelvin pullback of the compact physical metric**:
`Φ^*(s⁻² g) = Σ g(Φ) Σ` for the inversion `Φ(y) = y / |y|²`. -/
theorem pullMetric_kelvin {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}
    (hy : radS y ≠ 0) : pullMetric kelvin (confMetric invSq g) y = kelvinMetric g y := by
  rw [pullMetric, jacMat_kelvin hy, confMetric, kelvinMetric, Matrix.transpose_smul,
    reflMat_transpose, invSq_kelvin hy]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (radS y)⁻¹ * (radS y ^ 2 * (radS y)⁻¹) = 1 by field_simp, one_smul]

/-- The inverse of the physical metric, `Σ g⁻¹(Φ) Σ`. -/
noncomputable def kelvinInv (gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  reflMat y * gi (kelvin y) * reflMat y

theorem kelvinInv_mul_kelvinMetric {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {y : Fin 3 → ℝ} (hy : radS y ≠ 0) (h : gi (kelvin y) * g (kelvin y) = 1) :
    kelvinInv gi y * kelvinMetric g y = 1 := by
  have hS := reflMat_mul_self hy
  calc kelvinInv gi y * kelvinMetric g y =
      reflMat y * gi (kelvin y) * (reflMat y * reflMat y) * g (kelvin y) * reflMat y := by
        simp only [kelvinInv, kelvinMetric, Matrix.mul_assoc]
    _ = 1 := by
        rw [hS, Matrix.mul_one, Matrix.mul_assoc (reflMat y), h, Matrix.mul_one, hS]

theorem differentiableAt_reflMat {y : Fin 3 → ℝ} (hy : radS y ≠ 0) (p q : Fin 3) :
    DifferentiableAt ℝ (fun z => reflMat z p q) y := by
  have h : ContDiffAt ℝ 1 (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) p q -
      2 * (radS z)⁻¹ * (z p * z q)) y :=
    contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_radS_inv hy)).mul
      (((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) p).mul
        (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) q)).contDiffAt))
  refine (h.differentiableAt (by norm_num)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  simp only [reflMat, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

theorem differentiableAt_kelvinInv {gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {y : Fin 3 → ℝ} (hy : radS y ≠ 0)
    (hgi : ∀ a b, DifferentiableAt ℝ (fun x => gi x a b) (kelvin y)) (p q : Fin 3) :
    DifferentiableAt ℝ (fun z => kelvinInv gi z p q) y :=
  differentiableAt_mul_entry (differentiableAt_mul_entry (differentiableAt_reflMat hy)
    (differentiableAt_comp_entry hgi ((contDiffAt_kelvin (k := 1) hy).differentiableAt
      (by norm_num)))) (differentiableAt_reflMat hy) p q

/-- **The Kelvin transformation of the Ricci tensor**: on the physical exterior, the Ricci tensor
of `γ = Σ g(Φ) Σ` is the pullback `Jˡ_b Jʲ_d Ric(s⁻² g)_{lj}(Φ)` of the compact physical one. -/
theorem ricci_kelvin {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ}
    (hy : radS y ≠ 0) (h : MetricC3 (confMetric invSq g) (confInv invSq gi) (kelvin y))
    (hgi : ∀ a b, DifferentiableAt ℝ (fun x => gi x a b) (kelvin y))
    (hinv : ∀ᶠ x in 𝓝 (kelvin y), gi x * g x = 1) (b d : Fin 3) :
    ricci (kelvinMetric g) (kelvinInv gi) b d y = ∑ l, ∑ j, jacMat kelvin y l b *
      jacMat kelvin y j d * ricci (confMetric invSq g) (confInv invSq gi) l j (kelvin y) := by
  have hK : ContDiffAt ℝ 3 kelvin y := contDiffAt_kelvin hy
  have hev : kelvinMetric g =ᶠ[𝓝 y] pullMetric kelvin (confMetric invSq g) :=
    (eventually_radS_ne_zero hy).mono fun z hz => (pullMetric_kelvin hz).symm
  rw [ricci_congr hev EventuallyEq.rfl]
  refine ricci_pull h hK (differentiableAt_kelvinInv hy hgi) ?_ b d
  filter_upwards [eventually_radS_ne_zero hy, hK.continuousAt.eventually hinv] with z hz hz'
  rw [pullMetric_kelvin hz]
  exact kelvinInv_mul_kelvinMetric hz hz'

/-- **The Kelvin transformation of the Laplacian**: `Δ_γ (Y ∘ Φ) = (Δ_{s⁻² g} Y) ∘ Φ`. -/
theorem covLap_kelvin {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {y : Fin 3 → ℝ} (hy : radS y ≠ 0)
    (hN : MetricNear (confMetric invSq g) (confInv invSq gi) (kelvin y))
    (hinv : gi (kelvin y) * g (kelvin y) = 1) {Y : (Fin 3 → ℝ) → W}
    (hY : ContDiffAt ℝ 2 Y (kelvin y)) :
    covLap (kelvinMetric g) (kelvinInv gi) (fun z => Y (kelvin z)) y =
      covLap (confMetric invSq g) (confInv invSq gi) Y (kelvin y) := by
  have hev : kelvinMetric g =ᶠ[𝓝 y] pullMetric kelvin (confMetric invSq g) :=
    (eventually_radS_ne_zero hy).mono fun z hz => (pullMetric_kelvin hz).symm
  rw [covLap_congr hev rfl]
  refine covLap_pull hN (contDiffAt_kelvin hy) hY ?_
  rw [pullMetric_kelvin hy]
  exact kelvinInv_mul_kelvinMetric hy hinv

theorem kelvinInv_mul_pullMetric {g gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {y : Fin 3 → ℝ} (hy : radS y ≠ 0) (hinv : gi (kelvin y) * g (kelvin y) = 1) :
    kelvinInv gi y * pullMetric kelvin (confMetric invSq g) y = 1 := by
  rw [pullMetric_kelvin hy]; exact kelvinInv_mul_kelvinMetric hy hinv

end Kelvin

/-! ### The physical exterior: Ricci–Ernst equations after Kelvin inversion -/

section PhysicalExterior

open XSpace

variable {U : Pot2} {y : Fin 3 → ℝ}

theorem kelvin_mem_punctCube (hy : 4 < eucR y) : kelvin y ∈ punctCube := by
  refine ⟨kelvin_mem_box hy, fun h => ?_⟩
  have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
  have e := radS_kelvin y
  rw [h, show radS (0 : Fin 3 → ℝ) = 0 by simp [radS]] at e
  exact hy0 (inv_eq_zero.mp e.symm)

/-- The exterior Ernst map `Y(y) = (Z_M, Z_J, χ)` of the compact potentials at `x = y / |y|²`. -/
noncomputable def kelvinErnstY (uM uJ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ernstY uM uJ (kelvin y)

theorem inv_gEv_mul_eventually (hU : ‖U‖ ≤ delta0) {x : Fin 3 → ℝ} (hx : x ∈ openCube) :
    ∀ᶠ z in 𝓝 x, (gEv U z)⁻¹ * gEv U z = 1 := by
  filter_upwards [openCube_mem_nhds hx] with z hz
  rw [inv_gEv hU (inBox_of_mem_openCube hz)]
  exact giEv_mul_gEv hU (inBox_of_mem_openCube hz)

/-- **The exterior Ricci–Ernst equation** `Ric_γ = 2 ⟨dY, dY⟩_{2,1}` for the physical metric
`γ = Σ g(Φ) Σ` of the prescribed-moment solution on `{|y| > 4}`, from the compact equation
`ricci_gEv_eq_ernstStress` by the Kelvin covariance `ricci_kelvin`. -/
theorem ricci_kelvin_gEv (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hy : 4 < eucR y) (b d : Fin 3) :
    ricci (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹) b d y =
      stressT minkowski21L (kelvinErnstY (evalX U.1) (evalX U.2)) b d y := by
  have hx := kelvin_mem_punctCube hy
  have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
  have huM : ContDiffAt ℝ 2 (evalX U.1) (kelvin y) := (analyticAt_evalX U.1 hx.1).contDiffAt
  have huJ : ContDiffAt ℝ 2 (evalX U.2) (kelvin y) := (analyticAt_evalX U.2 hx.1).contDiffAt
  rw [ricci_kelvin hy0 (metricC3_phys_gEv hU hx.1 hx.2)
    (fun a b => (analyticAt_gEv_inv hU hx.1 a b).differentiableAt)
    (inv_gEv_mul_eventually hU hx.1)]
  simp only [ricci_gEv_eq_ernstStress hU hlap hx.1 hx.2]
  rw [show kelvinErnstY (evalX U.1) (evalX U.2) = fun z => ernstY (evalX U.1) (evalX U.2)
    (kelvin z) from rfl, stressT_pull minkowski21L
    ((contDiffAt_ernstY hx.2 huM huJ).differentiableAt (by norm_num))
    ((contDiffAt_kelvin (k := 1) hy0).differentiableAt (by norm_num))]
  simp only [stressT_ernstY hx.2 huM huJ]

/-- The compact Ernst equations in vector form, `Δ Y = 2λ Y` with `λ = tr T`. -/
theorem covLap_ernstY_gEv (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) {x : Fin 3 → ℝ} (hx : x ∈ punctCube) :
    covLap (confMetric invSq (gEv U)) (confInv invSq fun y => (gEv U y)⁻¹)
        (ernstY (evalX U.1) (evalX U.2)) x =
      (2 * curvedTrace (confInv invSq fun y => (gEv U y)⁻¹) minkowski21L
        (ernstY (evalX U.1) (evalX U.2)) x) • ernstY (evalX U.1) (evalX U.2) x := by
  set γ := confMetric invSq (gEv U) with hγ
  set γi := confInv invSq fun y => (gEv U y)⁻¹ with hγi
  set uM := evalX U.1
  set uJ := evalX U.2
  have huc : ∀ y ∈ openCube, ContDiffAt ℝ 2 uM y ∧ ContDiffAt ℝ 2 uJ y := fun y hy =>
    ⟨(analyticAt_evalX U.1 hy).contDiffAt, (analyticAt_evalX U.2 hy).contDiffAt⟩
  have hY : ContDiffOn ℝ 2 (ernstY uM uJ) punctCube := fun y hy =>
    (contDiffAt_ernstY hy.2 (huc y hy.1).1 (huc y hy.1).2).contDiffWithinAt
  have hZ : ∀ u ∈ [uM, uJ], ∀ k : Fin 3,
      (fun y => ernstY uM uJ y k) = (fun y => √(sqR y) * u y) →
      covLap γ γi (fun y => ernstY uM uJ y k) x =
        2 * curvedTrace γi minkowski21L (ernstY uM uJ) x * ernstY uM uJ x k := by
    intro u hu k hk
    have hcur : curvedTrace γi minkowski21L (ernstY uM uJ) x =
        ∑ a, ∑ b, γi x a b * ernstStress uM uJ x a b := by
      simp only [curvedTrace, stressT_ernstY hx.2 (huc x hx.1).1 (huc x hx.1).2]
    have huc' : ContDiffAt ℝ 2 u x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact (huc x hx.1).1
      · exact (huc x hx.1).2
    rw [hk, covLap_phys_ernst_gEv hU hlap hx.1 hx.2 hu huc', hcur, congrFun hk x]
  exact (curved_chi_equation isOpen_punctCube hY (fun y _ => ernstY_hyperboloid uM uJ y) hx γ γi
    (hZ uM (by simp) 0 rfl) (hZ uJ (by simp) 1 rfl)
    (by simp only [ernstY, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact half_pos (Real.sqrt_pos.mpr (ernstD_pos x)))).2

/-- **The exterior Ernst equations** `Δ_γ Y = 2 λ Y`, `λ = tr_γ T`, on `{|y| > 4}`, from the
compact equations by the Kelvin covariance of the Laplacian and of the trace. -/
theorem covLap_kelvin_gEv (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hy : 4 < eucR y) :
    covLap (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹)
        (kelvinErnstY (evalX U.1) (evalX U.2)) y =
      (2 * curvedTrace (kelvinInv fun x => (gEv U x)⁻¹) minkowski21L
        (kelvinErnstY (evalX U.1) (evalX U.2)) y) • kelvinErnstY (evalX U.1) (evalX U.2) y := by
  have hx := kelvin_mem_punctCube hy
  have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
  have h := metricC3_phys_gEv hU hx.1 hx.2
  have huM : ContDiffAt ℝ 2 (evalX U.1) (kelvin y) := (analyticAt_evalX U.1 hx.1).contDiffAt
  have huJ : ContDiffAt ℝ 2 (evalX U.2) (kelvin y) := (analyticAt_evalX U.2 hx.1).contDiffAt
  have hYc := contDiffAt_ernstY hx.2 huM huJ
  have hinvx := (inv_gEv_mul_eventually hU hx.1).self_of_nhds
  rw [show kelvinErnstY (evalX U.1) (evalX U.2) = fun z => ernstY (evalX U.1) (evalX U.2)
    (kelvin z) from rfl, covLap_kelvin hy0 h.metricNear hinvx hYc,
    covLap_ernstY_gEv hU hlap hx, curvedTrace_pull minkowski21L h.metricNear
      (kelvinInv_mul_pullMetric hy0 hinvx) (hYc.differentiableAt (by norm_num))
      ((contDiffAt_kelvin (k := 1) hy0).differentiableAt (by norm_num))]

end PhysicalExterior

/-! ### From the Ernst sigma model to `(V, ω)` -/

section SigmaModel

variable {n : ℕ} {g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

/-- The inverse-metric pairing `Q(u, v) = gⁱʲ uᵢ vⱼ`. -/
noncomputable def invQuad (H : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * (u i * v j)

/-- The coordinate gradient `(∂ᵢ f)ᵢ`. -/
noncomputable def grad (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => pd i f x

theorem invQuad_smul_left (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u v : Fin n → ℝ) :
    invQuad H (c • u) v = c * invQuad H u v := by
  simp only [invQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem invQuad_smul_right (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u v : Fin n → ℝ) :
    invQuad H u (c • v) = c * invQuad H u v := by
  simp only [invQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem invQuad_add_left (H : Matrix (Fin n) (Fin n) ℝ) (u u' v : Fin n → ℝ) :
    invQuad H (u + u') v = invQuad H u v + invQuad H u' v := by
  simp only [invQuad, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem invQuad_add_right (H : Matrix (Fin n) (Fin n) ℝ) (u v v' : Fin n → ℝ) :
    invQuad H u (v + v') = invQuad H u v + invQuad H u v' := by
  simp only [invQuad, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem invQuad_comm {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (u v : Fin n → ℝ) :
    invQuad H u v = invQuad H v u := by
  simp only [invQuad]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [symm_apply_of_transpose hH j i]; ring

theorem covLap_congr_fun {f f' : (Fin n → ℝ) → ℝ} (h : f =ᶠ[𝓝 x] f') :
    covLap g gi f x = covLap g gi f' x := by
  have h1 : ∀ k, pd k f x = pd k f' x := fun k => pd_congr h k
  have h2 : ∀ i j, pd i (pd j f) x = pd i (pd j f') x := fun i j =>
    pd_congr (h.eventuallyEq_nhds.mono fun z hz => pd_congr hz j) i
  simp only [covLap, h1, h2]

theorem grad_congr {f f' : (Fin n → ℝ) → ℝ} (h : f =ᶠ[𝓝 x] f') : grad f x = grad f' x :=
  funext fun k => pd_congr h k

/-- **The chain rule for the covariant Laplacian**:
`Δ (φ ∘ P) = φ'(P) Δ P + φ''(P) |dP|²_g`. -/
theorem covLap_comp_real {P : (Fin n → ℝ) → ℝ} (hP : ContDiffAt ℝ 2 P x) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ᶠ t in 𝓝 (P x), HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' (φ'' (P x)) (P x)) :
    covLap g gi (fun z => φ (P z)) x =
      φ' (P x) * covLap g gi P x + φ'' (P x) * invQuad (gi x) (grad P x) (grad P x) := by
  have hPd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ P z :=
    (hP.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hφP : ∀ᶠ z in 𝓝 x, HasDerivAt φ (φ' (P z)) (P z) := hP.continuousAt.eventually hφ
  have h1 : ∀ᶠ z in 𝓝 x, ∀ j, pd j (fun z => φ (P z)) z = φ' (P z) * pd j P z :=
    (hPd.and hφP).mono fun z hz j => by
      rw [pd_of_hasFDerivAt (f := fun z => φ (P z)) (hz.2.comp_hasFDerivAt z hz.1.hasFDerivAt),
        pd]
      simp only [_root_.smul_apply, smul_eq_mul]
  have hdP : ∀ j, DifferentiableAt ℝ (pd j P) x := fun j =>
    (contDiffAt_pd (m := 1) hP (by norm_num) j).differentiableAt (by norm_num)
  have hPx : DifferentiableAt ℝ P x := hP.differentiableAt (by norm_num)
  have hφ'P : DifferentiableAt ℝ (fun z => φ' (P z)) x := hφ'.differentiableAt.comp x hPx
  have hpdφ'P : ∀ i, pd i (fun z => φ' (P z)) x = φ'' (P x) * pd i P x := fun i => by
    rw [pd_of_hasFDerivAt (f := fun z => φ' (P z)) (hφ'.comp_hasFDerivAt x hPx.hasFDerivAt), pd]
    simp only [_root_.smul_apply, smul_eq_mul]
  have h2 : ∀ i j, pd i (pd j fun z => φ (P z)) x =
      φ'' (P x) * pd i P x * pd j P x + φ' (P x) * pd i (pd j P) x := fun i j => by
    have hev : pd j (fun z => φ (P z)) =ᶠ[𝓝 x] fun z => φ' (P z) * pd j P z :=
      h1.mono fun z hz => hz j
    rw [pd_congr hev i, pd_mul hφ'P (hdP j), hpdφ'P]
  have h1x := h1.self_of_nhds
  simp only [covLap, covLapAt, covHessAt, smul_eq_mul, h1x, h2, invQuad, grad]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j * (φ' (P x) * pd k P x) =
      φ' (P x) * ∑ k, chrAt (gi x) (fun l => dMat g l x) k i j * pd k P x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]; ring

/-- The Kaluza–Klein norm `V = (2 (χ + Z_M))⁻¹` of an Ernst map `Y = (Z_M, Z_J, χ)`. -/
noncomputable def ernstVf (Y : (Fin n → ℝ) → Fin 3 → ℝ) (z : Fin n → ℝ) : ℝ :=
  ernstV (Y z 0) (Y z 1)

/-- The twist potential `ω = 2 V Z_J` of an Ernst map. -/
noncomputable def ernstOmegaf (Y : (Fin n → ℝ) → Fin 3 → ℝ) (z : Fin n → ℝ) : ℝ :=
  ernstOmega (Y z 0) (Y z 1)

theorem pd_comp_component {Y : (Fin n → ℝ) → Fin 3 → ℝ} (hY : DifferentiableAt ℝ Y x)
    (a : Fin n) (k : Fin 3) : pd a Y x k = pd a (fun z => Y z k) x :=
  pd_apply_pi hY a k

/-- **The Ernst stress in `(V, ω)` form**: on the hyperboloid (`χ = √(¼ + Z_M² + Z_J²)`),
`2 ⟨dY, dY⟩_{2,1} = (dV ⊗ dV + dω ⊗ dω) / (2 V²)`. -/
theorem stressT_ernst_Vω {Y : (Fin n → ℝ) → Fin 3 → ℝ} (hY : DifferentiableAt ℝ Y x)
    (hχ : ∀ᶠ z in 𝓝 x, Y z 2 = ernstChi (Y z 0) (Y z 1)) (a b : Fin n) :
    stressT minkowski21L Y a b x =
      (pd a (ernstVf Y) x * pd b (ernstVf Y) x + pd a (ernstOmegaf Y) x * pd b (ernstOmegaf Y) x) /
        (2 * ernstVf Y x ^ 2) := by
  have hc : ∀ k, DifferentiableAt ℝ (fun z => Y z k) x := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).differentiableAt.comp x hY
  have h := ernst_metric_pullback (hc 0) (hc 1) (Pi.single a 1) (Pi.single b 1)
  have hχa : ∀ c, pd c (fun z => Y z 2) x = pd c (fun z => ernstChi (Y z 0) (Y z 1)) x :=
    fun c => pd_congr hχ c
  simp only [stressT, minkowski21L_apply, minkowski21, pd_comp_component hY, hχa]
  rw [show ernstVf Y = fun z => ernstV (Y z 0) (Y z 1) from rfl,
    show ernstOmegaf Y = fun z => ernstOmega (Y z 0) (Y z 1) from rfl]
  simp only [pd]
  rw [h]

/-- **The Ernst equations in `(V, ω)` form**: if `Δ_g Y = 2 λ Y` with `λ = tr_g T` on the
hyperboloid, then `Δ V = V⁻¹ (|dV|² - |dω|²)` and `Δ ω = 2 V⁻¹ ⟨dV, dω⟩`. -/
theorem covLap_ernst_Vω {Y : (Fin n → ℝ) → Fin 3 → ℝ} (hY : ContDiffAt ℝ 2 Y x)
    (hχ : ∀ᶠ z in 𝓝 x, Y z 2 = ernstChi (Y z 0) (Y z 1)) (hH : (gi x)ᵀ = gi x)
    (hlap : covLap g gi Y x = (2 * curvedTrace gi minkowski21L Y x) • Y x) :
    covLap g gi (ernstVf Y) x = (ernstVf Y x)⁻¹ *
        (invQuad (gi x) (grad (ernstVf Y) x) (grad (ernstVf Y) x) -
          invQuad (gi x) (grad (ernstOmegaf Y) x) (grad (ernstOmegaf Y) x)) ∧
      covLap g gi (ernstOmegaf Y) x = 2 * (ernstVf Y x)⁻¹ *
        invQuad (gi x) (grad (ernstVf Y) x) (grad (ernstOmegaf Y) x) := by
  set lam := curvedTrace gi minkowski21L Y x with hlam
  set P : (Fin n → ℝ) → ℝ := fun z => Y z 2 + Y z 0 with hPdef
  set ZJ : (Fin n → ℝ) → ℝ := fun z => Y z 1 with hZJ
  have hcomp : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun z => Y z k) x := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.contDiffAt.comp x hY
  have hPc : ContDiffAt ℝ 2 P x := (hcomp 2).add (hcomp 0)
  have hZc : ContDiffAt ℝ 2 ZJ x := hcomp 1
  have hPpos : 0 < P x := by
    simp only [hPdef]; rw [hχ.self_of_nhds]; exact ernstChi_add_pos _ _
  -- the Laplacians of `P` and `Z_J`
  have hlapP : covLap g gi P x = 2 * lam * P x := by
    have h := covLap_clm_comp g gi ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) 2) + (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) 0)) hY
    simp only [_root_.add_apply, ContinuousLinearMap.proj_apply, hlap,
      Pi.smul_apply, smul_eq_mul] at h
    rw [show P = fun z => Y z 2 + Y z 0 from rfl, h]; ring
  have hlapZ : covLap g gi ZJ x = 2 * lam * ZJ x := by
    have h := covLap_clm_comp g gi (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) 1) hY
    simp only [ContinuousLinearMap.proj_apply, hlap, Pi.smul_apply, smul_eq_mul] at h
    rw [show ZJ = fun z => Y z 1 from rfl, h]
  -- germs of `V` and `ω`
  have hVev : ernstVf Y =ᶠ[𝓝 x] fun z => (2 * P z)⁻¹ := hχ.mono fun z hz => by
    simp only [ernstVf, ernstV, hPdef, hz]
  have hωev : ernstOmegaf Y =ᶠ[𝓝 x] fun z => ZJ z * (P z)⁻¹ := by
    filter_upwards [hχ, hPc.continuousAt.eventually (lt_mem_nhds hPpos)] with z hz hz'
    simp only [ernstOmegaf, ernstOmega, ernstV, hZJ]
    rw [← hz]
    have : Y z 2 + Y z 0 ≠ 0 := ne_of_gt hz'
    simp only [hPdef]
    field_simp
  -- derivatives of `t ↦ (2t)⁻¹` and `t ↦ t⁻¹`
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := fun t => by
    simpa using (hasDerivAt_pow 2 t)
  have hφ : ∀ᶠ t in 𝓝 (P x), HasDerivAt (fun t => (2 * t)⁻¹) (-(2 * t ^ 2)⁻¹) t :=
    (lt_mem_nhds hPpos).mono fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (2 * t)⁻¹) (-((2 * t) ^ 2)⁻¹ * 2) t :=
        (hasDerivAt_inv (by positivity)).comp t h1
      exact h2.congr_deriv (by field_simp)
  have hφ' : HasDerivAt (fun t => -(2 * t ^ 2)⁻¹) ((P x ^ 3)⁻¹) (P x) := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (2 * P x)) (P x) :=
      (hsq (P x)).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ => (2 * t ^ 2)⁻¹) (-((2 * P x ^ 2) ^ 2)⁻¹ * (2 * (2 * P x)))
        (P x) := (hasDerivAt_inv (by positivity)).comp (P x) h1
    exact h2.neg.congr_deriv (by field_simp)
  have hψ : ∀ᶠ t in 𝓝 (P x), HasDerivAt (fun t => t⁻¹) (-(t ^ 2)⁻¹) t :=
    (lt_mem_nhds hPpos).mono fun t ht => hasDerivAt_inv ht.ne'
  have hψ' : HasDerivAt (fun t => -(t ^ 2)⁻¹) (2 * (P x ^ 3)⁻¹) (P x) := by
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-((P x ^ 2) ^ 2)⁻¹ * (2 * P x)) (P x) :=
      (hasDerivAt_inv (by positivity)).comp (P x) (hsq (P x))
    exact h2.neg.congr_deriv (by field_simp)
  -- gradients
  have hPd : DifferentiableAt ℝ P x := hPc.differentiableAt (by norm_num)
  have hZd : DifferentiableAt ℝ ZJ x := hZc.differentiableAt (by norm_num)
  have hgV : grad (ernstVf Y) x = (-(2 * P x ^ 2)⁻¹) • grad P x := by
    rw [grad_congr hVev]
    funext i
    simp only [grad, Pi.smul_apply, smul_eq_mul]
    rw [pd_of_hasFDerivAt (f := fun z => (2 * P z)⁻¹)
      ((hφ.self_of_nhds).comp_hasFDerivAt x hPd.hasFDerivAt), pd]
    simp only [_root_.smul_apply, smul_eq_mul]
  have hPinv : DifferentiableAt ℝ (fun z => (P z)⁻¹) x := hPd.inv hPpos.ne'
  have hgPinv : grad (fun z => (P z)⁻¹) x = (-(P x ^ 2)⁻¹) • grad P x := by
    funext i
    simp only [grad, Pi.smul_apply, smul_eq_mul]
    rw [pd_inv_fun hPd hPpos.ne']
  have hgω : grad (ernstOmegaf Y) x =
      (P x)⁻¹ • grad ZJ x + (-(ZJ x * (P x ^ 2)⁻¹)) • grad P x := by
    rw [grad_congr hωev]
    funext i
    simp only [grad, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [pd_mul hZd hPinv, pd_inv_fun hPd hPpos.ne']
    ring
  -- the trace `λ` in `(V, ω)` form
  have hTr : lam = (invQuad (gi x) (grad (ernstVf Y) x) (grad (ernstVf Y) x) +
      invQuad (gi x) (grad (ernstOmegaf Y) x) (grad (ernstOmegaf Y) x)) /
        (2 * ernstVf Y x ^ 2) := by
    rw [hlam, curvedTrace]
    simp only [stressT_ernst_Vω (hY.differentiableAt (by norm_num)) hχ, invQuad, grad]
    rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hVx : ernstVf Y x = (2 * P x)⁻¹ := hVev.self_of_nhds
  have hωx : ernstOmegaf Y x = ZJ x * (P x)⁻¹ := hωev.self_of_nhds
  have hsymm := invQuad_comm hH
  -- expand the pairings
  set A := invQuad (gi x) (grad P x) (grad P x)
  set B := invQuad (gi x) (grad P x) (grad ZJ x)
  set C := invQuad (gi x) (grad ZJ x) (grad ZJ x)
  have hVV : invQuad (gi x) (grad (ernstVf Y) x) (grad (ernstVf Y) x) =
      (2 * P x ^ 2)⁻¹ ^ 2 * A := by
    rw [hgV, invQuad_smul_left, invQuad_smul_right]; ring
  have hωω : invQuad (gi x) (grad (ernstOmegaf Y) x) (grad (ernstOmegaf Y) x) =
      (P x)⁻¹ ^ 2 * C - 2 * (P x)⁻¹ * (ZJ x * (P x ^ 2)⁻¹) * B +
        (ZJ x * (P x ^ 2)⁻¹) ^ 2 * A := by
    rw [hgω]
    simp only [invQuad_add_left, invQuad_add_right, invQuad_smul_left, invQuad_smul_right]
    rw [hsymm (grad ZJ x) (grad P x)]
    ring
  have hVω : invQuad (gi x) (grad (ernstVf Y) x) (grad (ernstOmegaf Y) x) =
      -(2 * P x ^ 2)⁻¹ * (P x)⁻¹ * B + (2 * P x ^ 2)⁻¹ * (ZJ x * (P x ^ 2)⁻¹) * A := by
    rw [hgV, hgω]
    simp only [invQuad_add_right, invQuad_smul_left, invQuad_smul_right]
    ring
  have hP0 := hPpos.ne'
  refine ⟨?_, ?_⟩
  · rw [covLap_congr_fun hVev, covLap_comp_real (φ'' := fun t => (t ^ 3)⁻¹) hPc hφ hφ', hlapP, hVx, hVV, hωω]
    rw [hTr, hVx, hVV, hωω]
    field_simp
    ring
  · rw [covLap_congr_fun hωev, covLap_mul hZc (by
      exact (contDiffAt_inv ℝ hP0).comp x hPc) hH, covLap_comp_real (φ'' := fun t => 2 * (t ^ 3)⁻¹) hPc hψ hψ', hlapP, hlapZ,
      hVx, hVω]
    have hcross : ∑ i, ∑ j, gi x i j * (pd i ZJ x * pd j (fun z => (P z)⁻¹) x) =
        -(P x ^ 2)⁻¹ * B := by
      have e := hgPinv
      have : ∑ i, ∑ j, gi x i j * (pd i ZJ x * pd j (fun z => (P z)⁻¹) x) =
          invQuad (gi x) (grad ZJ x) (grad (fun z => (P z)⁻¹) x) := rfl
      rw [this, e, invQuad_smul_right, hsymm]
    rw [hcross, hTr, hVx, hVV, hωω]
    field_simp
    ring

end SigmaModel

/-! ### The exterior Einstein–Ernst system in `(V, ω, γ)` form -/

section ExteriorSystem

open XSpace

variable {U : Pot2} {y : Fin 3 → ℝ}

theorem ernstY_two_eq_chi (uM uJ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) :
    ernstY uM uJ z 2 = ernstChi (ernstY uM uJ z 0) (ernstY uM uJ z 1) := by
  have hs : 0 ≤ sqR z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  have h2 := Real.sq_sqrt hs
  simp only [ernstY, ernstChi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ernstPF]
  rw [show (1 / 4 + (√(sqR z) * uM z) ^ 2 + (√(sqR z) * uJ z) ^ 2) =
    (1 + 4 * sqR z * (uM z ^ 2 + uJ z ^ 2)) / 2 ^ 2 by rw [mul_pow, mul_pow, h2]; ring,
    Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem kelvinInv_transpose {gi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (h : (gi (kelvin y))ᵀ = gi (kelvin y)) : (kelvinInv gi y)ᵀ = kelvinInv gi y := by
  rw [kelvinInv, Matrix.transpose_mul, Matrix.transpose_mul, reflMat_transpose, h,
    Matrix.mul_assoc]

/-- **The exterior Einstein–Ernst system** (`Ric₃`, `ΔV`, `Δω` equations of the abstract): on
`{|y| > 4}`, the physical metric `γ = Σ g(Φ) Σ`, the norm `V = (2 (χ + Z_M))⁻¹ > 0` and the twist
potential `ω = 2 V Z_J` of the prescribed-moment solution satisfy
`Ric_γ = (dV ⊗ dV + dω ⊗ dω) / (2V²)`, `Δ_γ V = V⁻¹ (|dV|² - |dω|²)`,
`Δ_γ ω = 2 V⁻¹ ⟨dV, dω⟩` (the last being `div_γ (V⁻² ∇ω) = 0`). -/
theorem exterior_einstein_ernst (hU : ‖U‖ ≤ delta0)
    (hlap : ∀ x : Fin 3 → ℝ, (∀ i, |x i| < 1 / 4) →
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.1 (Function.update x a u)) t) (x a) =
        evalX (calF U).1 x ∧
      ∑ a : Fin 3, deriv (fun t => deriv (fun u => evalX U.2 (Function.update x a u)) t) (x a) =
        evalX (calF U).2 x) (hy : 4 < eucR y) :
    (∀ b d, ricci (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹) b d y =
      (pd b (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) y *
          pd d (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) y +
        pd b (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) y *
          pd d (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) y) /
        (2 * ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) y ^ 2)) ∧
    covLap (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹)
        (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) y =
      (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) y)⁻¹ *
        (invQuad (kelvinInv (fun x => (gEv U x)⁻¹) y)
            (grad (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) y)
            (grad (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) y) -
          invQuad (kelvinInv (fun x => (gEv U x)⁻¹) y)
            (grad (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) y)
            (grad (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) y)) ∧
    covLap (kelvinMetric (gEv U)) (kelvinInv fun x => (gEv U x)⁻¹)
        (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) y =
      2 * (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2)) y)⁻¹ *
        invQuad (kelvinInv (fun x => (gEv U x)⁻¹) y)
          (grad (ernstVf (kelvinErnstY (evalX U.1) (evalX U.2))) y)
          (grad (ernstOmegaf (kelvinErnstY (evalX U.1) (evalX U.2))) y) := by
  have hx := kelvin_mem_punctCube hy
  have hy0 : radS y ≠ 0 := radS_ne_zero_of_eucR_pos (by linarith)
  have huM : ContDiffAt ℝ 2 (evalX U.1) (kelvin y) := (analyticAt_evalX U.1 hx.1).contDiffAt
  have huJ : ContDiffAt ℝ 2 (evalX U.2) (kelvin y) := (analyticAt_evalX U.2 hx.1).contDiffAt
  have hYc : ContDiffAt ℝ 2 (kelvinErnstY (evalX U.1) (evalX U.2)) y :=
    (contDiffAt_ernstY hx.2 huM huJ).comp y (contDiffAt_kelvin hy0)
  have hχ : ∀ᶠ z in 𝓝 y, kelvinErnstY (evalX U.1) (evalX U.2) z 2 =
      ernstChi (kelvinErnstY (evalX U.1) (evalX U.2) z 0)
        (kelvinErnstY (evalX U.1) (evalX U.2) z 1) :=
    Eventually.of_forall fun z => ernstY_two_eq_chi _ _ _
  have hH : (kelvinInv (fun x => (gEv U x)⁻¹) y)ᵀ = kelvinInv (fun x => (gEv U x)⁻¹) y :=
    kelvinInv_transpose (metricC3_gEv hU hx.1).metricNear.inv_symm
  have hV := covLap_ernst_Vω hYc hχ hH (covLap_kelvin_gEv hU hlap hy)
  refine ⟨fun b d => ?_, hV.1, hV.2⟩
  rw [ricci_kelvin_gEv hU hlap hy, stressT_ernst_Vω (hYc.differentiableAt (by norm_num)) hχ]

end ExteriorSystem

end StationaryEnds
