module

public import Mathlib

/-!
# Interior `L²` Hessian estimates on `ℝ³`

All functions live on `R3 = EuclideanSpace ℝ (Fin 3)` with Lebesgue measure, and `dd i f` is the
coordinate derivative `Df(x) eᵢ`.

* `dd_comm`: Schwarz symmetry `∂ᵢ∂ⱼf = ∂ⱼ∂ᵢf` for `C²` functions.
* `integral_hessSq_eq`: for a smooth compactly supported `v`, the Hessian–Laplacian identity
  `∫ Σᵢⱼ (∂ᵢ∂ⱼv)² = ∫ (Δv)²`, from two integrations by parts of Schwartz functions (this is the
  Plancherel identity `‖ξᵢξⱼ v̂‖ = ‖|ξ|² v̂‖` in physical space).
* `integral_hessSq_le_opA`: perturbation by a non-divergence operator `Lv = Σ aᵢⱼ ∂ᵢ∂ⱼv` whose
  coefficients satisfy `Σᵢⱼ (aᵢⱼ - δᵢⱼ)² ≤ ε² < 1` on the support of `v`:
  `∫ |∇²v|² ≤ (1 - ε)⁻² ∫ (Lv)²`.
* `exists_cutoff`: radial cutoffs `χ = 1` on `B̄(x₀, r)`, supported in `B(x₀, R)`, with
  `|∂χ| ≤ K/(R - r)` and `|∂²χ| ≤ K/(R - r)²` for an absolute constant `K`.
* `interior_hessian_estimate`: the interior `H²` estimate
  `∫_{B_r} |∇²u|² ≤ C (∫_{B_R} (Lu)² + (R - r)⁻² ∫_{B_R} |∇u|² + (R - r)⁻⁴ ∫_{B_R} u²)`
  with `C` depending only on `ε`.
-/

@[expose] public section

namespace StationaryEnds.Elliptic

open MeasureTheory Filter Topology Metric
open scoped ContDiff LineDeriv

/-- Three-dimensional Euclidean space with Lebesgue measure. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector `eᵢ`. -/
noncomputable def ev (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-- The coordinate derivative `∂ᵢ f (x) = Df(x) eᵢ`. -/
noncomputable def dd (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (ev i)

/-- The squared Hilbert–Schmidt norm of the Hessian `Σᵢⱼ (∂ᵢ∂ⱼ f)²`. -/
noncomputable def hessSq (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, ∑ j, dd i (dd j f) x ^ 2

/-- The squared gradient `Σᵢ (∂ᵢ f)²`. -/
noncomputable def gradSq (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, dd i f x ^ 2

/-- The flat Laplacian `Σᵢ ∂ᵢ∂ᵢ f`. -/
noncomputable def lapl (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, dd i (dd i f) x

/-- The non-divergence operator `Σᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ f`. -/
noncomputable def opA (a : Fin 3 → Fin 3 → R3 → ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  ∑ i, ∑ j, a i j x * dd i (dd j f) x

/-- The Kronecker delta. -/
def kd (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- Pointwise closeness of the coefficients to the identity: `Σᵢⱼ (aᵢⱼ - δᵢⱼ)² ≤ ε²`. -/
def CloseToId (a : Fin 3 → Fin 3 → R3 → ℝ) (ε : ℝ) (x : R3) : Prop :=
  ∑ i, ∑ j, (a i j x - kd i j) ^ 2 ≤ ε ^ 2

theorem hessSq_nonneg (f : R3 → ℝ) (x : R3) : 0 ≤ hessSq f x := by
  unfold hessSq; positivity

theorem gradSq_nonneg (f : R3 → ℝ) (x : R3) : 0 ≤ gradSq f x := by
  unfold gradSq; positivity

theorem norm_ev (i : Fin 3) : ‖ev i‖ = 1 := by simp [ev]

/-! ### Schwarz symmetry -/

theorem fderiv_apply_const_eq {g : R3 → R3 →L[ℝ] ℝ} {x : R3} (hg : DifferentiableAt ℝ g x)
    (v w : R3) : fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp

theorem dd_dd_eq {f : R3 → ℝ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    dd i (dd j f) x = fderiv ℝ (fderiv ℝ f) x (ev i) (ev j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact fderiv_apply_const_eq hd (ev j) (ev i)

/-- **Schwarz symmetry** of coordinate derivatives of a `C²` function. -/
theorem dd_comm {f : R3 → ℝ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    dd i (dd j f) x = dd j (dd i f) x := by
  rw [dd_dd_eq hf, dd_dd_eq hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-! ### The Hessian identity for Schwartz functions -/

section Schwartz

open SchwartzMap

/-- The coordinate line derivative `∂ᵢ` on Schwartz space. -/
noncomputable def sD (i : Fin 3) (v : 𝓢(R3, ℝ)) : 𝓢(R3, ℝ) := ∂_{ev i} v

theorem sD_apply (i : Fin 3) (v : 𝓢(R3, ℝ)) (x : R3) : sD i v x = fderiv ℝ v x (ev i) :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv (ev i) v x

theorem dd_schwartz (v : 𝓢(R3, ℝ)) (i : Fin 3) : dd i v = ⇑(sD i v) := by
  funext x
  exact (sD_apply i v x).symm

theorem sD_comm (v : 𝓢(R3, ℝ)) (i j : Fin 3) : sD i (sD j v) = sD j (sD i v) := by
  ext x
  have h := dd_comm ((v.smooth 2).contDiffAt (x := x)) i j
  rw [dd_schwartz v j, dd_schwartz (sD j v) i, dd_schwartz v i, dd_schwartz (sD i v) j] at h
  exact h

theorem integrable_mul_schwartz (f g : 𝓢(R3, ℝ)) : Integrable (fun x => f x * g x) :=
  ((SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable (μ := volume)).congr
    (Filter.Eventually.of_forall fun x => by simp)

/-- Integration by parts `∫ f ∂ᵢg = -∫ ∂ᵢf g`. -/
theorem integral_mul_sD (f g : 𝓢(R3, ℝ)) (i : Fin 3) :
    ∫ x, f x * sD i g x = -∫ x, sD i f x * g x :=
  SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f g (ev i)

/-- One summand of the Hessian identity: `∫ (∂ᵢ∂ⱼv)² = ∫ ∂ᵢ∂ᵢv · ∂ⱼ∂ⱼv`. -/
theorem integral_sq_dd_dd (v : 𝓢(R3, ℝ)) (i j : Fin 3) :
    ∫ x, sD i (sD j v) x ^ 2 = ∫ x, sD i (sD i v) x * sD j (sD j v) x := by
  have h1 : ∫ x, sD i (sD j v) x ^ 2 = ∫ x, sD i (sD j v) x * sD i (sD j v) x := by
    congr 1; funext x; ring
  rw [h1, integral_mul_sD (sD i (sD j v)) (sD j v) i]
  have h2 : sD i (sD i (sD j v)) = sD j (sD i (sD i v)) := by
    rw [sD_comm v i j, sD_comm (sD i v) i j]
  rw [h2, integral_mul_sD (sD i (sD i v)) (sD j v) j]

/-- **Hessian–Laplacian identity** for Schwartz functions. -/
theorem integral_hessSq_schwartz (v : 𝓢(R3, ℝ)) :
    ∫ x, hessSq v x = ∫ x, lapl v x ^ 2 := by
  have hdd : ∀ i j, dd i (dd j v) = ⇑(sD i (sD j v)) := fun i j => by
    rw [dd_schwartz v j, dd_schwartz]
  simp only [hessSq, lapl, hdd]
  have hsq : ∀ x, (∑ i, sD i (sD i v) x) ^ 2 =
      ∑ i, ∑ j, sD i (sD i v) x * sD j (sD j v) x := fun x => by
    rw [sq, Finset.sum_mul_sum]
  simp only [hsq]
  have hI1 : ∀ i j, Integrable (fun x => sD i (sD j v) x ^ 2) := fun i j => by
    simpa [sq] using integrable_mul_schwartz (sD i (sD j v)) (sD i (sD j v))
  have hI2 : ∀ i j, Integrable (fun x => sD i (sD i v) x * sD j (sD j v) x) := fun i j =>
    integrable_mul_schwartz _ _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI1 i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI2 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI1 i j, integral_finsetSum _ fun j _ => hI2 i j]
  exact Finset.sum_congr rfl fun j _ => integral_sq_dd_dd v i j

end Schwartz

/-! ### Compactly supported smooth functions -/

/-- Smooth compactly supported test functions on `ℝ³`. -/
structure IsTest (v : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  compact : HasCompactSupport v

theorem IsTest.toSchwartz_coe {v : R3 → ℝ} (hv : IsTest v) :
    ⇑(hv.compact.toSchwartzMap hv.smooth) = v := rfl

theorem IsTest.dd {v : R3 → ℝ} (hv : IsTest v) (i : Fin 3) : IsTest (dd i v) where
  smooth := by
    have h := dd_schwartz (hv.compact.toSchwartzMap hv.smooth) i
    rw [hv.toSchwartz_coe] at h
    rw [h]
    exact (sD i (hv.compact.toSchwartzMap hv.smooth)).smooth ⊤
  compact := hv.compact.fderiv_apply (𝕜 := ℝ) (ev i)

theorem IsTest.continuous {v : R3 → ℝ} (hv : IsTest v) : Continuous v :=
  hv.smooth.continuous

/-- **Hessian–Laplacian identity** `∫ |∇²v|² = ∫ (Δv)²` for test functions. -/
theorem integral_hessSq_eq {v : R3 → ℝ} (hv : IsTest v) :
    ∫ x, hessSq v x = ∫ x, lapl v x ^ 2 := by
  have h := integral_hessSq_schwartz (hv.compact.toSchwartzMap hv.smooth)
  rwa [hv.toSchwartz_coe] at h

theorem IsTest.integrable_of_continuous_mul {v : R3 → ℝ} (hv : IsTest v) {g : R3 → ℝ}
    (hg : Continuous g) : Integrable (fun x => g x * v x) :=
  (hg.mul hv.continuous).integrable_of_hasCompactSupport hv.compact.mul_left

theorem IsTest.integrable_hessSq {v : R3 → ℝ} (hv : IsTest v) : Integrable (hessSq v) := by
  unfold hessSq
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := ((hv.dd j).dd i).integrable_of_continuous_mul ((hv.dd j).dd i).continuous
  simpa [sq] using h

theorem IsTest.integrable_lapl_sq {v : R3 → ℝ} (hv : IsTest v) :
    Integrable (fun x => lapl v x ^ 2) := by
  have hc : IsTest (lapl v) := by
    refine ⟨?_, ?_⟩
    · exact ContDiff.sum fun i _ => ((hv.dd i).dd i).smooth
    · unfold lapl
      exact HasCompactSupport.finset_sum (s := Finset.univ) fun i _ => ((hv.dd i).dd i).compact
  simpa [sq] using hc.integrable_of_continuous_mul hc.continuous

/-! ### Perturbation by a non-divergence operator -/

/-- Cauchy–Schwarz over the pair index `(i, j)`. -/
theorem sq_sum_sum_mul_le (b h : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, b i j * h i j) ^ 2 ≤ (∑ i, ∑ j, b i j ^ 2) * ∑ i, ∑ j, h i j ^ 2 := by
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The elementary weighted square bound `(p + q)² ≤ p²/(1 - ε) + q²/ε`. -/
theorem sq_add_le_div {p q ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (p + q) ^ 2 ≤ p ^ 2 / (1 - ε) + q ^ 2 / ε := by
  have h1 : 0 < 1 - ε := by linarith
  rw [div_add_div _ _ h1.ne' hε.ne', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (ε * p - (1 - ε) * q)]

theorem lapl_eq_opA_add (a : Fin 3 → Fin 3 → R3 → ℝ) (f : R3 → ℝ) (x : R3) :
    lapl f x = opA a f x + ∑ i, ∑ j, (kd i j - a i j x) * dd i (dd j f) x := by
  simp only [lapl, opA, ← Finset.sum_add_distrib, ← add_mul, add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [kd]

/-- **Pointwise perturbation inequality** `(Δv)² ≤ (Lv)²/(1 - ε) + ε |∇²v|²`. -/
theorem lapl_sq_le {a : Fin 3 → Fin 3 → R3 → ℝ} {ε : ℝ} {f : R3 → ℝ} {x : R3}
    (hε : 0 < ε) (hε1 : ε < 1) (ha : CloseToId a ε x) :
    lapl f x ^ 2 ≤ opA a f x ^ 2 / (1 - ε) + ε * hessSq f x := by
  rw [lapl_eq_opA_add a]
  refine (sq_add_le_div hε hε1).trans ?_
  gcongr
  have hcs := sq_sum_sum_mul_le (fun i j => kd i j - a i j x) (fun i j => dd i (dd j f) x)
  have hb : ∑ i, ∑ j, (kd i j - a i j x) ^ 2 ≤ ε ^ 2 := by
    refine le_of_eq_of_le ?_ ha
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [div_le_iff₀ hε]
  calc (∑ i, ∑ j, (kd i j - a i j x) * dd i (dd j f) x) ^ 2
      ≤ (∑ i, ∑ j, (kd i j - a i j x) ^ 2) * hessSq f x := hcs
    _ ≤ ε ^ 2 * hessSq f x := by gcongr; exact hessSq_nonneg f x
    _ = ε * hessSq f x * ε := by ring

theorem dd_eq_zero_of_notMem_tsupport {f : R3 → ℝ} {x : R3} (hx : x ∉ tsupport f) (i : Fin 3) :
    dd i f x = 0 := by
  unfold dd
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  rfl

theorem tsupport_dd_subset (f : R3 → ℝ) (i : Fin 3) : tsupport (dd i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (ev i)

theorem dd_dd_eq_zero_of_notMem_tsupport {f : R3 → ℝ} {x : R3} (hx : x ∉ tsupport f)
    (i j : Fin 3) : dd i (dd j f) x = 0 :=
  dd_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_dd_subset f j h)) i

theorem opA_continuous {a : Fin 3 → Fin 3 → R3 → ℝ} (ha : ∀ i j, Continuous (a i j))
    {v : R3 → ℝ} (hv : IsTest v) : Continuous (opA a v) := by
  unfold opA
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (ha i j).mul ((hv.dd j).dd i).continuous

theorem opA_eq_zero_of_notMem {a : Fin 3 → Fin 3 → R3 → ℝ} {v : R3 → ℝ} {x : R3}
    (hx : x ∉ tsupport v) : opA a v x = 0 := by
  simp [opA, dd_dd_eq_zero_of_notMem_tsupport hx]

theorem integrable_opA_sq {a : Fin 3 → Fin 3 → R3 → ℝ} (ha : ∀ i j, Continuous (a i j))
    {v : R3 → ℝ} (hv : IsTest v) : Integrable (fun x => opA a v x ^ 2) := by
  refine ((opA_continuous ha hv).pow 2).integrable_of_hasCompactSupport (hv.compact.mono' ?_)
  intro x hx
  by_contra hxs
  exact hx (by simp [opA_eq_zero_of_notMem hxs])

/-- **Perturbative `L²` Hessian bound** `∫ |∇²v|² ≤ (1 - ε)⁻² ∫ (Lv)²` for a test function `v`
when the coefficients are `ε`-close to the identity on the support of `v`. -/
theorem integral_hessSq_le_opA {a : Fin 3 → Fin 3 → R3 → ℝ} (ha : ∀ i j, Continuous (a i j))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {v : R3 → ℝ} (hv : IsTest v)
    (hclose : ∀ x ∈ tsupport v, CloseToId a ε x) :
    ∫ x, hessSq v x ≤ ((1 - ε) ^ 2)⁻¹ * ∫ x, opA a v x ^ 2 := by
  have hpt : ∀ x, lapl v x ^ 2 ≤ opA a v x ^ 2 / (1 - ε) + ε * hessSq v x := fun x => by
    by_cases hx : x ∈ tsupport v
    · exact lapl_sq_le hε hε1 (hclose x hx)
    · have h0 : lapl v x = 0 := by simp [lapl, dd_dd_eq_zero_of_notMem_tsupport hx]
      have h2 : hessSq v x = 0 := by simp [hessSq, dd_dd_eq_zero_of_notMem_tsupport hx]
      simp [h0, h2, opA_eq_zero_of_notMem hx]
  have hA : Integrable (fun x => opA a v x ^ 2 / (1 - ε)) := (integrable_opA_sq ha hv).div_const _
  have hH : Integrable (fun x => ε * hessSq v x) := hv.integrable_hessSq.const_mul ε
  have hint := integral_mono hv.integrable_lapl_sq (hA.add hH) hpt
  have e1 := integral_add hA hH
  simp only [Pi.add_apply] at hint
  rw [e1, integral_div, integral_const_mul, ← integral_hessSq_eq hv] at hint
  have h1 : 0 < 1 - ε := by linarith
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have h2 : (1 - ε) * ∫ x, hessSq v x ≤ (∫ x, opA a v x ^ 2) / (1 - ε) := by linarith
  rw [le_div_iff₀ h1] at h2
  nlinarith [h2]

/-! ### Calculus rules for coordinate derivatives -/

theorem dd_mul {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dd i (fun y => f y * g y) x = f x * dd i g x + dd i f x * g x := by
  simp [dd, fderiv_fun_mul hf hg]
  ring

theorem dd_comp {φ : ℝ → ℝ} {s : R3 → ℝ} {x : R3} (hφ : DifferentiableAt ℝ φ (s x))
    (hs : DifferentiableAt ℝ s x) (i : Fin 3) :
    dd i (fun y => φ (s y)) x = deriv φ (s x) * dd i s x := by
  have h := (hφ.hasDerivAt.comp_hasFDerivAt x hs.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ s) x (ev i) = _
  rw [h]
  simp [dd]

theorem contDiff_dd {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (dd i f) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem dd_coord (x₀ : R3) (c : ℝ) (i j : Fin 3) (y : R3) :
    dd i (fun z : R3 => c * (z j - x₀ j)) y = c * kd i j := by
  have h : HasFDerivAt (fun z : R3 => c * (z j - x₀ j)) (c • EuclideanSpace.proj (𝕜 := ℝ) j) y :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).sub_const (x₀ j)).const_mul c
  rw [dd, h.fderiv]
  by_cases hij : i = j
  · subst hij; simp [ev, kd]
  · simp [ev, kd, hij, Ne.symm hij]

/-! ### Radial cutoffs with explicit derivative bounds -/

/-- The profile `ψ(t) = 1` for `t ≤ 0`, `ψ(t) = 0` for `t ≥ 1`. -/
noncomputable def psiC (t : ℝ) : ℝ := Real.smoothTransition (1 - t)

theorem psiC_contDiff : ContDiff ℝ ∞ psiC :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem psiC_eq_one {t : ℝ} (ht : t ≤ 0) : psiC t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem psiC_eq_zero {t : ℝ} (ht : 1 ≤ t) : psiC t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem psiC_mem (t : ℝ) : 0 ≤ psiC t ∧ psiC t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem psiC_eventually_const {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    ∃ c : ℝ, psiC =ᶠ[𝓝 t] fun _ => c := by
  by_cases h : t < 0
  · exact ⟨1, Filter.eventually_of_mem (isOpen_Iio.mem_nhds h) fun s hs => psiC_eq_one (le_of_lt hs)⟩
  · have h1 : 1 < t := by
      by_contra h1
      exact ht ⟨not_lt.mp h, not_lt.mp h1⟩
    exact ⟨0, Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1) fun s hs => psiC_eq_zero (le_of_lt hs)⟩

theorem deriv_psiC_eq_zero {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) : deriv psiC t = 0 := by
  obtain ⟨c, hc⟩ := psiC_eventually_const ht
  rw [hc.deriv_eq, deriv_const]

theorem deriv2_psiC_eq_zero {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    deriv (deriv psiC) t = 0 := by
  have hopen : IsOpen (Set.Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
  have hev : deriv psiC =ᶠ[𝓝 t] fun _ => 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs => deriv_psiC_eq_zero hs
  rw [hev.deriv_eq, deriv_const]

theorem exists_psiC_bound : ∃ K : ℝ, 0 < K ∧
    ∀ t, |deriv psiC t| ≤ K ∧ |deriv (deriv psiC) t| ≤ K := by
  have hc1 : Continuous (deriv psiC) := psiC_contDiff.continuous_deriv (by simp)
  have hd : ContDiff ℝ ∞ (deriv psiC) := by simpa using psiC_contDiff.iterate_deriv 1
  have hc2 : Continuous (deriv (deriv psiC)) := hd.continuous_deriv (by simp)
  have hs1 : HasCompactSupport (deriv psiC) :=
    HasCompactSupport.intro isCompact_Icc fun t ht => deriv_psiC_eq_zero ht
  have hs2 : HasCompactSupport (deriv (deriv psiC)) :=
    HasCompactSupport.intro isCompact_Icc fun t ht => deriv2_psiC_eq_zero ht
  obtain ⟨K1, hK1⟩ := hc1.bounded_above_of_compact_support hs1
  obtain ⟨K2, hK2⟩ := hc2.bounded_above_of_compact_support hs2
  refine ⟨|K1| + |K2| + 1, by positivity, fun t => ⟨?_, ?_⟩⟩
  · have := hK1 t
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self K1, abs_nonneg K2]
  · have := hK2 t
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self K2, abs_nonneg K1]

/-- The quadratic radial variable `s(y) = (‖y - x₀‖² - r²) / (ρ² - r²)`. -/
noncomputable def cutS (x₀ : R3) (r ρ : ℝ) (y : R3) : ℝ :=
  (‖y - x₀‖ ^ 2 - r ^ 2) * (ρ ^ 2 - r ^ 2)⁻¹

theorem hasFDerivAt_cutS (x₀ : R3) (r ρ : ℝ) (y : R3) :
    HasFDerivAt (cutS x₀ r ρ) ((ρ ^ 2 - r ^ 2)⁻¹ •
      ((2 : ℕ) • (innerSL ℝ (id y - x₀)).comp (ContinuousLinearMap.id ℝ R3))) y :=
  (((hasFDerivAt_id y).sub_const x₀).norm_sq.sub_const (r ^ 2)).mul_const ((ρ ^ 2 - r ^ 2)⁻¹)

theorem differentiable_cutS (x₀ : R3) (r ρ : ℝ) : Differentiable ℝ (cutS x₀ r ρ) :=
  fun y => (hasFDerivAt_cutS x₀ r ρ y).differentiableAt

theorem dd_cutS (x₀ : R3) (r ρ : ℝ) (i : Fin 3) (y : R3) :
    dd i (cutS x₀ r ρ) y = 2 * (ρ ^ 2 - r ^ 2)⁻¹ * (y i - x₀ i) := by
  rw [dd, (hasFDerivAt_cutS x₀ r ρ y).fderiv]
  simp [ev, EuclideanSpace.inner_single_right]
  ring

theorem abs_coord_le (x₀ y : R3) (i : Fin 3) : |y i - x₀ i| ≤ ‖y - x₀‖ := by
  have h := PiLp.norm_apply_le (y - x₀) i
  simpa [Real.norm_eq_abs] using h

/-- The radial cutoff `χ = ψ ∘ s`, equal to `1` on `B̄(x₀, r)` and to `0` off `B(x₀, ρ)`. -/
noncomputable def cutoffρ (x₀ : R3) (r ρ : ℝ) (y : R3) : ℝ := psiC (cutS x₀ r ρ y)

theorem contDiff_cutoffρ (x₀ : R3) (r ρ : ℝ) : ContDiff ℝ ∞ (cutoffρ x₀ r ρ) := by
  have hs : ContDiff ℝ ∞ (cutS x₀ r ρ) := by
    unfold cutS
    exact ((contDiff_norm_sq ℝ |>.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).mul
      contDiff_const
  exact psiC_contDiff.comp hs

theorem contDiff_deriv_psiC : ContDiff ℝ ∞ (deriv psiC) := by
  simpa using psiC_contDiff.iterate_deriv 1

theorem dd_cutoffρ (x₀ : R3) (r ρ : ℝ) (j : Fin 3) :
    dd j (cutoffρ x₀ r ρ) = fun y => deriv psiC (cutS x₀ r ρ y) *
      (2 * (ρ ^ 2 - r ^ 2)⁻¹ * (y j - x₀ j)) := by
  funext y
  change dd j (fun y => psiC (cutS x₀ r ρ y)) y = _
  rw [dd_comp ((psiC_contDiff.differentiable (by simp)) _) (differentiable_cutS x₀ r ρ y),
    dd_cutS]

theorem dd_dd_cutoffρ (x₀ : R3) (r ρ : ℝ) (i j : Fin 3) (y : R3) :
    dd i (dd j (cutoffρ x₀ r ρ)) y =
      deriv psiC (cutS x₀ r ρ y) * (2 * (ρ ^ 2 - r ^ 2)⁻¹ * kd i j) +
      deriv (deriv psiC) (cutS x₀ r ρ y) * (2 * (ρ ^ 2 - r ^ 2)⁻¹ * (y i - x₀ i)) *
        (2 * (ρ ^ 2 - r ^ 2)⁻¹ * (y j - x₀ j)) := by
  have hd1 : Differentiable ℝ (fun y : R3 => deriv psiC (cutS x₀ r ρ y)) :=
    (contDiff_deriv_psiC.differentiable (by simp)).comp (differentiable_cutS x₀ r ρ)
  have hl : Differentiable ℝ (fun z : R3 => 2 * (ρ ^ 2 - r ^ 2)⁻¹ * (z j - x₀ j)) :=
    fun z => (((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt).sub_const _).const_mul _
  rw [dd_cutoffρ, dd_mul (hd1 y) (hl y), dd_coord,
    dd_comp ((contDiff_deriv_psiC.differentiable (by simp)) _) (differentiable_cutS x₀ r ρ y),
    dd_cutS]

theorem cutS_gt_one {x₀ y : R3} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hy : ρ < ‖y - x₀‖) : 1 < cutS x₀ r ρ y := by
  have hD : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
  rw [cutS, ← div_eq_mul_inv, one_lt_div hD]
  nlinarith

theorem notMem_Icc_cutS {x₀ y : R3} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hy : ¬ ‖y - x₀‖ ≤ ρ) : cutS x₀ r ρ y ∉ Set.Icc (0 : ℝ) 1 := fun h =>
  absurd h.2 (not_le.mpr (cutS_gt_one hr hrρ (not_le.mp hy)))

theorem abs_kd_le (i j : Fin 3) : |kd i j| ≤ 1 := by
  unfold kd; split_ifs <;> simp

/-- Coordinate bound `|2 (yᵢ - x₀ᵢ)/(ρ² - r²)| ≤ 2/(ρ - r)` inside `B̄(x₀, ρ)`. -/
theorem abs_cutCoord_le {x₀ y : R3} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hy : ‖y - x₀‖ ≤ ρ) (i : Fin 3) :
    |2 * (ρ ^ 2 - r ^ 2)⁻¹ * (y i - x₀ i)| ≤ 2 / (ρ - r) := by
  have hD : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
  have hg : 0 < ρ - r := by linarith
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (ρ ^ 2 - r ^ 2)⁻¹)]
  calc 2 * (ρ ^ 2 - r ^ 2)⁻¹ * |y i - x₀ i| ≤ 2 * (ρ ^ 2 - r ^ 2)⁻¹ * ρ := by
        gcongr; exact (abs_coord_le x₀ y i).trans hy
    _ ≤ 2 / (ρ - r) := by
        rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_div_iff₀ hD hg]
        nlinarith

theorem two_inv_le {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) :
    2 * (ρ ^ 2 - r ^ 2)⁻¹ ≤ 2 / (ρ - r) ^ 2 := by
  have hD : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
  have hg : 0 < ρ - r := by linarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ hD (by positivity)]
  nlinarith

theorem dd_cutoffρ_le {K₀ : ℝ} (hb : ∀ t, |deriv psiC t| ≤ K₀ ∧ |deriv (deriv psiC) t| ≤ K₀)
    {x₀ : R3} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (y : R3) (i : Fin 3) :
    |dd i (cutoffρ x₀ r ρ) y| ≤ K₀ * (2 / (ρ - r)) := by
  have hK₀ : 0 ≤ K₀ := (abs_nonneg _).trans (hb 0).1
  have hg : 0 < ρ - r := by linarith
  rw [dd_cutoffρ]
  dsimp only
  by_cases hy : ‖y - x₀‖ ≤ ρ
  · rw [abs_mul]
    exact mul_le_mul (hb _).1 (abs_cutCoord_le hr hrρ hy i) (abs_nonneg _) hK₀
  · rw [deriv_psiC_eq_zero (notMem_Icc_cutS hr hrρ hy)]
    simp only [zero_mul, abs_zero]
    positivity

theorem dd_dd_cutoffρ_le {K₀ : ℝ} (hb : ∀ t, |deriv psiC t| ≤ K₀ ∧ |deriv (deriv psiC) t| ≤ K₀)
    {x₀ : R3} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (y : R3) (i j : Fin 3) :
    |dd i (dd j (cutoffρ x₀ r ρ)) y| ≤ 6 * K₀ / (ρ - r) ^ 2 := by
  have hK₀ : 0 ≤ K₀ := (abs_nonneg _).trans (hb 0).1
  have hg : 0 < ρ - r := by linarith
  rw [dd_dd_cutoffρ]
  by_cases hy : ‖y - x₀‖ ≤ ρ
  · have h1 : |deriv psiC (cutS x₀ r ρ y) * (2 * (ρ ^ 2 - r ^ 2)⁻¹ * kd i j)| ≤
        K₀ * (2 / (ρ - r) ^ 2) := by
      have hD : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (ρ ^ 2 - r ^ 2)⁻¹)]
      refine mul_le_mul (hb _).1 ?_ (by positivity) hK₀
      calc 2 * (ρ ^ 2 - r ^ 2)⁻¹ * |kd i j| ≤ 2 / (ρ - r) ^ 2 * 1 :=
            mul_le_mul (two_inv_le hr hrρ) (abs_kd_le i j) (abs_nonneg _) (by positivity)
        _ = 2 / (ρ - r) ^ 2 := mul_one _
    have h2 : |deriv (deriv psiC) (cutS x₀ r ρ y) * (2 * (ρ ^ 2 - r ^ 2)⁻¹ * (y i - x₀ i)) *
        (2 * (ρ ^ 2 - r ^ 2)⁻¹ * (y j - x₀ j))| ≤ K₀ * (2 / (ρ - r)) * (2 / (ρ - r)) := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul (hb _).2 (abs_cutCoord_le hr hrρ hy i) (abs_nonneg _) hK₀)
        (abs_cutCoord_le hr hrρ hy j) (abs_nonneg _) (by positivity)
    calc _ ≤ K₀ * (2 / (ρ - r) ^ 2) + K₀ * (2 / (ρ - r)) * (2 / (ρ - r)) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 6 * K₀ / (ρ - r) ^ 2 := by field_simp; ring
  · rw [deriv_psiC_eq_zero (notMem_Icc_cutS hr hrρ hy),
      deriv2_psiC_eq_zero (notMem_Icc_cutS hr hrρ hy)]
    simp only [zero_mul, zero_add, abs_zero]
    positivity

/-- An `L²`-adapted cutoff between `B̄(x₀, r)` and `B(x₀, R)` with constant `K`. -/
structure IsCutoff (x₀ : R3) (r R K : ℝ) (χ : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  tsupport_sub : tsupport χ ⊆ ball x₀ R
  nonneg : ∀ y, 0 ≤ χ y
  le_one : ∀ y, χ y ≤ 1
  eq_one : ∀ y ∈ closedBall x₀ r, χ y = 1
  dd_le : ∀ y i, |dd i χ y| ≤ K / (R - r)
  dd_dd_le : ∀ y i j, |dd i (dd j χ) y| ≤ K / (R - r) ^ 2

/-- **Cutoffs with explicit radius-gap bounds**: `|∂χ| ≤ K/(R - r)`, `|∂²χ| ≤ K/(R - r)²`. -/
theorem exists_cutoff : ∃ K : ℝ, 0 < K ∧ ∀ (x₀ : R3) (r R : ℝ), 0 ≤ r → r < R →
    ∃ χ : R3 → ℝ, IsCutoff x₀ r R K χ := by
  obtain ⟨K₀, hK₀, hb⟩ := exists_psiC_bound
  refine ⟨24 * K₀, by positivity, fun x₀ r R hr hrR => ⟨cutoffρ x₀ r ((r + R) / 2), ?_⟩⟩
  have hrρ : r < (r + R) / 2 := by linarith
  have hgap : 0 < R - r := by linarith
  have hρr : (r + R) / 2 - r = (R - r) / 2 := by ring
  have hD0 : 0 < ((r + R) / 2) ^ 2 - r ^ 2 := by nlinarith
  have hsupp : ∀ y : R3, cutoffρ x₀ r ((r + R) / 2) y ≠ 0 → y ∈ closedBall x₀ ((r + R) / 2) :=
    fun y hy => by
      rw [mem_closedBall, dist_eq_norm]
      by_contra h
      exact hy (psiC_eq_zero (cutS_gt_one hr hrρ (not_le.mp h)).le)
  have hts : tsupport (cutoffρ x₀ r ((r + R) / 2)) ⊆ closedBall x₀ ((r + R) / 2) :=
    closure_minimal (fun y hy => hsupp y hy) isClosed_closedBall
  refine
    { smooth := contDiff_cutoffρ x₀ r _
      compact := HasCompactSupport.intro (isCompact_closedBall x₀ ((r + R) / 2)) fun y hy => by
        by_contra h; exact hy (hsupp y h)
      tsupport_sub := hts.trans (closedBall_subset_ball (by linarith))
      nonneg := fun y => (psiC_mem _).1
      le_one := fun y => (psiC_mem _).2
      eq_one := fun y hy => psiC_eq_one (by
        rw [cutS]
        rw [mem_closedBall, dist_eq_norm] at hy
        have : ‖y - x₀‖ ^ 2 - r ^ 2 ≤ 0 := by nlinarith [norm_nonneg (y - x₀)]
        exact mul_nonpos_of_nonpos_of_nonneg this (inv_nonneg.mpr hD0.le))
      dd_le := fun y i => ?_
      dd_dd_le := fun y i j => ?_ }
  · refine (dd_cutoffρ_le hb hr hrρ y i).trans ?_
    rw [hρr, mul_div_assoc', div_le_div_iff₀ (by positivity) hgap]
    nlinarith
  · refine (dd_dd_cutoffρ_le hb hr hrρ y i j).trans ?_
    rw [hρr]
    field_simp
    nlinarith

/-! ### The interior estimate -/

theorem dd_add {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dd i (fun y => f y + g y) x = dd i f x + dd i g x := by
  simp [dd, fderiv_fun_add hf hg]

theorem continuous_dd {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : Continuous (dd i f) :=
  (contDiff_dd hf i).continuous

theorem continuous_dd_dd {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    Continuous (dd i (dd j f)) :=
  (contDiff_dd (contDiff_dd hf j) i).continuous

theorem continuous_hessSq {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (hessSq f) := by
  unfold hessSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_dd_dd hf i j).pow 2

theorem continuous_gradSq {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (gradSq f) := by
  unfold gradSq
  exact continuous_finsetSum _ fun i _ => (continuous_dd hf i).pow 2

theorem continuous_opA {a : Fin 3 → Fin 3 → R3 → ℝ} (ha : ∀ i j, Continuous (a i j))
    {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (opA a f) := by
  unfold opA
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (ha i j).mul (continuous_dd_dd hf i j)

theorem integrableOn_ball_of_continuous {f : R3 → ℝ} (hf : Continuous f) (x₀ : R3) (R : ℝ) :
    IntegrableOn f (ball x₀ R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
    ball_subset_closedBall

/-- Leibniz formula for the Hessian of a product. -/
theorem dd_dd_mul {χ u : R3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u) (i j : Fin 3)
    (y : R3) :
    dd i (dd j (fun z => χ z * u z)) y = χ y * dd i (dd j u) y + dd i χ y * dd j u y +
      dd j χ y * dd i u y + dd i (dd j χ) y * u y := by
  have hd : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ f := fun hf =>
    hf.differentiable (by simp)
  have h1 : dd j (fun z => χ z * u z) = fun z => χ z * dd j u z + dd j χ z * u z := by
    funext z; exact dd_mul (hd hχ z) (hd hu z) j
  rw [h1, dd_add (f := fun z => χ z * dd j u z) (g := fun z => dd j χ z * u z)
      ((hd hχ y).fun_mul (hd (contDiff_dd hu j) y)) ((hd (contDiff_dd hχ j) y).fun_mul (hd hu y)) i,
    dd_mul (hd hχ y) (hd (contDiff_dd hu j) y), dd_mul (hd (contDiff_dd hχ j) y) (hd hu y)]
  ring

theorem opA_mul_eq (a : Fin 3 → Fin 3 → R3 → ℝ) {χ u : R3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hu : ContDiff ℝ ∞ u) (y : R3) :
    opA a (fun z => χ z * u z) y = χ y * opA a u y +
      ∑ i, ∑ j, a i j y * (dd i χ y * dd j u y + dd j χ y * dd i u y) + u y * opA a χ y := by
  simp only [opA, dd_dd_mul hχ hu, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem abs_coeff_le_two {a : Fin 3 → Fin 3 → R3 → ℝ} {ε : ℝ} {x : R3} (hε1 : ε < 1)
    (hε : 0 < ε) (ha : CloseToId a ε x) (i j : Fin 3) : |a i j x| ≤ 2 := by
  have h1 : (a i j x - kd i j) ^ 2 ≤ ε ^ 2 := by
    refine le_trans ?_ ha
    refine (Finset.single_le_sum (f := fun j => (a i j x - kd i j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, (a i j x - kd i j) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : |a i j x - kd i j| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith
  have h3 := abs_kd_le i j
  calc |a i j x| = |(a i j x - kd i j) + kd i j| := by ring_nf
    _ ≤ |a i j x - kd i j| + |kd i j| := abs_add_le _ _
    _ ≤ 2 := by linarith

theorem sum_abs_sq_le (f : Fin 3 → ℝ) : (∑ i, |f i|) ^ 2 ≤ 3 * ∑ i, f i ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (|f 0| - |f 1|), sq_nonneg (|f 1| - |f 2|), sq_nonneg (|f 0| - |f 2|),
    sq_abs (f 0), sq_abs (f 1), sq_abs (f 2)]

/-- **Pointwise cutoff bound** for `L(χu)`. -/
theorem sq_opA_mul_cutoff_le {x₀ : R3} {r R K : ℝ} {χ : R3 → ℝ} (hχ : IsCutoff x₀ r R K χ)
    (hrR : r < R) {a : Fin 3 → Fin 3 → R3 → ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ ∞ u)
    {y : R3} (ha : ∀ i j, |a i j y| ≤ 2) :
    opA a (fun z => χ z * u z) y ^ 2 ≤ 3 * opA a u y ^ 2 +
      1296 * K ^ 2 / (R - r) ^ 2 * gradSq u y + 972 * K ^ 2 / (R - r) ^ 4 * u y ^ 2 := by
  have hg : 0 < R - r := by linarith
  set G : ℝ := ∑ i, |dd i u y| with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT : |∑ i, ∑ j, a i j y * (dd i χ y * dd j u y + dd j χ y * dd i u y)| ≤
      12 * (K / (R - r)) * G := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, a i j y * (dd i χ y * dd j u y + dd j χ y * dd i u y)|
        ≤ ∑ i, ∑ j, 2 * (K / (R - r) * |dd j u y| + K / (R - r) * |dd i u y|) := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul (ha i j) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (hχ.dd_le y i) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hχ.dd_le y j) (abs_nonneg _))
      _ = 12 * (K / (R - r)) * G := by
          rw [hG]; simp only [Fin.sum_univ_three]; ring
  have hU : |u y * opA a χ y| ≤ 18 * (K / (R - r) ^ 2) * |u y| := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, a i j y * dd i (dd j χ) y| ≤ ∑ i, ∑ j, 2 * (K / (R - r) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (ha i j) (hχ.dd_dd_le y i j) (abs_nonneg _) (by norm_num)
      _ = 18 * (K / (R - r) ^ 2) := by simp only [Fin.sum_univ_three]; ring
  have hA : |χ y * opA a u y| ≤ |opA a u y| := by
    rw [abs_mul, abs_of_nonneg (hχ.nonneg y)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one y)
  have htot : |opA a (fun z => χ z * u z) y| ≤
      |opA a u y| + 12 * (K / (R - r)) * G + 18 * (K / (R - r) ^ 2) * |u y| := by
    rw [opA_mul_eq a hχ.smooth hu]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hT)) hU)
  have hGsq : G ^ 2 ≤ 3 * gradSq u y := sum_abs_sq_le (fun i => dd i u y)
  have hsq : opA a (fun z => χ z * u z) y ^ 2 ≤
      (|opA a u y| + 12 * (K / (R - r)) * G + 18 * (K / (R - r) ^ 2) * |u y|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) htot 2
  refine hsq.trans ?_
  set p := |opA a u y| with hp
  set q := 12 * (K / (R - r)) * G with hq
  set w := 18 * (K / (R - r) ^ 2) * |u y| with hw
  have h3 : (p + q + w) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (p - q), sq_nonneg (q - w), sq_nonneg (p - w)]
  have hq2 : q ^ 2 = 144 * K ^ 2 / (R - r) ^ 2 * G ^ 2 := by
    rw [hq]; field_simp; ring
  have hw2 : w ^ 2 = 324 * K ^ 2 / (R - r) ^ 4 * u y ^ 2 := by
    rw [hw, mul_pow, sq_abs]; field_simp; ring
  have hp2 : p ^ 2 = opA a u y ^ 2 := by rw [hp, sq_abs]
  rw [hp2, hq2, hw2] at h3
  calc (p + q + w) ^ 2
      ≤ 3 * (opA a u y ^ 2 + 144 * K ^ 2 / (R - r) ^ 2 * G ^ 2 +
          324 * K ^ 2 / (R - r) ^ 4 * u y ^ 2) := h3
    _ = 3 * opA a u y ^ 2 + 432 * K ^ 2 / (R - r) ^ 2 * G ^ 2 +
          972 * K ^ 2 / (R - r) ^ 4 * u y ^ 2 := by ring
    _ ≤ 3 * opA a u y ^ 2 + 432 * K ^ 2 / (R - r) ^ 2 * (3 * gradSq u y) +
          972 * K ^ 2 / (R - r) ^ 4 * u y ^ 2 := by gcongr
    _ = _ := by ring

theorem eqOn_dd {f g : R3 → ℝ} {S : Set R3} (hS : IsOpen S) (h : Set.EqOn f g S) (i : Fin 3) :
    Set.EqOn (dd i f) (dd i g) S := fun z hz => by
  unfold dd
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hS.mem_nhds hz) h)]

/-- **Interior `H²` estimate with explicit radius gap.** For coefficients `ε`-close to the identity
on `B(x₀, R)` and `0 ≤ r < R`,
`∫_{B_r} |∇²u|² ≤ C (∫_{B_R} (Lu)² + (R - r)⁻² ∫_{B_R} |∇u|² + (R - r)⁻⁴ ∫_{B_R} u²)`. -/
theorem interior_hessian_estimate {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin 3 → Fin 3 → R3 → ℝ) (u : R3 → ℝ) (x₀ : R3) (r R : ℝ),
      (∀ i j, Continuous (a i j)) → ContDiff ℝ ∞ u → 0 ≤ r → r < R →
      (∀ x ∈ ball x₀ R, CloseToId a ε x) →
      ∫ x in ball x₀ r, hessSq u x ≤
        C * ((∫ x in ball x₀ R, opA a u x ^ 2) +
          ((R - r) ^ 2)⁻¹ * (∫ x in ball x₀ R, gradSq u x) +
          ((R - r) ^ 4)⁻¹ * ∫ x in ball x₀ R, u x ^ 2) := by
  obtain ⟨K, hK, hcut⟩ := exists_cutoff
  refine ⟨((1 - ε) ^ 2)⁻¹ * (3 + 1296 * K ^ 2 + 972 * K ^ 2), by
    have : 0 < 1 - ε := by linarith
    positivity, fun a u x₀ r R ha hu hr hrR hclose => ?_⟩
  obtain ⟨χ, hχ⟩ := hcut x₀ r R hr hrR
  have hg : 0 < R - r := by linarith
  set v : R3 → ℝ := fun z => χ z * u z with hv
  have hvT : IsTest v := ⟨hχ.smooth.mul hu, hχ.compact.mul_right⟩
  have hvsupp : tsupport v ⊆ ball x₀ R :=
    (tsupport_mul_subset_left (f := χ) (g := u)).trans hχ.tsupport_sub
  -- Step 1: on `B_r`, `v = u`.
  have heq : Set.EqOn v u (ball x₀ r) := fun z hz => by
    simp [v, hχ.eq_one z (ball_subset_closedBall hz)]
  have hhess : Set.EqOn (hessSq v) (hessSq u) (ball x₀ r) := fun z hz => by
    unfold hessSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [eqOn_dd isOpen_ball (eqOn_dd isOpen_ball heq j) i hz]
  have h1 : ∫ x in ball x₀ r, hessSq u x = ∫ x in ball x₀ r, hessSq v x :=
    setIntegral_congr_fun measurableSet_ball fun z hz => (hhess hz).symm
  have h2 : ∫ x in ball x₀ r, hessSq v x ≤ ∫ x, hessSq v x :=
    setIntegral_le_integral hvT.integrable_hessSq (Filter.Eventually.of_forall
      fun z => hessSq_nonneg v z)
  have h3 := integral_hessSq_le_opA ha hε hε1 hvT fun z hz => hclose z (hvsupp hz)
  -- Step 2: `L v` vanishes off `B_R`, where it obeys the pointwise cutoff bound.
  have h4 : ∫ x, opA a v x ^ 2 = ∫ x in ball x₀ R, opA a v x ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [opA_eq_zero_of_notMem (fun h => hz (hvsupp h))]; ring).symm
  have hcA : Continuous fun x => opA a u x ^ 2 := (continuous_opA ha hu).pow 2
  have hint : IntegrableOn (fun x => 3 * opA a u x ^ 2 +
      1296 * K ^ 2 / (R - r) ^ 2 * gradSq u x + 972 * K ^ 2 / (R - r) ^ 4 * u x ^ 2)
      (ball x₀ R) :=
    integrableOn_ball_of_continuous (by
      exact ((continuous_const.mul hcA).add (continuous_const.mul (continuous_gradSq hu))).add
        (continuous_const.mul (hu.continuous.pow 2))) x₀ R
  have h5 : ∫ x in ball x₀ R, opA a v x ^ 2 ≤ ∫ x in ball x₀ R, (3 * opA a u x ^ 2 +
      1296 * K ^ 2 / (R - r) ^ 2 * gradSq u x + 972 * K ^ 2 / (R - r) ^ 4 * u x ^ 2) :=
    setIntegral_mono_on (integrableOn_ball_of_continuous
      ((continuous_opA ha hvT.smooth).pow 2) x₀ R) hint measurableSet_ball fun z hz =>
      sq_opA_mul_cutoff_le hχ hrR hu fun i j =>
        abs_coeff_le_two hε1 hε (hclose z hz) i j
  have hiA : IntegrableOn (fun x => opA a u x ^ 2) (ball x₀ R) :=
    integrableOn_ball_of_continuous hcA x₀ R
  have hiG : IntegrableOn (fun x => gradSq u x) (ball x₀ R) :=
    integrableOn_ball_of_continuous (continuous_gradSq hu) x₀ R
  have hiU : IntegrableOn (fun x => u x ^ 2) (ball x₀ R) :=
    integrableOn_ball_of_continuous (hu.continuous.pow 2) x₀ R
  have e1 := integral_add ((hiA.const_mul 3).add (hiG.const_mul (1296 * K ^ 2 / (R - r) ^ 2)))
    (hiU.const_mul (972 * K ^ 2 / (R - r) ^ 4))
  have e2 := integral_add (hiA.const_mul 3) (hiG.const_mul (1296 * K ^ 2 / (R - r) ^ 2))
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul] at h5
  set IA := ∫ x in ball x₀ R, opA a u x ^ 2
  set IG := ∫ x in ball x₀ R, gradSq u x
  set IU := ∫ x in ball x₀ R, u x ^ 2
  have hIA : 0 ≤ IA := setIntegral_nonneg measurableSet_ball fun z _ => sq_nonneg _
  have hIG : 0 ≤ IG := setIntegral_nonneg measurableSet_ball fun z _ => gradSq_nonneg u z
  have hIU : 0 ≤ IU := setIntegral_nonneg measurableSet_ball fun z _ => sq_nonneg _
  have hε' : 0 < ((1 - ε) ^ 2)⁻¹ := by
    have : 0 < 1 - ε := by linarith
    positivity
  rw [h1]
  refine h2.trans (h3.trans ?_)
  rw [h4, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h5.trans ?_) hε'.le
  have hgi2 : 0 ≤ ((R - r) ^ 2)⁻¹ := by positivity
  have hgi4 : 0 ≤ ((R - r) ^ 4)⁻¹ := by positivity
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  rw [div_eq_mul_inv (1296 * K ^ 2), div_eq_mul_inv (972 * K ^ 2)]
  nlinarith [mul_nonneg hK2 (mul_nonneg hgi2 hIG), mul_nonneg hK2 (mul_nonneg hgi4 hIU),
    mul_nonneg hK2 hIA, mul_nonneg hgi2 hIG, mul_nonneg hgi4 hIU]

end StationaryEnds.Elliptic
