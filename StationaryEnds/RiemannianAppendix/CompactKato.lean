module

public import StationaryEnds.RiemannianAppendix.ShortLoopAndTransport

/-!
# The regularized Kato estimate on the compact side

We use the integrated Bochner identity for the Neumann harmonic form,
with its second fundamental form boundary term. Symmetry and trace
freeness give the refined Kato factor. A Fatou argument removes the
regularization and proves integrability even at the zero set.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Real


namespace Cut

/-- The regularized length of a vector with norm `r`. -/
def regNorm (r δ : ℝ) : ℝ := √(r ^ 2 + δ ^ 2)

theorem regNorm_pos (r : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < regNorm r δ := by
  unfold regNorm
  positivity

theorem regNorm_sq (r δ : ℝ) : regNorm r δ ^ 2 = r ^ 2 + δ ^ 2 :=
  sq_sqrt (by positivity)

theorem norm_le_regNorm (r δ : ℝ) : r ≤ regNorm r δ := by
  refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
  rw [regNorm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {P T : Type*} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} {ν : Measure T}

/-- Extend the density on the complement of the zero set by zero. -/
def singularDensity (J q : P → ℝ) (x : P) : ℝ := if 0 < q x then J x / q x else 0

/-- A uniform integral bound on the regularizations controls the original
integrand off the zero set. Integrability is a conclusion. -/
theorem singular_integral_le {J q : P → ℝ} {D : ℝ} (hJ : Measurable J) (hJ' : ∀ x, 0 ≤ J x)
    (hq : Measurable q) (hD : 0 ≤ D)
    (h : ∀ δ > 0, Integrable (fun x => J x / regNorm (q x) δ) μ ∧
      (∫ x, J x / regNorm (q x) δ ∂μ) ≤ D) :
    Integrable (singularDensity J q) μ ∧ (∫ x, singularDensity J q x ∂μ) ≤ D := by
  let δ := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by unfold δ; positivity
  have hδ' : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun n x => ENNReal.ofReal (J x / regNorm (q x) (δ n))
  have hm : ∀ n, Measurable (F n) := by
    intro n
    unfold F regNorm
    fun_prop
  have hlim : ∀ x, ENNReal.ofReal (singularDensity J q x) ≤ liminf (fun n => F n x) atTop := by
    intro x
    unfold singularDensity
    split
    next hx =>
      have h1 : Tendsto (fun n => regNorm (q x) (δ n)) atTop (𝓝 (q x)) := by
        unfold regNorm
        have ht := ((hδ'.pow 2).const_add (q x ^ 2)).sqrt
        rw [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq hx.le] at ht
        exact ht
      exact (ENNReal.tendsto_ofReal (tendsto_const_nhds.div h1 hx.ne')).liminf_eq.ge
    next => simp
  have hint : ∀ n, (∫⁻ x, F n x ∂μ) ≤ ENNReal.ofReal D := by
    intro n
    obtain ⟨hi,hu⟩ := h _ (hδ n)
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => div_nonneg (hJ' x) (regNorm_pos _ (hδ n)).le)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hu)
  have hl : liminf (fun n => ∫⁻ x, F n x ∂μ) atTop ≤ ENNReal.ofReal D := by
    refine liminf_le_of_le (h := ?_)
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (hint n)
  have hbound : (∫⁻ x, ENNReal.ofReal (singularDensity J q x) ∂μ) ≤ ENNReal.ofReal D :=
    (lintegral_mono hlim).trans ((lintegral_liminf_le (u := atTop) hm).trans hl)
  have hs : Measurable (singularDensity J q) :=
    Measurable.ite (measurableSet_lt measurable_const hq) (hJ.div hq) measurable_const
  have hs' : 0 ≤ᵐ[μ] singularDensity J q := by
    apply Eventually.of_forall
    intro x
    change 0 ≤ if 0 < q x then J x / q x else 0
    split
    next hx => exact div_nonneg (hJ' x) hx.le
    next => exact le_rfl
  have hi : Integrable (singularDensity J q) μ :=
    ⟨hs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hs').mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hs'] at hbound
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hD).mp hbound⟩

/-- Squared covariant derivative and its directional part in an adapted
orthonormal frame. -/
def gradSq (B : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, B i j ^ 2

def directionalSq (B : Fin 3 → Fin 3 → ℝ) : ℝ :=
  B 0 0 ^ 2 + B 1 0 ^ 2 + B 2 0 ^ 2

def bulk (r ρ : ℝ) (B : Fin 3 → Fin 3 → ℝ) (δ : ℝ) : ℝ :=
  (gradSq B + ρ) / regNorm r δ - r ^ 2 * directionalSq B / regNorm r δ ^ 3

theorem bulk_lower {B : Fin 3 → Fin 3 → ℝ} (hs : ∀ i j, B i j = B j i)
    (ht : B 0 0 + B 1 1 + B 2 2 = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (r : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : gradSq B / regNorm r δ ≤ 3 * bulk r ρ B δ := by
  have hg : 0 ≤ gradSq B := by unfold gradSq; positivity
  have hq := regNorm_pos r hδ
  have hk : directionalSq B ≤ 2 / 3 * gradSq B := refined_kato_frame B hs ht
  have he : 0 ≤ directionalSq B := by unfold directionalSq; positivity
  have h1 : r ^ 2 ≤ regNorm r δ ^ 2 := by rw [regNorm_sq]; linarith [sq_nonneg δ]
  have h2 := mul_le_mul h1 hk he (sq_nonneg _)
  have h3 := mul_nonneg hρ (sq_nonneg (regNorm r δ))
  unfold bulk
  field_simp
  linarith

/-- Data in the Bochner identity for a harmonic form on the compact side.
The adapted frame puts the form in the first direction wherever nonzero.
`ρ` is its Ricci term, `II` the boundary normal-curvature pairing. -/
structure NeumannForm (μ : Measure P) (ν : Measure T) (M C : ℝ) where
  q : P → ℝ
  qT : T → ℝ
  B : P → Fin 3 → Fin 3 → ℝ
  ρ : P → ℝ
  II : T → ℝ
  mq : Measurable q
  mB : ∀ i j, Measurable (fun x => B x i j)
  bound : ∀ x, 0 ≤ q x ∧ q x ≤ M
  boundary : ∀ t, 0 ≤ qT t ∧ qT t ≤ M
  attained : ∃ t, qT t = M
  closed : ∀ x i j, B x i j = B x j i
  coclosed : ∀ x, B x 0 0 + B x 1 1 + B x 2 2 = 0
  ricci : ∀ x, 0 ≤ ρ x
  curvature : ∀ t, |II t| ≤ C * qT t ^ 2
  bochner : ∀ δ > 0,
    Integrable (fun x => bulk (q x) (ρ x) (B x) δ) μ ∧
    Integrable (fun t => -II t / regNorm (qT t) δ) ν ∧
    (∫ x, bulk (q x) (ρ x) (B x) δ ∂μ) = ∫ t, -II t / regNorm (qT t) δ ∂ν

namespace NeumannForm

variable {C M : ℝ} (N : NeumannForm μ ν M C)

def J (x : P) : ℝ := gradSq (N.B x)

theorem measurable_J : Measurable N.J := by
  unfold J gradSq
  simp only [Fin.sum_univ_three]
  have hm := N.mB
  fun_prop

theorem J_nonneg (x : P) : 0 ≤ N.J x := by
  unfold J gradSq
  positivity

theorem flux_le (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) (t : T) :
    -N.II t / regNorm (N.qT t) δ ≤ C * M := by
  have ht := (N.boundary t).1
  rw [div_le_iff₀ (regNorm_pos _ hδ)]
  have hs := mul_le_mul (N.boundary t).2 (norm_le_regNorm (N.qT t) δ) ht
    (ht.trans (N.boundary t).2)
  have hh := mul_le_mul_of_nonneg_left hs hC
  linarith [N.curvature t, neg_le_abs (N.II t)]

variable [IsFiniteMeasure ν]

theorem regularized_integral_le (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x => N.J x / regNorm (N.q x) δ) μ ∧
    (∫ x, N.J x / regNorm (N.q x) δ ∂μ) ≤ (3 * C) * (M * ν.real univ) := by
  obtain ⟨hi,hf,he⟩ := N.bochner δ hδ
  have hbound : ∀ x, N.J x / regNorm (N.q x) δ ≤ 3 * bulk (N.q x) (N.ρ x) (N.B x) δ :=
    fun x => bulk_lower (N.closed x) (N.coclosed x) (N.ricci x) _ hδ
  have hm : Measurable (fun x => N.J x / regNorm (N.q x) δ) := by
    have hq := N.mq
    have hJ := N.measurable_J
    unfold regNorm
    fun_prop
  have hint : Integrable (fun x => N.J x / regNorm (N.q x) δ) μ := by
    refine (hi.const_mul 3).mono' hm.aestronglyMeasurable (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_of_nonneg (div_nonneg (N.J_nonneg x) (regNorm_pos _ hδ).le)]
    exact hbound x
  have h1 := integral_mono hint (hi.const_mul 3) hbound
  have h2 := integral_mono hf (integrable_const (C*M)) (N.flux_le hC hδ)
  rw [integral_const_mul,he] at h1
  rw [integral_const, smul_eq_mul] at h2
  exact ⟨hint,by linarith⟩

/-- **Step 2, Kato bound.** No integrability assumption is needed on
the singular density. -/
theorem singular_estimate (hC : 0 ≤ C) (hM : 0 ≤ M) :
    Integrable (singularDensity N.J N.q) μ ∧
      (∫ x, singularDensity N.J N.q x ∂μ) ≤ (3 * C) * (M * ν.real univ) :=
  singular_integral_le N.measurable_J N.J_nonneg N.mq
    (mul_nonneg (by positivity) (mul_nonneg hM measureReal_nonneg))
    (fun _ hδ => N.regularized_integral_le hC hδ)

end NeumannForm


end Cut

end StationaryEnds.RiemannianAppendix
