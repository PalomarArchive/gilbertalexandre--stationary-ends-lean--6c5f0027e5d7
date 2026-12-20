module

public import StationaryEnds.RiemannianAppendix.CompactKato
public import StationaryEnds.RiemannianAppendix.TorusShortLines

/-!
# Harmonic boundary data and dual curves

The uniform oscillation estimates on the two forms yield lower bounds on
their norms on a small-diameter torus. Integrating the duality identity
along the actual rectifiable boundary curve gives the second area
estimate of Step 2.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real


namespace Cut

variable {P T : Type*} [MeasurableSpace P] [MetricSpace T] [MeasurableSpace T]
variable {μ : Measure P} {ν : Measure T} {M C : ℝ}

/-- Norm of the intrinsic harmonic representative of the boundary class.
There is a critical point of the difference potential, and the two norms
have the oscillation estimates from the local Schauder bounds. -/
structure HarmonicTrace (N : NeumannForm μ ν M C) where
  η : T → ℝ
  measurable : Measurable η
  m : ℝ
  bounds : ∀ t, 0 ≤ η t ∧ η t ≤ m
  attained : ∃ t, η t = m
  critical : ∃ t, η t = N.qT t
  trace_lip : ∀ s t, |N.qT s - N.qT t| ≤ C * M * dist s t
  form_lip : ∀ s t, |η s - η t| ≤ C * m * dist s t

namespace HarmonicTrace

variable {N : NeumannForm μ ν M C} (H : HarmonicTrace N)

/-- The duality formula `m ∫ |η|² = |∫γ *η|` with a line integral
parametrized on the unit interval. The positive multiplicity allows an
arbitrary nonzero integral multiple of the primitive generator. -/
def Dual (γ : RectLoop T) : Prop :=
  ∃ (m : ℕ) (v f : ℝ → ℝ), 0 < m ∧
    IntegrableOn v (Icc 0 1) ∧ IntegrableOn f (Icc 0 1) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 1), 0 ≤ v t ∧ |f t| ≤ v t * H.η (γ.path t)) ∧
    (∫ t in Icc (0:ℝ) 1, v t) = γ.length ∧
    m * (∫ x, H.η x ^ 2 ∂ν) = |∫ t in Icc (0:ℝ) 1, f t|

theorem dual_upper {γ : RectLoop T} (h : H.Dual γ) :
    (∫ x, H.η x ^ 2 ∂ν) ≤ γ.length * H.m := by
  obtain ⟨m,v,f,hm,hv,hf,hb,he,hi⟩ := h
  have hbound : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), ‖f t‖ ≤ v t * H.m := by
    filter_upwards [hb] with t ht
    rw [Real.norm_eq_abs]
    exact ht.2.trans (mul_le_mul_of_nonneg_left (H.bounds _).2 ht.1)
  have h1 := integral_mono_ae hf.norm (hv.mul_const H.m) hbound
  rw [integral_mul_const,he] at h1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine (le_mul_of_one_le_left (integral_nonneg (fun _ => sq_nonneg _)) hm').trans ?_
  rw [hi,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans h1

theorem m_nonneg : 0 ≤ H.m := by
  obtain ⟨t,ht⟩ := H.attained
  exact ht ▸ (H.bounds t).1

variable [CompactSpace T]

include H in
theorem positive_trace (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hsmall : C * Metric.diam (univ : Set T) ≤ 1/2) (t : T) : M / 2 ≤ N.qT t := by
  obtain ⟨s,hs⟩ := N.attained
  have hd := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ s) (mem_univ t)
  have h1 := (abs_le.mp (H.trace_lip s t)).2
  rw [hs] at h1
  linarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hC hM),
    mul_le_mul_of_nonneg_left hsmall hM]

theorem m_lower (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hsmall : C * Metric.diam (univ : Set T) ≤ 1/2) : M / 2 ≤ H.m := by
  obtain ⟨t,ht⟩ := H.critical
  exact ((H.positive_trace hM hC hsmall t).trans ht.ge).trans (H.bounds t).2

theorem form_lower (hC : 0 ≤ C) (hsmall : C * Metric.diam (univ : Set T) ≤ 1/2)
    (t : T) : H.m / 2 ≤ H.η t := by
  obtain ⟨s,hs⟩ := H.attained
  have hd := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ s) (mem_univ t)
  have h1 := (abs_le.mp (H.form_lip s t)).2
  rw [hs] at h1
  linarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hC H.m_nonneg),
    mul_le_mul_of_nonneg_left hsmall H.m_nonneg]

variable [IsFiniteMeasure ν]

omit [CompactSpace T] in
theorem integrable_sq : Integrable (fun t => H.η t ^ 2) ν := by
  refine (integrable_const (H.m ^ 2)).mono' (H.measurable.pow_const _).aestronglyMeasurable
    (Eventually.of_forall ?_)
  intro t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (H.bounds t).1 (H.bounds t).2 2

/-- **Step 2, dual area estimate.** -/
theorem area_bound (hM : 0 < M) (hC : 0 ≤ C)
    (hsmall : C * Metric.diam (univ : Set T) ≤ 1/2) {γ : RectLoop T} (h : H.Dual γ) :
    M * ν.real univ ≤ 8 * γ.length := by
  have hm := H.m_lower hM.le hC hsmall
  have h1 := integral_mono (integrable_const ((H.m/2)^2)) H.integrable_sq
    (fun t => pow_le_pow_left₀ (div_nonneg H.m_nonneg (by norm_num)) (H.form_lower hC hsmall t) 2)
  rw [integral_const,smul_eq_mul] at h1
  exact dual_curve_bound measureReal_nonneg hM hm (by linarith) (H.dual_upper h)

end HarmonicTrace

end Cut

end StationaryEnds.RiemannianAppendix
