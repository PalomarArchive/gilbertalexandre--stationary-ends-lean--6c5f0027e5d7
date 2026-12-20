module

public import StationaryEnds.RiemannianAppendix.CalibrationPoles

/-!
# Exterior comparison across a narrow face

Partition by distance to a pole. Contraction through one mesh interval
sends every ray into the same collar. The weighted contributions decay
quadratically in the interval index.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X]
    {S T : Set X} {o x y z p : X} {R r₀ L a b : ℝ}

/-- Physical scale, narrow boundary and one fixed comparison collar. -/
structure Narrow (S T : Set X) (o : X) (R a : ℝ) : Prop where
  compact : IsCompact S
  crosses : Crosses S
  inner : ∀ x ∈ S, R ≤ dist x o
  outer : ∀ p ∈ frontier S, dist p o ≤ 2*R
  window : 0 < a
  scale : a ≤ R
  boundary : (frontier S).Nonempty
  small : ∀ p ∈ frontier S, ∀ z ∈ frontier S, dist p z ≤ a
  collar : ∀ p ∈ frontier S, ∀ z, dist p z ≤ 3*a → z ∈ T

namespace Narrow

variable (H : Narrow S T o R a)
include H

theorem comparison (hp : p ∈ frontier S) (hb : b = dist p y - a) (hz : z ∈ frontier S) :
    dist z y ∈ Icc b (b + 2*a) := by
  have hd := H.small p hp z hz
  constructor <;> linarith [dist_triangle p z y,dist_triangle z p y,dist_comm p z]

theorem first (hp : p ∈ frontier S) (hb : b = dist p y - a) (hy : y ∉ S)
    (hx : x ∈ S) : b ≤ dist x y := by
  obtain ⟨z,hz,he⟩ := H.crosses x hx y hy
  linarith [(H.comparison hp hb hz).1,dist_nonneg (x := x) (y := z)]

theorem passage (hp : p ∈ frontier S) (hb : b = dist p y - a) (hy : y ∉ S)
    (hx : x ∈ S) (he : dist x z = dist x y - dist z y)
    (hz : dist z y ∈ Icc (b-a) b) : z ∈ T := by
  by_cases hu : z ∈ S
  · obtain ⟨u,h₁,h₂⟩ := H.crosses z hu y hy
    exact H.collar u h₁ z (by linarith [(H.comparison hp hb h₁).1,H.window,hz.2,dist_comm z u])
  obtain ⟨u,h₁,h₂⟩ := H.crosses x hx z hu
  exact H.collar u h₁ z (by
    linarith [(H.comparison hp hb h₁).2,hz.1,dist_triangle x u y])

def strip (S : Set X) (o y : X) (r₀ a b : ℝ) (i : ℕ) :=
  S ∩ {x | dist x y < dist x o + dist y o - 2*r₀} ∩
    {x | dist x y ∈ Icc (b + i*a) (b + ((i:ℝ)+1)*a)}

variable {i : ℕ}

theorem index (hp : p ∈ frontier S) (hb : b = dist p y - a)
    (hx : x ∈ strip S o y r₀ a b i) : ((i:ℝ)+1)*a ≤ 5*dist x o := by
  have h₁ := H.outer p hp
  have h₂ := H.inner x hx.1.1
  linarith [hx.2.1,dist_triangle x o y,dist_triangle o p y,dist_comm p o,H.scale]

theorem contraction (hp : p ∈ frontier S) (hb : b = dist p y - a)
    (hl : 10*R ≤ dist y o) (hy : ∀ x ∈ S, dist x o < dist y o)
    (hne : (strip S o y r₀ a b i).Nonempty) :
    ∃ l ∈ Ioo (0:ℝ) 1, 1/4 ≤ l ∧
      ∀ x ∈ strip S o y r₀ a b i, l * dist x y ∈ Icc (b-a) b := by
  let t := b + ((i:ℝ)+1)*a
  have ha := H.window
  have h₁ := H.outer p hp
  have h₂ : dist y o ≤ dist p y + 2*R :=
    (dist_triangle y p o).trans (by rw [dist_comm y p]; linarith)
  have h₃ : b > 0 := by linarith [H.scale]
  have h₄ : b < t := lt_add_of_pos_right _ (by positivity)
  have ht := h₃.trans h₄
  let l := b/t
  have h₅ : 0 < l := div_pos h₃ ht
  have h₆ : l < 1 := (div_lt_one ht).mpr h₄
  refine ⟨l,⟨h₅,h₆⟩,?_,?_⟩
  · obtain ⟨x,hx⟩ := hne
    apply (le_div_iff₀ ht).mpr
    unfold t
    linarith [hx.2.1,dist_triangle_right x y o,hy x hx.1.1,H.scale]
  intro x hx
  have hu : dist x y ≤ t := hx.2.2
  have hd : t ≤ dist x y + a := by unfold t; linarith [hx.2.1]
  have he : l*t = b := div_mul_cancel₀ b ht.ne'
  exact ⟨by
    linarith [mul_le_mul_of_nonneg_left hd h₅.le,mul_le_of_le_one_left ha.le h₆.le],(mul_le_mul_of_nonneg_left hu h₅.le).trans_eq he⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit H in
theorem measurable_strip (o y : X) (r₀ a b : ℝ) (i : ℕ) (hs : IsClosed S) :
    MeasurableSet (strip S o y r₀ a b i) := by
  refine (hs.measurableSet.inter ((isOpen_lt (by fun_prop) (by fun_prop)).measurableSet)).inter ?_
  exact ((isClosed_Icc).preimage (continuous_id.dist continuous_const)).measurableSet

theorem strip_volume (hd : ExteriorDilation μ o r₀) (ht : μ T ≠ ⊤)
    (hp : p ∈ frontier S) (hb : b = dist p y - a)
    (hl : 10*R ≤ dist y o) (hy : ∀ x ∈ S, dist x o < dist y o) (i : ℕ) :
    μ.real (strip S o y r₀ a b i) ≤ 64 * μ.real T := by
  let U := strip S o y r₀ a b i
  rcases U.eq_empty_or_nonempty with he|hne
  · change μ.real U ≤ _
    rw [he,measureReal_empty]
    positivity
  obtain ⟨l,hm,hm',hu⟩ := H.contraction hp hb hl hy hne
  obtain ⟨C,he⟩ := hd y U (fun _ h => h.1.2) l hm
  have hy' : y ∉ S := fun h => (hy y h).false
  have hi : C.shrink U ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    apply H.passage hp hb hy' hx.1.1.1 (he x hx)
    rw [C.radial x hx,mul_zero,add_zero]
    exact hu x hx.1
  have hv := (C.shrink_spec hm.1 hm.2.le Subset.rfl
    (measurable_strip o y r₀ a b i H.compact.isClosed)).2.trans (measure_mono hi)
  have hh : l^3 * μ.real U ≤ μ.real T := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (pow_nonneg hm.1.le _)] using ENNReal.toReal_mono ht hv
  have he' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (show (0:ℝ) ≤ 1/4 by norm_num) hm' 3) (measureReal_nonneg (μ := μ) (s := U))
  change μ.real U ≤ _
  linarith

def inverseWeight (o x : X) := 1/(dist x o)^2

omit H [MeasurableSpace X] [BorelSpace X] in
theorem weight_nonneg (o x : X) : 0 ≤ inverseWeight o x := by
  unfold inverseWeight
  positivity

theorem weight_integrable [IsFiniteMeasureOnCompacts μ] :
    IntegrableOn (inverseWeight o) S μ := by
  apply ContinuousOn.integrableOn_compact H.compact
  exact continuousOn_const.div ((continuous_id.dist continuous_const).continuousOn.pow 2)
    fun x hx => (pow_pos (H.window.trans_le (H.scale.trans (H.inner x hx))) 2).ne'

theorem strip_cost [IsFiniteMeasureOnCompacts μ] (hd : ExteriorDilation μ o r₀)
    (ht : μ T ≠ ⊤) (hp : p ∈ frontier S) (hb : b = dist p y - a)
    (hl : 10*R ≤ dist y o) (hy : ∀ x ∈ S, dist x o < dist y o) (i : ℕ) :
    ∫ x in strip S o y r₀ a b i, inverseWeight o x ∂μ ≤
      (1600*μ.real T / a^2) * (1/((i:ℝ)+1)^2) := by
  let U := strip S o y r₀ a b i
  have hS : U ⊆ S := fun _ h => h.1.1
  have h₁ := H.strip_volume hd ht hp hb hl hy i
  have ha := H.window
  let k := 25/(((i:ℝ)+1)*a)^2
  have hu (x : X) (hx : x ∈ U) : inverseWeight o x ≤ k := by
    have hq := ha.trans_le (H.scale.trans (H.inner x hx.1.1))
    rw [inverseWeight]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      nlinarith only [pow_le_pow_left₀ (by positivity) (H.index hp hb hx) 2])
  have hU : μ U ≠ ⊤ := measure_ne_top_of_subset hS H.compact.measure_lt_top.ne
  have h₂ := integral_mono_ae (μ := μ.restrict U) (H.weight_integrable.mono_set hS)
    (integrableOn_const hU (C := k))
    ((ae_restrict_mem (measurable_strip o y r₀ a b i H.compact.isClosed)).mono hu)
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at h₂
  refine h₂.trans ((mul_le_mul_of_nonneg_right h₁ (show 0 ≤ k by unfold k; positivity)).trans ?_)
  unfold k
  rw [mul_pow, ← div_div]
  exact le_of_eq (by ring)

omit H [BorelSpace X] [MetricSpace X] in
theorem integral_cover {ι : Type*} {A : Set X} {w : X → ℝ}
    (h : IntegrableOn w A μ) (hn : ∀ x, 0 ≤ w x) (hm : MeasurableSet A)
    (s : Finset ι) (U : ι → Set X) (ht : ∀ i ∈ s, MeasurableSet (U i))
    (hi : ∀ i ∈ s, U i ⊆ A) (hc : ∀ x ∈ A, ∃ i ∈ s, x ∈ U i) :
    ∫ x in A, w x ∂μ ≤ ∑ i ∈ s, ∫ x in U i, w x ∂μ := by
  classical
  have hU (i : ι) (hs : i ∈ s) : Integrable ((U i).indicator w) μ :=
    (integrable_indicator_iff (ht i hs)).mpr (h.mono_set (hi i hs))
  have hp (x : X) (i : ι) (_ : i ∈ s) : 0 ≤ (U i).indicator w x :=
    Set.indicator_nonneg (fun t _ => hn t) _
  rw [← integral_indicator hm]
  refine (integral_mono ((integrable_indicator_iff hm).mpr h)
    (integrable_finsetSum s hU) ?_).trans ?_
  · intro x
    by_cases hx : x ∈ A
    · obtain ⟨i,hi',hu⟩ := hc x hx
      rw [Set.indicator_of_mem hx]
      exact le_trans (le_of_eq (Set.indicator_of_mem hu w).symm)
        (Finset.single_le_sum (hp x) hi')
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg (hp x)
  · rw [integral_finsetSum s hU]
    exact Finset.sum_le_sum fun i hi' => le_of_eq (integral_indicator (ht i hi'))
end Narrow

end StationaryEnds.RiemannianAppendix.Cut.Calibration
