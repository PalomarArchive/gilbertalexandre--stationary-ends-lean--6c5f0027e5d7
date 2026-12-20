module

public import StationaryEnds.Completeness.LapseGrowth

/-!
# Lower metric bound from logarithmic growth

A connector from x to y controls the distance of every earlier
point from a fixed origin by the distance of y plus the remaining
length. Integrating the reciprocal gives a logarithmic lower
bound without differentiating the distance function.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


open scoped ENNReal

theorem log_integral_lower {f j : ℝ → ℝ} {r k : ℝ} (hr : 0 < r)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hp : ∀ t, 0 ≤ f t)
    (hj : IntervalIntegrable j volume a b)
    (hd : ∀ t ∈ Icc a b, k / (r + ∫ s in t..b, f s) * f t ≤ j t) :
    k * (log (r + ∫ t in a..b, f t) - log r) ≤ ∫ t in a..b, j t := by
  let L (t : ℝ) := r + ∫ s in t..b, f s
  have hl (t : ℝ) (ht : t ∈ Icc a b) : 0 < L t :=
    add_pos_of_pos_of_nonneg hr (intervalIntegral.integral_nonneg ht.2 (fun s _ => hp s))
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hc : ContinuousOn L (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hi right_mem_uIcc
    rw [uIcc_of_le hab] at h
    exact (continuousOn_const.sub h).congr (fun t _ => by
      change r + (∫ s in t..b, f s) = r - (∫ s in b..t, f s)
      rw [intervalIntegral.integral_symm,sub_eq_add_neg])
  have hd' (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt L (-f t) t := by
    have hm := (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      (μ := volume) isOpen_Ioo t ht
    have hi' : IntervalIntegrable f volume t b :=
      (hf.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2.le
    exact (intervalIntegral.integral_hasDerivAt_left hi' hm
      (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add r
  have he : IntervalIntegrable (fun t => k / L t * f t) volume a b :=
    ((continuousOn_const.div hc (fun t ht => (hl t ht).ne')).mul hf).intervalIntegrable_of_Icc hab
  have ht : (∫ t in a..b, k / L t * f t) = -k * log (L b) - -k * log (L a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (continuousOn_const.mul (hc.log (fun t h => (hl t h).ne'))) ?_ he
    intro t h
    convert ((hd' t h).log (hl t (Ioo_subset_Icc_self h)).ne').const_mul (-k) using 1
    ring
  have hh := intervalIntegral.integral_mono_on hab he hj hd
  rw [ht,show L b = r by simp [L]] at hh
  change k * (log (L a) - log r) ≤ _
  linarith

variable {o : X} {ℓ : E3 → ℝ} {p M : ℝ}

lemma length_to_origin (h : Physical μ Φ g) (o : X) (hq : IndexForm.Admissible a b q u)
    {t : ℝ} (ht : t ∈ Icc a b) :
    1 + dist (Φ (q t)) o ≤ 1 + dist (Φ (q b)) o + ∫ s in t..b, speed g q u s := by
  have hs := Icc_subset_Icc ht.1 (le_rfl : b ≤ b)
  have ha : IndexForm.Admissible t b q u := ⟨fun _ hh => hq.1 _ (hs hh),hq.2.mono hs⟩
  have hd : dist (Φ (q b)) (Φ (q t)) ≤ ∫ s in t..b, speed g q u s := h.segment_length ht.2 ha
  linarith [dist_triangle (Φ (q t)) (Φ (q b)) o,dist_comm (Φ (q b)) (Φ (q t))]

theorem Growth.intrinsic_lower (hg : Growth Φ o ℓ M) (h : Physical μ Φ g)
    (hp : |p| ≤ 2) (x y : E3) :
    ENNReal.ofReal (exp (-(2*M)) * (log (1 + dist (Φ x) o) - log (1 + dist (Φ y) o))) ≤
      intrinsic (conformal g ℓ p) x y := by
  unfold intrinsic
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hab => le_iInf fun q =>
    le_iInf fun u => le_iInf fun hq => le_iInf fun hx => le_iInf fun hy => le_iInf fun hi => ?_
  subst x y
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (Real.log_le_log (by positivity) (length_to_origin h o hq (left_mem_Icc.mpr hab))) _)
    (Real.exp_pos _).le).trans ?_
  refine log_integral_lower (by positivity) hab (Physical.speed_cont h.smooth.continuous hq)
    (speed_nonneg _ _ _) hi ?_
  intro t ht
  rw [conformal_speed]
  refine mul_le_mul_of_nonneg_right ?_ (speed_nonneg _ _ _ _)
  exact le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    (length_to_origin h o hq ht)) (hg.exp_lower hp _)

theorem Growth.complete [ProperSpace X] (hg : Growth Φ o ℓ M)
    (h : Physical μ Φ g) (hc : Continuous ℓ) (hp : |p| ≤ 2) :
    Complete (conformal g ℓ p) := by
  have hs : Continuous (conformal g ℓ p) :=
    ((Real.continuous_exp.comp (continuous_const.mul hc)).pow 2).smul h.smooth.continuous
  refine ⟨intrinsic_finite hs,fun b hb q _ hq => length_eq_top ?_⟩
  intro R
  let A := exp (-(2*M))
  have ha : 0 < A := Real.exp_pos _
  let T := exp (R / A + log (1 + dist (Φ (q b)) o))
  have ht := (tendsto_dist_right_cocompact_atTop o).comp
    (Φ.isClosedEmbedding.tendsto_cocompact.comp hq)
  obtain ⟨a,h₀,h₁⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).and
    (ht.eventually (eventually_ge_atTop T))).exists
  have hh := Real.log_le_log (Real.exp_pos _)
    (show T ≤ 1 + dist (Φ (q a)) o from h₁.trans (le_add_of_nonneg_left zero_le_one))
  rw [Real.log_exp] at hh
  refine ⟨a,h₀,le_trans (ENNReal.ofReal_le_ofReal ?_) (hg.intrinsic_lower h hp _ _)⟩
  rw [mul_comm,← div_le_iff₀ ha]
  linarith

variable [BorelSpace X]

theorem conformal_of_complete (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hc : Continuous ℓ) (hl : LapseBound C ℓ) (he : EnergyBound C ℓ) (hp : |p| ≤ 2)
    (hg : Complete g) : Complete (conformal g ℓ p) := by
  have := proper_of_complete h ha C hg
  obtain ⟨_,hm⟩ := log_growth h ha (Φ 0) hc hl he
  exact hm.complete h hc hp

theorem conformal_iff (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (hc : Continuous ℓ) (hl : LapseBound C ℓ) (he : EnergyBound C ℓ) (hp : |p| < 2) :
    Complete (conformal g ℓ p) ↔ Complete g :=
  ⟨complete_of_subcritical h ha hl hp,conformal_of_complete h ha hc hl he hp.le⟩

end StationaryEnds.Completeness
