module

public import StationaryEnds.RiemannianAppendix.NormalLiftGradients

/-!
# Short nonzero loops in collapsed pieces

Use the metric slope coarea identities on one period. The regular
band and parity estimate force a positive lower bound on volume plus
boundary area if all short loops vanish in the period coordinates.
The threshold depends only on the uniform constants. No circle map,
regular band, or individual short loop is an input to the conclusion.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real


namespace Cut

variable {P : Type*} [MetricSpace P] [MeasurableSpace P] {μ : Measure P}
variable {b n N r : ℕ} {δ D : ℝ}
variable {T : Fin b → TorusParameter P} {U : NetPartition P n δ}

def size (μ : Measure P) (T : Fin b → TorusParameter P) :=
  μ.real univ + ∑ i, (T i).area

theorem size_nonneg (μ : Measure P) (T : Fin b → TorusParameter P) : 0 ≤ size μ T :=
  add_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ => TorusParameter.area_nonneg _)

theorem area_le_size (μ : Measure P) (T : Fin b → TorusParameter P) (i : Fin b) :
    (T i).area ≤ size μ T :=
  (Finset.single_le_sum (s := Finset.univ) (f := fun i => (T i).area)
    (fun _ _ => TorusParameter.area_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left measureReal_nonneg)

/-- The coarea identities for the metric slopes of a given map.
The level description is required at regular values only. -/
structure Coarea (μ : Measure P) (T : Fin b → TorusParameter P) (f : C(P,Circle)) (D : ℝ) where
  Q : P → ℝ
  B : Fin b → Plane → ℝ
  slope : ∀ p, SlopeAt f univ p (Q p)
  trace : ∀ i z, SlopeAt f (range (T i).φ) ((T i).φ z) (B i z)
  integrable : Integrable Q μ
  edge : ∀ i, IntegrableOn (fun z => B i z * (T i).density z) square
  cost : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ cost t
  finite : IntegrableOn cost (Icc 0 1)
  coarea : (∫ t in Icc (0:ℝ) 1, cost t) =
    (∫ p, Q p ∂μ) + ∑ i, ∫ z in square, B i z * (T i).density z
  regular : ∀ t ∈ Icc (0:ℝ) 1, ∀ q > 0, RegularAt T f t q Q B →
    ∃ A : Level T f t D Q B, cost t = A.F.area.real univ + A.F.length.real univ

namespace Coarea

variable [IsFiniteMeasure μ] {c : Cochain n} {hc : Cocycle U.graph c}
variable (H : Coarea μ T (U.map hc) D) (L : NormalLifts U T r D)
variable (hD : 0 < D) (hn : n ≤ N) (hb : ∀ i j, (c i j).natAbs ≤ coefficientBound N)

include L hD hn hb

theorem upper : (∫ t in Icc (0:ℝ) 1, H.cost t) ≤ liftBudget N D * size μ T := by
  have hQ := integral_mono H.integrable (integrable_const (liftBudget N D))
    (fun p => L.slope_upper hD hn hc hb (H.slope p))
  rw [integral_const,smul_eq_mul,mul_comm] at hQ
  rw [H.coarea,size,mul_add,Finset.mul_sum]
  refine add_le_add hQ (Finset.sum_le_sum fun i _ => ?_)
  have hi : IntegrableOn (T i).density square := (T i).regular.integrableOn_Icc
  have hB := integral_mono (H.edge i) (hi.const_mul (liftBudget N D))
    (fun z => mul_le_mul_of_nonneg_right (L.slope_upper hD hn hc hb (H.trace i z))
      ((T i).positive z).le)
  rw [integral_const_mul] at hB
  exact hB

omit [IsFiniteMeasure μ] in
theorem lower {m : Fin b} (hm : (T m).restriction (U.map hc) ≠ 0)
    (hm' : ∀ i ≠ m, (T i).restriction (U.map hc) = 0)
    (hs : ∀ i, levelCost D (bandWidth N r D / D) * (T i).area ≤ π) :
    bandWidth N r D * π ≤ levelCost D (bandWidth N r D / D) *
      (∫ t in Icc (0:ℝ) 1, H.cost t) := by
  let w := bandWidth N r D
  let C := levelCost D (w/D)
  have hw := bandWidth_pos N r D
  have hq : 0 < w/D := div_pos hw hD
  have hC : 0 ≤ C := levelCost_nonneg hD.le hq
  obtain ⟨a,ha,ha',hreg⟩ := L.regular_band hD hn hc hb H.slope H.trace
  have ht : Icc a (a+w) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha ha'
  have h₁ : ∀ t ∈ Icc a (a+w), π ≤ C * H.cost t := by
    intro t h
    obtain ⟨A,hA⟩ := H.regular _ (ht h) _ hq (hreg t h)
    rw [hA]
    exact A.cost hD.le hq (hreg t h) hm hm' hs
  have hi : IntegrableOn (fun _ : ℝ => π) (Icc a (a+w)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h₂ := setIntegral_mono_on hi ((H.finite.mono_set ht).const_mul C) measurableSet_Icc h₁
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,add_sub_cancel_left,
    max_eq_left (show 0 ≤ w from hw.le),integral_const_mul] at h₂
  have h₃ := setIntegral_mono_set H.finite (Eventually.of_forall H.nonneg)
    (Eventually.of_forall ht)
  exact h₂.trans (mul_le_mul_of_nonneg_left h₃ hC)

include H in
theorem estimate {m : Fin b} (hm : (T m).restriction (U.map hc) ≠ 0)
    (hm' : ∀ i ≠ m, (T i).restriction (U.map hc) = 0)
    (hs : ∀ i, levelCost D (bandWidth N r D / D) * (T i).area ≤ π) :
    bandWidth N r D * π ≤ levelCost D (bandWidth N r D / D) *
      (liftBudget N D * size μ T) := by
  have hq := div_pos (bandWidth_pos N r D) hD
  exact (H.lower L hD hn hb hm hm' hs).trans
    (mul_le_mul_of_nonneg_left (H.upper L hD hn hb) (levelCost_nonneg hD.le hq))

end Coarea

/-- A simultaneous smallness threshold for the two area tests and
the final coarea estimate. -/
theorem thresholds (N r : ℕ) (D : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ V : ℝ, 0 ≤ V → V < ε →
      wedgeCost N D * V < 1 ∧ levelCost D (bandWidth N r D / D) * V < π ∧
      levelCost D (bandWidth N r D / D) * (liftBudget N D * V) < bandWidth N r D * π := by
  let C := levelCost D (bandWidth N r D / D)
  let B := liftBudget N D
  let R := wedgeCost N D
  have hw := bandWidth_pos N r D
  have h₁ : ∀ᶠ V in 𝓝 (0:ℝ), R * V < 1 :=
    (continuous_const.mul continuous_id').continuousAt (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ V in 𝓝 (0:ℝ), C * V < π :=
    (continuous_const.mul continuous_id').continuousAt (gt_mem_nhds (by simp [pi_pos]))
  have h₃ : ∀ᶠ V in 𝓝 (0:ℝ), C * (B * V) < bandWidth N r D * π :=
    (continuous_const.mul (continuous_const.mul continuous_id')).continuousAt
      (gt_mem_nhds (by simp [mul_pos hw pi_pos]))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  exact ⟨ε,hε,fun V hV hv => h (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg hV])⟩

/-- **Step 3.** The quantitative conclusion is uniform in the piece,
its boundary tori, the net geometry and the unbounded initial periods. -/
theorem short_survival (N r : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {X : Type} [MetricSpace X] [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
        {b n : ℕ} {δ : ℝ} (T : Fin b → TorusParameter X) (H : Periods X b)
        (U : NetPartition X n δ),
        0 < b → n ≤ N → H.Spans T → HasMinimizers X →
        (∀ i, U.Tangential (T i) D) → NormalLifts U T r D →
        (∀ (c : Cochain n) (hc : Cocycle U.graph c),
          (∀ i j, (c i j).natAbs ≤ coefficientBound N) → Nonempty (Coarea ν T (U.map hc) D)) →
        size ν T < ε → ∃ γ : RectLoop X, γ.length < 15*δ ∧ H.cls γ ≠ 0 := by
  obtain ⟨ε,hε,hs⟩ := thresholds N r D
  refine ⟨ε,hε,?_⟩
  intro X _ _ ν _ b n δ T H U hb hn hspan hmin htan L hco hsize
  by_contra! hk
  have h₁ (i : Fin b) := hs _ (T i).area_nonneg ((area_le_size ν T i).trans_lt hsize)
  obtain ⟨c,hc,hc',hm,hm'⟩ := H.select T hspan U hn hmin hD.le htan
    (fun i => (h₁ i).1) hk ⟨0,hb⟩
  obtain ⟨A⟩ := hco c hc hc'
  have h₂ := A.estimate L hD hn hc' hm hm' (fun i => (h₁ i).2.1.le)
  exact (hs _ (size_nonneg ν T) hsize).2.2.not_ge h₂


end Cut

end StationaryEnds.RiemannianAppendix
