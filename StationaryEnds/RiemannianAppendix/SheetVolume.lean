module

public import StationaryEnds.RiemannianAppendix.SheetLift
public import StationaryEnds.RiemannianAppendix.PhysicalIntegration

/-!
# The volume bound for a finite number of sheets

Partition a compact tangent ball into finitely many injective Borel
pieces. At a point admitting several lifts, each lift contributes to a
different image indicator. Integration and the physical Jacobian bound
control multiplicity without choosing a measurable family of lifts.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Lift

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff ENNReal

variable {g : E3 → Bil3} {ψ : E3 → E3} {K : Set E3}

theorem injective_partition (hs : ContDiff ℝ ∞ ψ) (hc : IsCompact K)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ ψ x)) :
    ∃ (n : ℕ) (V : Fin n → Set E3), (⋃ i, V i) = K ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ i, MeasurableSet (V i) ∧ InjOn ψ (V i) := by
  choose U ho hm hu using fun x : K => chart_local_inj hs (hi x x.2)
  obtain ⟨s,hs₀⟩ := hc.elim_finite_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩)
  let f (i : Fin s.card) := K ∩ U (s.equivFin.symm i)
  have hf (i) : MeasurableSet (f i) := hc.measurableSet.inter (ho _).measurableSet
  refine ⟨s.card,disjointed f,?_,disjoint_disjointed _,fun i => ⟨?_,?_⟩⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) ?_
    intro x hx
    obtain ⟨u,hu',hx'⟩ := mem_iUnion₂.mp (hs₀ hx)
    refine mem_iUnion.mpr ⟨s.equivFin ⟨u,hu'⟩,hx,?_⟩
    simpa only [Equiv.symm_apply_apply] using hx'
  · exact disjointedRec (fun _ _ ht => MeasurableSet.diff ht (hf _)) (hf i)
  · exact (hu _).mono ((disjointed_le f i).trans inter_subset_right)

variable {X : Type*} {s : Finset E3}

private theorem count_images {n : ℕ} {V : Fin n → Set E3} (hc : (⋃ i, V i) = K)
    {f : E3 → X} (hi : ∀ i, InjOn f (V i)) {q : X}
    (hl : ∃ W : s → E3, Function.Injective W ∧ ∀ u, W u ∈ K ∧ f (W u) = q) :
    (s.card : ℝ≥0∞) ≤ ∑ i, (f '' V i).indicator 1 q := by
  classical
  obtain ⟨W,hw,hq⟩ := hl
  choose I hI using fun u => mem_iUnion.mp (hc.symm ▸ (hq u).1 : W u ∈ ⋃ i, V i)
  have hin : Function.Injective I := by
    intro u v he
    apply hw
    exact hi (I v) (he ▸ hI u) (hI v) ((hq u).2.trans (hq v).2.symm)
  have hmem (u) : q ∈ f '' V (I u) := ⟨W u,hI u,(hq u).2⟩
  calc
    _ = ∑ i ∈ Finset.univ.image I, (f '' V i).indicator 1 q := by
      rw [Finset.sum_image hin.injOn]
      simp [indicator_of_mem (hmem _)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => zero_le)

variable [MeasurableSpace X] {μ : Measure X} {U : Set X}

private theorem count_integral {n : ℕ} {V : Fin n → Set E3} (hc : (⋃ i, V i) = K)
    {f : E3 → X} (hi : ∀ i, InjOn f (V i)) (hm : ∀ i, MeasurableSet (f '' V i))
    (hU : MeasurableSet U)
    (hl : ∀ q ∈ U, ∃ W : s → E3, Function.Injective W ∧ ∀ u, W u ∈ K ∧ f (W u) = q) :
    (s.card : ℝ≥0∞) * μ U ≤ ∑ i, μ (f '' V i) := by
  calc
    _ = ∫⁻ q, (s.card : ℝ≥0∞) * U.indicator 1 q ∂μ := by
      rw [lintegral_const_mul' _ _ (by finiteness),lintegral_indicator_one hU]
    _ ≤ ∫⁻ q, ∑ i, (f '' V i).indicator 1 q ∂μ := by
      apply lintegral_mono
      intro q
      dsimp only
      by_cases hq : q ∈ U
      · rw [indicator_of_mem hq,Pi.one_apply,mul_one]
        exact count_images hc hi (hl q hq)
      · rw [indicator_of_notMem hq,mul_zero]
        exact zero_le
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => measurable_one.indicator (hm i))]
      exact Finset.sum_congr rfl (fun i _ => lintegral_indicator_one (hm i))

variable [MetricSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] {Φ : E3 ≃ₜ X} {S D : ℝ}

private theorem piece_volume (h : Physical μ Φ g) (hS : 0 < S)
    (hs : ContDiff ℝ ∞ ψ) (hm : MeasurableSet K) (hi : InjOn ψ K)
    (hb : ∀ v ∈ K, density (scaledPullback g S ψ v) ≤ D) :
    μ ((Φ ∘ ψ) '' K) ≤ ENNReal.ofReal (S^3 * D) * volume K := by
  have he := h.lintegral_exp hm hi (fun _ => 1) (fun v _ => hs.differentiable (by simp) v)
  simp only [setLIntegral_const,one_mul,mul_one] at he
  rw [he,← setLIntegral_const]
  apply setLIntegral_mono' hm
  intro v hv
  apply ENNReal.ofReal_le_ofReal
  rw [← density_pull _ hS]
  exact mul_le_mul_of_nonneg_left (hb v hv) (by positivity)

theorem sheet_volume (h : Physical μ Φ g) (hS : 0 < S)
    (hs : ContDiff ℝ ∞ ψ) (hc : IsCompact K)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ ψ x))
    (hb : ∀ v ∈ K, density (scaledPullback g S ψ v) ≤ D) (hD : 0 ≤ D)
    (hU : MeasurableSet U)
    (hl : ∀ q ∈ U, ∃ W : s → E3, Function.Injective W ∧
      ∀ u, W u ∈ K ∧ Φ (ψ (W u)) = q) :
    (s.card : ℝ) * μ.real U ≤ S^3 * D * volume.real K := by
  obtain ⟨n,V,hV,hd,hm⟩ := injective_partition hs hc hi
  have hsub (i) : V i ⊆ K := (subset_iUnion V i).trans_eq hV
  have hin (i) : InjOn (Φ ∘ ψ) (V i) := Φ.injective.comp_injOn (hm i).2
  have hm' (i) := (hm i).1.image_of_continuousOn_injOn
    (Φ.continuous.comp hs.continuous).continuousOn (hin i)
  have hh : (s.card : ℝ≥0∞) * μ U ≤ ENNReal.ofReal (S^3 * D) * volume K := by
    calc
      _ ≤ ∑ i, μ ((Φ ∘ ψ) '' V i) := count_integral hV hin hm' hU hl
      _ ≤ ∑ i, ENNReal.ofReal (S^3 * D) * volume (V i) :=
        Finset.sum_le_sum fun i _ => piece_volume h hS hs (hm i).1 (hm i).2
          (fun v hv => hb v (hsub i hv))
      _ = _ := by
        rw [← Finset.mul_sum,← measure_biUnion_finset (hd.set_pairwise _) (fun i _ => (hm i).1)]
        simp [hV]
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := S^3 * D))
    (hc.measure_lt_top (μ := volume)).ne
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (show 0 ≤ S^3 * D by
    positivity),Measure.real] using ENNReal.toReal_mono hfin hh

end StationaryEnds.RiemannianAppendix.Lift
