module

public import StationaryEnds.RiemannianAppendix.DegreeMoment

/-!
# Local change of variables and localization at a regular pole
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Degree

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

variable {Y E : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup E] [MeasureSpace E]

/-- A neighborhood of a single sheet at a pole. The local integration
formula is only needed on compact subsets of that neighborhood. -/
def CapChart (S : Set Y) (μ : Measure Y) (z J : Y → ℝ) (F : Y → E) (p : Y) : Prop :=
  (∀ V ∈ 𝓝 p, F '' V ∈ 𝓝 (0:E)) ∧
  ∃ U ∈ 𝓝 p, U ⊆ S ∧ InjOn F U ∧ ∃ e : ℤ,
    ∀ K : Set Y, IsCompact K → K ⊆ U → ∀ r : ℝ,
      (∫ y in K, (r^2-‖F y‖^2) * (z y * J y) ∂μ) =
        (e : ℝ) * ∫ v in F '' K, r^2-‖v‖^2

variable {S : Set Y} {μ : Measure Y} {z J : Y → ℝ} {F : Y → E}

omit [T2Space Y] [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasureSpace E] in
private theorem cap_cover (hS : IsCompact S) (hz : ContinuousOn z S)
    (hF : ∀ p ∈ S, (z p)^2 + ‖F p‖^2 = 1)
    {W : Set Y} (hW : IsOpen W) (hsub : ∀ p ∈ S, z p = 1 → p ∈ W) :
    ∀ᶠ a : ℝ in 𝓝[<] 1, ∀ p ∈ S, a < z p → p ∈ W := by
  by_cases hs : (S \ W).Nonempty
  · obtain ⟨p,hp,hm⟩ := (hS.diff hW).exists_isMaxOn hs (hz.mono sdiff_subset)
    have h : z p < 1 := by
      have h₁ : z p ≤ 1 := by nlinarith [hF p hp.1,sq_nonneg ‖F p‖]
      exact h₁.lt_of_ne fun he => hp.2 (hsub _ hp.1 he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with a ha q hq hqa
    by_contra h'
    have hh : z q ≤ z p := hm (show q ∈ S \ W from ⟨hq,h'⟩)
    exact (not_lt.mpr hh) (lt_trans ha hqa)
  exact Eventually.of_forall fun _ p hp _ => by
    by_contra h
    exact hs ⟨p,hp,h⟩

omit [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [MeasureSpace E] in
private theorem cap_image {a : ℝ} (ha : 0 < a) (ha' : a < 1) {K : Set Y}
    (hF : ∀ y ∈ K, (z y)^2 + ‖F y‖^2 = 1) (hz : ∀ y ∈ K, 0 < z y)
    (hs : closedBall (0:E) (√(1-a^2)) ⊆ F '' K) :
    F '' (K ∩ z ⁻¹' Ici a) = closedBall (0:E) (√(1-a^2)) := by
  have hR := Real.sq_sqrt (show 0 ≤ 1-a^2 by nlinarith)
  ext v
  rw [mem_closedBall,dist_zero_right]
  constructor
  · rintro ⟨p,⟨hp,hpz⟩,rfl⟩
    change a ≤ z p at hpz
    nlinarith [hF p hp,Real.sqrt_nonneg (1-a^2)]
  · intro hv
    obtain ⟨p,hp,rfl⟩ := hs (by simpa [mem_closedBall] using hv : v ∈ _)
    exact ⟨p,⟨hp,show a ≤ z p by nlinarith [hF p hp,hz p hp,norm_nonneg (F p)]⟩,rfl⟩

omit [LocallyCompactSpace Y] in
private theorem cap_integral {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {K : Set Y} (hK : IsCompact K) (hz : ContinuousOn z K)
    (hF : ∀ y ∈ K, (z y)^2 + ‖F y‖^2 = 1) (hz' : ∀ y ∈ K, 0 < z y)
    (hs : closedBall (0:E) (√(1-a^2)) ⊆ F '' K)
    {e : ℤ} (hc : ∀ L : Set Y, IsCompact L → L ⊆ K → ∀ r : ℝ,
      (∫ y in L, (r^2-‖F y‖^2) * (z y * J y) ∂μ) =
        (e : ℝ) * ∫ v in F '' L, r^2-‖v‖^2) :
    (∫ y in K, weight a (z y) * J y ∂μ) = (e : ℝ) * moment E (√(1-a^2)) := by
  have hL : IsCompact (K ∩ z ⁻¹' Ici a) := hK.of_isClosed_subset (hz.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici)
    inter_subset_left
  have hR := Real.sq_sqrt (show 0 ≤ 1-a^2 by nlinarith)
  have h := hc _ hL inter_subset_left (√(1-a^2))
  rw [cap_image ha ha' hF hz' hs] at h
  refine Eq.trans ?_ h
  have he : K ∩ (K ∩ z ⁻¹' Ici a) = K ∩ z ⁻¹' Ici a := inter_eq_right.mpr inter_subset_left
  rw [← he,← setIntegral_indicator hL.measurableSet]
  apply setIntegral_congr_fun hK.measurableSet
  intro p hp
  simp only [Set.indicator,mem_inter_iff,hp,true_and,mem_preimage,mem_Ici,weight,hR]
  rcases lt_trichotomy a (z p) with h | h | h
  · rw [ite_eq_left h,ite_eq_left h.le]
    linear_combination (z p * J p) * hF p hp
  · rw [h,ite_eq_right (lt_irrefl _),ite_eq_left le_rfl]
    linear_combination (z p * J p) * hF p hp
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_le.mpr h),zero_mul]

/-- At a regular pole, the weighted integral is a signed count times
the Euclidean moment of a shrinking ball. Compactness excludes all
other sheets once the cap is sufficiently small. -/
theorem cap_count [IsFiniteMeasureOnCompacts μ]
    (hS : IsCompact S) (hz : ContinuousOn z S) (hJ : ContinuousOn J S)
    (hF : ∀ p ∈ S, (z p)^2 + ‖F p‖^2 = 1)
    (h : ∀ p ∈ S, z p = 1 → CapChart S μ z J F p) :
    ∃ m : ℤ, ∀ᶠ a : ℝ in 𝓝[<] 1,
      (∫ y in S, weight a (z y) * J y ∂μ) = (m:ℝ) * moment E (√(1-a^2)) := by
  classical
  let P := S ∩ z ⁻¹' {1}
  have hP : IsCompact P := hS.of_isClosed_subset
    (hz.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton) inter_subset_left
  have h₀ (y : Y) (hy : y ∈ P) : F y = 0 := by
    apply norm_eq_zero.mp
    have h₁ : z y = 1 := hy.2
    nlinarith [hF y hy.1]
  have hf : P.Finite := by
    apply hP.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro y hy
    obtain ⟨U,hU,_,hi,_⟩ := (h y hy.1 hy.2).2
    refine ⟨interior U,isOpen_interior,eq_singleton_iff_unique_mem.mpr
      ⟨⟨mem_interior_iff_mem_nhds.mpr hU,hy⟩,?_⟩⟩
    exact fun p hp => hi (interior_subset hp.1) (mem_of_mem_nhds hU)
      ((h₀ p hp.2).trans (h₀ y hy).symm)
  let _ : Fintype P := hf.fintype
  obtain ⟨U,hU,hdis⟩ := hf.t2_separation
  choose V hV hVS _ e he using fun p : P => (h p.val p.property.1 p.property.2).2
  have hk (p : P) : ∃ K, IsCompact K ∧ p.val ∈ interior K ∧
      K ⊆ V p ∧ K ⊆ U p.val ∧ ∀ y ∈ K, 0 < z y := by
    have hp : S ∈ 𝓝 p.val := mem_of_superset (hV p) (hVS p)
    have h₁ : z p.val = 1 := p.property.2
    have hz' := (hz.continuousAt hp).eventually (lt_mem_nhds
      (show 0 < z p.val by rw [h₁]; exact zero_lt_one))
    have hK := inter_mem (hV p) (inter_mem ((hU p.val).2.mem_nhds (hU p.val).1) hz')
    obtain ⟨K,hK₁,hK₂,hK₃⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hK)
    have H := hK₃.trans interior_subset
    exact ⟨K,hK₁,hK₂,fun _ hy => (H hy).1,fun _ hy => (H hy).2.1,
      fun _ hy => (H hy).2.2⟩
  choose K hK hKi hKV hKU hKz using hk
  have hKS (p : P) := (hKV p).trans (hVS p)
  have hKd : Pairwise (Function.onFun Disjoint K) := by
    intro p q hpq
    exact (hdis p.property q.property (fun heq => hpq (Subtype.ext heq))).mono
      (hKU p) (hKU q)
  have hball : ∀ᶠ a : ℝ in 𝓝[<] 1,
      ∀ p : P, closedBall (0:E) (√(1-a^2)) ⊆ F '' K p := by
    refine eventually_all.mpr fun p => ?_
    have hn := (h p.val p.property.1 p.property.2).1 (K p)
      (mem_interior_iff_mem_nhds.mp (hKi p))
    obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
    have hlim : Tendsto (fun a : ℝ => √(1-a^2)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun a : ℝ => √(1-a^2)) 1 := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Iio 1)
    filter_upwards [hlim.eventually (gt_mem_nhds hr)] with a ha
    exact (closedBall_subset_closedBall (le_of_lt ha)).trans hr'
  have hcov := cap_cover hS hz hF (isOpen_iUnion (fun p : P => isOpen_interior
    (s := K p))) (fun p hp he => mem_iUnion.mpr ⟨⟨p,hp,he⟩,hKi _⟩)
  refine ⟨∑ p : P, e p,?_⟩
  filter_upwards [hball,hcov,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with a hball' hcov' ha ha'
  have hmeas : MeasurableSet (⋃ p, K p) := MeasurableSet.iUnion fun p => (hK p).measurableSet
  have heq : (∫ y in S, weight a (z y) * J y ∂μ) =
      ∫ y in ⋃ p, K p, weight a (z y) * J y ∂μ := by
    have he' : S ∩ (⋃ p, K p) = ⋃ p, K p := inter_eq_right.mpr (iUnion_subset hKS)
    rw [← he',← setIntegral_indicator hmeas]
    apply setIntegral_congr_fun hS.measurableSet
    intro y hy
    by_cases hy' : y ∈ ⋃ p, K p
    · rw [Set.indicator_of_mem hy']
    have hy'' : ¬a < z y := fun ht => hy' (iUnion_mono
      (fun _ => interior_subset) (hcov' y hy ht))
    rw [Set.indicator_of_notMem hy']
    simp [weight,hy'']
  have hi : IntegrableOn (fun y => weight a (z y) * J y) S μ :=
    ((continuous_weight a).comp_continuousOn hz |>.mul hJ).integrableOn_compact hS
  rw [heq,integral_iUnion_fintype (fun p => (hK p).measurableSet) hKd
    (fun p => hi.mono_set (hKS p)),Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  exact fun p _ => cap_integral ha ha' (hK p) (hz.mono (hKS p))
    (fun y hy => hF y (hKS p hy)) (hKz p) (hball' p)
    (fun L hL hLK => he p L hL (hLK.trans (hKV p)))

end StationaryEnds.RiemannianAppendix.Cut.Degree
