module

public import StationaryEnds.RiemannianAppendix.SpinCritical

/-!
# Summation over regular bands

Choose a compact set of nearly full measure in the complement of the
critical values. A fine uniform mesh covers it by closed regular
intervals. The costs on their open interiors add without overlap.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

private theorem mesh {N : Set ℝ} (hn : IsClosed N) (hv : volume N = 0)
    {r : ℝ} (hr : r < 1) :
    ∃ (I : Finset ℕ) (a b : ℕ → ℝ),
      (∀ i ∈ I, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1 ∧ Disjoint (Icc (a i) (b i)) N) ∧
      (↑I : Set ℕ).PairwiseDisjoint (fun i => Ioo (a i) (b i)) ∧
      r < ∑ i ∈ I, (b i - a i) := by
  classical
  let U := Ioo 0 1 \ N
  have hU : MeasurableSet U := measurableSet_Ioo.diff hn.measurableSet
  have vu : volume.real U = 1 := by
    unfold U
    rw [measureReal_def,measure_sdiff_null hv,Real.volume_Ioo]
    simp
  have fu : volume U ≠ ⊤ := by
    unfold U
    rw [measure_sdiff_null hv,Real.volume_Ioo]
    finiteness
  obtain ⟨K,hk,hK,vk⟩ := hU.exists_isCompact_sdiff_lt fu
    (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hr))
  have hl : r < volume.real K := by
    have he := (ENNReal.toReal_lt_toReal
      (measure_ne_top_of_subset sdiff_subset fu) ENNReal.ofReal_ne_top).mpr vk
    rw [← measureReal_def,measureReal_sdiff hk hK.measurableSet fu,vu,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hr.le)] at he
    linarith
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open hn.isOpen_compl
    (show K ⊆ Nᶜ from fun _ h => (hk h).2)
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hδ
  let m := (n:ℝ) + 1
  have hm : 0 < m := by unfold m; positivity
  let a (i : ℕ) := (i:ℝ)/m
  let b (i : ℕ) := ((i:ℝ)+1)/m
  let T (i : ℕ) := Icc (a i) (b i)
  let I := (Finset.range (n+1)).filter fun i => (K ∩ T i).Nonempty
  have hab (i : ℕ) : a i < b i := div_lt_div_of_pos_right (by linarith) hm
  have hc : K ⊆ ⋃ i ∈ I, T i := by
    intro t ht
    have h1 := (hk ht).1
    let i := ⌊t*m⌋₊
    have hp := mul_nonneg h1.1.le hm.le
    have hi : i < n+1 := by
      apply (Nat.floor_lt hp).mpr
      push_cast
      exact (mul_lt_mul_of_pos_right h1.2 hm).trans_eq (one_mul m)
    have hi' : t ∈ T i := ⟨(div_le_iff₀ hm).mpr (Nat.floor_le hp),
      (le_div_iff₀ hm).mpr (Nat.lt_floor_add_one _).le⟩
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,t,ht,hi'⟩,hi'⟩⟩
  refine ⟨I,a,b,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h1,t,ht,hi'⟩ := Finset.mem_filter.mp hi
    refine ⟨div_nonneg (Nat.cast_nonneg _) hm.le,hab i,?_,?_⟩
    · apply (div_le_iff₀ hm).mpr
      rw [one_mul]
      unfold m
      exact_mod_cast (Finset.mem_range.mp h1)
    · apply Set.disjoint_left.mpr
      intro x hx hn
      apply hsub _ hn
      refine mem_thickening_iff.mpr ⟨t,ht,?_⟩
      have hba : b i - a i = 1/m := by unfold a b; ring
      rw [Real.dist_eq, abs_lt]
      change t ∈ Icc (a i) (b i) at hi'
      change 1/m < δ at hn'
      constructor <;> linarith [hx.1,hx.2,hi'.1,hi'.2]
  · have hsep (i j : ℕ) (hij : i < j) : b i ≤ a j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hij) hm.le
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    rcases lt_or_gt_of_ne hij with h|h
    · exact (hi.2.trans_le (hsep i j h)).not_ge hj.1.le
    · exact (hj.2.trans_le (hsep j i h)).not_ge hi.1.le
  · have fk : IsCompact (⋃ i ∈ I, T i) :=
      I.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)
    refine (hl.trans_le (measureReal_mono hc fk.measure_lt_top.ne)).trans_le
      ((measureReal_biUnion_finset_le I T).trans ?_)
    exact Finset.sum_le_sum fun i _ => by
      unfold T
      rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (hab i).le)]

private theorem strip_sum {E : Type*} [TopologicalSpace E] [MeasureSpace E] [BorelSpace E]
    {T : Set E} {v w : E → ℝ}
    (ht : IsClosed T) (hv : ContinuousOn (fun x => (v x : Circle)) T)
    (hw : IntegrableOn w T) (hp : ∀ x ∈ T, 0 ≤ w x)
    {I : Finset ℕ} {a b : ℕ → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, b i ≤ 1)
    (hd : (↑I : Set ℕ).PairwiseDisjoint fun i => Ioo (a i) (b i)) :
    ∑ i ∈ I, (∫ x in T ∩ {x | Int.fract (v x) ∈ Ioo (a i) (b i)}, w x)
      ≤ ∫ x in T, w x := by
  let U (i : ℕ) := T ∩ {x | Int.fract (v x) ∈ Ioo (a i) (b i)}
  have hu (i : ℕ) (hi : i ∈ I) : MeasurableSet (U i) :=
    measurable_strip ht hv (ha i hi) (hb i hi)
  have he : (↑I : Set ℕ).PairwiseDisjoint U := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (hd hi hj hij) hx.2 hy.2
  rw [← integral_biUnion_finset I hu he (fun _ _ => hw.mono_set inter_subset_left)]
  exact setIntegral_mono_set hw ((ae_restrict_mem ht.measurableSet).mono hp)
    (Eventually.of_forall (show ⋃ i ∈ I, U i ⊆ T from
      iUnion₂_subset fun _ _ => inter_subset_left))

/-- A lower bound on regular bands adds up to a full period. -/
theorem regular_sum {S : Set E3} {Y : Plane → E3} {f : E3 → ℝ}
    {D : E3 → E3 →L[ℝ] ℝ} {W : E3 → ℝ} {B : Plane → ℝ} {C : ℝ}
    (hS : IsCompact S) (hY : Continuous Y) (hy : ∀ z, Y z ∈ S)
    (hd : ContinuousOn D S) (hf : SmoothPhase S f D)
    (hW : IntegrableOn W S) (hB : IntegrableOn B square)
    (hw : ∀ x ∈ S, 0 ≤ W x) (hb : ∀ z ∈ square, 0 ≤ B z) (hc : 0 ≤ C)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ x ∈ S, Int.fract (f x) ∈ Icc a b → D x ≠ 0) →
      Real.pi^2*(b-a) ≤ C*((∫ x in S ∩ {x | Int.fract (f x) ∈ Ioo a b}, W x) +
        (∫ z in square ∩ {z | Int.fract (f (Y z)) ∈ Ioo a b}, B z))) :
    Real.pi^2 ≤ C*((∫ x in S, W x) + (∫ z in square, B z)) := by
  by_contra! H
  have hp : 0 < Real.pi^2 := by positivity
  obtain ⟨I,a,b,hI,hs,ha⟩ := mesh (hf.compact_exceptional hS hd).isClosed
    (hf.null_exceptional hS) (div_lt_one hp |>.mpr H)
  apply ((div_lt_iff₀' hp).mp ha).not_ge
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi => h _ _ (hI i hi).1 (hI i hi).2.1
    (hI i hi).2.2.1 ?_).trans ?_
  · intro x hx he hd'
    apply Set.disjoint_left.mp (hI i hi).2.2.2 he
    exact ⟨⟨(hI i hi).1.trans he.1,he.2.trans (hI i hi).2.2.1⟩,x,
      ⟨hx,hd'⟩,(AddCircle.coe_fract _).symm⟩
  · rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hl (i : ℕ) (hi : i ∈ I) := (hI i hi).1
    have hu (i : ℕ) (hi : i ∈ I) := (hI i hi).2.2.1
    exact mul_le_mul_of_nonneg_left
      (add_le_add (strip_sum hS.isClosed hf.continuous hW hw hl hu hs)
        (strip_sum (v := fun z => f (Y z)) isClosed_Icc
          (hf.continuous.comp hY.continuousOn (fun z _ => hy z)) hB hb hl hu hs)) hc

end StationaryEnds.RiemannianAppendix.Cut.Spin
