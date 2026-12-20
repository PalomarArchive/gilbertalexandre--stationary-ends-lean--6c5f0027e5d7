module

public import StationaryEnds.RiemannianAppendix.CalibrationProjection
public import StationaryEnds.RiemannianAppendix.UnitTrace

/-!
# Intrinsic length preserves variation on a compact region

Marking each rectifiable curve by its accumulated variation gives
a unit-speed parametrization in the region. Thus lifting the curve
from the ambient metric to the intrinsic one does not increase its
variation.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X] {S : Set X} {Φ : E3 ≃ₜ X}

theorem unit_chord {p : ℝ → X} {s : ℝ → ℝ} (hS : MapsTo p (Icc 0 1) S)
    (hc : ContinuousOn s (Icc 0 1))
    (h : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b → dist (p a) (p b) ≤ s b - s a)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    UnitTrace S (p a) (p b) (s b-s a) := by
  have hm : 0 ≤ s b-s a := dist_nonneg.trans (h _ ha _ hb hab)
  let l := fun t => s a + (s b-s a)*t
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : ∃ r ∈ Icc a b, s r = l t := by
    apply intermediate_value_Icc hab (hc.mono (Icc_subset_Icc ha.1 hb.2))
    constructor <;> unfold l <;> nlinarith [ht.1,ht.2]
  choose! τ hτ hτ' using he
  have hτ₀ (t : ℝ) (ht : t ∈ Icc 0 1) : τ t ∈ Icc 0 1 :=
    Icc_subset_Icc ha.1 hb.2 (hτ _ ht)
  have hle (x : ℝ) (hx : x ∈ Icc 0 1) (y : ℝ) (hy : y ∈ Icc 0 1) :
      dist (p x) (p y) ≤ |s x-s y| := by
    rcases le_total x y with hxy|hxy
    · rw [abs_sub_comm]
      exact (h _ hx _ hy hxy).trans (le_abs_self _)
    rw [dist_comm]
    exact (h _ hy _ hx hxy).trans (le_abs_self _)
  have h₀ : p (τ 0) = p a := dist_le_zero.mp (by
    simpa [hτ' 0 (by simp),l] using hle _ (hτ₀ 0 (by simp)) _ ha)
  have h₁ : p (τ 1) = p b := dist_le_zero.mp (by
    simpa [hτ' 1 (by simp),l] using hle _ (hτ₀ 1 (by simp)) _ hb)
  rw [← h₀,← h₁]
  apply UnitTrace.of_path (p := fun t => p (τ t)) (fun t ht => hS (hτ₀ t ht))
  intro t ht u hu
  have hd := hle _ (hτ₀ t ht) _ (hτ₀ u hu)
  rw [hτ' _ ht,hτ' _ hu] at hd
  unfold l at hd
  rwa [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hm] at hd

theorem length_variation {P : Type*} [MetricSpace P] {π : X → P}
    {q : ℝ → X} (hq : ContinuousOn q (Icc 0 1)) (hS : MapsTo q (Icc 0 1) S)
    (hπ : ∀ x ∈ S, ∀ y ∈ S, ∀ l, UnitTrace S x y l → dist (π x) (π y) ≤ l) :
    eVariationOn (π ∘ q) (Icc 0 1) ≤ eVariationOn q (Icc 0 1) := by
  by_cases hfin : BoundedVariationOn q (Icc 0 1)
  swap
  · exact le_of_le_of_eq le_top (not_ne_iff.mp hfin).symm
  let s := fun t => variationOnFromTo q (Icc 0 1) 0 t
  have h₀ : s 0 = 0 := variationOnFromTo.self _ _ _
  have h₁ : s 1 = (eVariationOn q (Icc 0 1)).toReal := by
    unfold s
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one,inter_self]
  have hle (x : ℝ) (hx : x ∈ Icc 0 1) (y : ℝ) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) :
      dist (q x) (q y) ≤ s y - s x := by
    have h₂ := variationOnFromTo.add hfin.locallyBoundedVariationOn
      (left_mem_Icc.mpr zero_le_one) hx hy
    rw [variationOnFromTo.eq_of_le _ _ hxy, inter_eq_self_of_subset_right
      (Icc_subset_Icc hx.1 hy.2)] at h₂
    have h₃ := (hfin.mono (Icc_subset_Icc hx.1 hy.2)).dist_le
      (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
    unfold s
    linarith
  have hc : ContinuousOn s (Icc 0 1) := fun t ht =>
    (hfin.continuousWithinAt_variationOnFromTo_iff
      (left_mem_Icc.mpr zero_le_one) ht).mpr (hq t ht)
  refine (variation_bound (u := s) ?_).trans_eq ?_
  · intro a ha b hb hab
    rw [dist_comm]
    exact hπ _ (hS ha) _ (hS hb) _ (unit_chord hS hc hle ha hb hab)
  rw [h₀,h₁,sub_zero,ENNReal.ofReal_toReal hfin]

def compactDomain (U : LengthDomain Φ S 1) : Domain U.Point X := by
  classical
  let π (x : X) := if h : x ∈ S then U.point x h
    else U.point U.connected.nonempty.choose U.connected.nonempty.choose_spec
  have he (x : X) (hx : x ∈ S) : U.e (π x) = x := by
    rw [show π x = U.point x hx by simp only [π,hx,↓reduceDIte],U.e_point]
  refine ⟨U.e,π,fun x => U.inj (he _ x.mem),fun x y => by simpa using U.ambient x y,
    ?_,U.intrinsic.minimize⟩
  intro p hp hm
  rw [U.image] at hm
  refine length_variation hp hm ?_
  intro x hx y hy l hl
  rw [U.distance,he _ hx,he _ hy]
  simpa using U.upper hl

@[simp] theorem compact_range (U : LengthDomain Φ S 1) : range (compactDomain U).i = S :=
  U.image

theorem compact_distance (U : LengthDomain Φ S 1) {p q : U.Point} {d : ℝ}
    (ht : UnitTrace S ((compactDomain U).i p) ((compactDomain U).i q) d) :
    dist p q ≤ d := by
  rw [U.distance]
  exact (U.upper ht).trans_eq (div_one _)

theorem compact_length (U : LengthDomain Φ S 1) {q : ℝ → X} {d : ℝ}
    (hq : ContinuousOn q (Icc 0 1)) (hS : MapsTo q (Icc 0 1) S)
    (hv : eVariationOn q (Icc 0 1) ≤ ENNReal.ofReal d) (hd : 0 ≤ d) :
    dist ((compactDomain U).π (q 0)) ((compactDomain U).π (q 1)) ≤ d := by
  have hm := (compactDomain U).paths q hq (by rwa [compact_range])
  have he := (eVariationOn.edist_le _ (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)).trans (hm.trans hv)
  rw [edist_dist] at he
  exact (ENNReal.ofReal_le_ofReal_iff hd).mp he

end StationaryEnds.RiemannianAppendix.Cut.Calibration
