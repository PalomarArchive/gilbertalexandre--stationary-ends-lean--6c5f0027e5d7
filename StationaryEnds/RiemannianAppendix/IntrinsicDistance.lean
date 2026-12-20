module

public import StationaryEnds.RiemannianAppendix.SegmentEnergy

/-!
# Intrinsic distance and points between two given points

The upper length comparison in Physical alone would allow distances
to shrink. The opposite inequality says that paths of length arbitrarily
close to the distance exist. Together they give metric segments by
minimizing the remaining distance on a compact sphere.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace Blowdown
variable {g : E3 → Bil3} {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X}


/-- The upper approximation in the intrinsic length definition. -/
def LengthApprox (Φ : E3 ≃ₜ X) (g : E3 → Bil3) : Prop :=
  ∀ x y : X, ∀ d : ℝ, dist x y < d → ∃ q u : ℝ → E3, IndexForm.Admissible 0 1 q u ∧
    Φ (q 0) = x ∧ Φ (q 1) = y ∧ (∫ t in (0:ℝ)..1, √(g (q t) (u t) (u t))) < d

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
  (ha : LengthApprox Φ g) {x y : X} {r : ℝ}

include h in
theorem split_length {q u : ℝ → E3} (hq : IndexForm.Admissible 0 1 q u)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (Φ (q t)) (Φ (q 0)) + dist (Φ (q 1)) (Φ (q t)) ≤
      ∫ s in (0:ℝ)..1, √(g (q s) (u s) (u s)) := by
  have h₁ : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have h₂ := Icc_subset_Icc ht.1 (le_refl 1)
  have a := h.segment_length (q := q) (u := u) ht.1
    ⟨fun s hs => hq.1 s (h₁ hs), hq.2.mono h₁⟩
  have b := h.segment_length (q := q) (u := u) ht.2
    ⟨fun s hs => hq.1 s (h₂ hs), hq.2.mono h₂⟩
  have hc := Physical.speed_cont h.smooth.continuous hq
  exact (add_le_add a b).trans_eq (intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono h₁).intervalIntegrable_of_Icc ht.1)
    ((hc.mono h₂).intervalIntegrable_of_Icc ht.2))

include h ha in
theorem almost_between (hr : r ∈ Icc 0 (dist x y)) {d : ℝ} (hd : dist x y < d) :
    ∃ z, dist z x = r ∧ r + dist y z < d := by
  obtain ⟨q,u,hq,hx,hy,hl⟩ := ha x y d hd
  have hc : ContinuousOn q (Icc 0 1) := fun s hs =>
    (hq.1 s hs).continuousAt.continuousWithinAt
  have ha' : r ∈ Icc (dist (Φ (q 0)) x) (dist (Φ (q 1)) x) := by
    rwa [hx,hy,dist_self,dist_comm y]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    ((continuous_id.dist (continuous_const (y := x))).comp_continuousOn
      (Φ.continuous.comp_continuousOn hc)) ha'
  change dist (Φ (q t)) x = r at he
  have hi := (split_length h hq ht).trans_lt hl
  exact ⟨Φ (q t),he,by rwa [← he,← hx,← hy]⟩

include h ha in
theorem between [ProperSpace X] (hr : r ∈ Icc 0 (dist x y)) :
    ∃ z, dist z x = r ∧ r + dist y z = dist x y := by
  obtain ⟨u,hu,_⟩ := almost_between h ha hr (lt_add_one (dist x y))
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere x r).exists_isMinOn ⟨u,hu⟩
    (f := fun a => dist y a) (continuous_const.dist continuous_id).continuousOn
  change dist z x = r at hz
  refine ⟨z,hz,le_antisymm ?_ ?_⟩
  · by_contra! hn
    obtain ⟨v,hv,hlt⟩ := almost_between h ha hr hn
    exact (not_lt.mpr (add_le_add_right (show dist y z ≤ dist y v from hm hv) r)) hlt
  · rw [← hz,dist_comm z x,dist_comm y z]
    exact dist_triangle _ _ _

end Blowdown
end StationaryEnds.RiemannianAppendix
