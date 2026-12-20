module

public import StationaryEnds.RiemannianAppendix.AnchoredChart

/-!
# Uniform Euclidean distance limits

The centers of the rescalings may move arbitrarily. An additive
distance error is independent of both points and vanishes after scaling.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace FlatExterior

section Distances

variable {ι : Type*} {a b : ι → ι → ℝ}

theorem additive_error {ε D K : ℝ} (hε : 0 < ε)
    (ha : ∀ x y, 0 ≤ a x y) (hD : 0 < D) (hK : 0 < K)
    (hu : ∀ x y, b x y ≤ (1+ε) * a x y + D)
    (hl : ∀ x y, a x y ≤ (1+ε) * b x y + K) :
    ∃ L, 0 < L ∧ ∀ x y, |b x y - a x y| ≤ ε * a x y + L := by
  refine ⟨D+K,by positivity,fun x y => abs_le.mpr ⟨?_,?_⟩⟩
  · rcases le_total (a x y) (b x y) with h|h
    · linarith [mul_nonneg hε.le (ha x y)]
    linarith [hl x y,mul_le_mul_of_nonneg_left h hε.le]
  linarith [hu x y]

/-- The scaled distances agree uniformly over all pairs at bounded scaled distance. -/
def UniformDistances (a b : ι → ι → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℝ in atTop, ∀ x y, a x y ≤ R*S →
    |b x y / S - a x y / S| < ε

theorem uniform_distances_of_additive
    (h : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ x y, |b x y - a x y| ≤ ε*a x y + L) :
    UniformDistances a b := by
  intro R hR ε hε
  let δ := ε/(2*R)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*R = ε/2 := by unfold δ; field_simp
  obtain ⟨L,hL,hl⟩ := h _ hδ
  filter_upwards [eventually_gt_atTop (L/(ε/2)),eventually_gt_atTop 0] with S hs hS x y hx
  rw [← sub_div,abs_div,abs_of_pos hS,div_lt_iff₀ hS]
  have hh := mul_le_mul_of_nonneg_left hx hδ.le
  rw [← mul_assoc,he] at hh
  linarith [hl x y,(div_lt_iff₀ (half_pos hε)).mp hs]

end Distances

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {o : X}
    (B : FlatExterior g Φ o) (h : Physical μ Φ g) (ha : LengthApprox Φ g)

include h ha

theorem model_error {ε : ℝ} (hε : 0 < ε) :
    ∃ L, 0 < L ∧ ∀ x y, |dist (B.toModel x) (B.toModel y) - dist (Φ x) (Φ y)| ≤
      ε * dist (Φ x) (Φ y) + L := by
  have hc : 1 < 1+ε := by linarith
  obtain ⟨D,hD,hu⟩ := B.model_upper h ha hc
  obtain ⟨K,hK,hl⟩ := B.space_upper h hc
  refine additive_error hε (fun x y => dist_nonneg) hD (K:=K+6*B.R)
    (by have := B.pos; positivity) hu ?_
  intro x y
  have hx := B.space_model_error x
  rw [dist_comm] at hx
  linarith [B.space_model_error y,hl (B.toModel x) (B.toModel y),
    dist_triangle (Φ x) (Φ (B.toSpace (B.toModel x))) (Φ y),
    dist_triangle (Φ (B.toSpace (B.toModel x))) (Φ (B.toSpace (B.toModel y))) (Φ y)]

theorem space_error {ε : ℝ} (hε : 0 < ε) :
    ∃ L, 0 < L ∧ ∀ u v, |dist (Φ (B.toSpace u)) (Φ (B.toSpace v)) - dist u v| ≤
      ε * dist u v + L := by
  have hc : 1 < 1+ε := by linarith
  obtain ⟨D,hD,hu⟩ := B.space_upper h hc
  obtain ⟨K,hK,hl⟩ := B.model_upper h ha hc
  refine additive_error hε (fun x y => dist_nonneg) hD (K:=K+4*B.R)
    (by have := B.pos; positivity) hu ?_
  intro x y
  have hx := B.model_space_error x
  rw [dist_comm] at hx
  linarith [B.model_space_error y,hl (B.toSpace x) (B.toSpace y),
    dist_triangle x (B.toModel (B.toSpace x)) y,
    dist_triangle (B.toModel (B.toSpace x)) (B.toModel (B.toSpace y)) y]

theorem model_distances : UniformDistances
    (fun x y => dist (Φ x) (Φ y)) (fun x y => dist (B.toModel x) (B.toModel y)) :=
  uniform_distances_of_additive fun _ hε => B.model_error h ha hε

theorem space_distances : UniformDistances (dist : E3 → E3 → ℝ)
    (fun u v => dist (Φ (B.toSpace u)) (Φ (B.toSpace v))) :=
  uniform_distances_of_additive fun _ hε => B.space_error h ha hε

end FlatExterior

end StationaryEnds.RiemannianAppendix
