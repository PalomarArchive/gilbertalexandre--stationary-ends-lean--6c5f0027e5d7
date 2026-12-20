module

public import StationaryEnds.RiemannianAppendix.SegmentPoincareMean
public import StationaryEnds.RiemannianAppendix.AnnularDiameter

/-!
# Propagation of estimates across a connected cut
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut.Oscillation

variable {X : Type*} [MetricSpace X] {S V : Set X} {r D : ℝ} {B : Finset X}

/-- A bound that propagates across intersecting members of a cover
reaches the full connected set in at most the number of members. -/
theorem propagation (hS : IsPreconnected S) (hb : ∀ x ∈ B, x ∈ S)
    (hc : ∀ z ∈ S, ∃ x ∈ B, dist z x < r/4) (hr : 0 < r)
    (P : ℕ → X → Prop) (hm : ∀ n x, P n x → P (n+1) x)
    (hstep : ∀ n, ∀ x ∈ B, ∀ y ∈ B, dist x y < r/2 → P n x → P (n+1) y)
    (h₀ : ∃ x ∈ B, P 0 x) :
    ∀ y ∈ B, P B.card y := by
  classical
  obtain ⟨x,hx,h₀⟩ := h₀
  have ha (n : ℕ) : P n x := by
    induction n with
    | zero => exact h₀
    | succ n ih => exact hm n x ih
  let A (n : ℕ) := B.filter (P n)
  have hstrict (n : ℕ) (hy : ∃ y ∈ B, ¬ P n y) : A n ⊂ A (n+1) := by
    let U := ⋃ z ∈ B, ⋃ (_ : P n z), ball z (r/4)
    let V := ⋃ z ∈ B, ⋃ (_ : ¬ P n z), ball z (r/4)
    have hoU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hoV : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hUV : S ⊆ U ∪ V := by
      intro z hz
      obtain ⟨p,hp,hd⟩ := hc z hz
      by_cases h : P n p
      · exact Or.inl (mem_iUnion₂.mpr ⟨p,hp,mem_iUnion.mpr ⟨h,mem_ball.mpr hd⟩⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨p,hp,mem_iUnion.mpr ⟨h,mem_ball.mpr hd⟩⟩)
    obtain ⟨y,hy,hpy⟩ := hy
    have hU : x ∈ U := mem_iUnion₂.mpr ⟨x,hx,mem_iUnion.mpr ⟨ha n,mem_ball_self (by positivity)⟩⟩
    have hV : y ∈ V := mem_iUnion₂.mpr ⟨y,hy,mem_iUnion.mpr ⟨hpy,mem_ball_self (by positivity)⟩⟩
    obtain ⟨z,_,hu,hv⟩ := hS U V hoU hoV hUV ⟨x,hb _ hx,hU⟩ ⟨y,hb _ hy,hV⟩
    obtain ⟨p,hp,hu⟩ := mem_iUnion₂.mp hu
    obtain ⟨pp,hu⟩ := mem_iUnion.mp hu
    obtain ⟨q,hq,hv⟩ := mem_iUnion₂.mp hv
    obtain ⟨pq,hv⟩ := mem_iUnion.mp hv
    have hdist : dist p q < r/2 := by
      linarith [dist_triangle p z q,dist_comm p z,mem_ball.mp hu,mem_ball.mp hv]
    refine ⟨fun t ht => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hm n t (Finset.mem_filter.mp ht).2⟩,fun hh => pq ?_⟩
    exact (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hq,hstep n p hp q hq hdist pp⟩))).2
  have hcount (n : ℕ) (hn : ∃ y ∈ B, ¬ P n y) : n < (A n).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h₀⟩⟩
    | succ n ih =>
      obtain ⟨y,hy,hp⟩ := hn
      have hh : ∃ y ∈ B, ¬ P n y := ⟨y,hy,fun h => hp (hm _ _ h)⟩
      exact (Nat.succ_le_of_lt (ih hh)).trans_lt (Finset.card_lt_card (hstrict n hh))
  intro y hy
  by_contra hn
  exact (not_lt_of_ge (Finset.card_filter_le _ _)) (hcount B.card ⟨y,hy,hn⟩)

end Cut.Oscillation

end StationaryEnds.RiemannianAppendix
