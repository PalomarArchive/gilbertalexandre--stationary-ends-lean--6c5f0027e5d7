module

public import StationaryEnds.RiemannianAppendix.AnnularDiameter

/-!
# Ball centers on a prescribed subset of the annulus
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff

namespace Cut.Oscillation

variable {X : Type*} [MetricSpace X] {S V : Set X} {r D : ℝ} {B : Finset X}

variable {o : X} {R b : ℝ} {N : ℕ}

theorem subcover (hS : S.Nonempty) (ha : S ⊆ ball o (20*R) \ ball o R)
    (hn : AnnularNet o R (b/2) N) :
    ∃ B : Finset X, B.card ≤ N ∧ (∀ x ∈ B, x ∈ S) ∧
      ∀ z ∈ S, ∃ x ∈ B, dist z x < b*R/4 := by
  classical
  obtain ⟨x,hx⟩ := hS
  obtain ⟨A,hA,hc⟩ := hn
  let d := b/2/4*R
  have h (y : X) : ∃ p ∈ S, ∀ z ∈ S, dist z y < d → dist z p < b*R/4 := by
    by_cases he : ∃ z ∈ S, dist z y < d
    · obtain ⟨p,hp,hp'⟩ := he
      refine ⟨p,hp,fun z _ hz => ?_⟩
      unfold d at hz hp'
      linarith [dist_triangle z y p,dist_comm p y]
    exact ⟨x,hx,fun z hz hz' => False.elim (he ⟨z,hz,hz'⟩)⟩
  choose p hp hp' using h
  refine ⟨A.image p,Finset.card_image_le.trans hA,?_,?_⟩
  · intro u hu
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hu
    exact hp _
  intro z hz
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hc (ha hz))
  exact ⟨p y,Finset.mem_image_of_mem _ hy,hp' y z hz (mem_ball.mp hm)⟩

end Cut.Oscillation

end StationaryEnds.RiemannianAppendix
