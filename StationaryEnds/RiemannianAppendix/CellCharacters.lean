module

public import StationaryEnds.RiemannianAppendix.IntegralCharacters

/-!
# Extending characters over a piece and its bounded attachments

The embedded piece uses the original ambient topology, with intrinsic
metrics on the piece and its tori. The maps on attached regions are
only required to detect their respective carried classes. Compatible
integer multiples suffice since real corrections can be extended from
the common torus at each step.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

open Character

variable {X : Type*} [MetricSpace X] {S U : Set X} {K c : ℝ}

/-- A piece embedded in the end, with its physical boundary tori. -/
structure Cell (S : Set X) (K : ℝ) where
  Y : Piece
  G : Body Y K
  e : G.X → X
  continuous : Continuous e
  inj : Function.Injective e
  image : range e = S
  frame : ∀ i, (G.torus i).Frame

namespace Cell

variable (B : Cell S K)

include B in
theorem compact : IsCompact S := B.image ▸ isCompact_range B.continuous

def face (i : Fin B.Y.n) : Boundary X (B.G.torus i) where
  e := B.e ∘ (B.G.collar i).ι
  continuous := B.continuous.comp (B.G.collar i).lip.continuous
  inj := B.inj.comp (Function.LeftInverse.injective (B.G.collar i).retract)
  frame := B.frame i

theorem inside (i : Fin B.Y.n) : range (B.face i).e ⊆ S :=
  (range_comp_subset_range (B.G.collar i).ι B.e).trans B.image.subset

/-- Transfer a circle map from intrinsic to ambient coordinates on
the physical piece. -/
theorem transfer (f : C(B.G.X,Circle)) :
    ∃ F : PhaseField S, ∀ x, F.f (B.e x) = f x := by
  classical
  let h := (B.continuous.isClosedEmbedding B.inj).isEmbedding.toHomeomorph
  let g := Function.extend B.e f (fun _ => 0)
  have he (x : B.G.X) : g (B.e x) = f x := B.inj.extend_apply _ _ x
  have hc : ContinuousOn g (range B.e) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh : (range B.e).domRestrict g = f ∘ h.symm := by
      funext y
      obtain ⟨x,rfl⟩ := h.surjective y
      rw [Function.comp_apply,h.symm_apply_apply]
      exact he x
    rw [hh]
    exact f.continuous.comp h.symm.continuous
  exact ⟨⟨g,B.image ▸ hc⟩,he⟩

theorem transfer_period {f : C(B.G.X,Circle)} {F : PhaseField U}
    (h : ∀ x, F.f (B.e x) = f x) (i : Fin B.Y.n) (hi : range (B.face i).e ⊆ U)
    (γ : RectLoop (B.G.torus i).T) :
    (B.face i).period F hi γ = winding f ((B.G.collar i).includeLoop γ) :=
  (winding_post γ _ _ f ((B.face i).pull F hi) (fun _ _ => (h _).symm)).symm

/-- A finite family of regions attached to distinct faces of the piece. -/
structure Filling (A : Set (Fin B.Y.n)) (V : Fin B.Y.n → Set X) : Prop where
  closed : ∀ j ∈ A, IsClosed (V j)
  face : ∀ j ∈ A, range (B.face j).e = S ∩ V j
  disjoint : A.PairwiseDisjoint V

namespace Filling

variable {B} {A : Set (Fin B.Y.n)} {V : Fin B.Y.n → Set X} (D : B.Filling A V)

include D

theorem inside (j : Fin B.Y.n) (hj : j ∈ A) : range (B.face j).e ⊆ V j := by
  rw [D.face j hj]
  exact inter_subset_right

theorem extend (f : C(B.G.X,Circle))
    (h : ∀ j, ∀ hj : j ∈ A, ∃ G : PhaseField (V j), ∀ γ,
      winding f ((B.G.collar j).includeLoop γ) = (B.face j).period G (D.inside j hj) γ) :
    ∃ F : PhaseField (S ∪ ⋃ j ∈ A, V j), ∀ x, F.f (B.e x) = f x := by
  classical
  suffices ∀ A' ⊆ A, ∃ F : PhaseField (S ∪ ⋃ j ∈ A', V j), ∀ x, F.f (B.e x) = f x from
    this A Subset.rfl
  intro A'
  induction A', A'.toFinite using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [biUnion_empty,union_empty]
    exact B.transfer f
  | @insert j J hj hJ ih =>
    intro hJA
    have hjA := hJA (mem_insert j J)
    have hJA' : J ⊆ A := (subset_insert _ _).trans hJA
    obtain ⟨F,hF⟩ := ih hJA'
    obtain ⟨G,hG⟩ := h _ hjA
    let W := S ∪ ⋃ k ∈ J, V k
    have hw : IsClosed W :=
      B.compact.isClosed.union (hJ.isClosed_biUnion fun k hk => D.closed _ (hJA' hk))
    have hr : range (B.face j).e = W ∩ V j := by
      rw [D.face _ hjA]
      refine Subset.antisymm (inter_subset_inter_left _ subset_union_left) ?_
      rintro x ⟨hx,hx'⟩
      rcases hx with h₀|h₀
      · exact ⟨h₀,hx'⟩
      obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp h₀
      have hne : j ≠ k := fun e => hj (e.symm ▸ hk)
      exact False.elim (disjoint_left.mp (D.disjoint hjA (hJA' hk) hne) hx' hxk)
    have hs : range (B.face j).e ⊆ W := (B.inside j).trans subset_union_left
    obtain ⟨H,hHF,_⟩ := (B.face j).glue F G hw (D.closed _ hjA) hr hs (D.inside _ hjA)
      (fun γ => (B.transfer_period hF j hs γ).trans (hG γ))
    rw [biUnion_insert,union_comm (V j),← union_assoc]
    have he (x : B.G.X) : B.e x ∈ S := B.image.subset (mem_range_self x)
    exact ⟨H,fun x => (hHF (Or.inl (he x))).trans (hF x)⟩

/-- Every short essential class on an attaching torus is detected
by some map on its far side. -/
def Detects (c : ℝ) : Prop :=
  ∀ j, ∀ hj : j ∈ A, ∀ γ : RectLoop (B.G.torus j).T,
    (B.G.torus j).cls γ ≠ 0 → γ.length ≤ c →
    ∃ F : PhaseField (V j), (B.face j).period F (D.inside j hj) γ ≠ 0

theorem choose (E : Carried B.G c) (h : D.Detects c) :
    ∃ m : Fin B.Y.n → Dual, (∀ j ∈ A, m j (E.v j) ≠ 0) ∧
      ∀ j, ∀ hj : j ∈ A, ∃ F : PhaseField (V j), ∀ γ,
        ((B.face j).period F (D.inside j hj) γ : ℚ) = m j ((B.G.torus j).cls γ) := by
  classical
  have H (j) (hj : j ∈ A) : ∃ p : Dual, p (E.v j) ≠ 0 ∧
      ∃ F : PhaseField (V j), ∀ γ,
        ((B.face j).period F (D.inside j hj) γ : ℚ) = p ((B.G.torus j).cls γ) := by
    obtain ⟨γ,hγ,hc⟩ := E.rep j
    obtain ⟨F,hF⟩ := h j hj γ (by rw [hγ]; exact E.ne j) hc
    obtain ⟨p,hp⟩ := (B.face j).character F (D.inside _ hj)
    refine ⟨p,?_,F,hp⟩
    rw [← hγ,← hp]
    exact_mod_cast hF
  choose! m hm using H
  exact ⟨m,fun j hj => (hm _ hj).1,fun j hj => (hm _ hj).2⟩

theorem realize {m : Fin B.Y.n → Dual}
    (hm : ∀ j, ∀ hj : j ∈ A, ∃ F : PhaseField (V j), ∀ γ,
        ((B.face j).period F (D.inside j hj) γ : ℚ) = m j ((B.G.torus j).cls γ))
    {f : C(B.G.X,Circle)} {b : Fin B.Y.n → ℤ}
    (h : ∀ j ∈ A, ∀ γ, (winding f ((B.G.collar j).includeLoop γ) : ℚ) =
      b j * m j ((B.G.torus j).cls γ)) :
    ∃ F : PhaseField (S ∪ ⋃ j ∈ A, V j), ∀ x, F.f (B.e x) = f x := by
  refine D.extend f ?_
  intro j hj
  obtain ⟨F,hF⟩ := hm _ hj
  refine ⟨F.scale (b j),fun γ => ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [h _ hj,(B.face j).period_scale,Int.cast_mul,hF]

/-- On a bounded side, detect an arbitrary nonzero class that agrees
in direction with the carried class. -/
theorem branch (E : Carried B.G c) (h : D.Detects c) (i : Fin B.Y.n)
    (hA : ∀ j, j ∈ A ↔ j ≠ i)
    (γ : RectLoop (B.G.torus i).T) (hne : (B.G.torus i).cls γ ≠ 0)
    (hpair : pair (E.v i) ((B.G.torus i).cls γ) = 0)
    (hu : U = S ∪ ⋃ j ∈ A, V j) (hi : range (B.face i).e ⊆ U) :
    ∃ F : PhaseField U, (B.face i).period F hi γ ≠ 0 := by
  subst U
  obtain ⟨m,hm,hf⟩ := D.choose E h
  obtain ⟨f,b,hf',hb⟩ := E.branch i m (fun j hj => hm _ ((hA j).mpr hj)) γ hne hpair
  obtain ⟨F,hF⟩ := D.realize hf (b := b) (f := f) (fun j hj => hb _ ((hA j).mp hj))
  exact ⟨F,by rw [B.transfer_period hF]; exact hf'⟩

/-- On a region with the bounded sides attached, every character
at either remaining face extends after scaling. -/
theorem trunk (E : Carried B.G c) (h : D.Detects c) (i o : Fin B.Y.n) (hne : o ≠ i)
    (hA : ∀ j, j ∈ A ↔ j ≠ i ∧ j ≠ o) (p : Dual)
    (hu : U = S ∪ ⋃ j ∈ A, V j) (hi : range (B.face i).e ⊆ U) :
    ∃ (F : PhaseField U) (d : ℤ), d ≠ 0 ∧
      ∀ γ, ((B.face i).period F hi γ : ℚ) = d * p ((B.G.torus i).cls γ) := by
  subst U
  obtain ⟨m,hm,hf⟩ := D.choose E h
  obtain ⟨f,d,b,hd,hf',hb⟩ := E.trunk_map i o hne p m (fun j hj hj' => hm _ ((hA j).mpr ⟨hj,hj'⟩))
  obtain ⟨F,hF⟩ := D.realize hf (b := b) (f := f) (fun j hj =>
    hb _ ((hA j).mp hj).1 ((hA j).mp hj).2)
  exact ⟨F,d,hd,fun γ => by rw [B.transfer_period hF]; exact hf' γ⟩


end Filling
end Cell
end Cut

end StationaryEnds.RiemannianAppendix
