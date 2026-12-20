module

public import StationaryEnds.RiemannianAppendix.CutExhaustion
public import StationaryEnds.RiemannianAppendix.CellCharacters

/-!
# Incidence of the physical boundary tori

Each connected embedded boundary torus occurs exactly once. Finiteness
and disjointness of the cut faces identify the incoming index and all
the outgoing indices. No separate directed graph is required.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] {S : Set X} {ι κ : Type*}

/-- A disjoint finite family of compact connected parts. -/
structure Parts (S : Set X) (F : ι → Set X) : Prop where
  closed : ∀ i, IsClosed (F i)
  connected : ∀ i, IsConnected (F i)
  apart : Pairwise (fun i j => Disjoint (F i) (F j))
  union : (⋃ i, F i) = S

namespace Parts

variable {F : ι → Set X} {G : κ → Set X} (h : Parts S F)

include h

theorem unique {i j : ι} (he : F i = F j) : i = j := by
  obtain ⟨x,hx⟩ := (h.connected i).nonempty
  exact by_contra fun hn => disjoint_left.mp (h.apart hn) hx (he ▸ hx)

theorem subset (i : ι) : F i ⊆ S := (subset_iUnion F i).trans h.union.subset

variable [Finite ι]

theorem contains {A : Set X} (ha : A ⊆ S) (hc : IsPreconnected A) {i}
    (hi : (A ∩ F i).Nonempty) : A ⊆ F i := by
  classical
  let V := ⋃ j ∈ ({i}ᶜ : Set ι), F j
  have hv : IsClosed V := Set.toFinite _ |>.isClosed_biUnion fun j _ => h.closed j
  have hs : A ⊆ F i ∪ V := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h.union.symm.subset (ha hx))
    by_cases h' : j = i
    · exact Or.inl (h' ▸ hj)
    exact Or.inr (mem_iUnion₂.mpr ⟨j,h',hj⟩)
  intro x hx
  by_contra hn
  obtain ⟨y,_,hy,hy'⟩ := isPreconnected_closed_iff.mp hc _ _ (h.closed i) hv hs hi
    ⟨x,hx,(hs hx).resolve_left hn⟩
  obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp hy'
  exact disjoint_left.mp (h.apart (show j ≠ i from hj)) hyj hy

theorem identify [Finite κ] (g : Parts S G) : ∃ e : ι ≃ κ, ∀ i, F i = G (e i) := by
  have H (i) : ∃ j, F i = G j := by
    obtain ⟨x,hx⟩ := (h.connected i).nonempty
    obtain ⟨j,hj⟩ := mem_iUnion.mp (g.union.symm.subset (h.subset i hx))
    exact ⟨j,Subset.antisymm (g.contains (h.subset i) (h.connected i).isPreconnected ⟨x,hx,hj⟩)
      (h.contains (g.subset j) (g.connected j).isPreconnected ⟨x,hj,hx⟩)⟩
  choose e he using H
  have hi : Function.Injective e :=
    fun i j h' => h.unique ((he i).trans ((congrArg G h').trans (he j).symm))
  have hs : Function.Surjective e := by
    intro j
    obtain ⟨x,hx⟩ := (g.connected j).nonempty
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.union.symm.subset (g.subset j hx))
    exact ⟨i,by_contra fun h' => disjoint_left.mp (g.apart h') ((he i) ▸ hi) hx⟩
  exact ⟨Equiv.ofBijective e ⟨hi,hs⟩,he⟩

end Parts

namespace Exhaustion

variable (E : Exhaustion X) (k : ℕ) (P : Side (E.K k))

abbrev Child := {Q : Side (E.K (k+1)) // E.parent k Q = P}

def part : Option (E.Child k P) → Set X
  | none => frontier P.U
  | some Q => frontier Q.val.U

variable [LocallyConnectedSpace X] [PreconnectedSpace X]

theorem parts : Parts (frontier (E.piece k P)) (E.part k P) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    cases i <;> exact isClosed_frontier
  · rintro (_|Q)
    · exact P.face_connected E.Φ (E.closed k) (E.connected k)
    exact Q.val.face_connected E.Φ (E.closed _) (E.connected _)
  · have h (Q : E.Child k P) : Disjoint (frontier P.U) (frontier Q.val.U) := by
      refine disjoint_left.mpr fun x hx hq => ?_
      exact disjoint_left.mp (E.avoids _ Q.val) hq.1 (E.nested k (P.frontier_mem (E.closed k) hx))
    rintro (_|Q) (_|Q') hne
    · exact False.elim (hne rfl)
    · exact h Q'
    · exact (h Q).symm
    exact E.disjoint _ _ _ (fun he => hne (congrArg some (Subtype.ext he)))
  · refine Subset.antisymm (iUnion_subset ?_) ?_
    · rintro (_|Q)
      · exact E.entry _ P
      exact E.exit _ Q.property
    intro x hx
    rcases E.piece_frontier _ P hx with h | ⟨Q,hq,hx'⟩
    · exact mem_iUnion.mpr ⟨none,h⟩
    exact mem_iUnion.mpr ⟨some ⟨Q,hq⟩,hx'⟩

end Exhaustion

variable {K : ℝ}

/-- Embedded piece with distinct boundary tori covering its topological
frontier. There is no choice of incoming or outgoing labels here. -/
structure Block (S : Set X) (K : ℝ) extends Cell S K where
  apart : Pairwise (fun i j => Disjoint (range (toCell.face i).e) (range (toCell.face j).e))
  cover : (⋃ i, range (toCell.face i).e) = frontier S

theorem Block.parts (B : Block S K) :
    Parts (frontier S) (fun i => range (B.face i).e) := by
  refine ⟨fun i => (isCompact_range (B.face i).continuous).isClosed,?_,B.apart,B.cover⟩
  intro i
  have : ConnectedSpace (B.G.torus i).T :=
    (B.frame i).e.connectedSpace_iff.mpr inferInstance
  exact isConnected_range (B.face i).continuous

namespace Block

variable [LocallyConnectedSpace X] [PreconnectedSpace X]
variable {E : Exhaustion X} {k : ℕ} {P : Side (E.K k)}
variable (B : Block (E.piece k P) K)

theorem indices : ∃ e : Fin B.Y.n ≃ Option (E.Child k P),
    ∀ i, range (B.face i).e = E.part k P (e i) := by
  have := E.finite (k+1)
  exact B.parts.identify (E.parts k P)

def label := B.indices.choose

theorem face_eq (j : Fin B.Y.n) : range (B.face j).e = E.part k P (B.label j) :=
  B.indices.choose_spec j

def entry := B.label.symm none

theorem entry_eq : range (B.face B.entry).e = frontier P.U := by
  rw [B.face_eq,entry,B.label.apply_symm_apply]
  rfl

def out (Q : E.Child k P) := B.label.symm (some Q)

theorem out_eq (Q : E.Child k P) : range (B.face (B.out Q)).e = frontier Q.val.U := by
  rw [B.face_eq,out,B.label.apply_symm_apply]
  rfl

theorem out_ne (Q : E.Child k P) : B.out Q ≠ B.entry := fun h =>
  Option.some_ne_none _ (B.label.symm.injective h)

theorem out_injective : Function.Injective B.out :=
  fun _ _ h => Option.some.inj (B.label.symm.injective h)

theorem out_surjective {j : Fin B.Y.n} (hj : j ≠ B.entry) : ∃ Q, B.out Q = j := by
  cases h : B.label j with
  | none => exact False.elim (hj (B.label.eq_symm_apply.mpr h))
  | some Q => exact ⟨Q,B.label.symm_apply_eq.mpr h.symm⟩

/-- The entire outward attachment at a face. No region is attached
along the incoming face. -/
def far (j : Fin B.Y.n) :=
  (B.label j).elim ∅ (fun Q => closure Q.val.U)

theorem far_out (Q : E.Child k P) : B.far (B.out Q) = closure Q.val.U := by
  rw [far,out,B.label.apply_symm_apply]
  rfl

theorem filling {A : Set (Fin B.Y.n)} (hA : B.entry ∉ A) :
    B.toCell.Filling A B.far := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨Q,rfl⟩ := B.out_surjective (show j ≠ B.entry from fun e => hA (e ▸ hj))
    rw [B.far_out]
    exact isClosed_closure
  · intro j hj
    obtain ⟨Q,rfl⟩ := B.out_surjective (show j ≠ B.entry from fun e => hA (e ▸ hj))
    rw [B.far_out,B.out_eq]
    exact E.piece_meets k Q.property
  intro j hj j' hj' hne
  obtain ⟨Q,rfl⟩ := B.out_surjective (show j ≠ B.entry from fun e => hA (e ▸ hj))
  obtain ⟨Q',rfl⟩ := B.out_surjective (show j' ≠ B.entry from fun e => hA (e ▸ hj'))
  change Disjoint (B.far (B.out Q)) (B.far (B.out Q'))
  rw [B.far_out,B.far_out]
  exact E.disjoint_closure _ _ _ (fun e => hne (congrArg B.out (Subtype.ext e)))

theorem whole :
    closure P.U = E.piece k P ∪ ⋃ j ∈ {j | j ≠ B.entry}, B.far j := by
  refine Subset.antisymm ?_ (union_subset inter_subset_left (iUnion₂_subset ?_))
  · intro x hx
    rcases E.piece_cover k _ hx with h | ⟨Q,hq,hx'⟩
    · exact Or.inl h
    exact Or.inr (mem_iUnion₂.mpr ⟨B.out ⟨Q,hq⟩,B.out_ne _,by rw [B.far_out]; exact subset_closure hx'⟩)
  intro j hj
  obtain ⟨Q,rfl⟩ := B.out_surjective hj
  rw [B.far_out]
  exact closure_mono (E.down _ Q.property)

end Block

namespace Block

variable [LocallyConnectedSpace X] [PreconnectedSpace X] [NoncompactSpace X]
variable {E : Exhaustion X} {k : ℕ} (B : Block (E.piece k (E.main k)) K)

def exit := B.out ⟨E.main (k+1),E.predecessor k⟩

theorem exit_eq : range (B.face B.exit).e = frontier (E.main (k+1)).U := B.out_eq _

theorem distinct : B.exit ≠ B.entry := B.out_ne _

theorem bounded {Q : E.Child k (E.main k)} (h : B.out Q ≠ B.exit) :
    Q.val ≠ E.main (k+1) := fun he => h (congrArg B.out (Subtype.ext he))

theorem band_eq :
    E.band k (k+1) = E.piece k (E.main k) ∪
      ⋃ j ∈ {j | j ≠ B.entry ∧ j ≠ B.exit}, B.far j := by
  refine Subset.antisymm ?_ (union_subset (E.piece_band k) (iUnion₂_subset ?_))
  · intro x hx
    rcases E.band_cover k hx with h | ⟨Q,hq,hne,hx'⟩
    · exact Or.inl h
    have hn : B.out ⟨Q,hq⟩ ≠ B.exit := fun he =>
      hne (congrArg Subtype.val (B.out_injective he))
    exact Or.inr (mem_iUnion₂.mpr ⟨B.out ⟨Q,hq⟩,⟨B.out_ne _,hn⟩,by
      rw [B.far_out]
      exact subset_closure hx'⟩)
  intro j hj
  obtain ⟨Q,rfl⟩ := B.out_surjective hj.1
  rw [B.far_out]
  exact E.child_band k Q.property (B.bounded hj.2)


end Block

/-- The two intrinsic parametrizations of one cut use the same
distance function in the ambient coordinates. -/
def Boundary.matchOfDist {A B : Torus} (b : Boundary X A) (c : Boundary X B)
    (he : range b.e = range c.e) (d : X → X → ℝ)
    (h₁ : ∀ x y, dist x y = d (b.e x) (b.e y))
    (h₂ : ∀ x y, dist x y = d (c.e x) (c.e y)) : b.Match c := by
  let eq : range b.e ≃ range c.e := Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp he x)
  let i := (Equiv.ofInjective b.e b.inj).trans
    (eq.trans (Equiv.ofInjective c.e c.inj).symm)
  have hi (x : A.T) : c.e (i x) = b.e x :=
    congrArg Subtype.val ((Equiv.ofInjective c.e c.inj).apply_symm_apply
      (eq ((Equiv.ofInjective b.e b.inj) x)))
  have his : Isometry i := Isometry.of_dist_eq (fun x y => by rw [h₂,hi,hi,h₁])
  exact ⟨⟨i,his⟩,hi⟩

end Cut

end StationaryEnds.RiemannianAppendix
