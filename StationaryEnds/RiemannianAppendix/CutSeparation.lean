module

public import StationaryEnds.RiemannianAppendix.DistanceSmoothing

/-!
# Separation of the exterior pieces

Two closed connected sets covering Euclidean space have connected
intersection. An attempted separation would give a nontrivial circle
map, by gluing an Urysohn function modulo one on the first set to zero
on the second. A continuous real lift rules this out. We apply the
intersection property to show connectivity both of the incoming
boundary of an exterior component and of each truncated piece.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] {A B : Set X}

theorem circle_unique {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hA : IsPreconnected A)
    (h : ∀ x ∈ A, (u x : Circle) = (v x : Circle))
    {x : X} (hx : x ∈ A) (he : u x = v x) : EqOn u v A := by
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
  have hh : (fun y : A => u y) = fun y : A => v y :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq (hu.comp continuous_subtype_val)
      (hv.comp continuous_subtype_val) (funext fun y => h y y.property) ⟨x,hx⟩ he
  exact fun y hy => congrFun hh ⟨y,hy⟩

theorem circle_lift (Φ : E3 ≃ₜ X) {f : X → Circle} (hf : Continuous f)
    {x : X} (hx : f x = 0) : ∃ u : X → ℝ, Continuous u ∧ u x = 0 ∧ ∀ y, (u y : Circle) = f y := by
  let g : C(E3,Circle) := ⟨_,hf.comp Φ.continuous⟩
  obtain ⟨F,⟨h₀,h⟩,-⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    g (Φ.symm x) 0 (by simp [g,hx])
  refine ⟨F ∘ Φ.symm,F.continuous.comp Φ.symm.continuous,h₀,fun y => ?_⟩
  exact (congrFun h (Φ.symm y)).trans (congrArg f (Φ.apply_symm_apply y))

/-- Unicoherence, in the closed-cover form needed for cutting. -/
theorem closed_cover (Φ : E3 ≃ₜ X) (ha : IsClosed A) (hb : IsClosed B)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hc : ∀ x, x ∈ A ∨ x ∈ B) :
    IsPreconnected (A ∩ B) := by
  classical
  rw [isPreconnected_closed_iff]
  rintro S T hS hT hs ⟨x,hx,hxs⟩ ⟨y,hy,hyt⟩
  by_contra hn
  have hab := ha.inter hb
  obtain ⟨f,hf,hf',-⟩ := exists_continuous_zero_one_of_isClosed (hab.inter hS)
    (hab.inter hT) (disjoint_left.mpr fun z hz hz' => hn ⟨z,hz.1,hz.2,hz'.2⟩)
  let g := A.piecewise (fun z => (f z : Circle)) 0
  have h₀ : ∀ z ∈ A ∩ B, (f z : Circle) = 0 := by
    intro z hz
    rcases hs hz with h | h
    · rw [show f z = 0 from hf ⟨hz,h⟩,AddCircle.coe_zero]
    · rw [show f z = 1 from hf' ⟨hz,h⟩,AddCircle.coe_period]
  have h₁ : ∀ z ∈ A, g z = (f z : Circle) := by
    intro z hz
    exact A.piecewise_eqOn _ _ hz
  have h₂ : ∀ z ∈ B, g z = 0 := by
    intro z hz
    by_cases h : z ∈ A
    · exact (h₁ z h).trans (h₀ _ ⟨h,hz⟩)
    · exact A.piecewise_eqOn_compl _ _ h
  have hg : Continuous g := by
    refine Continuous.piecewise ?_ ((AddCircle.continuous_mk' (1:ℝ)).comp f.continuous)
      continuous_const
    intro z hz
    have hs : Aᶜ ⊆ B := fun z h => (hc z).resolve_left h
    exact h₀ _ ⟨ha.frontier_subset hz,closure_minimal hs hb (by rw [closure_compl]; exact hz.2)⟩
  obtain ⟨u,hu,hx',hu'⟩ := circle_lift Φ hg (h₂ x hx.2)
  have hf₁ : u y = f y := circle_unique hu f.continuous hA
    (fun z hz => (hu' z).trans (h₁ z hz)) hx.1
    (hx'.trans (show f x = 0 from hf ⟨hx,hxs⟩).symm) hy.1
  have hf₂ : u y = 0 := circle_unique hu (continuous_const (y := (0:ℝ))) hB
    (fun z hz => (hu' z).trans ((h₂ z hz).trans (AddCircle.coe_zero _).symm)) hx.2 hx' hy.2
  exact one_ne_zero ((show f y = 1 from hf' ⟨hy,hyt⟩).symm.trans (hf₁.symm.trans hf₂))

/-- A connected component of the complement of a cut core. -/
@[ext]
structure Side (A : Set X) where
  U : Set X
  nonempty : U.Nonempty
  component : ∀ x ∈ U, U = connectedComponentIn Aᶜ x

namespace Side

variable {x : X} (P Q : Side A)

def ofMem (h : x ∈ Aᶜ) : Side A where
  U := connectedComponentIn Aᶜ x
  nonempty := ⟨x,mem_connectedComponentIn h⟩
  component _ h' := connectedComponentIn_eq h'

theorem ofMem_mem (h : x ∈ Aᶜ) : x ∈ (ofMem h).U := mem_connectedComponentIn h

theorem eq_of_mem (hp : x ∈ P.U) (hq : x ∈ Q.U) : P = Q :=
  Side.ext ((P.component _ hp).trans (Q.component _ hq).symm)

theorem outside : P.U ⊆ Aᶜ := by
  intro y hy
  exact connectedComponentIn_subset Aᶜ y ((P.component _ hy) ▸ hy)

theorem connected : IsConnected P.U := by
  obtain ⟨x,hx⟩ := P.nonempty
  rw [P.component _ hx]
  exact isConnected_connectedComponentIn_iff.mpr (P.outside hx)

theorem maximal (hB : IsPreconnected B) (h : B ⊆ Aᶜ) (hi : (B ∩ P.U).Nonempty) : B ⊆ P.U := by
  obtain ⟨x,hx,hx'⟩ := hi
  rw [P.component _ hx']
  exact hB.subset_connectedComponentIn hx h

/-- The unique predecessor at a smaller cut. -/
def parent (h : B ⊆ A) : Side B := ofMem (show P.nonempty.choose ∈ Bᶜ from
  compl_subset_compl.mpr h (P.outside P.nonempty.choose_spec))

theorem subset_parent (h : B ⊆ A) : P.U ⊆ (P.parent h).U :=
  (P.parent h).maximal P.connected.isPreconnected (P.outside.trans (compl_subset_compl.mpr h))
    ⟨_,P.nonempty.choose_spec,ofMem_mem _⟩

variable [LocallyConnectedSpace X]

theorem isOpen (ha : IsClosed A) : IsOpen P.U := by
  obtain ⟨x,hx⟩ := P.nonempty
  rw [P.component _ hx]
  exact ha.isOpen_compl.connectedComponentIn

theorem closure_out (ha : IsClosed A) : closure P.U ∩ Aᶜ ⊆ P.U := by
  rintro y ⟨hy,hy'⟩
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hy _ ((ofMem hy').isOpen ha) (ofMem_mem hy')
  rw [P.eq_of_mem (ofMem hy') hx' hx]
  exact ofMem_mem hy'

theorem frontier_mem (ha : IsClosed A) : frontier P.U ⊆ A := by
  intro y hy
  by_contra hn
  exact hy.2 ((P.isOpen ha).interior_eq.symm ▸ P.closure_out ha ⟨hy.1,hn⟩)

theorem frontier_subset (ha : IsClosed A) : frontier P.U ⊆ frontier A := by
  intro y hy
  refine ⟨subset_closure (P.frontier_mem ha hy),?_⟩
  intro hn
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hy.1 _ isOpen_interior hn
  exact P.outside hx' (interior_subset hx)

theorem frontier_eq (ha : IsClosed A) : frontier P.U = closure P.U ∩ A := by
  refine Subset.antisymm (fun _ h => ⟨h.1,P.frontier_mem ha h⟩)
    (fun _ h => ⟨h.1,fun hn => P.outside (interior_subset hn) h.2⟩)

variable [PreconnectedSpace X]

omit [LocallyConnectedSpace X] in
theorem boundary (hA : A.Nonempty) : (frontier P.U).Nonempty := by
  by_contra! h
  obtain ⟨x,hx⟩ := hA
  have he := (isClopen_iff_frontier_eq_empty.mpr h).eq_univ P.nonempty
  exact P.outside (show x ∈ P.U by rw [he]; trivial) hx

/-- The complement of one side consists of the core with all other
sides attached along their nonempty frontiers. -/
theorem complement (ha : IsClosed A) (hA : IsConnected A) : IsConnected P.Uᶜ := by
  obtain ⟨x,hx⟩ := hA.nonempty
  have hs : A ⊆ P.Uᶜ := fun _ hy hu => P.outside hu hy
  refine ⟨⟨x,hs hx⟩,isPreconnected_of_forall x ?_⟩
  intro y hy
  by_cases h : y ∈ A
  · exact ⟨A,hs,hx,h,hA.isPreconnected⟩
  let Q := ofMem (show y ∈ Aᶜ from h)
  obtain ⟨p,hp⟩ := Q.boundary hA.nonempty
  have h' : Q.U ⊆ P.Uᶜ := fun z hz hz' =>
    hy ((P.eq_of_mem Q hz' hz).symm ▸ ofMem_mem h)
  exact ⟨A ∪ closure Q.U,union_subset hs (closure_minimal h' (P.isOpen ha).isClosed_compl),
    Or.inl hx,Or.inr (subset_closure (ofMem_mem h)),
    IsPreconnected.union p (Q.frontier_mem ha hp) hp.1 hA.isPreconnected
      Q.connected.isPreconnected.closure⟩

/-- The entire incoming face is connected. -/
theorem face_connected (Φ : E3 ≃ₜ X) (ha : IsClosed A) (hA : IsConnected A) :
    IsConnected (frontier P.U) := by
  refine ⟨P.boundary hA.nonempty,?_⟩
  rw [frontier,(P.isOpen ha).interior_eq,sdiff_eq]
  exact closed_cover Φ isClosed_closure (P.isOpen ha).isClosed_compl
    P.connected.isPreconnected.closure (P.complement ha hA).isPreconnected
    (fun x => (em (x ∈ P.U)).imp_left fun h => subset_closure h)

/-- The piece from one cut to the next is connected, even when the
outer cut has additional bounded complementary components. -/
theorem piece_connected (Φ : E3 ≃ₜ X) (ha : IsClosed A) (hA : IsConnected A)
    (hb : IsClosed B) (hB : IsConnected B) (h : A ⊆ B) :
    IsConnected (closure P.U ∩ B) := by
  have h₁ : closure P.U ∩ (P.Uᶜ ∪ B) = closure P.U ∩ B := by
    ext x
    refine ⟨fun hx => ⟨hx.1,hx.2.elim (fun hx' => h (P.frontier_mem ha
      ⟨hx.1,fun hm => hx' (interior_subset hm)⟩)) id⟩,fun hx => ⟨hx.1,Or.inr hx.2⟩⟩
  obtain ⟨x,hx⟩ := hA.nonempty
  have h₂ := IsConnected.union (show (P.Uᶜ ∩ B).Nonempty from
    ⟨x,fun h' => P.outside h' hx,h hx⟩) (P.complement ha hA) hB
  obtain ⟨y,hy⟩ := P.boundary hA.nonempty
  refine ⟨⟨y,hy.1,h (P.frontier_mem ha hy)⟩,?_⟩
  rw [← h₁]
  exact closed_cover Φ isClosed_closure ((P.isOpen ha).isClosed_compl.union hb)
    P.connected.isPreconnected.closure h₂.isPreconnected
    (fun z => (em (z ∈ P.U)).imp (fun h' => subset_closure h') (fun h' => Or.inl h'))

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
/-- Every compact core has a side containing a full exterior. -/
theorem exterior (Φ : E3 ≃ₜ X) (ha : IsCompact A) :
    ∃ P : Side A, P.U ∈ cocompact X := by
  obtain ⟨D,hD⟩ := (ha.image Φ.symm.continuous).isBounded.subset_closedBall (0:E3)
  let M := max 1 D
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let S := {z : E3 | ‖z‖ ∈ Ioi M}
  have hs : IsPreconnected (Φ '' S) :=
    (preconnected_norm_shell isPreconnected_Ioi (Ioi_subset_Ioi hm.le)).image Φ
      Φ.continuous.continuousOn
  have ht : Φ '' S ⊆ Aᶜ := by
    rintro _ ⟨z,hz,rfl⟩ hz'
    have h := hD (mem_image_of_mem _ hz')
    rw [Φ.symm_apply_apply,mem_closedBall,dist_zero_right] at h
    exact (not_lt.mpr (h.trans (le_max_right _ _))) hz
  obtain ⟨x,hx⟩ := ((tendsto_norm_cocompact_atTop (E := E3)).eventually
    (eventually_gt_atTop M)).exists
  let P := ofMem (ht (mem_image_of_mem Φ (show x ∈ S from hx)))
  have hi : Φ '' S ⊆ P.U := P.maximal hs ht ⟨_,mem_image_of_mem Φ hx,ofMem_mem _⟩
  refine ⟨P,mem_cocompact.mpr ⟨_,(isCompact_closedBall (0:E3) M).image Φ.continuous,?_⟩⟩
  intro y hy
  refine hi ⟨Φ.symm y,?_,Φ.apply_symm_apply _⟩
  exact lt_of_not_ge (fun h => hy ⟨Φ.symm y,by simpa [mem_closedBall] using h,
    Φ.apply_symm_apply _⟩)

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem compact_of_other (h : P.U ∈ cocompact X) (hne : Q ≠ P) : IsCompact (closure Q.U) := by
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp h
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro x hx
  by_contra hn
  exact hne (Q.eq_of_mem P hx (hsub hn))

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem unique [NoncompactSpace X] (h : P.U ∈ cocompact X) (h' : Q.U ∈ cocompact X) : P = Q := by
  obtain ⟨x,hx,hx'⟩ := Filter.nonempty_of_mem (inter_mem h h')
  exact P.eq_of_mem Q hx hx'

omit [LocallyConnectedSpace X] [PreconnectedSpace X] in
theorem parent_exterior (h : B ⊆ A) (he : P.U ∈ cocompact X) :
    (P.parent h).U ∈ cocompact X := mem_of_superset he (P.subset_parent h)


end Side

end Cut

end StationaryEnds.RiemannianAppendix
