module

public import StationaryEnds.RiemannianAppendix.CutCollars

/-!
# The exhaustion by connected cut cores

The negative flow reaches the interior from every frontier point,
so the cores are regular closed sets. The covering and separation
properties of their complementary components give the incidence data
used below. In particular the height induction on bounded sides
follows directly from a compactness argument.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X]

theorem Flow.regular_closed [MeasurableSpace X] [BorelSpace X] [LocallyConnectedSpace X]
    {o : X} {R a D w : ℝ} {C : RegularCut o R a D w} (F : Flow C)
    (hw : 0 < w) (hR : 0 < R) : C.core ⊆ closure (interior C.core) := by
  intro x hx
  by_cases h : x ∈ interior C.core
  · exact subset_closure h
  have hb : x ∈ frontier C.core := ⟨subset_closure hx,h⟩
  have hp := width_pos hw
  let I := Ico (-width w) 0
  have hs : (fun s => F.H s x) '' I ⊆ interior C.core := by
    rintro _ ⟨s,hs,rfl⟩
    have hc := isPreconnected_Icc.image (s := Icc (-width w) 0) _ (F.along x).continuousOn
    have he (u : ℝ) (hu : u ∈ Icc (-width w) 0) : C.f o (F.H u x) = C.t + u :=
      F.face_level hw hR hb (abs_le.mpr ⟨hu.1,hu.2.trans hp.le⟩)
    have ht : x ∈ (fun s => F.H s x) '' Icc (-width w) 0 :=
      ⟨0,right_mem_Icc.mpr (by linarith),F.zero x⟩
    apply C.inside
    · unfold RegularCut.core Average.K
      rw [connectedComponentIn_eq hx]
      refine hc.subset_connectedComponentIn ht ?_ (mem_image_of_mem _ ⟨hs.1,hs.2.le⟩)
      rintro _ ⟨u,hu,rfl⟩
      exact (he u hu).trans_le (add_le_of_nonpos_right hu.2)
    · rw [he s ⟨hs.1,hs.2.le⟩]
      exact add_lt_of_neg_right _ hs.2
  have h₀ : (0:ℝ) ∈ closure I := by
    rw [show I = Ico (-width w) 0 from rfl,closure_Ico (by linarith)]
    exact right_mem_Icc.mpr (by linarith)
  have h' : F.H 0 x ∈ closure (interior C.core) :=
    closure_mono hs (image_closure_subset_closure_image (F.along x) (mem_image_of_mem _ h₀))
  rwa [F.zero] at h'

/-- Topological consequences of the regular cut construction. -/
structure Exhaustion (X : Type*) [MetricSpace X] where
  Φ : E3 ≃ₜ X
  K : ℕ → Set X
  compact : ∀ k, IsCompact (K k)
  connected : ∀ k, IsConnected (K k)
  nested : ∀ k, K k ⊆ interior (K (k+1))
  covers : ∀ S : Set X, IsCompact S → ∃ k, S ⊆ K k
  regular : ∀ k, K k ⊆ closure (interior (K k))
  finite : ∀ k, Finite (Side (K k))
  disjoint : ∀ k, ∀ P Q : Side (K k), P ≠ Q → Disjoint (frontier P.U) (frontier Q.U)
  union : ∀ k, (⋃ P : Side (K k), frontier P.U) = frontier (K k)

def decade (n k : ℕ) : ℝ := 10^(k+n)

theorem decade_pos (n k : ℕ) : 0 < decade n k := by unfold decade; positivity

theorem decade_succ (n k : ℕ) : decade n (k+1) = 10 * decade n k := by
  rw [decade,decade,Nat.succ_add,pow_succ']

theorem decade_top (n : ℕ) : Tendsto (decade n) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)).comp
    (tendsto_atTop_mono (fun k => Nat.le_add_right k n) tendsto_id)

/-- The measured regular cuts on a decade tail. -/
structure Cuts [MeasurableSpace X] (μ : Measure X) (o : X) (n : ℕ) (a D w L : ℝ) where
  C : ∀ k, RegularCut o (decade n k) a D w
  B : ∀ k, Collars μ (C k) L

namespace Cuts

variable [MeasurableSpace X] [BorelSpace X] [LocallyConnectedSpace X]
variable [PreconnectedSpace X] [ProperSpace X] {μ : Measure X} {o : X}
variable {n : ℕ} {a D w L r₀ : ℝ} (F : Cuts μ o n a D w L)

def exhaustion (Φ : E3 ≃ₜ X) (G : ExteriorNormals μ o r₀) (hw : 0 < w) : Exhaustion X where
  Φ := Φ
  K k := (F.C k).core
  compact k := (F.C k).compact (decade_pos _ _)
  connected k := (F.C k).connected (decade_pos _ _)
  nested k := (F.C k).nested G (decade_pos _ _) (decade_succ n k).ge (F.C (k+1))
  covers S hS := by
    obtain ⟨R,hR⟩ := hS.isBounded.subset_closedBall o
    obtain ⟨k,hk⟩ := ((decade_top n).eventually (eventually_ge_atTop R)).exists
    exact ⟨k,hR.trans ((closedBall_subset_closedBall hk).trans
      (((F.C k).contains G (decade_pos _ _)).trans interior_subset))⟩
  regular k := (F.B k).regular_closed hw (decade_pos _ _)
  finite k := (F.B k).finite hw (decade_pos _ _)
  disjoint k := (F.B k).disjoint hw (decade_pos _ _)
  union k := (F.B k).union hw (decade_pos _ _)

end Cuts

namespace Exhaustion

variable (E : Exhaustion X) (k : ℕ)

def main : Side (E.K k) := (Side.exterior E.Φ (E.compact k)).choose

theorem exterior : (E.main k).U ∈ cocompact X := (Side.exterior E.Φ (E.compact k)).choose_spec

theorem step : E.K k ⊆ E.K (k+1) := (E.nested k).trans interior_subset

theorem mono : Monotone E.K := monotone_nat_of_le_succ E.step

def parent (Q : Side (E.K (k+1))) : Side (E.K k) := Q.parent (E.step k)

theorem smaller (Q : Side (E.K (k+1))) : Q.U ⊆ (E.parent k Q).U := Q.subset_parent _

theorem predecessor [NoncompactSpace X] : E.parent k (E.main (k+1)) = E.main k :=
  Side.unique _ _ ((E.main (k+1)).parent_exterior (E.step k) (E.exterior _)) (E.exterior _)

theorem compact_side (P : Side (E.K k)) (hp : P ≠ E.main k) : IsCompact (closure P.U) :=
  (E.main k).compact_of_other _ (E.exterior k) hp

theorem down {P : Side (E.K k)} {Q : Side (E.K (k+1))}
    (h : E.parent k Q = P) : Q.U ⊆ P.U := h ▸ E.smaller k Q

theorem bounded_child [NoncompactSpace X] {P : Side (E.K k)} {Q : Side (E.K (k+1))}
    (h : E.parent k Q = P) (hp : P ≠ E.main k) : Q ≠ E.main (k+1) :=
  fun e => hp (h.symm.trans ((congrArg _ e).trans (E.predecessor k)))

/-- Induction down the bounded attachments. Compactness gives a later
cut containing the whole side and hence a bound on descent depth. -/
theorem bounded_induction [NoncompactSpace X] (p : ∀ k, Side (E.K k) → Prop)
    (step : ∀ k P, P ≠ E.main k → (∀ Q, E.parent k Q = P → p (k+1) Q) → p k P) :
    ∀ k P, P ≠ E.main k → p k P := by
  suffices ∀ d k P, P ≠ E.main k → P.U ⊆ E.K (k+d) → p k P by
    intro k P hp
    obtain ⟨d,hd⟩ := E.covers _ (E.compact_side k P hp)
    exact this d k P hp (subset_closure.trans (hd.trans (E.mono (Nat.le_add_left _ _))))
  intro d
  induction d with
  | zero =>
    intro k P _ hs
    obtain ⟨x,hx⟩ := P.nonempty
    exact False.elim (P.outside hx (hs hx))
  | succ d ih =>
    intro k P hp hs
    refine step k P hp fun Q hq => ih _ Q (E.bounded_child k hq hp) ?_
    rw [show k+1+d = k+d.succ by omega]
    exact (E.down _ hq).trans hs

variable [LocallyConnectedSpace X]

omit [LocallyConnectedSpace X] in
theorem closed : IsClosed (E.K k) := (E.compact k).isClosed

theorem disjoint_closure (P Q : Side (E.K k)) (h : P ≠ Q) :
    Disjoint (closure P.U) (closure Q.U) := by
  refine disjoint_left.mpr (fun x hp hq => ?_)
  by_cases hx : x ∈ E.K k
  · exact disjoint_left.mp (E.disjoint k P Q h)
      ((P.frontier_eq (E.closed k)).symm ▸ (show x ∈ closure P.U ∩ E.K k from ⟨hp,hx⟩))
      ((Q.frontier_eq (E.closed k)).symm ▸ (show x ∈ closure Q.U ∩ E.K k from ⟨hq,hx⟩))
  exact h (P.eq_of_mem Q (P.closure_out (E.closed k) ⟨hp,hx⟩)
    (Q.closure_out (E.closed k) ⟨hq,hx⟩))

omit [LocallyConnectedSpace X] in
theorem avoids (P : Side (E.K k)) : Disjoint (closure P.U) (interior (E.K k)) :=
  disjoint_left.mpr fun _ hx hi => by
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx _ isOpen_interior hi
    exact P.outside hy' (interior_subset hy)

omit [LocallyConnectedSpace X] in
theorem outer (P : Side (E.K k)) : Disjoint (interior (closure P.U)) (E.K k) :=
  disjoint_left.mpr fun _ hx hi => by
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (E.regular k hi) _ isOpen_interior hx
    exact disjoint_left.mp (E.avoids k P) (interior_subset hy) hy'

theorem closure_in_parent (Q : Side (E.K (k+1))) : closure Q.U ⊆ (E.parent k Q).U := by
  intro x hx
  exact (E.parent k Q).closure_out (E.closed k) ⟨closure_mono (E.smaller k Q) hx,
    fun hn => disjoint_left.mp (E.avoids _ Q) hx (E.nested k hn)⟩

def piece (P : Side (E.K k)) := closure P.U ∩ E.K (k+1)

omit [LocallyConnectedSpace X] in
theorem piece_compact (P : Side (E.K k)) : IsCompact (E.piece k P) :=
  (E.compact (k+1)).inter_left isClosed_closure

theorem piece_connected [PreconnectedSpace X] (P : Side (E.K k)) : IsConnected (E.piece k P) :=
  P.piece_connected E.Φ (E.closed k) (E.connected k) (E.closed _) (E.connected _) (E.step k)

theorem entry (P : Side (E.K k)) : frontier P.U ⊆ frontier (E.piece k P) := by
  intro x hx
  have hm := P.frontier_mem (E.closed k) hx
  refine ⟨subset_closure (show x ∈ E.piece k P from ⟨hx.1,E.step k hm⟩),fun hi => ?_⟩
  exact disjoint_left.mp (E.outer k P) (interior_mono inter_subset_left hi) hm

theorem exit {P : Side (E.K k)} {Q : Side (E.K (k+1))} (h : E.parent k Q = P) :
    frontier Q.U ⊆ frontier (E.piece k P) := by
  intro x hx
  have hm := Q.frontier_subset (E.closed _) hx
  refine ⟨subset_closure (show x ∈ E.piece k P from
    ⟨closure_mono (E.down k h) hx.1,Q.frontier_mem (E.closed _) hx⟩),?_⟩
  exact fun hi => hm.2 (interior_mono inter_subset_right hi)

theorem piece_meets {P : Side (E.K k)} {Q : Side (E.K (k+1))} (h : E.parent k Q = P) :
    frontier Q.U = E.piece k P ∩ closure Q.U := by
  rw [Q.frontier_eq (E.closed _)]
  exact Set.ext fun _ => ⟨fun hx => ⟨⟨closure_mono (E.down k h) hx.1,hx.2⟩,hx.1⟩,
    fun hx => ⟨hx.2,hx.1.2⟩⟩

theorem piece_frontier (P : Side (E.K k)) {x : X} (hx : x ∈ frontier (E.piece k P)) :
    x ∈ frontier P.U ∨ ∃ Q, E.parent k Q = P ∧ x ∈ frontier Q.U := by
  have hm := (E.piece_compact k P).isClosed.frontier_subset hx
  by_cases h : x ∈ P.U
  · have hx' : x ∈ frontier (E.K (k+1)) := by
      refine ⟨subset_closure hm.2,fun hi => hx.2 ?_⟩
      unfold piece
      rw [interior_inter]
      exact ⟨interior_mono subset_closure ((P.isOpen (E.closed k)).interior_eq.symm ▸ h),hi⟩
    obtain ⟨Q,hq⟩ := mem_iUnion.mp ((E.union (k+1)).symm ▸ hx' :
      x ∈ ⋃ Q : Side (E.K (k+1)), frontier Q.U)
    exact Or.inr ⟨Q,(E.parent k Q).eq_of_mem P (E.closure_in_parent k Q hq.1) h,hq⟩
  exact Or.inl ⟨hm.1,fun hi => h (interior_subset hi)⟩

theorem piece_cover (P : Side (E.K k)) {x : X} (hx : x ∈ closure P.U) :
    x ∈ E.piece k P ∨ ∃ Q, E.parent k Q = P ∧ x ∈ Q.U := by
  by_cases h : x ∈ E.K (k+1)
  · exact Or.inl ⟨hx,h⟩
  let Q := Side.ofMem (show x ∈ (E.K (k+1))ᶜ from h)
  have hp := P.closure_out (E.closed k) ⟨hx,fun hn => h (E.step k hn)⟩
  have hq : x ∈ Q.U := Side.ofMem_mem _
  exact Or.inr ⟨Q,(E.parent k Q).eq_of_mem P (E.smaller k Q hq) hp,hq⟩


variable [NoncompactSpace X]

omit [LocallyConnectedSpace X] in
theorem main_anti : Antitone (fun j => (E.main j).U) := by
  apply antitone_nat_of_succ_le
  intro j
  exact E.down j (E.predecessor j)

def band (m n : ℕ) := closure (E.main m).U \ (E.main n).U

omit [NoncompactSpace X] in
theorem band_closed (m n : ℕ) : IsClosed (E.band m n) :=
  isClosed_closure.sdiff ((E.main n).isOpen (E.closed _))

theorem band_meets {m l n : ℕ} (h : m ≤ l) (h' : l ≤ n) :
    frontier (E.main l).U = E.band m l ∩ E.band l n := by
  ext x
  constructor
  · intro hx
    have hn : x ∉ (E.main l).U := fun hp =>
      hx.2 (((E.main l).isOpen (E.closed _)).interior_eq.symm ▸ hp)
    exact ⟨⟨closure_mono (E.main_anti h) hx.1,hn⟩,
      ⟨hx.1,fun hp => hn (E.main_anti h' hp)⟩⟩
  exact fun hx => ⟨hx.2.1,fun hi => hx.1.2 (interior_subset hi)⟩

omit [LocallyConnectedSpace X] in
theorem band_union {m l n : ℕ} (h : m ≤ l) (h' : l ≤ n) :
    E.band m l ∪ E.band l n = E.band m n := by
  ext x
  constructor
  · rintro (hx|hx)
    · exact ⟨hx.1,fun hp => hx.2 (E.main_anti h' hp)⟩
    exact ⟨closure_mono (E.main_anti h) hx.1,hx.2⟩
  intro hx
  by_cases hp : x ∈ (E.main l).U
  · exact Or.inr ⟨subset_closure hp,hx.2⟩
  exact Or.inl ⟨hx.1,hp⟩

theorem band_face {m l n : ℕ} (h : m ≤ l) (h' : l ≤ n) :
    frontier (E.main l).U ⊆ E.band m n := by
  rw [E.band_meets h h',← E.band_union h h']
  exact inter_subset_left.trans subset_union_left

omit [LocallyConnectedSpace X] [NoncompactSpace X] in
theorem piece_band : E.piece k (E.main k) ⊆ E.band k (k+1) :=
  fun _ hx => ⟨hx.1,fun hp => (E.main _).outside hp hx.2⟩

omit [NoncompactSpace X] in
theorem child_band {Q : Side (E.K (k+1))} (hq : E.parent k Q = E.main k)
    (hf : Q ≠ E.main (k+1)) : closure Q.U ⊆ E.band k (k+1) :=
  fun _ hx => ⟨closure_mono (E.down k hq) hx,
    fun hp => disjoint_left.mp (E.disjoint_closure _ _ _ hf) hx (subset_closure hp)⟩

omit [NoncompactSpace X] in
theorem band_cover {x : X} (hx : x ∈ E.band k (k+1)) :
    x ∈ E.piece k (E.main k) ∨ ∃ Q, E.parent k Q = E.main k ∧ Q ≠ E.main (k+1) ∧ x ∈ Q.U := by
  rcases E.piece_cover k _ hx.1 with h | ⟨Q,hq,hx'⟩
  · exact Or.inl h
  exact Or.inr ⟨Q,hq,fun e => hx.2 (e ▸ hx'),hx'⟩


end Exhaustion
end Cut

end StationaryEnds.RiemannianAppendix
