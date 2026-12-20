module

public import StationaryEnds.RiemannianAppendix.CutIncidence
public import StationaryEnds.RiemannianAppendix.CompactSide

/-!
# Detection on bounded complementary regions

Use a genuine circle map on each compact side to test nullity in
the harmonic estimate. If all such maps were zero on a short class,
the diameter estimate would identify its line with the carried line.
Characters detecting that line are assembled from the descendant
regions by induction. No decomposition of a bounding chain is used.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] {K C c : ℝ}

namespace Boundary

variable {A B : Torus} {S : Set X} (b : Boundary X A)

/-- A period from the actual compact side and the Neumann data
dual to its kernel. -/
structure Neumann (h : range b.e ⊆ S) (C : ℝ) where
  ξ : PhaseField S
  essential : ∃ γ, b.period ξ h γ ≠ 0
  data : CompactSide A (b.character ξ h).choose C

def Detects (h : range b.e ⊆ S) (c : ℝ) : Prop :=
  ∀ γ : RectLoop A.T, A.cls γ ≠ 0 → γ.length ≤ c → ∃ F : PhaseField S, b.period F h γ ≠ 0

theorem detect_of_parallel {h : range b.e ⊆ S} (N : b.Neumann h C)
    (hC : 0 < C) (hsmall : 4*c*C ≤ 1/2) (hc : c < lengthThreshold C)
    {v : Slope} (hall : A.Through c) (hv : A.Rep c v)
    (hpar : ∀ γ, A.cls γ ≠ 0 → pair v (A.cls γ) = 0 →
      ∃ F : PhaseField S, b.period F h γ ≠ 0) :
    b.Detects h c := by
  intro γ hγ hl
  by_cases h₁ : b.period N.ξ h γ = 0
  · have hd := N.data.no_short_null hC hsmall hc hγ
      (show A.Rep c (A.cls γ) from ⟨γ,rfl,hl⟩).short (by
        rw [← (b.character N.ξ h).choose_spec γ,h₁,Int.cast_zero])
    exact hpar γ hγ (Torus.shared hall hv ⟨γ,rfl,hl⟩ hd)
  exact ⟨N.ξ,h₁⟩

theorem Detects.congr {T : Set X} {b : Boundary X A} {h : range b.e ⊆ S}
    (hd : b.Detects h c) (e : S = T) : b.Detects (h.trans e.subset) c := by
  subst T
  exact hd

theorem Match.detects {b : Boundary X A} {b' : Boundary X B} (m : b.Match b')
    {h : range b.e ⊆ S} {h' : range b'.e ⊆ S} (hd : b'.Detects h' c) : b.Detects h c := by
  intro γ hγ hl
  obtain ⟨F,hF⟩ := hd (m.post γ) (m.nonzero γ hγ) ((m.short γ).trans hl)
  exact ⟨F,by rw [← m.period_eq F h h']; exact hF⟩

/-- Every rational character on this face extends across the given
region after multiplication by a nonzero integer. -/
def Extends (h : range b.e ⊆ S) : Prop :=
  ∀ p : Character.Dual, ∃ (F : PhaseField S) (d : ℤ), d ≠ 0 ∧
    ∀ γ, (b.period F h γ : ℚ) = d * p (A.cls γ)

theorem Extends.glue {b : Boundary X A} {T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (he : range b.e = S ∩ T) {hf : range b.e ⊆ T} (h : b.Extends hf)
    (F : PhaseField S) :
    ∃ (H : PhaseField (S ∪ T)) (d : ℤ), d ≠ 0 ∧ EqOn H.f (F.scale d).f S := by
  have h' : range b.e ⊆ S := he.subset.trans inter_subset_left
  obtain ⟨p,hp⟩ := b.character F h'
  obtain ⟨G,d,hd,hg⟩ := h p
  have hw (γ) : b.period (F.scale d) h' γ = b.period G hf γ := by
    apply Int.cast_injective (α := ℚ)
    rw [b.period_scale,Int.cast_mul,hp,hg]
  obtain ⟨H,hH,_⟩ := b.glue (F.scale d) G hS hT he h' hf hw
  exact ⟨H,d,hd,hH⟩

theorem Extends.nontrivial {b : Boundary X A} {h : range b.e ⊆ S} (he : b.Extends h) :
    ∃ (F : PhaseField S) (γ : RectLoop A.T), b.period F h γ ≠ 0 := by
  obtain ⟨F,d,hd,hf⟩ := he (LinearMap.fst ℚ ℚ ℚ)
  refine ⟨F,b.frame.α,fun hn => ?_⟩
  have h₀ := hf b.frame.α
  rw [hn,b.frame.cls_α] at h₀
  exact hd (by simpa using h₀.symm)

end Boundary

namespace Exhaustion

variable {E : Exhaustion X}

/-- Intrinsic metric on each cut, shared by both pieces containing it. -/
structure Pieces (E : Exhaustion X) (K : ℝ) where
  B : ∀ k P, Block (E.piece k P) K
  distance : ℕ → X → X → ℝ
  units : ∀ k P j l (Q : Side (E.K l)), let b := (B k P).face j
    range b.e = frontier Q.U → ∀ x y, dist x y = distance l (b.e x) (b.e y)

namespace Pieces

variable (G : E.Pieces K)
variable [LocallyConnectedSpace X] [PreconnectedSpace X]

def incoming (k : ℕ) (P : Side (E.K k)) := (G.B k P).face (G.B k P).entry

theorem incoming_eq (k : ℕ) (P : Side (E.K k)) : range (G.incoming k P).e = frontier P.U :=
  (G.B k P).entry_eq

theorem incoming_inside (k : ℕ) (P : Side (E.K k)) : range (G.incoming k P).e ⊆ closure P.U :=
  (G.incoming_eq k P).subset.trans frontier_subset_closure

def overlap (k : ℕ) (P : Side (E.K k)) (Q : E.Child k P) :
    ((G.B k P).face ((G.B k P).out Q)).Match (G.incoming (k+1) Q.val) :=
  Boundary.matchOfDist _ _
    (((G.B k P).out_eq Q).trans (G.incoming_eq _ Q.val).symm)
    (G.distance (k+1)) (G.units _ _ _ _ Q.val ((G.B k P).out_eq Q))
    (G.units _ _ _ _ Q.val (G.incoming_eq _ Q.val))

def HasNeumann (C : ℝ) : Prop := ∀ k P, P ≠ E.main k →
  Nonempty ((G.incoming k P).Neumann (G.incoming_inside k P) C)

def Detection (c : ℝ) (k : ℕ) (P : Side (E.K k)) :=
  (G.incoming k P).Detects (G.incoming_inside k P) c

theorem detects_out (k : ℕ) (P : Side (E.K k)) (Q : E.Child k P)
    (h : G.Detection c (k+1) Q.val)
    {A : Set (Fin (G.B k P).Y.n)} (D : (G.B k P).toCell.Filling A (G.B k P).far)
    (hQ : (G.B k P).out Q ∈ A) :
    ((G.B k P).face ((G.B k P).out Q)).Detects (D.inside _ hQ) c := by
  exact (G.overlap k P Q).detects (Boundary.Detects.congr h ((G.B k P).far_out Q).symm)

variable [NoncompactSpace X]

/-- Detect short classes on every bounded side, including the terminal
pieces with no outward attachments. -/
theorem bounded (A : ∀ k P, Carried (G.B k P).G c) (H : G.HasNeumann C)
    (hC : 0 < C) (hsmall : 4*c*C ≤ 1/2) (hc : c < lengthThreshold C) :
    ∀ k P, P ≠ E.main k → G.Detection c k P := by
  refine E.bounded_induction (G.Detection c) ?_
  intro k P hp ih
  obtain ⟨N⟩ := H _ _ hp
  let B := G.B k P
  let T := {j | j ≠ B.entry}
  have D : B.toCell.Filling T B.far := B.filling (by simp [T])
  have hd : D.Detects c := by
    intro j hj
    obtain ⟨Q,rfl⟩ := B.out_surjective hj
    exact G.detects_out k P Q (ih _ Q.property) D hj
  refine (G.incoming k P).detect_of_parallel N hC hsmall hc
    ((A k P).through B.entry) ((A k P).rep B.entry) ?_
  exact fun γ hγ hpair => D.branch (A k P) hd B.entry (fun _ => Iff.rfl)
    γ hγ hpair B.whole (G.incoming_inside _ _)

/-- Both boundary faces of the compact region between consecutive
unbounded sides have the extension property. -/
theorem trunk (A : ∀ k P, Carried (G.B k P).G c)
    (h : ∀ k P, P ≠ E.main k → G.Detection c k P) (k : ℕ) :
    let B := G.B k (E.main k)
    let S := E.band k (k+1)
    (∃ h₁ : range (B.face B.entry).e ⊆ S, (B.face B.entry).Extends h₁) ∧
    (∃ h₂ : range (B.face B.exit).e ⊆ S, (B.face B.exit).Extends h₂) := by
  let B := G.B k (E.main k)
  let T := {j | j ≠ B.entry ∧ j ≠ B.exit}
  have D : B.toCell.Filling T B.far := B.filling (by simp [T])
  have hd : D.Detects c := by
    intro j hj
    obtain ⟨Q,rfl⟩ := B.out_surjective hj.1
    exact G.detects_out k _ Q (h _ _ (B.bounded hj.2)) D hj
  have hs (j) : range (B.face j).e ⊆ E.band k (k+1) := (B.inside j).trans (E.piece_band k)
  exact ⟨⟨hs _,fun p => D.trunk (A k _) hd _ _ B.distinct (fun _ => Iff.rfl) p B.band_eq (hs _)⟩,
    ⟨hs _,fun p => D.trunk (A k _) hd _ _ B.distinct.symm (fun _ => and_comm) p B.band_eq (hs _)⟩⟩


end Pieces
end Exhaustion
end Cut

end StationaryEnds.RiemannianAppendix
