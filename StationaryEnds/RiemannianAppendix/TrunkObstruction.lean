module

public import StationaryEnds.RiemannianAppendix.BranchDetection

/-!
# The annular contradiction on the unbounded side

If the two extension properties held at every scale, a distant torus
could be detected by some circle map on each finite band containing
it. A finite band can include an entire ordinary Euclidean annulus
about the torus. Every circle map on this annulus has a real lift.
The argument requires neither an exterior homology computation nor
a compact-support hypothesis on formal cutting relations.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut

variable {X : Type*} [MetricSpace X] {S T U : Set X}

/-- Some embedded torus occupying the face has a detectable loop. -/
def Detected (T S : Set X) : Prop :=
  ∃ (A : Torus) (b : Boundary X A), range b.e = T ∧
    ∃ (h : range b.e ⊆ S) (F : PhaseField S) (γ : RectLoop A.T), b.period F h γ ≠ 0

def Continues (T S : Set X) : Prop :=
  ∃ (A : Torus) (b : Boundary X A), range b.e = T ∧ ∃ h : range b.e ⊆ S, b.Extends h

theorem Continues.detected (h : Continues T S) : Detected T S := by
  obtain ⟨A,b,he,hs,hb⟩ := h
  exact ⟨A,b,he,hs,hb.nontrivial⟩

theorem Detected.extend (h : Detected T S) (hS : IsClosed S) (hU : IsClosed U)
    (h' : Continues (S ∩ U) U) : Detected T (S ∪ U) := by
  obtain ⟨A,b,he,hs,F,γ,hγ⟩ := h
  obtain ⟨B,c,hc,_,hg⟩ := h'
  obtain ⟨H,d,hd,hH⟩ := hg.glue hS hU hc F
  refine ⟨A,b,he,hs.trans subset_union_left,H,γ,?_⟩
  have hh := b.period_congr (hf := hs.trans (subset_union_left (t := U))) (hg := hs)
    (F := H) (G := F.scale d) (hH.mono hs) γ
  rw [hh,b.period_scale]
  exact mul_ne_zero hd hγ

theorem Detected.annulus (h : Detected T S) (Φ : E3 ≃ₜ X) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (ht : T ⊆ {x | ‖Φ.symm x‖ ∈ Icc r R})
    (hs : {x | ‖Φ.symm x‖ ∈ Icc r R} ⊆ S) : False := by
  obtain ⟨A,b,he,hi,F,γ,hγ⟩ := h
  have hl := RealLift.annulus Φ hr hR F.cont (fun _ hx => hs hx)
  exact hγ (hl.zero b.continuous (he.subset.trans ht) (b.pull F hi) (fun _ => rfl) γ)

namespace Exhaustion

variable (E : Exhaustion X) [LocallyConnectedSpace X]

def Both : Prop :=
  ∀ k, Continues (frontier (E.main k).U) (E.band k (k+1)) ∧
       Continues (frontier (E.main (k+1)).U) (E.band k (k+1))

variable [NoncompactSpace X]

theorem detect_between (h : E.Both) {m l n : ℕ} (hm : m ≤ l) (hn : l + 1 ≤ n) :
    Detected (frontier (E.main l).U) (E.band m n) := by
  have hr : Detected (frontier (E.main l).U) (E.band l n) := by
    induction n,hn using Nat.le_induction with
    | base => exact (h l).1.detected
    | succ j hj ih =>
      have hl : l ≤ j := by omega
      rw [← E.band_union hl (Nat.le_succ j)]
      exact ih.extend (E.band_closed _ _) (E.band_closed _ _)
        (by rw [← E.band_meets hl (Nat.le_succ j)]; exact (h j).1)
  refine Nat.decreasingInduction (motive := fun k _ =>
    Detected (frontier (E.main l).U) (E.band k n)) ?_ hr hm
  intro k hk ih
  have he : k + 1 ≤ n := by omega
  rw [← E.band_union (Nat.le_succ k) he,union_comm]
  exact ih.extend (E.band_closed _ _) (E.band_closed _ _)
    (by rw [inter_comm,← E.band_meets (Nat.le_succ k) he]; exact (h k).2)

/-- No chain of regular cuts in a topological three-space can have
both extension properties at every level. -/
theorem obstruction : ¬ E.Both := by
  intro h
  obtain ⟨D,hD⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (E.Φ.isClosedEmbedding.tendsto_cocompact (E.exterior 0)) 0
  let r := max 1 D + 1
  have hr : 0 < r := by unfold r; linarith [le_max_left (1:ℝ) D]
  have hr' : D < r := by unfold r; linarith [le_max_right (1:ℝ) D]
  obtain ⟨k,hk⟩ := E.covers _ ((isCompact_closedBall (0:E3) r).image E.Φ.continuous)
  let l := k+1
  obtain ⟨u,hu⟩ := ((E.compact l).image E.Φ.symm.continuous).isBounded.subset_closedBall 0
  let R := max r u
  have hR : r ≤ R := le_max_left _ _
  obtain ⟨j,hj⟩ := E.covers _ ((isCompact_closedBall (0:E3) R).image E.Φ.continuous)
  let n := max j (l+1)
  have hd := E.detect_between h (Nat.zero_le l) (le_max_right j (l+1))
  refine hd.annulus E.Φ hr hR ?_ ?_
  · intro x hx
    have hm := (E.main l).frontier_mem (E.closed _) hx
    have hu' := hu (mem_image_of_mem _ hm)
    rw [mem_closedBall,dist_zero_right] at hu'
    refine ⟨le_of_not_gt fun hn => ?_,hu'.trans (le_max_right _ _)⟩
    have he : x ∈ E.K k := hk ⟨E.Φ.symm x,by simpa [mem_closedBall] using hn.le,
      E.Φ.apply_symm_apply _⟩
    exact disjoint_left.mp (E.avoids l (E.main l)) hx.1 (E.nested k he)
  intro x hx
  have hx' : ‖E.Φ.symm x‖ ∈ Icc r R := hx
  have ha : E.Φ.symm x ∈ (closedBall 0 D)ᶜ := by
    rw [mem_compl_iff,mem_closedBall,dist_zero_right]
    exact (hr'.trans_le hx'.1).not_ge
  have hb : E.Φ (E.Φ.symm x) ∈ (E.main 0).U := hD ha
  rw [E.Φ.apply_symm_apply] at hb
  have he : x ∈ E.K j := hj ⟨E.Φ.symm x,by simpa [mem_closedBall] using hx'.2,
    E.Φ.apply_symm_apply _⟩
  exact ⟨subset_closure hb,fun hn => (E.main n).outside hn (E.mono (le_max_left _ _) he)⟩

namespace Pieces

variable [PreconnectedSpace X] {E : Exhaustion X} {K C c : ℝ} (G : E.Pieces K)

/-- The analytic obstruction on all the genuine pieces of a regular
exhaustion. -/
theorem obstruction (A : ∀ k P, Carried (G.B k P).G c) (H : G.HasNeumann C)
    (hC : 0 < C) (hsmall : 4*c*C ≤ 1/2) (hc : c < lengthThreshold C) : False := by
  have hd := G.bounded A H hC hsmall hc
  apply E.obstruction
  intro k
  obtain ⟨he,hx⟩ := G.trunk A hd k
  let B := G.B k (E.main k)
  exact ⟨⟨_,B.face B.entry,B.entry_eq,he⟩,⟨_,B.face B.exit,B.exit_eq,hx⟩⟩

omit [LocallyConnectedSpace X] [PreconnectedSpace X] [NoncompactSpace X] in
theorem scales (hK : 0 < K) (hC : 0 < C) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 4*c*C ≤ 1/2 ∧ c < lengthThreshold C ∧ 0 < δ₀ ∧
      ∀ (N r : ℕ) (D : ℝ), 0 < D → ∃ ε : ℝ, 0 < ε ∧
      ∀ {Y : Piece} (B : Body Y K), 0 < Y.n → B.mass < ε →
        ∀ δ ∈ Ioc 0 δ₀, B.Analysis δ D N r → Nonempty (Carried B c) := by
  have hp := lengthThreshold_pos hC
  let a := min (1/(2*K)) (min (1/(8*K*C)) (lengthThreshold C / (2*K)))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1/K := by
    refine (min_le_left _ _).trans_lt ?_
    gcongr
    linarith
  have hsmall : 4*(K*a)*C ≤ 1/2 := by
    have hl : a ≤ 1/(8*K*C) := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(le_div_iff₀ (by positivity)).mp hl]
  have hshort : K*a < lengthThreshold C := by
    have hl : a ≤ lengthThreshold C / (2*K) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity)).mp hl]
  obtain ⟨δ₀,hδ,hscale⟩ := Body.scale hK ha
  refine ⟨K*a,δ₀,by positivity,hsmall,hshort,hδ,fun N r D hD =>
    ⟨(short_survival N r hD).choose,(short_survival N r hD).choose_spec.1,?_⟩⟩
  intro Y B hn hm δ hδ'' A
  have hd : 15*δ ≤ 15*δ₀ := by linarith [hδ''.2]
  exact (B.carries_of_small hK ha ha' (hd.trans hscale) hD A hn hm).select

def Charts (δ₀ D : ℝ) (N r : ℕ) : Prop := ∀ k P, ∃ δ ∈ Ioc 0 δ₀,
  Nonempty ((G.B k P).G.Analysis δ D N r)

/-- A uniform obstruction independent of the exhaustion and the
number of pieces. The chart scales can vary below the chosen bound. -/
theorem no_collapse (X : Type*) [MetricSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [NoncompactSpace X] (hK : 0 < K) (hC : 0 < C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (N r : ℕ) (D : ℝ), 0 < D → ∃ ε : ℝ, 0 < ε ∧
      ∀ {E : Exhaustion X} (G : E.Pieces K), G.HasNeumann C → G.Charts δ₀ D N r →
        ¬ (∀ k P, (G.B k P).G.mass < ε) := by
  obtain ⟨c,δ₀,_,hsmall,hc,hδ,h⟩ := scales hK hC
  refine ⟨δ₀,hδ,fun N r D hD => ?_⟩
  obtain ⟨ε,hε,hb⟩ := h N r D hD
  refine ⟨ε,hε,?_⟩
  intro E G H L hm
  apply G.obstruction (c := c) _ H hC hsmall hc
  intro k P
  apply Classical.choice
  obtain ⟨δ,hd,⟨A⟩⟩ := L k P
  exact hb _ (Fin.pos (G.B k P).entry) (hm k P) δ hd A


end Pieces
end Exhaustion
end Cut

end StationaryEnds.RiemannianAppendix
