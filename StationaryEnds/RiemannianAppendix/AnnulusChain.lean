module

public import StationaryEnds.RiemannianAppendix.PointedGH

/-!
# Finite chains in members of a uniformly covered annulus

A path of arbitrarily many jumps can be projected to the centers of
a net. Deleting returns to each successive center bounds the cost of
propagating a ball-volume estimate by the size of the net.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X] {p q o : X} {S r t : ℝ}

/-- Points accessible by finitely many steps within a prescribed set. -/
inductive Travel (A : Set X) (r : ℝ) (p : X) : X → Prop where
  | start (hp : p ∈ A) : Travel A r p p
  | step {q y : X} (h : Travel A r p q) (hy : y ∈ A) (hd : dist q y ≤ r) :
      Travel A r p y

namespace Travel

variable {A : Set X}

theorem left (h : Travel A r p q) : p ∈ A := by
  induction h with
  | start h => exact h
  | step _ _ _ ih => exact ih

theorem right (h : Travel A r p q) : q ∈ A := by
  cases h with
  | start h => exact h
  | step _ h => exact h

theorem project (h : Travel A r p q) {B : Set X}
    (hc : ∀ x ∈ A, ∃ y ∈ B, dist x y < t)
    (u : X) (hu : u ∈ B) (hd : dist p u < t) :
    ∃ y ∈ B, dist q y < t ∧ Travel B (r+2*t) u y := by
  induction h with
  | start _ => exact ⟨u,hu,hd,start hu⟩
  | @step q y _ hy hq ih =>
    obtain ⟨a,_,ha,h⟩ := ih
    obtain ⟨b,hb,hb'⟩ := hc _ hy
    exact ⟨b,hb,hb',step h hb (by
      linarith [dist_triangle a q b,dist_triangle q y b,dist_comm q a])⟩

theorem skip (h : Travel A r p q) (hne : q ≠ p) :
    ∃ x, dist p x ≤ r ∧ Travel (A \ {p}) r x q := by
  induction h with
  | start _ => exact (hne rfl).elim
  | @step a y _ hy ha ih =>
    by_cases he : a = p
    · subst a
      exact ⟨y,ha,start ⟨hy,hne⟩⟩
    obtain ⟨x,hx,h⟩ := ih he
    exact ⟨x,hx,step h ⟨hy,hne⟩ ha⟩

theorem cost {n : ℕ} {B : Finset X} {u : X → ℝ}
    (h : Travel (B : Set X) r p q) (hn : B.card ≤ n)
    (hu : ∀ x, 0 ≤ u x)
    (hs : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ r → u x ≤ 8 * u y) :
    u p ≤ 8^n * u q := by
  classical
  induction n generalizing B p with
  | zero => exact (Nat.not_lt_of_ge hn (Finset.card_pos.mpr ⟨p,h.left⟩)).elim
  | succ n ih =>
    by_cases he : q = p
    · rw [he]
      exact le_mul_of_one_le_left (hu p) (one_le_pow₀ (by norm_num))
    obtain ⟨x,hx,h'⟩ := h.skip he
    rw [← Finset.coe_erase] at h'
    have hB : (B.erase p).card ≤ n := by
      rw [Finset.card_erase_of_mem (show p ∈ B from h.left)]
      omega
    have h₀ := ih h' hB (fun a ha b hb => hs a
      (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
    have h₁ := hs p h.left x (Finset.mem_of_mem_erase h'.left) hx
    rw [pow_succ',mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))

theorem internal (h : Travel A r p q) : Travel {x | Travel A r p x} r p q := by
  induction h with
  | start hp => exact start (start hp)
  | step h hy hd ih => exact step ih (step h hy hd) hd

end Travel

/-- The buffered annulus and dimensionless step size in the original metric. -/
def outer (o : X) (S : ℝ) := {x | S/40 ≤ dist x o ∧ dist x o ≤ 40*S}
def jump : ℝ := 1/100000

theorem jump_pos : 0 < jump := by norm_num [jump]

def reachable (o : X) (S : ℝ) (p : X) := {q | Travel (outer o S) (jump*S) p q}

theorem reachable_self (hs : 0 < S) (hp : dist p o = S) : p ∈ reachable o S p :=
  Travel.start (by unfold outer; simp only [mem_ofPred_eq,hp]; constructor <;> linarith)

theorem reachable_outer (hq : q ∈ reachable o S p) : q ∈ outer o S :=
  Travel.right hq

theorem reachable_ball (hs : 0 < S) (hq : q ∈ reachable o S p)
    (hd : dist q o / S ∈ Icc (1/25) 35) :
    ball q (jump*S) ⊆ reachable o S p := by
  have h₁ := (le_div_iff₀ hs).mp hd.1
  have h₂ := (div_le_iff₀ hs).mp hd.2
  intro y hy
  have h := mem_ball.mp hy
  refine Travel.step hq ?_ (by rw [dist_comm]; exact h.le)
  unfold outer
  unfold jump at h
  constructor
  · linarith [dist_triangle q y o,dist_comm y q]
  · linarith [dist_triangle y q o]

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [NoncompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {r₀ : ℝ}

theorem dyadic_covers (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ S : ℝ in atTop, ∃ B : Finset X, B.card ≤ N ∧
      ∀ x, S ≤ dist x o → dist x o < 2^n*S → ∃ y ∈ B, dist x y < ε*S := by
  classical
  induction n with
  | zero =>
    exact ⟨0,Eventually.of_forall fun S => ⟨∅,le_rfl,fun x hx h =>
      False.elim (by rw [pow_zero,one_mul] at h; exact not_lt_of_ge hx h)⟩⟩
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,_,hM⟩ := G.shell_cover_at hr (a:=ε/2^n) (by positivity)
    refine ⟨N+M,?_⟩
    filter_upwards [hN,(tendsto_id.const_mul_atTop (show (0:ℝ)<2^n by positivity)).eventually hM]
      with S h₀ h₁
    obtain ⟨B,hB,hb⟩ := h₀
    obtain ⟨D,_,hD,hd,_⟩ := h₁
    refine ⟨B ∪ D,(Finset.card_union_le _ _).trans (Nat.add_le_add hB hD),?_⟩
    intro x hx h
    rcases lt_or_ge (dist x o) (2^n*S) with he|he
    · obtain ⟨y,hy,ht⟩ := hb x hx he
      exact ⟨y,Finset.mem_union_left _ hy,ht⟩
    have h' : dist x o < 2*(2^n*S) := by rwa [pow_succ',mul_assoc] at h
    obtain ⟨y,hy,ht⟩ := mem_iUnion₂.mp (hd
      (show x ∈ ball o (2*(2^n*S)) \ ball o (2^n*S) from
        ⟨mem_ball.mpr h',fun hi => not_lt_of_ge he (mem_ball.mp hi)⟩))
    refine ⟨y,Finset.mem_union_right _ hy,?_⟩
    have hl : dist x y < ε/2^n*(2^n*S) := mem_ball.mp ht
    rwa [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hl

theorem outer_covers (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ S : ℝ in atTop, ∃ B : Finset X, B.card ≤ N ∧
      ∀ x ∈ outer o S, ∃ y ∈ B, dist x y < ε*S := by
  obtain ⟨N,hN⟩ := dyadic_covers G hr 11 (ε:=40*ε) (by positivity)
  refine ⟨N,?_⟩
  have ht : Tendsto (fun S : ℝ => S/40) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually hN,eventually_gt_atTop 0] with S h hs
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,?_⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := hb x hx.1 (by linarith [hx.2])
  exact ⟨y,hy,by linarith⟩

/-- Uniform metric entropy in the reachable piece, with centers taken
inside that piece. In particular the centers themselves are noncollapsed. -/
theorem reachable_covers (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ S : ℝ in atTop, ∀ p, dist p o = S →
      ∃ B : Finset X, B.card ≤ N ∧ (B : Set X) ⊆ reachable o S p ∧
        ∀ x ∈ reachable o S p, ∃ y ∈ B, dist x y < ε*S := by
  classical
  obtain ⟨N,hN⟩ := outer_covers G hr (ε:=ε/2) (by positivity)
  refine ⟨N,?_⟩
  filter_upwards [hN,eventually_gt_atTop 0] with S h hs
  obtain ⟨B,hB,hb⟩ := h
  intro p hp
  have ht (y : X) : ∃ z ∈ reachable o S p,
      (∃ x ∈ reachable o S p, dist x y < ε/2*S) → dist z y < ε/2*S := by
    by_cases h : ∃ x ∈ reachable o S p, dist x y < ε/2*S
    · obtain ⟨x,hx,hd⟩ := h
      exact ⟨x,hx,fun _ => hd⟩
    exact ⟨p,reachable_self hs hp,fun h' => (h h').elim⟩
  choose f hf he using ht
  refine ⟨B.image f,Finset.card_image_le.trans hB,?_,?_⟩
  · intro z hz
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    exact hf y
  · intro x hx
    obtain ⟨y,hy,hd⟩ := hb x (reachable_outer hx)
    exact ⟨f y,Finset.mem_image_of_mem f hy,
      by linarith [dist_triangle_right x (f y) y,he y ⟨x,hx,hd⟩]⟩

end StationaryEnds.RiemannianAppendix.Blowdown
