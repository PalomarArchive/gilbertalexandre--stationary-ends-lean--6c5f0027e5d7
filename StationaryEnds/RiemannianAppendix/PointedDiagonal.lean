module

public import StationaryEnds.RiemannianAppendix.CompactTable

/-!
# Simultaneous convergence of lifted finite nets

Uniform distortion, radial convergence, exact preservation of the
marked point and exhaustion of the accessible prelimit pieces hold
along a single strictly increasing sequence of indices.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Sampling

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {T : Nets Φ o S p}
    {σ : ℕ → ℕ} {d : Option (Label T.N) → Option (Label T.N) → ℝ}

theorem diagonal {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k, P k (f k) := by
  choose b hb using fun k => eventually_atTop.mp (h k)
  let f : ℕ → ℕ := Nat.rec (b 0) (fun k m => max (b (k+1)) (m+1))
  refine ⟨f,strictMono_nat_of_lt_succ (fun k => ?_),fun k => hb k _ ?_⟩
  · exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  · cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _

structure Accurate (T : Nets Φ o S p) (d : Option (Label T.N) → Option (Label T.N) → ℝ)
    (k n : ℕ) : Prop where
  radial : ∀ i ∈ names T.N k,
    |dist (T.u n i) o / S n - d (some i) none| < step k
  metric : ∀ i ∈ names T.N k, ∀ j ∈ names T.N k,
    |dist (T.u n i) (T.u n j) / S n - d (some i) (some j)| < step k
  cover : ∀ y ∈ reachable o (S n) (Φ (p n)),
    ∃ i ∈ names T.N k, dist y (T.u n i) / S n < step k

theorem Record.diagonal (D : Record T σ d) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k, Accurate T d k (τ k) := by
  suffices ∀ k, ∀ᶠ n in atTop, Accurate T d k (σ n) by
    obtain ⟨f,hf,h⟩ := Sampling.diagonal this
    exact ⟨σ ∘ f,D.strict.comp hf,h⟩
  intro k
  have hh (i j) : ∀ᶠ n in atTop,
      |T.table (σ n) i j - d i j| < step k := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (D.limits i j) _ (step_pos k)
  filter_upwards [(eventually_all_finset (names T.N k)).mpr
    (fun i _ => hh (some i) none), (eventually_all_finset (names T.N k)).mpr
    (fun i _ => (eventually_all_finset (names T.N k)).mpr
      (fun j _ => hh (some i) (some j))),D.strict.tendsto_atTop.eventually (T.cover k)]
      with n hr hm hc using ⟨hr,hm,hc⟩

structure Rounding {N : ℕ → ℕ} {D : Option (Label N) → Option (Label N) → ℝ}
    (Z : CompactTable D) where
  pick : ℕ → Z.Z → Label N
  mark : ∀ k, pick k (Z.pt none) = none
  mem : ∀ k z, pick k z ∈ names N k
  close : ∀ k z, dist z (Z.pt (pick k z)) < 2*step k

theorem rounding_exists {N : ℕ → ℕ} {D : Option (Label N) → Option (Label N) → ℝ}
    (Z : CompactTable D) : Nonempty (Rounding Z) := by
  classical
  choose f hf he using Z.net
  let u (k : ℕ) (z : Z.Z) : Label N := if z = Z.pt none then none else f k z
  refine ⟨⟨u,fun k => by simp [u],?_,?_⟩⟩
  · intro k z
    unfold u
    split
    · exact mark_mem _ _
    · exact hf k z
  · intro k z
    unfold u
    split
    · rename_i h
      rw [h,dist_self]
      exact mul_pos (by norm_num) (step_pos k)
    · exact he k z

namespace Accurate

variable {k n : ℕ} (A : Accurate T d k n) {Z : CompactTable d} (W : Rounding Z)

include A

theorem radial_error (z : Z.Z) :
    |dist (T.u n (W.pick k z)) o / S n - Z.s z| < 3*step k := by
  have he := A.radial _ (W.mem k z)
  rw [← Z.radial] at he
  have hl := Z.lipschitz.dist_le_mul z (Z.pt (W.pick k z))
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hl
  rw [abs_lt] at he ⊢
  rw [abs_le] at hl
  constructor <;> linarith [W.close k z]

theorem metric_error (z y : Z.Z) :
    |dist (T.u n (W.pick k z)) (T.u n (W.pick k y)) / S n - dist z y| < 5*step k := by
  have he := A.metric _ (W.mem k z) _ (W.mem k y)
  rw [← Z.distance] at he
  let a := Z.pt (W.pick k z)
  let b := Z.pt (W.pick k y)
  have h₁ := abs_le.mp (abs_dist_sub_le z a b)
  have h₂ := abs_le.mp (abs_dist_sub_le b y z)
  rw [dist_comm b z,dist_comm y z,dist_comm b y] at h₂
  rw [abs_lt] at he ⊢
  constructor <;> linarith [W.close k z,W.close k y]

theorem exhaust {x : X} (hx : x ∈ reachable o (S n) (Φ (p n))) :
    ∃ z, dist x (T.u n (W.pick k z)) / S n < 4*step k := by
  obtain ⟨i,hi,hd⟩ := A.cover _ hx
  let z := Z.pt i
  refine ⟨z,?_⟩
  have he := A.metric _ hi _ (W.mem k z)
  rw [← Z.distance] at he
  have ht := div_le_div_of_nonneg_right
    (dist_triangle x (T.u n i) (T.u n (W.pick k z))) (T.positive n).le
  rw [add_div] at ht
  linarith [abs_lt.mp he,W.close k z]

end Accurate

def Exhausts (P : PointedGH Φ o S p) :=
  (∀ n z, P.l n z ∈ reachable o (S n) (Φ (p n))) ∧
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ reachable o (S n) (Φ (p n)),
      ∃ z, dist x (P.l n z) / S n < ε

theorem step_small (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, a * step k < ε :=
  (step_zero.const_mul a).eventually (gt_mem_nhds (by simpa using hε : a*0 < ε))

theorem Nets.realization (T : Nets Φ o S p) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ P : PointedGH Φ o (S ∘ σ) (p ∘ σ), Exhausts P := by
  obtain ⟨τ,hτ,d,hd⟩ := T.converges
  have D : Record T τ d := ⟨hτ,hd⟩
  obtain ⟨Z⟩ := D.compact_table
  obtain ⟨W⟩ := rounding_exists Z
  obtain ⟨σ,hσ,h⟩ := D.diagonal
  let l (k : ℕ) (z : Z.Z) := T.u (σ k) (W.pick k z)
  have hu : Z.s (Z.pt none) = 1 := (Z.radial none).trans D.unit
  have hp (k : ℕ) : l k (Z.pt none) = Φ (p (σ k)) := by
    rw [show l k (Z.pt none) = T.u (σ k) (W.pick k (Z.pt none)) by rfl,W.mark,T.marked]
  have hr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ z,
      |dist (l k z) o / (S ∘ σ) k - Z.s z| < ε :=
    (step_small 3 hε).mono fun k hk z => ((h k).radial_error W z).trans hk
  have hm (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ z y,
      |dist (l k z) (l k y) / (S ∘ σ) k - dist z y| < ε :=
    (step_small 5 hε).mono fun k hk z y => ((h k).metric_error W z y).trans hk
  refine ⟨σ,hσ,⟨Z.Z,Z.pt none,Z.s,Z.continuous,l,hp,hu,hr,hm⟩,
    fun k z => T.inside _ _,?_⟩
  intro ε hε
  filter_upwards [step_small 4 hε] with k hk x hx
  obtain ⟨z,hz⟩ := (h k).exhaust W hx
  exact ⟨z,hz.trans hk⟩

end Sampling

end StationaryEnds.RiemannianAppendix.Blowdown
