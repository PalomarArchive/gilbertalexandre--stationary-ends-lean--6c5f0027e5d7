module

public import StationaryEnds.RiemannianAppendix.BishopNoncollapse

/-!
# Countably many nets at marked blowdown scales

A separate finite alphabet records each precision. The nets are chosen
inside the accessible piece, and we add the origin and the marked point
to every finite distance table.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3}

namespace Sampling

def step (k : ℕ) : ℝ := 1 / (k+1 : ℝ)

theorem step_pos (k : ℕ) : 0 < step k := by unfold step; positivity

theorem step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Labels include a distinguished mark. The outer option will also
record distances to the origin, which lies outside the annulus. -/
abbrev Label (N : ℕ → ℕ) := Option (Σ k, Fin (N k))

def sample {N : ℕ → ℕ} (k : ℕ) (i : Fin (N k)) : Label N := some ⟨k,i⟩

def names (N : ℕ → ℕ) (k : ℕ) : Finset (Label N) :=
  insert none (Finset.univ.image (sample k))

theorem sample_mem {N : ℕ → ℕ} (k : ℕ) (i : Fin (N k)) :
    sample k i ∈ names N k :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem mark_mem (N : ℕ → ℕ) (k : ℕ) : none ∈ names N k := Finset.mem_insert_self _ _

omit [MetricSpace X] in
theorem index_net {A : Set X} {x : X} (hx : x ∈ A) {B : Finset X} {N : ℕ}
    (hc : B.card ≤ N) (hb : (B : Set X) ⊆ A) :
    ∃ f : Fin N → X, (∀ i, f i ∈ A) ∧ ∀ y ∈ B, ∃ i, f i = y := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=B) (β:=Fin N)
    (by simpa using hc)
  let f := Function.extend e (fun y : B => (y : X)) (fun _ => x)
  have he (y : B) : f (e y) = y := e.injective.extend_apply _ _ _
  refine ⟨f,?_,fun y hy => ⟨e ⟨y,hy⟩,he _⟩⟩
  intro i
  by_cases hi : ∃ y, e y = i
  · obtain ⟨y,rfl⟩ := hi
    rw [he]
    exact hb y.property
  rw [show f i = x by simp [f,hi]]
  exact hx

structure Nets (Φ : E3 ≃ₜ X) (o : X) (S : ℕ → ℝ) (p : ℕ → E3) where
  N : ℕ → ℕ
  u : ℕ → Label N → X
  positive : ∀ n, 0 < S n
  sphere : ∀ n, dist (Φ (p n)) o = S n
  marked : ∀ n, u n none = Φ (p n)
  inside : ∀ n i, u n i ∈ reachable o (S n) (Φ (p n))
  cover : ∀ k, ∀ᶠ n in atTop, ∀ y ∈ reachable o (S n) (Φ (p n)),
    ∃ i ∈ names N k, dist y (u n i) / S n < step k

theorem nets_exist [MeasurableSpace X] [BorelSpace X] [ProperSpace X] [NoncompactSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {r₀ b : ℝ} (G : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀)
    (hS : Tendsto S atTop atTop) (hp : ∀ n, Pass μ Φ o b (S n) (p n)) :
    Nonempty (Nets Φ o S p) := by
  classical
  let A (n : ℕ) := reachable o (S n) (Φ (p n))
  have hx (n : ℕ) : Φ (p n) ∈ A n := reachable_self (hp n).1 (hp n).2.1
  choose N hN using fun k => reachable_covers G hr (step_pos k)
  have he (k n : ℕ) : ∃ f : Fin (N k) → X, (∀ i, f i ∈ A n) ∧
      ((∃ B : Finset X, B.card ≤ N k ∧ (B : Set X) ⊆ A n ∧
        ∀ y ∈ A n, ∃ z ∈ B, dist y z < step k*S n) →
      ∀ y ∈ A n, ∃ i, dist y (f i) / S n < step k) := by
    by_cases ht : ∃ B : Finset X, B.card ≤ N k ∧ (B : Set X) ⊆ A n ∧
        ∀ y ∈ A n, ∃ z ∈ B, dist y z < step k*S n
    · obtain ⟨B,hc,hb,hd⟩ := ht
      obtain ⟨f,hf,hi⟩ := index_net (hx n) hc hb
      refine ⟨f,hf,?_⟩
      intro _ y hy
      obtain ⟨z,hz,hd'⟩ := hd y hy
      obtain ⟨i,rfl⟩ := hi z hz
      exact ⟨i,(div_lt_iff₀ (hp n).1).mpr hd'⟩
    exact ⟨fun _ => Φ (p n),fun _ => hx n,fun h => (ht h).elim⟩
  choose u hu hd using he
  let U (n : ℕ) : Label N → X
    | none => Φ (p n)
    | some ⟨k,i⟩ => u k n i
  refine ⟨⟨N,U,fun n => (hp n).1,fun n => (hp n).2.1,fun _ => rfl,?_,?_⟩⟩
  · rintro n (_|⟨k,i⟩)
    · exact hx n
    · exact hu k n i
  · intro k
    filter_upwards [hS.eventually (hN k)] with n hn y hy
    obtain ⟨i,hi⟩ := hd k n (hn _ (hp n).2.1) y hy
    exact ⟨sample k i,sample_mem k i,hi⟩

namespace Nets

variable (T : Nets Φ o S p)

def extend (n : ℕ) : Option (Label T.N) → X
  | none => o
  | some i => T.u n i

theorem radius_le (n : ℕ) (i : Option (Label T.N)) :
    dist (T.extend n i) o ≤ 40*S n := by
  cases i with
  | none => rw [extend,dist_self]; exact mul_nonneg (by norm_num) (T.positive n).le
  | some i => exact (reachable_outer (T.inside n i)).2

def table (n : ℕ) (i j : Option (Label T.N)) :=
  dist (T.extend n i) (T.extend n j) / S n

theorem table_mem (n : ℕ) (i j : Option (Label T.N)) :
    T.table n i j ∈ Icc (0:ℝ) 80 := by
  refine ⟨div_nonneg dist_nonneg (T.positive n).le,(div_le_iff₀ (T.positive n)).mpr ?_⟩
  linarith [dist_triangle_right (T.extend n i) (T.extend n j) o,
    T.radius_le n i,T.radius_le n j]

theorem converges :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ d : Option (Label T.N) → Option (Label T.N) → ℝ,
      ∀ i j, Tendsto (fun n => T.table (σ n) i j) atTop (𝓝 (d i j)) := by
  let Q (n : ℕ) (i j : Option (Label T.N)) : Icc (0:ℝ) 80 :=
    ⟨T.table n i j,T.table_mem n i j⟩
  obtain ⟨d,_,σ,hσ,hd⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (Q n))
  refine ⟨σ,hσ,fun i j => d i j,?_⟩
  intro i j
  exact continuous_subtype_val.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd i) j)

end Nets

end Sampling

end StationaryEnds.RiemannianAppendix.Blowdown
