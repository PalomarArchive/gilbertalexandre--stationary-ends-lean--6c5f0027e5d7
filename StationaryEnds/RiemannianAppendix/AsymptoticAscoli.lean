module

public import StationaryEnds.RiemannianAppendix.PointedNets

/-!
# A simultaneous compactness lemma for approximate maps

The maps need only be asymptotically equicontinuous. This permits the
pointwise choices of nearby lifts in a Gromov–Hausdorff approximation,
whose prelimit maps need not be continuous.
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

variable {ι α β : Type*} [Fintype ι] [MetricSpace α] [MetricSpace β]
    {K : Set α} {U : Set β} {f : ℕ → ι → α → β}

/-- Uniform oscillation at each sufficiently late stage, with the
threshold allowed to depend on the requested precision. -/
def RegularFamily (K : Set α) (f : ℕ → ι → α → β) :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
    ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (f n i x) (f n i y) < ε

theorem finite_sites (hk : IsCompact K) :
    ∃ A : ℕ → Finset α, ∀ k, (A k : Set α) ⊆ K ∧
      ∀ x ∈ K, ∃ y ∈ A k, dist x y < step k := by
  classical
  choose s hs hf hc using fun k => hk.finite_cover_balls (step_pos k)
  refine ⟨fun k => (hf k).toFinset,fun k => ⟨by simpa using hs k,?_⟩⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hc k hx)
  exact ⟨y,(hf k).mem_toFinset.mpr hy,mem_ball.mp hd⟩

omit [MetricSpace α] in
theorem sampled_limit (hu : IsCompact U) (hb : ∀ᶠ n in atTop, ∀ i, MapsTo (f n i) K U)
    (A : ℕ → Finset α) (ha : ∀ k, (A k : Set α) ⊆ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i k, ∀ x ∈ A k,
      ∃ b, Tendsto (fun n => f (σ n) i x) atTop (𝓝 b) := by
  let J := ι × (Σ k, ↥(A k))
  let Q (n : ℕ) (j : J) := f n j.1 j.2.2
  have hc : IsCompact (pi (univ : Set J) (fun _ => U)) := isCompact_univ_pi fun _ => hu
  obtain ⟨q,_,σ,hσ,ht⟩ := hc.tendsto_subseq' (x:=Q) (hb.frequently.mono fun n hn j _ =>
    hn _ (ha _ j.2.2.property))
  refine ⟨σ,hσ,?_⟩
  intro i k x hx
  exact ⟨_,tendsto_pi_nhds.mp ht (i,⟨k,⟨x,hx⟩⟩)⟩

theorem uniform_subsequence (hk : IsCompact K) (hu : IsCompact U)
    (hb : ∀ᶠ n in atTop, ∀ i, MapsTo (f n i) K U) (he : RegularFamily K f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i,
      UniformCauchySeqOn (fun n => f (σ n) i) atTop K := by
  obtain ⟨A,ha⟩ := finite_sites hk
  obtain ⟨σ,hσ,hs⟩ := sampled_limit hu hb A (fun k => (ha k).1)
  refine ⟨σ,hσ,?_⟩
  intro i
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := he (ε/4) (by positivity)
  obtain ⟨k,hk⟩ := (step_zero.eventually (gt_mem_nhds hδ)).exists
  have hh : ∀ᶠ n in atTop, ∀ y ∈ A k, ∀ m ≥ n,
      dist (f (σ n) i y) (f (σ m) i y) < ε/4 := by
    apply (eventually_all_finset _).mpr
    intro y hy
    obtain ⟨l,hl⟩ := hs i k y hy
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε/4) (by positivity)
    exact (eventually_ge_atTop N).mono fun n hn m hm => hN n hn m (hn.trans hm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hσ.tendsto_atTop.eventually h).and hh)
  refine ⟨N,?_⟩
  intro m hm n hn x hx
  obtain ⟨y,hy,hxy⟩ := (ha k).2 x hx
  have h₁ := (hN m hm).1 i x hx y ((ha k).1 hy) (hxy.trans hk)
  have h₂ := (hN n hn).1 i x hx y ((ha k).1 hy) (hxy.trans hk)
  have h₃ := (hN N le_rfl).2 y hy m hm
  have h₄ := (hN N le_rfl).2 y hy n hn
  exact lt_of_le_of_lt (dist_triangle4 (f (σ m) i x) (f (σ m) i y)
    (f (σ n) i y) (f (σ n) i x)) (by
      rw [dist_comm (f (σ n) i y) (f (σ n) i x)]
      linarith [dist_triangle_left (f (σ m) i y) (f (σ n) i y) (f (σ N) i y)])

theorem ascoli [CompleteSpace β] (hk : IsCompact K) (hu : IsCompact U)
    (hb : ∀ᶠ n in atTop, ∀ i, MapsTo (f n i) K U) (he : RegularFamily K f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ι → α → β, ∀ i,
      TendstoUniformlyOn (fun n => f (σ n) i) (g i) atTop K := by
  classical
  obtain ⟨σ,hσ,h⟩ := uniform_subsequence hk hu hb he
  have ht (i : ι) (x : α) : ∃ y, x ∈ K → Tendsto (fun n => f (σ n) i x) atTop (𝓝 y) := by
    by_cases hx : x ∈ K
    · obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete ((h i).cauchySeq hx)
      exact ⟨y,fun _ => hy⟩
    exact ⟨f 0 i x,fun h => (hx h).elim⟩
  choose g hg using ht
  exact ⟨σ,hσ,g,fun i => (h i).tendstoUniformlyOn_of_tendsto (hg i)⟩

omit [Fintype ι] in
theorem RegularFamily.of_lip {B : ℝ} (hb : 0 < B)
    (he : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist (f n i x) (f n i y) ≤ B*dist x y + ε) :
    RegularFamily K f := by
  intro ε hε
  refine ⟨ε/2/B,by positivity,?_⟩
  filter_upwards [he (ε/2) (by positivity)] with n hn i x hx y hy hd
  linarith [hn i x hx y hy,(lt_div_iff₀ hb).mp hd]

omit [Fintype ι] in
theorem RegularFamily.prod {γ : Type*} [MetricSpace γ] {h : ℕ → ι → α → γ}
    (hf : RegularFamily K f) (hh : RegularFamily K h) :
    RegularFamily K (fun n i x => (f n i x,h n i x)) := by
  intro ε hε
  obtain ⟨a,ha,h⟩ := hf ε hε
  obtain ⟨b,hb,k⟩ := hh ε hε
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [h,k] with n h₁ h₂ i x hx y hy hd
  exact max_lt (h₁ i x hx y hy (lt_min_iff.mp hd).1)
    (h₂ i x hx y hy (lt_min_iff.mp hd).2)

end Sampling

end StationaryEnds.RiemannianAppendix.Blowdown
