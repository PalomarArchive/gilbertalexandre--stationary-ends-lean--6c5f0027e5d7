module

public import StationaryEnds.Completion.AnnularJets
public import StationaryEnds.RiemannianAppendix.BlowdownCurvatureLimit

/-!
# Finite jets at moving parameter points

The values and derivatives of each chart's Christoffel symbols are
uniformly bounded to arbitrary order along convergent parameter
families. The charts need only have bounded metric jets and converge
pointwise to a positive definite metric.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


open StationaryEnds.Completion (Jet Rate)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {x : E3}
    {ι : Type} {L : Filter ι} {N : ι → ℕ} {u : ι → E3}

lemma around_germ {Q : ℕ → E3 → Prop} (h : ∀ᶠ p in around x, Q p.1 p.2) :
    ∀ᶠ p in around x, ∀ᶠ y in 𝓝 p.2, Q p.1 y := by
  obtain ⟨Z,hZ,U,hU,hq⟩ := eventually_prod_iff.mp h
  obtain ⟨V,hV,hVo,hx⟩ := _root_.mem_nhds_iff.mp (show {y | U y} ∈ 𝓝 x from hU)
  filter_upwards [tendsto_fst.eventually hZ,tendsto_snd.eventually (hVo.eventually_mem hx)]
    with p hn hp
  exact (hVo.eventually_mem hp).mono fun _ hy => hq hn (hV hy)

lemma around_const (x : E3) :
    Tendsto (fun n : ℕ => (n,x)) atTop (around x) :=
  tendsto_id.prodMk tendsto_const_nhds

omit [NormedSpace ℝ V] in
lemma moving_rate {f : ι → V} {v : V} (h : Tendsto f L (𝓝 v)) : Rate L false f :=
  Rate.of_bound (le_trans (norm_nonneg v) (le_of_lt (lt_add_one _)))
    ((h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h' => h'.le)

theorem BoundedJets.moving {f : ℕ → E3 → V} (hb : BoundedJets f x)
    (ht : Tendsto (fun i => (N i,u i)) L (around x)) (k : ℕ) :
    Jet L u k false (fun i => f (N i)) := by
  refine Jet.of_iterated ((ht.eventually hb.smooth).mono fun _ h => h.of_le (by simp)) ?_
  obtain ⟨C,hC,hb'⟩ := hb.bound k
  intro j hj
  exact Rate.of_bound (by linarith) ((ht.eventually hb').mono fun _ h => h j hj)

theorem BoundedJets.of_moving {f : ℕ → E3 → V}
    (hs : ∀ᶠ p in around x, ContDiffAt ℝ ∞ (f p.1) p.2)
    (hj : ∀ k, Jet (around x) Prod.snd k false (fun p => f p.1)) : BoundedJets f x := by
  refine BoundedJets.of_orders hs fun j => ?_
  obtain ⟨C,_,hC⟩ := ((hj j).iterated j le_rfl).bound
  exact ⟨C,hC⟩

theorem smooth_moving {f : V → W} {v : V} {a : ι → V} (hf : ContDiffAt ℝ ∞ f v)
    (ht : Tendsto a L (𝓝 v)) (k : ℕ) : Jet L a k false (fun _ => f) := by
  have h : ContDiffAt ℝ k f v := hf.of_le (by simp)
  exact Jet.of_iterated (ht.eventually (h.eventually (by simp))) fun j _ =>
    moving_rate ((hf.continuousAt_iteratedFDeriv (k := j) (by simp)).tendsto.comp ht)

theorem jet_pair {f : ι → E3 → V} {g : ι → E3 → W} {k : ℕ}
    (hf : Jet L u k false f) (hg : Jet L u k false g) :
    Jet L u k false (fun i y => (f i y,g i y)) := by
  apply ((hf.map (ContinuousLinearMap.inl ℝ V W)).add
    (hg.map (ContinuousLinearMap.inr ℝ V W))).congr
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp

theorem JetLimit.connection_moving {f : ℕ → E3 → Bil3} {H : E3 → Bil3} {U : Set E3}
    (h : JetLimit f H U) (hx : x ∈ U) (hp : ∀ v, v ≠ 0 → 0 < H x v v)
    (ht : Tendsto (fun i => (N i,u i)) L (around x)) (k : ℕ) :
    Jet L u k false (fun i => MetricConnection.christoffel (f (N i))) := by
  have ha := Chart.connection_smooth (q := Chart.first H x) hp
  have hb := smooth_moving ha ((Chart.first_limit h hx).comp ht) k
  exact hb.comp (f := fun i y => Chart.first (f (N i)) y) (x := u) (jet_pair ((h.bounded x hx).moving ht k) ((h.deriv.bounded x hx).moving ht k))

end StationaryEnds.RiemannianAppendix.Blowdown
