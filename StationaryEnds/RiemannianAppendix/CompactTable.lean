module

public import StationaryEnds.RiemannianAppendix.PointedNets
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Compact realization of the limiting distance table

The limiting table is a pseudometric. Taking its completion identifies
zero-distance labels. Finite nets persist at every precision, so the
closure of the annular sample points is compact.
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

open UniformSpace

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {T : Nets Φ o S p}
    {σ : ℕ → ℕ} {d : Option (Label T.N) → Option (Label T.N) → ℝ}

structure Record (T : Nets Φ o S p) (σ : ℕ → ℕ)
    (d : Option (Label T.N) → Option (Label T.N) → ℝ) : Prop where
  strict : StrictMono σ
  limits : ∀ i j, Tendsto (fun n => T.table (σ n) i j) atTop (𝓝 (d i j))

namespace Record

variable (D : Record T σ d)

include D

theorem self (i : Option (Label T.N)) : d i i = 0 := by
  refine tendsto_nhds_unique (D.limits i i) ?_
  simpa only [Nets.table,dist_self,zero_div] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))

theorem symm (i j : Option (Label T.N)) : d i j = d j i := by
  refine tendsto_nhds_unique (D.limits i j) ?_
  simpa only [Nets.table,dist_comm (T.extend _ j)] using D.limits j i

theorem triangle (i j k : Option (Label T.N)) : d i k ≤ d i j + d j k := by
  refine le_of_tendsto_of_tendsto (D.limits i k) ((D.limits i j).add (D.limits j k))
    (Eventually.of_forall fun n => ?_)
  simp only [Nets.table,← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (T.positive _).le

theorem unit : d (some none) none = 1 := by
  refine tendsto_nhds_unique (D.limits (some none) none) ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  change (1:ℝ) = T.table (σ n) (some none) none
  rw [Nets.table,Nets.extend,Nets.extend,T.marked,T.sphere,div_self (T.positive _).ne']

theorem net (k : ℕ) (i : Label T.N) :
    ∃ j ∈ names T.N k, d (some i) (some j) ≤ step k := by
  by_contra! h
  have hu : ∀ᶠ n in atTop, ∀ j ∈ names T.N k,
      step k < T.table (σ n) (some i) (some j) :=
    (eventually_all_finset _).mpr fun j hj =>
      (D.limits _ _).eventually (lt_mem_nhds (h j hj))
  obtain ⟨n,hn,hc⟩ := (hu.and (D.strict.tendsto_atTop.eventually (T.cover k))).exists
  obtain ⟨j,hj,he⟩ := hc _ (T.inside (σ n) i)
  exact (not_lt_of_ge (hn j hj).le) he

end Record

structure CompactTable {N : ℕ → ℕ} (d : Option (Label N) → Option (Label N) → ℝ) where
  Z : Type
  [metric : MetricSpace Z]
  [compact : CompactSpace Z]
  pt : Label N → Z
  s : Z → ℝ
  continuous : Continuous s
  lipschitz : LipschitzWith 1 s
  radial : ∀ i, s (pt i) = d (some i) none
  distance : ∀ i j, dist (pt i) (pt j) = d (some i) (some j)
  net : ∀ k z, ∃ i ∈ names N k, dist z (pt i) < 2*step k

attribute [instance] CompactTable.metric CompactTable.compact

theorem Record.compact_table (D : Record T σ d) : Nonempty (CompactTable d) := by
  let I := Option (Label T.N)
  let _ : PseudoMetricSpace I := {
    dist := d
    dist_self := D.self
    dist_comm := D.symm
    dist_triangle := D.triangle
  }
  let e (i : I) : Completion I := i
  have he (i j : I) : dist (e i) (e j) = d i j := Completion.dist_eq i j
  let v (i : Label T.N) : Completion I := e (some i)
  have hv (i j : Label T.N) : dist (v i) (v j) = d (some i) (some j) := he _ _
  have ht : TotallyBounded (range v) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := (step_zero.eventually (gt_mem_nhds hε)).exists
    refine ⟨v '' (names T.N k : Set _),(names T.N k).finite_toSet.image v,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,hd⟩ := D.net k i
    exact mem_iUnion₂.mpr ⟨v j,mem_image_of_mem v hj,mem_ball.mpr ((hv i j).le.trans_lt
      (hd.trans_lt hk))⟩
  let Y := closure (range v)
  let _ : CompactSpace Y :=
    isCompact_iff_compactSpace.mp (ht.closure.isCompact_of_isClosed isClosed_closure)
  let pt (i : Label T.N) : Y := ⟨v i,subset_closure (mem_range_self i)⟩
  let s (y : Y) := dist (y : Completion I) (e none)
  have hs : LipschitzWith 1 s := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    exact abs_dist_sub_le _ _ _
  refine ⟨⟨Y,pt,s,hs.continuous,hs,fun i => he _ _,hv,?_⟩⟩
  intro k y
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp y.property (step k) (step_pos k)
  obtain ⟨j,hj,hd⟩ := D.net k i
  refine ⟨j,hj,?_⟩
  change dist (y : Completion I) (v j) < 2*step k
  linarith [dist_triangle (y : Completion I) (v i) (v j),hv i j]

end Sampling

end StationaryEnds.RiemannianAppendix.Blowdown
