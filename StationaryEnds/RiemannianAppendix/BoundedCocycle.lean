module

public import StationaryEnds.RiemannianAppendix.TorusShortLines

/-!
# Uniformly bounded integral cocycles and actual circle maps

A finite graph and a mod-two pattern have only finitely many possibilities
when the number of vertices is bounded. Pick one integral lift for each
realized possibility. The lifts yield continuous circle maps by a partition
of unity with real-valued local lifts on all the positive sets.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric


namespace Cut

abbrev Cochain (n : ℕ) := Fin n → Fin n → ℤ

/-- The integral equations on directed edges and on three-cliques. -/
structure Cocycle {n : ℕ} (G : Set (Fin n × Fin n)) (c : Cochain n) : Prop where
  reverse : ∀ i j, c i j = -c j i
  clique : ∀ i j k, (i,j) ∈ G → (j,k) ∈ G → (k,i) ∈ G → c i j + c j k + c k i = 0

def residue {n : ℕ} (c : Cochain n) : Fin n → Fin n → ZMod 2 :=
  fun i j => c i j

theorem bounded_cocycle_fixed (n : ℕ) :
    ∃ C : ℕ, ∀ G : Set (Fin n × Fin n), ∀ c : Cochain n, Cocycle G c →
      ∃ d, Cocycle G d ∧ residue d = residue c ∧ ∀ i j, (d i j).natAbs ≤ C := by
  classical
  let R := {p : Set (Fin n × Fin n) × (Fin n → Fin n → ZMod 2) |
    ∃ d, Cocycle p.1 d ∧ residue d = p.2}
  choose d hd using fun p : R => p.property
  obtain ⟨C,hC⟩ := (finite_range (fun q : R × Fin n × Fin n =>
    (d q.1 q.2.1 q.2.2).natAbs)).bddAbove
  refine ⟨C,?_⟩
  intro G c hc
  let p : R := ⟨(G,residue c),c,hc,rfl⟩
  exact ⟨d p,(hd p).1,(hd p).2,fun i j => hC ⟨(p,i,j),rfl⟩⟩

/-- The integer bound is uniform over all nets of the given size bound,
irrespective of their geometry or the original periods. -/
theorem bounded_cocycle (N : ℕ) :
    ∃ C : ℕ, ∀ n ≤ N, ∀ G : Set (Fin n × Fin n), ∀ c : Cochain n, Cocycle G c →
      ∃ d, Cocycle G d ∧ residue d = residue c ∧ ∀ i j, (d i j).natAbs ≤ C := by
  choose K hK using bounded_cocycle_fixed
  obtain ⟨C,hC⟩ := (finite_range (fun i : Fin (N+1) => K i)).bddAbove
  refine ⟨C,?_⟩
  intro n hn G c hc
  obtain ⟨d,hd,hres,hb⟩ := hK n G c hc
  have hle : K n ≤ C := hC ⟨⟨n, Nat.lt_succ_of_le hn⟩,rfl⟩
  exact ⟨d,hd,hres,fun i j => (hb i j).trans hle⟩

variable {P : Type*} [MetricSpace P] {n : ℕ} {δ : ℝ}

/-- A partition for a net at scale `δ`. The fixed choice of nearest
centers is used to close polygons. -/
structure NetPartition (P : Type*) [MetricSpace P] (n : ℕ) (δ : ℝ) where
  pos : 0 < δ
  center : Fin n → P
  near : P → Fin n
  close : ∀ x, dist x (center (near x)) < δ
  ψ : Fin n → P → ℝ
  cont : ∀ i, Continuous (ψ i)
  nonneg : ∀ i x, 0 ≤ ψ i x
  total : ∀ x, ∑ i, ψ i x = 1
  positive : ∀ i x, dist x (center i) < 9 / 5 * δ → 0 < ψ i x
  support : ∀ i x, ψ i x ≠ 0 → dist x (center i) < 2 * δ

namespace NetPartition

variable (U : NetPartition P n δ)

def graph : Set (Fin n × Fin n) := {e | dist (U.center e.1) (U.center e.2) < 5 * δ}

def localValue (c : Cochain n) (i : Fin n) (x : P) : ℝ := ∑ j, U.ψ j x * c i j

def circle (c : Cochain n) (x : P) : AddCircle (1:ℝ) :=
  U.localValue c (U.near x) x

theorem positive_near (x : P) : 0 < U.ψ (U.near x) x :=
  U.positive _ x (by linarith [U.close x,U.pos])

theorem edge {i j : Fin n} {x : P} (hi : 0 < U.ψ i x) (hj : 0 < U.ψ j x) :
    (i,j) ∈ U.graph := by
  change dist (U.center i) (U.center j) < 5 * δ
  linarith [U.pos,U.support i x hi.ne',U.support j x hj.ne',
    dist_triangle_left (U.center i) (U.center j) x]

theorem overlap {c : Cochain n} (hc : Cocycle U.graph c) {x : P} {i k : Fin n}
    (hi : 0 < U.ψ i x) (hk : 0 < U.ψ k x) :
    U.localValue c i x - U.localValue c k x = c i k := by
  apply cocycle_transition _ _ _ (U.total x)
  intro j _ hj
  have hj' := lt_of_le_of_ne (U.nonneg j x) (Ne.symm hj)
  have h := hc.clique i j k (U.edge hi hj') (U.edge hj' hk) (U.edge hk hi)
  linarith [hc.reverse j k,hc.reverse k i]

theorem value_of_positive {c : Cochain n} (hc : Cocycle U.graph c) {x : P} {i : Fin n}
    (hi : 0 < U.ψ i x) : (U.localValue c i x : AddCircle (1:ℝ)) = U.circle c x := by
  unfold circle
  rw [← sub_eq_zero, ← AddCircle.coe_sub, U.overlap hc hi (U.positive_near x)]
  apply (AddCircle.coe_eq_zero_iff _).mpr
  exact ⟨c i (U.near x),by simp⟩

theorem cont_localValue (c : Cochain n) (i : Fin n) : Continuous (U.localValue c i) := by
  unfold localValue
  exact continuous_finsetSum _ (fun j _ => (U.cont j).mul continuous_const)

theorem cont_circle {c : Cochain n} (hc : Cocycle U.graph c) : Continuous (U.circle c) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h := (AddCircle.continuous_mk' (1:ℝ)).comp (U.cont_localValue c (U.near x))
  refine h.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [(U.cont (U.near x)).continuousAt (lt_mem_nhds (U.positive_near x))] with y hy
  exact (U.value_of_positive hc hy).symm

theorem bound_cast {c : Cochain n} {C : ℕ} (hb : ∀ i j, (c i j).natAbs ≤ C)
    (i j : Fin n) : |(c i j : ℝ)| ≤ C := by
  have h : |c i j| ≤ (C:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hb i j
  exact_mod_cast h


theorem local_bound (c : Cochain n) {C : ℕ} (hb : ∀ i j, (c i j).natAbs ≤ C)
    (i : Fin n) (x : P) : |U.localValue c i x| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, U.ψ j x * C := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (U.nonneg j x)]
      exact mul_le_mul_of_nonneg_left (bound_cast hb i j) (U.nonneg j x)
    _ = _ := by rw [← Finset.sum_mul,U.total,one_mul]

/-- In any normal lift, derivative estimates on the partition give
uniform estimates of the same order on each real lift of the circle map. -/
theorem derivative_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : V → P) (u : V) (k : ℕ) {D : ℝ}
    (hs : ∀ j, ContDiffAt ℝ k (U.ψ j ∘ φ) u)
    (hd : ∀ j, ‖iteratedFDeriv ℝ k (U.ψ j ∘ φ) u‖ ≤ D)
    {c : Cochain n} {C : ℕ} (hb : ∀ i j, (c i j).natAbs ≤ C) (i : Fin n) :
    ContDiffAt ℝ k (U.localValue c i ∘ φ) u ∧
    ‖iteratedFDeriv ℝ k (U.localValue c i ∘ φ) u‖ ≤ n * (C * D) := by
  let f := fun j => (c i j : ℝ) • (U.ψ j ∘ φ)
  have h : ∀ j ∈ Finset.univ, ContDiffAt ℝ k (f j) u :=
    fun j _ => (hs j).const_smul (c i j : ℝ)
  have he : U.localValue c i ∘ φ = fun y => ∑ j, f j y := by
    ext
    simp only [localValue,f,Function.comp_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he]
  refine ⟨ContDiffAt.sum h,?_⟩
  rw [iteratedFDeriv_fun_sum_apply h]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, (C:ℝ) * D := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      unfold f
      rw [iteratedFDeriv_const_smul_apply (hs j), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (bound_cast hb i j) (hd j) (norm_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]


end NetPartition

end Cut

end StationaryEnds.RiemannianAppendix
