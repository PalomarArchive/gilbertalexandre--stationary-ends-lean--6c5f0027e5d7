module

public import StationaryEnds.Completion.AnalyticWeights
public import StationaryEnds.Completion.ClosedHolder
public import StationaryEnds.Completion.RayGauge

/-!
# Closed-ball regularity at the omitted point

After the finite bootstrap and analytic continuation, the metric and
potentials have finite Hölder norms of every order on smaller closed
balls. The weighted estimates concern the original punctured fields,
so no convention for their values at zero is used.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.Completion.Coupled
open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal ContDiff

open Punctured Matrix

theorem Punctured.AllDecay.uniform {ι : Type*} [Fintype ι] {p : ℝ} {f : ι → Scalar}
    (h : ∀ i, AllDecay p (f i)) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝[≠] (0:R3), ∀ i (l : List (Fin 3)), l.length ≤ j →
      |ddl l (f i) x| ≤ C * ‖x‖ ^ (p - l.length) := by
  classical
  let V := {l : List (Fin 3) // l.length ≤ j}
  let : Fintype V := (List.finite_length_le (Fin 3) j).fintype
  choose C hC hB using fun i (l : V) => h i l.1
  let S := ∑ q : ι × V, C q.1 q.2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun q _ => hC q.1 q.2)
  refine ⟨S+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hB i))] with x hx
  intro i l hl
  have ht : C i ⟨l,hl⟩ ≤ S := Finset.single_le_sum
    (f := fun q : ι × V => C q.1 q.2) (fun q _ => hC q.1 q.2)
    (Finset.mem_univ (i,(⟨l,hl⟩ : V)))
  exact (hx i ⟨l,hl⟩).trans
    (mul_le_mul_of_nonneg_right (ht.trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

namespace Ernst.PuncturedSystem

variable {R : ℝ} {U : Pair} {G I : MetricField}

theorem weighted_decay (h : PuncturedSystem R U G I) (i j : Fin 3) :
    AllDecay 2 (fun x => G x i j - (1:Mat3) i j) ∧
    AllDecay 2 (fun x => I x i j - (1:Mat3) i j) ∧
    AllDecay 2 (fun x => metricEuler G x i j) := by
  obtain ⟨r,hr,_,_,_,ha,_⟩ := h.analytic_extension
  have h0 := mem_ball_self (x := (0:R3)) hr
  have hG := (ha.metric i j _ h0).sub (analyticAt_const (v := (1:Mat3) i j))
  have hI := (ha.inverse i j _ h0).sub (analyticAt_const (v := (1:Mat3) i j))
  have hW := ha.euler i j _ h0
  have he := eventually_punct hr
  refine ⟨Decay.all_of_extension (n := 2) (h.Gquad i j) hG ?_,
    Decay.all_of_extension (n := 2) (h.Iquad i j) hI ?_,
    Decay.all_of_extension (n := 2) (h.Zquad i j) hW ?_⟩
  · filter_upwards [he] with x hx
    rw [Pi.sub_apply,completeMetric_eq G hx]
  · filter_upwards [he] with x hx
    rw [Pi.sub_apply,completeMetric_eq I hx]
  · filter_upwards [he] with x hx
    rw [completeMetric_euler G hx]

/-- The conclusion of the removal lemma, with one radius and one bound
for all Cartesian derivatives of the physical Euler field through order four. -/
def Removable (R : ℝ) (U : Pair) (G : MetricField) : Prop :=
  ∃ r ∈ Ioo (0:ℝ) R, ∃ V : Pair, ∃ C > (0:ℝ),
    (∀ k, EqOn (V k) (U k) (punct r)) ∧ EqOn (completeMetric G) G (punct r) ∧
    completeMetric G 0 = 1 ∧ (∀ i j, fderiv ℝ (fun x => completeMetric G x i j) 0 = 0) ∧
    (∀ k, ContDiffOn ℝ 2 (V k) (closedBall 0 r) ∧
      cjNorm (1/2) 2 (closedBall 0 r) (V k) < ⊤) ∧
    (∀ i j, ContDiffOn ℝ 2 (fun x => completeMetric G x i j) (closedBall 0 r) ∧
      cjNorm (1/2) 2 (closedBall 0 r) (fun x => completeMetric G x i j) < ⊤) ∧
    ∀ x ∈ closedBall (0:R3) r, x ≠ 0 → ∀ i j (l : List (Fin 3)), l.length ≤ 4 →
      |ddl l (fun y => metricEuler G y i j) x| ≤ C * ‖x‖ ^ (2 - (l.length:ℝ))

theorem removable (h : PuncturedSystem R U G I) : Removable R U G := by
  obtain ⟨t,ht,htR,V,he,ha,hD,_⟩ := h.analytic_extension
  obtain ⟨C,hC,hW⟩ := AllDecay.uniform
    (f := fun q : Fin 3 × Fin 3 => fun x => metricEuler G x q.1 q.2)
    (fun q => (h.weighted_decay q.1 q.2).2.2) 4
  obtain ⟨s,hs,hb⟩ := punct_of_eventually hW
  let r := min s t / 2
  have hr : 0 < r := half_pos (lt_min hs ht)
  have hrs : r < s := (half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _)
  have hrt : r < t := (half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _)
  have hn (f : Scalar) (hf : AnalyticOnNhd ℝ f (ball 0 t)) :
      ContDiffOn ℝ 2 f (closedBall 0 r) ∧ cjNorm (1/2) 2 (closedBall 0 r) f < ⊤ :=
    ⟨hf.contDiffOn_of_completeSpace.mono (closedBall_subset_ball hrt),
      analytic_cjNorm_closedBall hf hrt (by norm_num) (by norm_num) _⟩
  refine ⟨r,⟨hr,hrt.trans htR⟩,V,C,hC,?_,completeMetric_eq G,ha.origin,hD,
    fun k => hn _ (ha.potentials k),fun i j => hn _ (ha.metric i j),?_⟩
  · exact fun k x hx => he k ⟨ball_subset_ball hrt.le hx.1,hx.2⟩
  exact fun x hx hx' i j => hb x ⟨closedBall_subset_ball hrs hx,hx'⟩ (i,j)

end Ernst.PuncturedSystem

open Ernst

/-- The Cartesian weighted hypotheses and the punctured radial equations
of the manuscript imply the full removal lemma on a smaller ball. -/
theorem radial_removal {R : ℝ} {G : MetricField} {U : Pair} (hR : 0 < R)
    (hG : ∀ x ∈ punct R, ∀ i j, ContDiffAt ℝ 5 (fun y => G y i j) x)
    (hU : ∀ x ∈ punct R, ∀ k, ContDiffAt ℝ 5 (U k) x)
    (hg : ∀ i j, KelvinBounds.weightedFive (3/2) (fun x => G x i j - (1:Mat3) i j))
    (hu : ∀ k, KelvinBounds.weightedFive 0 (U k))
    (hp : ∀ x ∈ punct R, (G x).PosDef)
    (hr : ∀ x ∈ punct R, G x *ᵥ vec x = vec x)
    (he : KelvinBounds.RayEquations R G U) : PuncturedSystem.Removable R U G := by
  have hb := KelvinBounds.of_weightedFive hR hG hU hg hu hp hr
  exact PuncturedSystem.removable (I := fun y => (G y)⁻¹)
    ⟨hR,hb.metric,hb.potentials,he.1,he.2.2⟩

end StationaryEnds.Completion.Coupled
