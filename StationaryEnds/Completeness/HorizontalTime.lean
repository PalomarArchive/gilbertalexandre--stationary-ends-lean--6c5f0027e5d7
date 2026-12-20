module

public import StationaryEnds.Completeness.BoundaryArrival

/-!
# The horizontal time coordinate

The stationary shift evaluated on a rest-space geodesic has one value
in all spatial charts. A primitive on the open parameter interval
constructs a single time coordinate without a spatial exactness or
topology assumption.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

variable {c : ℝ → ℝ × X} {r : ℝ → Event} {p : ℝ × ℝ}

variable [T2Space X] [PreconnectedSpace X]
variable {γ : ℝ → Point S.restSpace D}

def inPatch (γ : ℝ → Point G D) (i : I) (t : ℝ) := (A.patch i).symm (γ t).val

lemma UnitArc.rest_line (h : UnitArc γ (Ioc 0 b)) (ht : t ∈ Ioo 0 b)
    (hn : γ t ≠ base S.restSpace D) (hi : (γ t).val ∈ (A.patch i).target)
    (C : MetricConnection g) (hc : Coercive g)
    (he : g =ᶠ[𝓝 (inPatch γ i t)] S.restSpace.form i) :
    ∃ q u, Line C q u ∧ q =ᶠ[𝓝 t] inPatch γ i ∧
      ∀ᶠ s in 𝓝 t, q s ∈ (A.patch i).source ∧ A.patch i (q s) = (γ s).val := by
  have hs := half_lt_self ht.1
  have hh := h.mono (show Icc (t/2) b ⊆ Ioc 0 b from fun _ hu =>
    ⟨(half_pos ht.1).trans_le hu.1,hu.2⟩)
  obtain ⟨q,u,hq,heq⟩ := hh.local_line (hs.trans ht.2) ⟨hs.le,ht.2.le⟩ hn hi C hc he
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs ht.2)] at heq
  refine ⟨q,u,hq,?_,heq⟩
  filter_upwards [heq] with s h'
  rw [inPatch,← h'.2,(A.patch i).left_inv h'.1]

lemma UnitArc.coords (h : UnitArc γ (Ioc 0 b)) (ht : t ∈ Ioo 0 b)
    (hn : γ t ≠ base S.restSpace D) (hi : (γ t).val ∈ (A.patch i).target) :
    ContDiffAt ℝ ∞ (inPatch γ i) t ∧ ∀ᶠ s in 𝓝 t, (γ s).val ∈ (A.patch i).target := by
  obtain ⟨g,C,hc,he⟩ := S.restSpace.model ((A.patch i).map_target hi)
  obtain ⟨q,u,hq,hq',hs⟩ := h.rest_line ht hn hi C hc he
  refine ⟨hq.smooth.contDiffAt.congr_of_eventuallyEq hq'.symm,?_⟩
  filter_upwards [hs] with s h'
  rw [← h'.2]
  exact (A.patch i).map_source h'.1

def timeRate (S : ProductMetric G) (γ : ℝ → Point S.restSpace D) (i : I) (t : ℝ) :=
  -S.form i (inPatch γ i t) (deriv (inPatch γ i) t)

lemma UnitArc.timeRate_eq (h : UnitArc γ (Ioc 0 b)) (ht : t ∈ Ioo 0 b)
    (hn : γ t ≠ base S.restSpace D) (hi : (γ t).val ∈ (A.patch i).target)
    (hj : (γ t).val ∈ (A.patch j).target) : timeRate S γ i t = timeRate S γ j t := by
  obtain ⟨hq,he⟩ := h.coords ht hn hi
  have he' : A.change i j ∘ inPatch γ i =ᶠ[𝓝 t] inPatch γ j := by
    filter_upwards [he] with s hs
    simp only [Atlas.change,Function.comp_apply,inPatch,(A.patch i).right_inv hs]
  have hv : inPatch γ i t ∈ A.overlap i j :=
    ⟨(A.patch i).map_target hi,by rw [mem_preimage,inPatch,(A.patch i).right_inv hi]; exact hj⟩
  have hf := (LocalChart.change hv).at_point
  have hd : deriv (inPatch γ j) t =
      fderiv ℝ (A.change i j) (inPatch γ i t) (deriv (inPatch γ i) t) :=
    he'.deriv_eq.symm.trans (((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hq.differentiableAt (by simp)).hasDerivAt).deriv)
  rw [timeRate,timeRate,hd,← he'.self_of_nhds,Function.comp_apply]
  exact congrArg Neg.neg (S.change _ _ _ hv _)

lemma UnitArc.timeRate_continuous (h : UnitArc γ (Ioc 0 b)) (ht : t ∈ Ioo 0 b)
    (hn : γ t ≠ base S.restSpace D) (hi : (γ t).val ∈ (A.patch i).target) :
    ContinuousAt (timeRate S γ i) t := by
  have hc := (h.coords ht hn hi).1
  have hs : ContDiffAt ℝ ∞ (S.form i) (inPatch γ i t) := S.smooth_form ((A.patch i).map_target hi)
  exact ((hs.continuousAt.comp hc.continuousAt).clm_apply ((hc.continuousAt_fderiv
    (by simp)).clm_apply (continuousAt_const (y := (1:ℝ))))).neg

def HorizontalTime (S : ProductMetric G) (γ : ℝ → Point S.restSpace D) (b : ℝ) (τ : ℝ → ℝ) :=
  ∀ t ∈ Ioo (0:ℝ) b, ∀ i, (γ t).val ∈ (A.patch i).target →
    HasDerivAt τ (timeRate S γ i t) t

theorem UnitArc.horizontal_time (h : UnitArc γ (Ioc 0 b)) (hb : 0 < b)
    (hn : ∀ t ∈ Ioc (0:ℝ) b, γ t ≠ base S.restSpace D) :
    ∃ τ, HorizontalTime S γ b τ := by
  have hm (t : ℝ) (ht : t ∈ Ioo (0:ℝ) b) := hn t (Ioo_subset_Ioc_self ht)
  have hc (t : ℝ) (ht : t ∈ Ioo (0:ℝ) b) :=
    A.cover _ (D.outside ((outside_iff _).mpr (hm t ht)))
  have hf (t : ℝ) : ∃ y : ℝ, t ∈ Ioo (0:ℝ) b →
      ∀ i, (γ t).val ∈ (A.patch i).target → y = timeRate S γ i t := by
    by_cases ht : t ∈ Ioo (0:ℝ) b
    · obtain ⟨i,hi⟩ := hc t ht
      exact ⟨_,fun _ _ hj => h.timeRate_eq ht (hm t ht) hi hj⟩
    exact ⟨0,fun h' => False.elim (ht h')⟩
  choose f he using hf
  have hs : ContinuousOn f (Ioo (0:ℝ) b) := by
    intro t ht
    obtain ⟨i,hi⟩ := hc t ht
    apply ContinuousAt.continuousWithinAt
    apply (h.timeRate_continuous ht (hm t ht) hi).congr
    filter_upwards [(h.coords ht (hm t ht) hi).2,isOpen_Ioo.mem_nhds ht] with s hs hs'
    exact (he _ hs' _ hs).symm
  refine ⟨fun t => ∫ s in b/2..t, f s,fun t ht i hi => ?_⟩
  have hh : b/2 ∈ Ioo 0 b := ⟨half_pos hb,half_lt_self hb⟩
  have hu : IntervalIntegrable f volume (b/2) t :=
    (hs.mono (ordConnected_Ioo.uIcc_subset hh ht)).intervalIntegrable
  rw [← he _ ht _ hi]
  exact intervalIntegral.integral_hasDerivAt_right hu
    (hs.stronglyMeasurableAtFilter isOpen_Ioo _ ht)
    (hs.continuousAt (isOpen_Ioo.mem_nhds ht))

end StationaryEnds.Completeness.Full
