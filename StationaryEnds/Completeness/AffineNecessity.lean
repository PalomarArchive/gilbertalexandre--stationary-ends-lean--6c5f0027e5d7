module

public import StationaryEnds.Completeness.HorizontalLift
public import StationaryEnds.Completeness.ConformalCompleteness
public import StationaryEnds.Completion.IntrinsicMetric

/-!
# Escaping lifts obstruct affine completeness

A finite escaping rest-space geodesic has a horizontal lift on a
terminal interval. Uniqueness of the spacetime spray would identify
it with part of a global affine geodesic, whose projection cannot
escape on a finite time interval.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Spacetime

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open ContinuousLinearMap

variable {g : E3 → Bil3} {v : E3 → ℝ} {A : Form} (S : Field g v A)


variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {b : ℝ}
  {q u : ℝ → E3} {B : Event → Bil}

lemma Field.terminal_lift (H : Terminal S.restConnection Φ q u b) :
    ∃ τ : ℝ → ℝ, ∀ t ∈ Ioo 0 b, AffineAt (metric g v A) (lifted τ q) (horizontal A q u) t := by
  let f (t : ℝ) := -A (q t) (u t)
  have hc : ContinuousOn f (Ioo 0 b) := by
    intro t ht
    have hu := H.unit t (Ioo_subset_Ioc_self ht)
    have h₀ := left_mem_Icc.mpr ht.2.le
    exact (((S.shift.continuous.continuousAt.comp
      (hu.tangent _ h₀).continuousAt).clm_apply
        (hu.motion _ h₀).continuousAt).neg).continuousWithinAt
  refine ⟨fun t => ∫ s in b/2..t, f s,fun t ht => ?_⟩
  have hu := H.unit t (Ioo_subset_Ioc_self ht)
  have h₀ := left_mem_Icc.mpr ht.2.le
  refine S.horizontal_affine (hu.tangent _ h₀) (hu.motion _ h₀) ?_
  have hh : b/2 ∈ Ioo 0 b := ⟨half_pos H.positive,half_lt_self H.positive⟩
  have hi : IntervalIntegrable f volume (b/2) t :=
    (hc.mono (ordConnected_Ioo.uIcc_subset hh ht)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ ht)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

lemma reversed {z : ℝ → State} {f : State → State} {a t : ℝ}
    (hz : HasDerivAt z (f (z (a-t))) (a-t)) :
    HasDerivAt (fun r => z (a-r)) (-f (z (a-t))) t := by
  simpa [Function.comp_def] using hz.scomp t ((hasDerivAt_id' t).const_sub a)

theorem extend_affine (hs : ContDiff ℝ ∞ B) (hi : ∀ x, (B x).IsInvertible)
    (hf : ContDiff ℝ ∞ (spray B)) (hc : AffineComplete B) {Y W : ℝ → Event}
    (hb : 0 < b) (hy : ∀ t ∈ Ioo 0 b, AffineAt B Y W t) :
    ∃ Z : ℝ → Event, Continuous Z ∧ ∀ t ∈ Ioc 0 (b/2), Y t = Z t := by
  let a := b/2
  obtain ⟨U,V,hU,hV,h⟩ := hc (Y a) (W a)
  have hct : Continuous U := continuous_iff_continuousAt.mpr (fun t => (h t).tangent.continuousAt)
  refine ⟨fun t => U (t-a),hct.comp (continuous_id.sub continuous_const),fun t ht => ?_⟩
  have h₁ (s : ℝ) (hs' : s ∈ Icc 0 (a-t)) : a-s ∈ Ioo 0 b := by
    constructor
    · linarith [hs'.2,ht.1]
    linarith [hs'.1,show a < b from half_lt_self hb]
  have h₂ : EqOn (fun s => (Y (a-s), W (a-s))) (fun s => (U (0-s),V (0-s)))
      (Icc 0 (a-t)) := by
    refine Evolutions.solution_unique hf.neg (fun s hs' => ?_) (fun s _ => ?_) ?_
    · exact reversed ((hy _ (h₁ s hs')).spray_curve hs (hi _))
    · exact reversed ((h (0-s)).spray_curve hs (hi _))
    simp [hU,hV]
  have he := congrArg Prod.fst (h₂ (right_mem_Icc.mpr (sub_nonneg.mpr ht.2)))
  simpa using he

theorem Field.obstruction (H : Terminal S.restConnection Φ q u b) :
    ¬ AffineComplete (metric g v A) := by
  intro hc
  obtain ⟨τ,ht⟩ := S.terminal_lift H
  obtain ⟨Z,hz,he⟩ := extend_affine S.smooth_metric S.invertible S.smooth_spray hc H.positive ht
  have hk := (isCompact_Icc (a := 0) (b := b/2)).image hz.snd
  obtain ⟨a,ha,hi⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (half_pos H.positive))).and
    (H.escapes.eventually (eventually_mem_set.mpr hk.compl_mem_cocompact))).exists
  exact hi ⟨a,Ioc_subset_Icc_self ha,congrArg Prod.snd (he _ ha).symm⟩

open Completion.Geometry

include S in
theorem Field.rest_complete (hc : AffineComplete (metric g v A)) :
    Complete (rest g v) := by
  let C := S.restConnection
  rw [complete_iff_proper (physical C) (approximates C) C]
  by_contra hn
  obtain ⟨_,_,_,ht⟩ := escaping_segment (physical C) (approximates C) C hn
  exact S.obstruction ht hc

end StationaryEnds.Completeness.Spacetime
