module

public import StationaryEnds.Completeness.ClosedEnd

/-!
# Restricting a filled metric to a closed exterior

Completeness at infinity is unchanged by excising any open ball. A
unit-speed escape on the exterior has finite ambient length. In the
opposite direction the ambient incomplete geodesic has a smooth
terminal segment entirely in the exterior.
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

namespace ClosedEnd
variable {R : ℝ}


open Completion.Geometry

lemma smooth_terminal {Φ : E3 ≃ₜ Space C} (h : Terminal C Φ q u b) :
    ContDiffOn ℝ ∞ q (Ioo 0 b) := by
  have hh (t : ℝ) (ht : t ∈ Ioo 0 b) := h.unit t (Ioo_subset_Ioc_self ht)
  have ha (t : ℝ) (ht : t ∈ Ioo 0 b) := (hh t ht).tangent _ (left_mem_Icc.mpr ht.2.le)
  have hm (t : ℝ) (ht : t ∈ Ioo 0 b) := (hh t ht).motion _ (left_mem_Icc.mpr ht.2.le)
  have hf (n : ℕ) : ContDiffOn ℝ n q (Ioo 0 b) ∧ ContDiffOn ℝ n u (Ioo 0 b) := by
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.mpr fun t ht => (ha t ht).continuousAt.continuousWithinAt,
        contDiffOn_zero.mpr fun t ht => (hm t ht).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨⟨fun _ ht => (ha _ ht).differentiableAt.differentiableWithinAt,
        fun h => by simp at h,ih.2.congr (fun _ ht => (ha _ ht).deriv)⟩,?_,fun h => by simp at h,?_⟩
      · exact fun _ ht => (hm _ ht).differentiableAt.differentiableWithinAt
      have hg : ContDiffOn ℝ n (fun s => C.Γ (q s)) (Ioo 0 b) :=
        (C.smoothΓ.of_le (by simp)).comp_contDiffOn ih.1
      exact ((hg.clm_apply ih.2).clm_apply ih.2).neg.congr (fun _ ht => (hm _ ht).deriv)
  exact contDiffOn_infty.mpr fun n => (hf n).1

variable {H : Riemannian (atlas R)}

lemma incomplete_of_terminal (C : MetricConnection g)
    (he : ∀ v : E3, R < ‖v‖ → H.form () v = g v)
    (h : Terminal C (chart C) q u b) : ¬ Complete H := by
  intro hc
  obtain ⟨D,_⟩ := Core.enlarge (atlas R) isCompact_empty
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) b ∧ R < ‖q t‖ := by
    filter_upwards [Ioo_mem_nhdsGT h.positive,
      h.escapes (isCompact_closedBall (0:E3) R).compl_mem_cocompact] with t ht ht'
    refine ⟨ht,?_⟩
    simpa [mem_closedBall] using ht'
  obtain ⟨d,hd,hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  refine (no_unit_escape_iff H D).mpr hc d hd (place R ∘ q)
    ((tendsto_place R).comp h.escapes) ?_
  intro t ht
  have heq : Subtype.val ∘ (place R ∘ q) =ᶠ[𝓝 t] q := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact place_val (hm hr).2.le
  refine ⟨(),?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht,heq.eventually_nhds] with s h₀ hs'
  have hu := h.unit s (Ioo_subset_Ioc_self (hm h₀).1)
  have hz := left_mem_Icc.mpr (hm h₀).1.2.le
  have h₁ := (hm h₀).2
  have h₂ : Subtype.val ∘ (place R ∘ q) =ᶠ[𝓝 s] q := hs'
  have h₃ : (place R ∘ q) s ∈ ((atlas R).patch ()).target := ((atlas R).patch ()).map_source h₁
  refine ⟨h₃,((smooth_terminal h).contDiffAt (isOpen_Ioo.mem_nhds (hm h₀).1)
    ).congr_of_eventuallyEq h₂,?_⟩
  change H.form () ((Subtype.val ∘ (place R ∘ q)) s) (deriv (Subtype.val ∘ (place R ∘ q)) s)
    (deriv (Subtype.val ∘ (place R ∘ q)) s) = 1
  rw [h₂.self_of_nhds,he _ h₁,h₂.deriv_eq,(hu.tangent _ hz).deriv]
  exact hu.unit _ hz

lemma complete_of_filled (C : MetricConnection g)
    (he : ∀ v : E3, R < ‖v‖ → H.form () v = g v)
    (h : Completeness.Complete g) : Complete H := by
  obtain ⟨D,_⟩ := Core.enlarge (atlas R) isCompact_empty
  apply (no_unit_escape_iff H D).mp
  intro b hb d ht hd
  let q := Subtype.val ∘ d
  have hq (s : ℝ) (hs : s ∈ Ioc 0 (b/2)) :
      ContDiffAt ℝ ∞ q s ∧ speed g q (deriv q) s = 1 := by
    obtain ⟨i,hi⟩ := hd _ ⟨hs.1,hs.2.trans_lt (half_lt_self hb)⟩
    have hh := hi.self_of_nhds
    have hw : R < ‖q s‖ := hh.1
    have he' : H.form () (q s) (deriv q s) (deriv q s) = 1 := hh.2.2
    refine ⟨hh.2.1,?_⟩
    rw [speed,← he _ hw,he',Real.sqrt_one]
  have ha (a : ℝ) (ha' : a ∈ Ioc 0 (b/2)) : IndexForm.Admissible a (b/2) q (deriv q) :=
    admissible_of_smooth fun s hs =>
      (hq _ ⟨ha'.1.trans_le hs.1,hs.2⟩).1.of_le (by simp)
  have hl : Completeness.curveLength g q (b/2) < ⊤ := by
    refine finite_length (M := b/2) ha
      (fun _ hh => speed_integrable C.smooth.continuous hh.2 (ha _ hh)) ?_
    intro a ha'
    have h' : EqOn (speed g q (deriv q)) (fun _ => (1:ℝ)) (uIcc a (b/2)) := by
      rw [uIcc_of_le ha'.2]
      exact fun _ h₀ => (hq _ ⟨ha'.1.trans_le h₀.1,h₀.2⟩).2
    rw [intervalIntegral.integral_congr h',intervalIntegral.integral_const,smul_eq_mul,mul_one]
    exact sub_le_self _ ha'.1.le
  exact hl.ne (h.2 _ (half_pos hb) q (fun _ hs =>
    (hq _ hs).1.continuousAt.continuousWithinAt) ((tendsto_val R).comp ht))

theorem complete_iff_filled (C : MetricConnection g)
    (he : ∀ v : E3, R < ‖v‖ → H.form () v = g v) :
    Complete H ↔ Completeness.Complete g := by
  refine ⟨fun h => ?_,complete_of_filled C he⟩
  rw [Completeness.complete_iff_proper (physical C) (approximates C) C]
  by_contra hn
  obtain ⟨_,_,_,ht⟩ := escaping_segment (physical C) (approximates C) C hn
  exact incomplete_of_terminal C he ht h

theorem complete_iff_exterior (C : MetricConnection g)
    (he : ∀ v : E3, R < ‖v‖ → H.form () v = g v) :
    Complete H ↔ ADM.CompleteTowardInfinity (chartMetric g) :=
  (complete_iff_filled C he).trans (Completeness.complete_iff_exterior C)

end ClosedEnd

end StationaryEnds.Completeness.Full
