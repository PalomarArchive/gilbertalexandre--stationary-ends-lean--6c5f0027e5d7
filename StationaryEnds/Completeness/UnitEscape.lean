module

public import StationaryEnds.Completeness.TheoremThreeA

/-!
# Testing completeness with unit-speed escapes

A finite escaping unit-speed smooth curve suffices to detect failure
of completeness. Every incomplete space has such an escape, obtained
from the minimizing arc on the quotient by a compact core.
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

variable {d : ℝ → X}

def UnitSpeed (G : Riemannian A) (d : ℝ → X) (i : I) (t : ℝ) :=
  let q := (A.patch i).symm ∘ d
  d t ∈ (A.patch i).target ∧ ContDiffAt ℝ ∞ q t ∧
    G.form i (q t) (deriv q t) (deriv q t) = 1

def NoUnitEscape (G : Riemannian A) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ d : ℝ → X, Tendsto d (𝓝[>] 0) (cocompact X) →
    (∀ t ∈ Ioo (0:ℝ) b, ∃ i, ∀ᶠ s in 𝓝 t, UnitSpeed G d i s) → False

lemma unit_speed_bound (D : Core A)
    (hst : s ≤ t) (hi : ∀ r ∈ Icc s t, UnitSpeed G d i r) :
    G.distance D (d s) (d t) ≤ t-s := by
  let q := (A.patch i).symm ∘ d
  have hq (r : ℝ) (hr : r ∈ Icc s t) : ContDiffAt ℝ ∞ q r := (hi _ hr).2.1
  have ha : Arc A i s t q (deriv q) := by
    refine ⟨hst,⟨fun r hr => ((hq _ hr).differentiableAt (by simp)).hasDerivAt,?_⟩,
      fun r hr => (A.patch i).map_target (hi _ hr).1⟩
    intro r hr
    exact (((hq _ hr).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y := (1:ℝ)))).continuousWithinAt
  have he : EqOn (speed (G.form i) q (deriv q)) (fun _ => (1:ℝ)) (uIcc s t) := by
    rw [uIcc_of_le hst]
    intro r hr
    exact (congrArg Real.sqrt (hi _ hr).2.2).trans Real.sqrt_one
  have hm (r : ℝ) (hr : r ∈ Icc s t) : A.patch i (q r) = d r :=
    (A.patch i).right_inv (hi _ hr).1
  have hl := Riemannian.length_upper (G := G) D ha
  rwa [hm _ (left_mem_Icc.mpr hst),hm _ (right_mem_Icc.mpr hst),
    Riemannian.length,intervalIntegral.integral_congr he,intervalIntegral.integral_const,
    smul_eq_mul,mul_one] at hl

variable [T2Space X] [PreconnectedSpace X] [LocallyCompactSpace X]

theorem no_unit_escape_iff (G : Riemannian A) (D : Core A) :
    NoUnitEscape G ↔ Complete G := by
  constructor
  · intro h
    apply (complete_iff_proper G D).mpr
    by_contra hn
    obtain ⟨b,γ,hb,hγ,h₀,hesc⟩ := incomplete_arc (intermediate G D) (base G D) hn
    refine h b hb (fun t => (γ t).val) (val_cocompact.comp hesc) ?_
    intro t ht
    have hs := half_lt_self ht.1
    have hh := hγ.mono (show Icc (t/2) b ⊆ Ioc 0 b from fun _ hu =>
      ⟨(half_pos ht.1).trans_le hu.1,hu.2⟩)
    obtain ⟨i,q,u,hq,hu,_,he⟩ := hh.local_model (hs.trans ht.2) ⟨hs.le,ht.2.le⟩
      (h₀ _ (Ioo_subset_Ioc_self ht))
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs ht.2)] at he
    have hq' : (A.patch i).symm ∘ (fun t => (γ t).val) =ᶠ[𝓝 t] q := by
      filter_upwards [he] with s hs'
      rw [Function.comp_apply,← hs'.2.1,(A.patch i).left_inv hs'.1]
    refine ⟨i,?_⟩
    filter_upwards [he,hq'.eventually_nhds] with s hs' he'
    have hi : (γ s).val ∈ (A.patch i).target := by
      rw [← hs'.2.1]
      exact (A.patch i).map_source hs'.1
    have hf : (A.patch i).symm ∘ (fun t => (γ t).val) =ᶠ[𝓝 s] q := he'
    refine ⟨hi,hq.contDiffAt.congr_of_eventuallyEq hf,?_⟩
    rw [hf.self_of_nhds,hf.deriv_eq,(hu s).deriv]
    exact hs'.2.2
  intro hc b hb d he hm
  have := proper_of_complete D hc
  have ht : b/2 ∈ Ioo (0:ℝ) b := ⟨half_pos hb,half_lt_self hb⟩
  have hle (t : ℝ) (ht' : t ∈ Ioo (0:ℝ) (b/2)) :
      dist (project G D (d t)) (project G D (d (b/2))) ≤ 1 * (b/2-t) := by
    refine segment_bound (f := project G D ∘ d) ?_ ⟨ht'.1,ht'.2.trans ht.2⟩ ht ht'.2.le
    intro r hr
    obtain ⟨i,hi⟩ := hm r hr
    refine ⟨_,hi,fun u v _ _ huv hs => ?_⟩
    rw [Function.comp_apply,Function.comp_apply,dist_project,one_mul]
    exact unit_speed_bound D huv (i := i) (fun _ hw => hs hw)
  have hk := compact_preimage (isCompact_closedBall (project G D (d (b/2))) (b/2))
  obtain ⟨t,ht',hh⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.1)).and
    (he.eventually (eventually_mem_set.mpr hk.compl_mem_cocompact))).exists
  exact hh (mem_closedBall.mpr ((hle t ht').trans (by linarith [ht'.1])))

end StationaryEnds.Completeness.Full
