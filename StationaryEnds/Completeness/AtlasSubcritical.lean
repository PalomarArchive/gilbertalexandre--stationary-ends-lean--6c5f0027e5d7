module

public import StationaryEnds.Completeness.ConformalSegment

/-!
# The subcritical implication with arbitrary end topology

If the original metric is incomplete, a finite escaping unit arc stays
off the collapsed core. The traced second variation on each compact
subarc controls the lapse weight by an integrable power. The same
continuous curve thus violates completeness of the conformal metric.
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

variable {D : Core A} {L : X → ℝ} {p : ℝ} {γ : ℝ → Point G D}

variable {η : ℝ → X} {f : ℝ → ℝ}

lemma curve_estimate (hf : ContinuousOn f (Ioc 0 b)) (hn : ∀ t, 0 ≤ f t)
    (h : ∀ s t, s ∈ Ioc 0 b → s ≤ t → t ≤ b →
      intrinsic G (η s) (η t) ≤ ENNReal.ofReal (∫ r in s..t, f r))
    {M : ℝ} (hm : ∀ s ∈ Ioc 0 b, (∫ r in s..b, f r) ≤ M) :
    curveLength G η b ≤ ENNReal.ofReal M := by
  have hi (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ b) :
      IntervalIntegrable f volume s t :=
    (hf.mono (show Icc s t ⊆ Ioc 0 b from fun _ hz => ⟨hs.trans_le hz.1,hz.2.trans ht⟩)).intervalIntegrable_of_Icc hst
  have hp (s t : ℝ) (hst : s ≤ t) : 0 ≤ ∫ r in s..t, f r :=
    intervalIntegral.integral_nonneg hst (fun t _ => hn t)
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => ?_
  have hj (n : ℕ) (hu : Division b n t) :
      (∑ i ∈ Finset.range n, intrinsic G (η (t i)) (η (t (i+1)))) ≤
        ENNReal.ofReal (∫ r in t 0..t n, f r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : Division b n t :=
        ⟨fun i hi => hu.1 i (by omega),fun i hi => hu.2 i (by omega)⟩
      have ha := hs.1 0 (Nat.zero_le _)
      have hh := hs.1 n le_rfl
      have hst := hu.2 n (Nat.lt_succ_self _)
      have hb := hu.1 (n+1) le_rfl
      have hl := hi _ _ ha.1 hs.first_le_last hh.2
      have hr := hi _ _ hh.1 hst hb.2
      rw [Finset.sum_range_succ,← intervalIntegral.integral_add_adjacent_intervals hl hr,
        ENNReal.ofReal_add (hp _ _ hs.first_le_last) (hp _ _ hst)]
      exact add_le_add (ih hs) (h _ _ hh hst hb.2)
  have hs := ht.1 0 (Nat.zero_le _)
  exact (hj n ht).trans (ENNReal.ofReal_le_ofReal
    ((intervalIntegral.integral_mono_interval le_rfl ht.first_le_last (ht.1 n le_rfl).2
      (Eventually.of_forall hn) (hi _ _ hs.1 hs.2 le_rfl)).trans (hm _ hs)))

variable [T2Space X] [PreconnectedSpace X]

theorem RicciTail.short (h : RicciTail G D L) (hp : |p| < 2) (hb : 0 < b)
    (hγ : UnitArc γ (Ioc 0 b)) (hn : ∀ t ∈ Ioc 0 b, γ t ≠ base G D) :
    curveLength (scale G h.smooth p) (fun t => (γ t).val) (b/2) < ⊤ := by
  let d := b/2
  let f := fun t => L (γ t).val
  have hs : Ioc 0 d ⊆ Ioc 0 b := Ioc_subset_Ioc_right (half_lt_self hb).le
  have hc : ContinuousOn f (Ioc 0 d) := fun t ht =>
    ((h.smooth.continuousAt (D.outside ((outside_iff _).mpr (hn _ (hs ht))))).comp
      (continuous_val (hn _ (hs ht)))).comp_continuousWithinAt ((hγ.mono hs).continuous _ ht)
  have hl (a : ℝ) (ha : a ∈ Ioc 0 d) : |f d - f a| ≤ log (d/a)/2 + 3 := by
    have hi : Icc (a/2) (2*d) ⊆ Ioc 0 b :=
      fun _ hx => ⟨(half_pos ha.1).trans_le hx.1,hx.2.trans_eq (mul_div_cancel₀ b two_ne_zero)⟩
    exact h.log_bound ha.1 ha.2 (hγ.mono hi) (fun _ ht => hn _ (hi ht))
  let M := 2*d*exp (3*|p| - p*f d)/(2-|p|)
  have hi : ContinuousOn (weight p f) (Ioc 0 d) :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul hc)
  refine lt_of_le_of_lt (curve_estimate (M := M) hi (fun _ => (exp_pos _).le) ?_ ?_)
    ENNReal.ofReal_lt_top
  · intro s t h₁ hst h₂
    have hl : Icc s t ⊆ Ioc 0 b :=
      fun _ hx => hs ⟨h₁.1.trans_le hx.1,hx.2.trans h₂⟩
    exact (hγ.mono hl).scaled hst (fun _ ht => hn _ (hl ht)) h.smooth p
  intro s h₁
  have hi : Icc s d ⊆ Ioc 0 d := fun _ hx => ⟨h₁.1.trans_le hx.1,hx.2⟩
  exact (subcritical_integral hp h₁.1 h₁.2 (hc.mono hi) (fun _ hx => hl _ (hi hx))).2

variable [LocallyCompactSpace X]

theorem RicciTail.subcritical (h : RicciTail G D L) (hp : |p| < 2)
    (hc : Complete (scale G h.smooth p)) : Complete G := by
  apply (complete_iff_proper G D).mpr
  by_contra hn
  obtain ⟨b,γ,hb,hγ,ho,ht⟩ := incomplete_arc (intermediate G D) (base G D) hn
  have hs : Ioc 0 (b/2) ⊆ Ioc 0 b := Ioc_subset_Ioc_right (half_lt_self hb).le
  have hh : ContinuousOn (fun t => (γ t).val) (Ioc 0 (b/2)) :=
    fun t ht => (continuous_val (ho _ (hs ht))).comp_continuousWithinAt ((hγ.mono hs).continuous t ht)
  exact (h.short hp hb hγ ho).ne (hc _ (half_pos hb) _ hh
    (fun _ ht => D.outside ((outside_iff _).mpr (ho _ (hs ht)))) (val_cocompact.comp ht))

end StationaryEnds.Completeness.Full
