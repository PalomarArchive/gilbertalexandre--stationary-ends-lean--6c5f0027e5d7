module

public import StationaryEnds.RiemannianAppendix.IntrinsicDistance

/-!
# Completeness toward infinity by the intrinsic length of curves

Take the infimum of the lengths of all continuously differentiable
connectors, and measure a continuous curve by finite sums of these
intrinsic distances. The parameter interval has an open end at zero.
No regularity of a general escaping curve beyond continuity is needed.
Each admissible connector must have integrable speed.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


open RiemannianAppendix RiemannianAppendix.Blowdown
open scoped ENNReal

def speed (g : E3 → Bil3) (q u : ℝ → E3) (t : ℝ) := √(g (q t) (u t) (u t))

def intrinsic (g : E3 → Bil3) (x y : E3) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (b : ℝ) (_ : a ≤ b) (q : ℝ → E3) (u : ℝ → E3) (_ : IndexForm.Admissible a b q u)
    (_ : q a = x) (_ : q b = y) (_ : IntervalIntegrable (speed g q u) volume a b),
    ENNReal.ofReal (∫ t in a..b, speed g q u t)

def Division (b : ℝ) (n : ℕ) (t : ℕ → ℝ) : Prop :=
  (∀ i ≤ n, t i ∈ Ioc 0 b) ∧ (∀ i < n, t i ≤ t (i+1))

def curveLength (g : E3 → Bil3) (q : ℝ → E3) (b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → ℝ) (_ : Division b n t),
    ∑ i ∈ Finset.range n, intrinsic g (q (t i)) (q (t (i+1)))

def Complete (g : E3 → Bil3) : Prop :=
  (∀ x y, intrinsic g x y < ⊤) ∧
    ∀ (b : ℝ), 0 < b → ∀ q : ℝ → E3, ContinuousOn q (Ioc 0 b) →
      Tendsto q (𝓝[>] 0) (cocompact E3) → curveLength g q b = ⊤

variable {g : E3 → Bil3} {q u : ℝ → E3} {a b : ℝ}

lemma speed_integrable (hg : Continuous g) (hab : a ≤ b)
    (hq : IndexForm.Admissible a b q u) :
    IntervalIntegrable (speed g q u) volume a b :=
  (Physical.speed_cont hg hq).intervalIntegrable_of_Icc hab

lemma speed_nonneg (g : E3 → Bil3) (q u : ℝ → E3) (t : ℝ) : 0 ≤ speed g q u t :=
  Real.sqrt_nonneg _

lemma intrinsic_le (hab : a ≤ b) (hq : IndexForm.Admissible a b q u)
    (hi : IntervalIntegrable (speed g q u) volume a b) :
    intrinsic g (q a) (q b) ≤ ENNReal.ofReal (∫ t in a..b, speed g q u t) := by
  unfold intrinsic
  exact iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le hab (iInf_le_of_le q
    (iInf_le_of_le u (iInf_le_of_le hq (iInf_le_of_le rfl (iInf_le_of_le rfl
      (iInf_le_of_le hi le_rfl))))))))

lemma intrinsic_finite (hg : Continuous g) (x y : E3) : intrinsic g x y < ⊤ := by
  let q := fun t : ℝ => x + t • (y-x)
  have hq : IndexForm.Admissible 0 1 q (fun _ => y-x) := by
    refine ⟨fun t _ => ?_,continuousOn_const⟩
    simpa [q] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have he := intrinsic_le zero_le_one hq (speed_integrable hg zero_le_one hq)
  have hx : q 0 = x := by simp [q]
  have hy : q 1 = y := by simp [q]
  rw [hx,hy] at he
  exact he.trans_lt ENNReal.ofReal_lt_top

lemma length_dominates (ha : a ∈ Ioc 0 b) :
    intrinsic g (q a) (q b) ≤ curveLength g q b := by
  let t : ℕ → ℝ := fun i => if i = 0 then a else b
  have hd : Division b 1 t := by
    constructor
    · intro i _
      dsimp [t]
      split
      · exact ha
      exact ⟨ha.1.trans_le ha.2,le_rfl⟩
    intro i hi
    have : i = 0 := by omega
    simpa [this,t] using ha.2
  refine le_iSup_of_le 1 (le_iSup_of_le t (le_iSup_of_le hd ?_))
  simp [t]

lemma Division.first_le_last {n : ℕ} {t : ℕ → ℝ} (ht : Division b n t) : t 0 ≤ t n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih ⟨fun i hi => ht.1 i (by omega),fun i hi => ht.2 i (by omega)⟩).trans
      (ht.2 n (by omega))

lemma length_sum_le {n : ℕ} {t : ℕ → ℝ} (ht : Division b n t)
    (hq : ∀ a ∈ Ioc 0 b, IndexForm.Admissible a b q u)
    (hi : ∀ a ∈ Ioc 0 b, IntervalIntegrable (speed g q u) volume a b) :
    (∑ i ∈ Finset.range n, intrinsic g (q (t i)) (q (t (i+1)))) ≤
      ENNReal.ofReal (∫ x in t 0..t n, speed g q u x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : Division b n t := ⟨fun i h => ht.1 i (by omega),fun i h => ht.2 i (by omega)⟩
    have ha := hd.1 0 (Nat.zero_le _)
    have hm := hd.1 n le_rfl
    have hb := ht.1 (n+1) le_rfl
    have hs := ht.2 n (by omega)
    have hc : IndexForm.Admissible (t n) (t (n+1)) q u := by
      have hsub : Icc (t n) (t (n+1)) ⊆ Icc (t n) b := Icc_subset_Icc le_rfl hb.2
      exact ⟨fun _ hx => (hq _ hm).1 _ (hsub hx),(hq _ hm).2.mono hsub⟩
    have hl := (hi _ ha).trans (hi _ hm).symm
    have hr := (hi _ hm).trans (hi _ hb).symm
    have hn (a c : ℝ) (h : a ≤ c) : 0 ≤ ∫ x in a..c, speed g q u x :=
      intervalIntegral.integral_nonneg h (fun x _ => speed_nonneg _ _ _ _)
    rw [Finset.sum_range_succ,← intervalIntegral.integral_add_adjacent_intervals hl hr,
      ENNReal.ofReal_add (hn _ _ hd.first_le_last) (hn _ _ hs)]
    exact add_le_add (ih hd) (intrinsic_le hs hc hr)

theorem finite_length {M : ℝ} (hq : ∀ a ∈ Ioc 0 b, IndexForm.Admissible a b q u)
    (hi : ∀ a ∈ Ioc 0 b, IntervalIntegrable (speed g q u) volume a b)
    (he : ∀ a ∈ Ioc 0 b, (∫ x in a..b, speed g q u x) ≤ M) :
    curveLength g q b < ⊤ := by
  refine lt_of_le_of_lt (b := ENNReal.ofReal M) ?_ ENNReal.ofReal_lt_top
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => ?_
  refine (length_sum_le ht hq hi).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₀ := ht.1 0 (Nat.zero_le _)
  have h₁ := ht.1 n le_rfl
  have hl := (hi _ h₀).trans (hi _ h₁).symm
  have hr := hi _ h₁
  refine le_trans ?_ (he _ h₀)
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg h₁.2 (fun x _ => speed_nonneg _ _ _ _))

lemma length_eq_top (h : ∀ M : ℝ, ∃ a ∈ Ioc 0 b,
    ENNReal.ofReal M ≤ intrinsic g (q a) (q b)) :
    curveLength g q b = ⊤ := by
  by_contra he
  obtain ⟨a,ha,hm⟩ := h ((curveLength g q b).toReal + 1)
  have hh := hm.trans (length_dominates ha)
  rw [ENNReal.ofReal_le_iff_le_toReal he] at hh
  linarith

lemma intrinsic_eq_dist {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {Φ : E3 ≃ₜ X} (h : Physical μ Φ g) (ha : LengthApprox Φ g) (x y : E3) :
    intrinsic g x y = ENNReal.ofReal (dist (Φ x) (Φ y)) := by
  refine le_antisymm ?_ ?_
  · have ht := intrinsic_finite h.smooth.continuous x y
    rw [ENNReal.le_ofReal_iff_toReal_le ht.ne dist_nonneg]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨p,v,hp,hx,hy,he⟩ := ha (Φ x) (Φ y) _ (lt_add_of_pos_right _ hε)
    have hf := intrinsic_le zero_le_one hp (speed_integrable h.smooth.continuous zero_le_one hp)
    rw [Φ.injective hx,Φ.injective hy] at hf
    exact (ENNReal.le_ofReal_iff_toReal_le ht.ne (add_nonneg dist_nonneg hε.le)).mp
      (hf.trans (ENNReal.ofReal_le_ofReal he.le))
  unfold intrinsic
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hab => le_iInf fun p =>
    le_iInf fun v => le_iInf fun hp => le_iInf fun hx => le_iInf fun hy => le_iInf fun _ => ?_
  rw [← hx,← hy,dist_comm]
  exact ENNReal.ofReal_le_ofReal (h.segment_length hab hp)

end StationaryEnds.Completeness
