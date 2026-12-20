module

public import StationaryEnds.RiemannianAppendix.CalibrationMinimum

/-!
# Local minimization at fixed lift increment

A change in the interior of either arm preserves the displacement
constraint if it preserves the chosen lift increment. On sufficiently
short subarcs this follows from the covering property of the circle.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {P : Type*} [MetricSpace P] {F : C(P,Circle)} {M T L δ d e : ℝ}
  {p q : ℝ → P} {u v : ℝ → ℝ} {φ : P → ℝ}

structure MinArc (F : C(P,Circle)) (d : ℝ) (p : ℝ → P) (u : ℝ → ℝ) : Prop
    extends Arc F d p u where
  least : ∀ ⦃d'⦄, Way F (p 0) (p 1) d' (u 1-u 0) → d ≤ d'

theorem minimizing.left (h : minimizing F φ d e p q u v) (a : Fork F d e p q u v) :
    MinArc F d p u := by
  refine ⟨a.left,?_⟩
  intro d' h'
  have hw : Way F (p 0) (q 1) e (v 1-v 0) := a.joint.symm ▸ a.right.way
  have he := h h' hw rfl
  nlinarith [h'.1,a.left.nonneg]

theorem minimizing.right (h : minimizing F φ d e p q u v) (a : Fork F d e p q u v) :
    MinArc F e q v := by
  refine ⟨a.right,?_⟩
  intro e' h'
  rw [← a.joint] at h'
  have he := h a.left.way h' rfl
  nlinarith [h'.1,a.right.nonneg]

theorem MinArc.segment (H : MinArc F d p u) {a b d' : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (h : Way F (p a) (p b) d' (u b-u a)) : d * (b-a) ≤ d' := by
  have hw := ((H.part_way le_rfl ha (hab.trans hb)).trans h).trans
    (H.part_way (ha.trans hab) hb le_rfl)
  rw [show u a-u 0 + (u b-u a) + (u 1-u b) = u 1-u 0 by ring] at hw
  linarith [H.least hw]

theorem lift_rise_unique {x y : P} {d' r r' : ℝ} (h : Way F x y d r)
    (h' : Way F x y d' r') (hr : |r| < 1/2) (hr' : |r'| < 1/2) : r = r' := by
  have he : ((r-r' : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_sub,h.endpoints,h'.endpoints,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  have ha : (k:ℝ) = r-r' := by simpa using hk
  have hlt : |k| < (1:ℤ) := by
    have hlt : |(k:ℝ)| < 1 := by
      rw [ha]
      linarith [abs_sub r r']
    exact_mod_cast hlt
  have hz : k = 0 := by have := abs_lt.mp hlt; omega
  rw [hz,Int.cast_zero] at ha
  linarith

theorem MinArc.short (H : MinArc F d p u) (h : Tight F M) (hM : 0 < M)
    (hg : HasMinimizers P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : M * (d * (b-a)) < 1/2) :
    dist (p b) (p a) = d * (b-a) := by
  rw [dist_comm]
  have he := H.speed b ⟨ha.trans hab,hb⟩ a ⟨ha,hab.trans hb⟩
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)] at he
  obtain ⟨r,hr⟩ := hg.way F (p a) (p b)
  have hw := H.part_way ha hab hb
  have he' := lift_rise_unique hr hw
    (((h hr).trans (mul_le_mul_of_nonneg_left he hM.le)).trans_lt hs) ((h hw).trans_lt hs)
  rw [he'] at hr
  exact le_antisymm he (H.segment ha hab hb hr)

theorem MinArc.local_unit (H : MinArc F d p u) (h : Tight F M) (hM : 0 < M)
    (hg : HasMinimizers P) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ Icc (0:ℝ) d, ∀ b ∈ Icc (0:ℝ) d, dist a b < ε →
      dist (p (a/d)) (p (b/d)) = dist a b := by
  refine ⟨1/2/M,by positivity,?_⟩
  have he (a b : ℝ) (ha : a ∈ Icc 0 d) (hb : b ∈ Icc 0 d)
      (hab : a ≤ b) (hs : dist a b < 1/2/M) :
      dist (p (b/d)) (p (a/d)) = dist a b := by
    have hk : d * (b/d - a/d) = b-a := by field_simp
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)] at hs ⊢
    exact (H.short h hM hg (div_nonneg ha.1 hd.le) (by gcongr)
      ((div_le_one hd).mpr hb.2) (by rw [hk,mul_comm]; exact (lt_div_iff₀ hM).mp hs)).trans hk
  intro a ha b hb hs
  rcases le_total a b with hab | hba
  · rw [dist_comm (p _)]
    exact he _ _ ha hb hab hs
  rw [dist_comm a] at hs ⊢
  exact he _ _ hb ha hba hs

end StationaryEnds.RiemannianAppendix.Cut.Calibration
