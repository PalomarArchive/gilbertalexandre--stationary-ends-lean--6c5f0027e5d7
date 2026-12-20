module

public import StationaryEnds.Completeness.AtlasGrowth

/-!
# The radial lower bound for conformal length

A truncated logarithm of distance to the core is constant near the
core, and its increments on every other small chart patch are bounded
by conformal length. It is therefore a proper Lipschitz function for
the collapsed conformal distance, without differentiating distance at
the cut locus.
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

def truncated (r : ℝ) := max (log r - log 3) 0

lemma truncated_zero {r : ℝ} (hr : 0 < r) (h : r ≤ 3) : truncated r = 0 :=
  max_eq_right (sub_nonpos.mpr (Real.log_le_log hr h))

lemma truncated_le {r s t : ℝ} (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    truncated s - truncated t ≤ |s-t|/r := by
  have h₀ : 0 ≤ |s-t|/r := div_nonneg (abs_nonneg _) hr.le
  rw [truncated,truncated,sub_le_iff_le_add,max_le_iff]
  refine ⟨?_,add_nonneg h₀ (le_max_right _ _)⟩
  refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
  rw [← sub_le_iff_le_add,sub_sub_sub_cancel_right]
  have hs' := hr.trans_le hs
  have ht' := hr.trans_le ht
  rw [← Real.log_div hs'.ne' ht'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hs' ht')).trans ?_
  rw [show s/t-1 = (s-t)/t by field_simp]
  exact (div_le_div_of_nonneg_right (le_abs_self _) ht'.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hr ht)

lemma truncated_abs {r s t : ℝ} (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    |truncated s - truncated t| ≤ |s-t|/r :=
  abs_sub_le_iff.mpr ⟨truncated_le hr hs ht,by rw [abs_sub_comm]; exact truncated_le hr ht hs⟩

variable [T2Space X] [PreconnectedSpace X] {M : ℝ}

def height (G : Riemannian A) (D : Core A) (M : ℝ) (x : X) :=
  exp (-(2*M))/4 * truncated (1 + G.distance D x D.center)

omit [T2Space X] in
lemma height_zero (G : Riemannian A) (D : Core A) (M : ℝ) (x : X)
    (hx : G.distance D x D.center ≤ 2) : height G D M x = 0 := by
  have hu : 0 < 1+G.distance D x D.center := add_pos_of_pos_of_nonneg one_pos (G.nonneg _ _ _)
  rw [height,truncated_zero hu (by linarith),mul_zero]

lemma Growth.height_far (h : Growth G D L M) (hl : SmoothScalar A L) (hp : |p| ≤ 2)
    {r : ℝ} (hr : 0 < r) (ha : Arc A i a b q u)
    (hm : ∀ t ∈ Icc a b, 1 ≤ G.distance D (A.patch i (q t)) D.center ∧
      1 + G.distance D (A.patch i (q t)) D.center ∈ Icc r (4*r)) :
    |height G D M (A.patch i (q a)) - height G D M (A.patch i (q b))| ≤
      (scale G hl p).length i a b q u := by
  let k := exp (-(2*M))
  have hk : 0 < k := exp_pos _
  obtain ⟨h₁,_⟩ := (hm a (left_mem_Icc.mpr ha.ordered)).2
  obtain ⟨h₃,_⟩ := (hm b (right_mem_Icc.mpr ha.ordered)).2
  have he := truncated_abs hr h₁ h₃
  rw [add_sub_add_left_eq_sub] at he
  have hh := he.trans (div_le_div_of_nonneg_right
    ((G.abs_sub_le _ _ _ _).trans (G.length_upper D ha)) hr.le)
  have hl' : k/(4*r) * G.length i a b q u ≤ (scale G hl p).length i a b q u := by
    rw [Riemannian.length,Riemannian.length,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ha.ordered
      ((ha.integrable G).const_mul _) (ha.integrable (scale G hl p)) fun t ht => ?_
    rw [scaled_speed]
    have h' := hm t ht
    refine mul_le_mul_of_nonneg_right ?_ (speed_nonneg _ _ _ _)
    exact (div_le_div_of_nonneg_left hk.le (by linarith [h'.1]) h'.2.2).trans
      (h.exp_lower hp _ h'.1)
  rw [height,height,← mul_sub,abs_mul,abs_of_pos (show 0 < exp (-(2*M))/4 by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [show exp (-(2*M))/4 * (G.length i a b q u / r) = k/(4*r) * G.length i a b q u by
    unfold k; ring]
  exact hl'

lemma Growth.height_bound (h : Growth G D L M) (hl : SmoothScalar A L) (hp : |p| ≤ 2)
    (x y : X) :
    |height G D M x - height G D M y| ≤ (scale G hl p).distance D x y := by
  have hk (x : X) (hx : x ∈ D.carrier) : height G D M x = 0 :=
    height_zero _ _ _ _ (by rw [G.core_distance hx D.contains]; norm_num)
  refine Riemannian.le_distance (fun _ ht => ht.absolute
    (fun _ hx _ hy => (hk _ hx).trans (hk _ hy).symm) ?_)
  intro z
  let d := fun x => G.distance D x D.center
  have hc : Continuous d := continuous_distance _ _ _
  by_cases hz : d z < 2
  · refine ⟨_,hc.continuousAt.eventually (gt_mem_nhds hz),?_⟩
    intro i s t q u ha hm
    have h₁ : d (A.patch i (q s)) < 2 := hm (left_mem_Icc.mpr ha.ordered)
    have h₂ : d (A.patch i (q t)) < 2 := hm (right_mem_Icc.mpr ha.ordered)
    rw [height_zero G D M _ h₁.le,height_zero G D M _ h₂.le,sub_self,abs_zero]
    exact (scale G hl p).length_nonneg ha.ordered
  let r := (1+d z)/2
  have hr : 0 < r := by unfold r; linarith
  have hw : ∀ᶠ y in 𝓝 z, 1 ≤ d y ∧ 1 + d y ∈ Icc r (4*r) := by
    have hh : Continuous (fun y => 1 + d y) := continuous_const.add hc
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 1 < d z by linarith)),
      hh.continuousAt (Icc_mem_nhds (show r < 1+d z by unfold r; linarith)
        (show 1+d z < 4*r by unfold r; linarith))] with y hy hy'
    exact ⟨le_of_lt hy,hy'⟩
  exact ⟨_,hw,fun ha hm => h.height_far hl hp hr ha (fun _ ht => hm ht)⟩

variable [LocallyCompactSpace X]

theorem Growth.complete_scale [ProperSpace (Point G D)] (h : Growth G D L M)
    (hl : SmoothScalar A L) (hp : |p| ≤ 2) :
    Complete (scale G hl p) := by
  let H := scale G hl p
  let k := exp (-(2*M))/4
  have hk : 0 < k := by unfold k; positivity
  have he : height G D M D.center = 0 := height_zero _ _ _ _ (by simp)
  have hb (P : Point H D) (R : ℝ) (hR : dist P (base H D) ≤ R) :
      dist (project G D P.val) (base G D) ≤ exp (R/k + log 3) := by
    rw [← project_core G D.contains,dist_project]
    have hh := h.height_bound hl hp P.val D.center
    rw [he,sub_zero] at hh
    have ht := (le_abs_self _).trans (hh.trans hR)
    unfold height at ht
    let d := G.distance D P.val D.center
    have h₀ : 0 ≤ d := G.nonneg _ _ _
    have h₁ : log (1+d)-log 3 ≤ R/k :=
      (le_max_left _ _).trans ((le_div_iff₀ hk).mpr ((mul_comm _ _).le.trans ht))
    have h₂ := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h₁)
    rw [Real.exp_log (show 0 < 1+d by linarith)] at h₂
    exact (le_add_of_nonneg_left one_pos.le).trans h₂
  apply (complete_iff_proper _ D).mpr
  refine ⟨fun P r => ?_⟩
  let R := r + dist P (base H D)
  have hc := compact_preimage (isCompact_closedBall (base G D) (exp (R/k+log 3)))
  refine (hc.image (continuous_project H D)).of_isClosed_subset isClosed_closedBall ?_
  intro Q hQ
  have hu := (dist_triangle Q P (base H D)).trans
    (add_le_add_left (mem_closedBall.mp hQ) _)
  exact ⟨Q.val,hb Q R hu,project_val Q⟩

theorem VacuumTail.complete_scale (h : VacuumTail G D L) (hp : |p| ≤ 2) (hc : Complete G) :
    Complete (scale G h.control.smooth p) := by
  have := proper_of_complete D hc
  obtain ⟨_,hh⟩ := h.growth
  exact hh.complete_scale h.control.smooth hp

theorem VacuumTail.iff_scale (h : VacuumTail G D L) (hp : |p| < 2) :
    Complete (scale G h.control.smooth p) ↔ Complete G :=
  ⟨h.control.subcritical hp,h.complete_scale hp.le⟩

end StationaryEnds.Completeness.Full
