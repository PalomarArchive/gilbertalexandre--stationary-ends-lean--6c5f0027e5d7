module

public import StationaryEnds.Completeness.AtlasCalabi
public import StationaryEnds.Completeness.WeightedBochner

/-!
# A Bochner estimate on the uncollapsed region

Maximize the actual Ernst energy times the squared cutoff on a compact
metric ball. The maximum point has a smooth local upper support for the
squared distance. In the associated coordinates the local Ernst energy
is a smooth supersolution, giving the same constant as in a single
global chart.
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

variable [T2Space X] [PreconnectedSpace X] {N : X → ℝ} {P Q : Point G D}

def weighted (P : Point G D) (a : ℝ) (Q : Point G D) :=
  (a ^ 2 - dist Q P ^ 2) ^ 2 * energy G Q.val

lemma vacuum_maximum (h : VacuumTail G D N) (hp : Q ≠ base G D)
    (ha : dist Q P < a) (hc : UpperSupport D P Q) (he : 0 < energy G Q.val)
    (hm : IsMaxOn (weighted P a) (closedBall P a) Q) :
    weighted P a Q ≤ 54 * a ^ 2 := by
  obtain ⟨F,g,C,v,U,hv,hQ,hU,hbound,heq,hg,hl⟩ := hc
  have hn : F v ∉ D.carrier := by rw [hQ]; exact (outside_iff _).mpr hp
  obtain ⟨V,W,_,hs,hE⟩ := h.energy_near C hv hn
  let e := C.ernstEnergy V W
  have h' := hs.self_of_nhds
  have h₁ : ContDiffAt ℝ ∞ e v := C.ernstEnergy_smooth h'.norm h'.potential h'.lapse
  have h₂ : e v = energy G Q.val :=
    hE.self_of_nhds.symm.trans (congrArg _ hQ)
  have h₃ : 0 < e v := h₂.symm ▸ he
  let H := fun z => a^2 - U z
  have hh : ContDiff ℝ ∞ H := contDiff_const.sub hU
  have hh' : H v = a^2 - dist Q P ^ 2 := congrArg (a^2 - ·) heq
  have hhp : 0 < H v := by
    rw [hh']
    nlinarith [show 0 ≤ dist Q P from dist_nonneg]
  have hw : weighted P a Q = H v^2 * e v := by rw [hh',h₂]; rfl
  have hlm : IsLocalMax (H^2 * e) v := by
    have ht := hv.chart.continuous.eventually
      ((continuous_project G D).continuousAt.eventually
        (eventually_ne_nhds (show project G D (F v) ≠ base G D by rwa [hQ,project_val])))
    filter_upwards [hh.continuous.continuousAt.eventually (lt_mem_nhds hhp),
      h₁.continuousAt.eventually (lt_mem_nhds h₃),hbound,hE,ht] with z hz hz' hu he' ht'
    change 0 < H z at hz
    have hdom : H z ≤ a^2 - dist (project G D (F z)) P ^ 2 := sub_le_sub_left hu _
    have hzk : project G D (F z) ∈ closedBall P a := by
      rw [mem_closedBall]
      nlinarith [show 0 ≤ dist (project G D (F z)) P from dist_nonneg,
        show 0 ≤ dist Q P from dist_nonneg]
    have hval : (project G D (F z)).val = F z := by
      refine project_outside G ?_
      exact fun h => ht' (project_core G h)
    have hval' : e z = energy G (project G D (F z)).val := by rw [hval]; exact he'.symm
    change H z^2 * e z ≤ H v^2 * e v
    rw [← hw]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hdom 2) (le_of_lt hz')).trans ?_
    rw [hval']
    exact hm hzk
  rw [hw]
  refine weighted_bochner C hh.contDiffAt h₁ hhp hlm h₃ (C.bochner hs) ?_ ?_ ?_
  · rw [hh']
    exact sub_le_self _ (sq_nonneg _)
  · unfold H
    rw [const_sub_laplace C hU]
    linarith
  · unfold H
    rw [const_sub_gradientSq C hU,hg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ha.le 2) (by norm_num)

theorem VacuumTail.ball_bound [ProperSpace (Point G D)] (h : VacuumTail G D N)
    (ha : 0 < a) (hd : a < dist (base G D) P) :
    a^2 * energy G P.val ≤ 54 := by
  by_cases he : 0 < energy G P.val
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (le_of_not_gt he)).trans (by norm_num)
  have hk := isCompact_closedBall P a
  have hn (Q : Point G D) (hQ : Q ∈ closedBall P a) : Q ≠ base G D :=
    fun he => (mem_closedBall.mp hQ).not_gt (he ▸ hd)
  have hc : ContinuousOn (weighted P a) (closedBall P a) := by
    have hh : Continuous (fun Q => dist Q P) := continuous_id.dist continuous_const
    refine ((continuous_const.sub (hh.pow 2)).pow 2).continuousOn.mul ?_
    intro Q hQ
    exact ((h.energy_continuous ((outside_iff Q).mpr (hn Q hQ))).comp
      (continuous_val (hn Q hQ))).continuousWithinAt
  have hp := mem_closedBall_self (x := P) ha.le
  obtain ⟨Q,hQ,hm⟩ := hk.exists_isMaxOn ⟨P,hp⟩ hc
  have h₁ : a ^ 2 * (a ^ 2 * energy G P.val) ≤ weighted P a Q := by
    have he : weighted P a P = a ^ 2 * (a ^ 2 * energy G P.val) := by
      simp only [weighted,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
      ring
    exact he.ge.trans (hm hp)
  have h₂ := lt_of_lt_of_le (by positivity) h₁
  have he' : 0 < energy G Q.val := pos_of_mul_pos_right h₂ (sq_nonneg _)
  have h₃ : dist Q P < a := by
    refine lt_of_le_of_ne (mem_closedBall.mp hQ) fun ht => ?_
    simp [weighted,ht] at h₂
  have hu := upper_support h.control (h₃.trans hd)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  rw [mul_comm (a^2) 54]
  exact h₁.trans (vacuum_maximum h (hn _ hQ) h₃ hu he' hm)

theorem VacuumTail.decay [ProperSpace (Point G D)] (h : VacuumTail G D N)
    (P : Point G D) (hp : P ≠ base G D) :
    dist P (base G D) ^ 2 * energy G P.val ≤ 216 := by
  have hd := dist_pos.mpr hp
  have hu := h.ball_bound (P := P) (half_pos hd) (by rw [dist_comm (base G D)]; exact half_lt_self hd)
  linarith

end StationaryEnds.Completeness.Full
