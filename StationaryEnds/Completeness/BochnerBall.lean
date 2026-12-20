module

public import StationaryEnds.Completeness.CalabiSupport
public import StationaryEnds.Completeness.WeightedBochner

/-!
# Bochner estimate on complete metric balls

Use a smooth upper support for the squared distance at a positive
maximum of the weighted energy. This avoids any hypothesis on the
cut locus, including at the center.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}


theorem bochner_ball [ProperSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) (x : E3) (hp : 0 < a) {e : E3 → ℝ}
    (he : ∀ z, dist (Φ z) (Φ x) ≤ a → ContDiffAt ℝ ∞ e z)
    (hb : ∀ z, dist (Φ z) (Φ x) ≤ a → 2 / 3 * e z ^ 2 ≤ C.laplace e z)
    (hr : ∀ z, dist (Φ z) (Φ x) ≤ a → ∀ v, 0 ≤ C.ricci z v) :
    a ^ 2 * e x ≤ 54 := by
  by_cases hx : 0 < e x
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (le_of_not_gt hx)).trans (by norm_num)
  let d (z : E3) := dist (Φ z) (Φ x)
  let K := Φ.symm '' closedBall (Φ x) a
  let P (z : E3) := (a ^ 2 - d z ^ 2) ^ 2 * e z
  have hk : IsCompact K := (isCompact_closedBall (Φ x) a).image Φ.symm.continuous
  have hmem (z : E3) : z ∈ K ↔ d z ≤ a := by
    simp [K,d,Homeomorph.image_eq_preimage_symm,mem_closedBall]
  have hdx : d x = 0 := dist_self _
  have hx' : x ∈ K := (hmem _).mpr (hdx.le.trans hp.le)
  have hc : ContinuousOn P K := by
    have hd : Continuous d := Φ.continuous.dist continuous_const
    exact ((continuous_const.sub (hd.pow 2)).pow 2).continuousOn.mul
      (fun z hz => (he z ((hmem _).mp hz)).continuousAt.continuousWithinAt)
  obtain ⟨y,hyk,hm⟩ := hk.exists_isMaxOn ⟨x,hx'⟩ hc
  have hy := (hmem _).mp hyk
  have hxy : a ^ 2 * (a ^ 2 * e x) ≤ P y := by
    have hx0 : P x = a ^ 2 * (a ^ 2 * e x) := by
      unfold P
      rw [hdx]
      ring
    exact hx0.ge.trans (hm hx')
  have hpy := lt_of_lt_of_le (by positivity) hxy
  have hey : 0 < e y := pos_of_mul_pos_right hpy (sq_nonneg _)
  have hyd : d y < a := by
    exact lt_of_le_of_ne hy fun hy' => by simp [P,hy'] at hpy
  obtain ⟨F,hF,hbound,heq,hg,hl⟩ := calabi h ha C x y (fun z hz => hr z (hz.trans hy))
  let H (z : E3) := a ^ 2 - F z
  have hh : ContDiff ℝ ∞ H := contDiff_const.sub hF
  have hh' : H y = a ^ 2 - d y ^ 2 := congrArg (a ^ 2 - ·) heq
  have hhp : 0 < H y := by
    rw [hh']
    nlinarith [show 0 ≤ d y from dist_nonneg]
  have hhm : IsLocalMax (H^2 * e) y := by
    filter_upwards [hh.continuous.continuousAt.eventually (lt_mem_nhds hhp),
      (he y hy).continuousAt.eventually (lt_mem_nhds hey)] with z hz hz'
    change 0 < H z at hz
    have hdom : H z ≤ a ^ 2 - d z ^ 2 := sub_le_sub_left (hbound z) _
    have hzk : z ∈ K := (hmem _).mpr (by nlinarith)
    change H z ^ 2 * e z ≤ H y ^ 2 * e y
    rw [hh']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hdom 2)
      (le_of_lt hz')).trans (hm hzk)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  apply hxy.trans
  rw [mul_comm (a^2),show P y = H y ^ 2 * e y from by simp [P,hh']]
  refine weighted_bochner C hh.contDiffAt (he y hy) hhp hhm hey (hb y hy) ?_ ?_ ?_
  · rw [hh']
    exact sub_le_self _ (sq_nonneg _)
  · unfold H
    rw [const_sub_laplace C hF]
    linarith
  · unfold H
    rw [const_sub_gradientSq C hF,hg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy 2) (by norm_num)

end StationaryEnds.Completeness
