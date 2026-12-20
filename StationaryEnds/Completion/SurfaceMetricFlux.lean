module

public import StationaryEnds.Completion.SurfaceMetricDefects
public import StationaryEnds.Completion.SurfaceMetricRadial

/-!
# A locally positive metric residual

Decreasing the flux of the regularized logarithm offsets both
bounded error terms. The limiting residual is nonnegative and
uniformly positive in a neighborhood of the diagonal.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g}
  {f ρ : E3 → ℝ} {V : ℝ → ℝ} {x y : E3} {L B : ℝ} {N : E3 → E3}

theorem Joint.tame {a : PairSpace → ℝ} (h : Joint S a) (G : Bounded S N L) :
    Tame S N (fun _ x y => a (x,y)) :=
  G.tame fun t _ x hx y hy =>
    ((h x hx y hy).comp (f := Prod.snd) (t,x,y) contDiffAt_snd).of_le (by simp)

def tailTerm (C : MetricConnection g) (f : E3 → ℝ) (V : ℝ → ℝ) (p : PairSpace) :=
  4 * deriv (deriv V) (spanSq g p.1 p.2) * (spanSq g p.1 p.2-radialSquare C f p.1 p.2) +
  2 * deriv V (spanSq g p.1 p.2) * (2-radialTrace C f p.1 p.2)

theorem MetricLevel.tail_joint (G : MetricLevel C f S) (hV : ContDiff ℝ ∞ V) :
    Joint S (tailTerm C f V) := by
  intro x hx y hy
  have hd := (span_short C S).smooth x hx y hy
  have hu := ((deriv_smooth (deriv_smooth hV)).of_le (by simp :
    (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hd
  have hw := ((deriv_smooth hV).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ hd
  exact ((contDiffAt_const.mul hu).mul (hd.sub (G.square_joint x hx y hy))).add
    ((contDiffAt_const.mul hw).mul (contDiffAt_const.sub (G.trace_short.smooth x hx y hy)))

theorem MetricLevel.defect_tame (G : MetricLevel C f S) (hV : ContDiff ℝ ∞ V) :
    Tame S (normal f) (metricDefect C f V) := by
  obtain ⟨L,H⟩ := G.bounds
  exact ((G.trace_short.divide C H.toEmbedded).sub
    ((Tame.const _ _ 2).mul (G.square_fourth.divide C H.toEmbedded))).sub ((G.tail_joint hV).tame H)

theorem MetricLevel.defect_swap (G : MetricLevel C f S) (hV : ContDiff ℝ ∞ V) :
    Tame S (normal f) (fun t x y => metricDefect C f V t y x) := by
  obtain ⟨L,H⟩ := G.bounds
  have ht : Tame S (normal f) (fun t x y => radialTrace C f y x / (spanSq g y x+t)) := by
    simpa only [Prod.swap_prod_mk,spanSq_swap g] using G.trace_short.flip.divide C H.toEmbedded
  have hs : Tame S (normal f) (fun t x y => radialSquare C f y x / (spanSq g y x+t)^2) := by
    simpa only [Prod.swap_prod_mk,spanSq_swap g] using G.square_fourth.flip.divide C H.toEmbedded
  exact (ht.sub ((Tame.const _ _ 2).mul hs)).sub ((G.tail_joint hV).flip.tame H)

theorem Fourth.vanish {a : PairSpace → ℝ} (h : Fourth S a) (hx : x ∈ S) :
    a (x,x) = 0 := by
  induction h with
  | mul h _ => simp only [h.vanish x hx,zero_mul]
  | sub _ _ h k => simp only [h,k,sub_zero]
  | div _ _ h => simp only [h,zero_div]
  | sum _ h => exact Finset.sum_eq_zero fun i _ => h i

def metricKernel (C : MetricConnection g) (f : E3 → ℝ) (B : ℝ) :=
  metricDefect C f (adjust (16*B))

theorem MetricLevel.defect_formula (G : MetricLevel C f S) (hx : x ∈ S) (hy : y ∈ S)
    (B : ℝ) :
    let s := spanSq g x y
    let u := radialTrace C f x y / s
    let v := radialSquare C f x y / s^2
    metricKernel C f B 0 x y =
      cap (16*B) s * (u-2*v) - 2 * deriv (cap (16*B)) s * (1-s*v) := by
  have ht : spanSq g x y * (radialTrace C f x y / spanSq g x y) = radialTrace C f x y := by
    rcases eq_or_ne x y with h|h
    · subst y
      have h' : radialTrace C f x x = 0 := G.trace_short.vanish x hx
      rw [h',zero_div,mul_zero]
    exact mul_div_cancel₀ _ (spanSq_pos C h).ne'
  have hs : spanSq g x y ^ 2 * (radialSquare C f x y / spanSq g x y ^ 2) =
      radialSquare C f x y := by
    rcases eq_or_ne x y with h|h
    · subst y
      have h' : radialSquare C f x x = 0 := G.square_fourth.vanish hx
      rw [h',zero_div,mul_zero]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (spanSq_pos C h).ne')
  simp only [metricKernel,metricDefect,add_zero]
  rw [cap_adjust_deriv,cap_adjust]
  linear_combination -2 * deriv (adjust (16*B)) (spanSq g x y) * ht -
    4 * deriv (deriv (adjust (16*B))) (spanSq g x y) * hs

theorem weighted_cap_lower {s u v : ℝ} (hb : 1 ≤ B) (hs : 0 ≤ s)
    (hu : |u| ≤ B) (hv : |v| ≤ B) :
    cap (16*B) s ≤ cap (16*B) s * (u-2*v) - 2 * deriv (cap (16*B)) s * (1-s*v) := by
  have hb' : 0 < B := one_pos.trans_le hb
  have hd := cap_deriv (show 0 < 16*B by positivity) hs
  have hp := cap_nonneg (16*B) s
  by_cases he : 2 < 4*(16*B)*s
  · rw [cap_vanish he,cap_zero he.le]
    ring_nf
    exact le_rfl
  have hw : 1/2 ≤ 1-s*v := by
    nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self v).trans hv) hs]
  have hh : 2 * deriv (cap (16*B)) s * (1-s*v) ≤ -(16*B)*cap (16*B) s := by
    calc
      _ ≤ 2 * (-(16*B)*cap (16*B) s) * (1-s*v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by linarith)
      _ ≤ 2 * (-(16*B)*cap (16*B) s) * (1/2) :=
        mul_le_mul_of_nonpos_left hw (by nlinarith [mul_nonneg hb'.le hp])
      _ = _ := by ring
  have hk : 1 ≤ (u-2*v) + 16*B := by linarith [neg_le_abs u,le_abs_self v]
  linarith only [mul_le_mul_of_nonneg_left hk hp,hh]

structure FluxBound (S : Set E3) (C : MetricConnection g) (f : E3 → ℝ) (B : ℝ) : Prop where
  level : MetricLevel C f S
  large : 1 ≤ B
  lower : ∀ x ∈ S, ∀ y ∈ S, cap (16*B) (spanSq g x y) ≤ metricKernel C f B 0 x y

theorem MetricLevel.flux (G : MetricLevel C f S) : ∃ B, FluxBound S C f B := by
  obtain ⟨A,_,a⟩ := (G.trace_short.divide C G.toEmbedded).size
  obtain ⟨D,_,d⟩ := (G.square_fourth.divide C G.toEmbedded).size
  let B := max 1 (max A D)
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨B,G,hb,fun x hx y hy => ?_⟩
  rw [G.defect_formula hx hy B]
  refine weighted_cap_lower hb (spanSq_nn C x y) ?_ ?_
  · simpa only [add_zero] using (a 0 ⟨le_rfl,zero_le_one⟩ x hx y hy).trans
      (show A ≤ B from (le_max_left _ _).trans (le_max_right _ _))
  · simpa only [add_zero] using (d 0 ⟨le_rfl,zero_le_one⟩ x hx y hy).trans
      (show D ≤ B from (le_max_right _ _).trans (le_max_right _ _))

theorem FluxBound.nonneg (H : FluxBound S C f B) (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ metricKernel C f B 0 x y :=
  (cap_nonneg _ _).trans (H.lower x hx y hy)

theorem FluxBound.minor (H : FluxBound S C f B) :
    ∃ r > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r → 1/2 ≤ metricKernel C f B 0 x y := by
  obtain ⟨A,hA,h⟩ := (span_short C S).bounds H.level.compact
  have h0 : (1:ℝ)/2 < cap (16*B) 0 := by rw [cap_one (by simp)]; norm_num
  obtain ⟨δ,hδ,hc⟩ := Metric.eventually_nhds_iff.mp
    ((cap_smooth _).continuous.continuousAt.eventually (lt_mem_nhds h0))
  refine ⟨Real.sqrt (δ/A),by positivity,fun x hx y hy hxy =>
    (le_of_lt (hc (y := spanSq g x y) ?_)).trans (H.lower x hx y hy)⟩
  rw [dist_zero_right]
  exact (h x hx y hy).1.trans_lt ((lt_div_iff₀' hA).mp
    ((Real.lt_sqrt (norm_nonneg _)).mp hxy))

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
