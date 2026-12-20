module

public import StationaryEnds.Completion.FlatRicci
public import StationaryEnds.Completion.BernsteinMaximum

/-! # Comparison on closed exterior annuli

The weak maximum principle for the physical Laplacian follows from
the directional second derivative test. We apply it to both signs of
a solution with a nonnegative potential.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic Matrix
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {Q I : MetricField} {f g : Scalar} {x : R3}

theorem FlatChart.near_inverse (h : FlatChart Q) :
    ∀ᶠ y in ADM.infinity, Bernstein.Near (fun i j x => (Q x)⁻¹ i j) y := by
  have hc (i j : Fin 3) : ∀ᶠ y in ADM.infinity, |(Q y)⁻¹ i j - kd i j| ≤ 1/12 :=
    ((Metric.tendsto_nhds.mp (h.inverse_tends i j)) (1/12) (by norm_num)).mono
      fun _ hy => by simpa only [Real.dist_eq, kd,Matrix.one_apply] using hy.le
  exact eventually_all.mpr fun i => eventually_all.mpr (hc i)

theorem metricLapl_maximum (h : Bernstein.Near (fun i j x => I x i j) x)
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) :
    metricLapl Q I f x ≤ 0 := by
  simpa only [metricLapl,dd,hm.fderiv_eq_zero,zero_apply,mul_zero,
    Finset.sum_const_zero,sub_zero,opA] using h.maximum hf hm


private theorem dd_lin (a b : ℝ) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) :
    dd i (fun y => a * f y - b * g y) x = a * dd i f x - b * dd i g x := by
  simp only [dd,fderiv_fun_sub (hf.const_mul a) (hg.const_mul b),fderiv_const_mul hf,
    fderiv_const_mul hg,sub_apply,smul_apply,smul_eq_mul]

theorem metricLapl_linear (Q I : MetricField) (a b : ℝ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    metricLapl Q I (fun y => a * f y - b * g y) x =
      a * metricLapl Q I f x - b * metricLapl Q I g x := by
  have he (j : Fin 3) : dd j (fun y => a * f y - b * g y) =ᶠ[𝓝 x]
      fun y => a * dd j f y - b * dd j g y := by
    filter_upwards [Bernstein.eventually_diff hf,Bernstein.eventually_diff hg] with y hy hz
      using dd_lin a b hy hz j
  have hd (i j : Fin 3) : dd i (dd j (fun y => a * f y - b * g y)) x =
      a * dd i (dd j f) x - b * dd i (dd j g) x := by
    rw [Bernstein.dd_eq (he j)]
    exact dd_lin a b (Bernstein.diff (Bernstein.smooth_dd hf j))
      (Bernstein.diff (Bernstein.smooth_dd hg j)) i
  have hc (i j : Fin 3) : (∑ k, connection Q I k i j x * dd k (fun y => a * f y - b * g y) x) =
      a * ∑ k, connection Q I k i j x * dd k f x -
      b * ∑ k, connection Q I k i j x * dd k g x := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [(he k).self_of_nhds]
    ring
  rw [metricLapl, metricLapl, metricLapl, Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hd,hc]
  ring

/-- A positive strict supersolution of the exterior Laplace equation. -/
structure Barrier (Q : MetricField) (f : Scalar) (x : R3) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  positive : 0 < f x
  negative : metricLapl Q (fun y => (Q y)⁻¹) f x < 0

/-- The potential may depend on the point. -/
structure Absorbing (Q : MetricField) (f : Scalar) (x : R3) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  eqn : ∃ c : ℝ, 0 ≤ c ∧ metricLapl Q (fun y => (Q y)⁻¹) f x = c * f x

theorem compare_annulus {r R b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε)
    (hq : ∀ y : R3, r ≤ ‖y‖ → Bernstein.Near (fun i j x => (Q x)⁻¹ i j) y)
    (hf : ∀ y : R3, r ≤ ‖y‖ → Absorbing Q f y)
    (hg : ∀ y : R3, r ≤ ‖y‖ → Barrier Q g y)
    (hr : ∀ y : R3, ‖y‖ = r → |f y| ≤ b * g y)
    (hR : ∀ y : R3, ‖y‖ = R → |f y| ≤ ε)
    (hx : r ≤ ‖x‖) (hx' : ‖x‖ ≤ R) :
    |f x| ≤ ε + b * g x := by
  let S := {y : R3 | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}
  have hc : IsCompact S := by
    refine (isCompact_closedBall (0 : R3) R).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact fun _ hy => mem_closedBall_zero_iff.mpr hy.2
  have hm (a : ℝ) (ha : |a| ≤ 1) : a * f x ≤ ε + b * g x := by
    let u := fun y => a * f y - b * g y
    have hu (y : R3) (hy : r ≤ ‖y‖) : ContDiffAt ℝ ∞ u y :=
      (contDiffAt_const.mul (hf y hy).smooth).sub (contDiffAt_const.mul (hg y hy).smooth)
    obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn (show S.Nonempty from ⟨x,hx,hx'⟩)
      (show ContinuousOn u S from fun y hy => (hu y hy.1).continuousAt.continuousWithinAt)
    suffices h : u z ≤ ε by
      rw [← sub_le_iff_le_add]
      exact (hm (show x ∈ S from ⟨hx,hx'⟩)).trans h
    have hza : a * f z ≤ |f z| := by
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (by positivity) ha)
    rcases hz.1.eq_or_lt with hz1|hz1
    · exact sub_le_iff_le_add.mpr (hza.trans
        ((hr z hz1.symm).trans (le_add_of_nonneg_left hε)))
    rcases hz.2.eq_or_lt with hz2|hz2
    · exact sub_le_iff_le_add.mpr (hza.trans ((hR z hz2).trans
        (le_add_of_nonneg_right (mul_pos hb (hg z hz.1).positive).le)))
    have hz0 : IsLocalMax u z := hm.isLocalMax
      ((continuous_norm.continuousAt.eventually (lt_mem_nhds hz1)).and
        (continuous_norm.continuousAt.eventually (gt_mem_nhds hz2)) |>.mono
          fun _ hy => ⟨hy.1.le,hy.2.le⟩)
    have hd := metricLapl_maximum (Q:=Q) (I:=fun y => (Q y)⁻¹) (hq z hz.1)
      ((hu z hz.1).of_le (by simp)) hz0
    obtain ⟨c,hc,hce⟩ := (hf z hz.1).eqn
    unfold u at hd ⊢
    rw [metricLapl_linear _ _ _ _ (hf z hz.1).smooth (hg z hz.1).smooth,hce] at hd
    by_contra! h
    have hpos : 0 < a * f z := by linarith [mul_pos hb (hg z hz.1).positive]
    have hy := mul_nonneg hc hpos.le
    rw [mul_left_comm] at hy
    linarith [mul_neg_of_pos_of_neg hb (hg z hz.1).negative]
  have hn := hm (-1) (by norm_num)
  rw [abs_le]
  constructor
  · linarith
  · simpa only [one_mul] using hm 1 (by norm_num)

/-- A decaying solution is dominated on a tail by any positive strict
supersolution, including one asymptotic to the fundamental solution. -/
theorem compare_exterior (hq : FlatChart Q)
    (hf : ∀ᶠ x in ADM.infinity, Absorbing Q f x) (ht : Tendsto f ADM.infinity (𝓝 0))
    (hg : ∀ᶠ x in ADM.infinity, Barrier Q g x) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in ADM.infinity, |f x| ≤ b * g x := by
  obtain ⟨r,_,hr⟩ := ADM.eventually_iff.mp (hq.near_inverse.and (hf.and hg))
  let R := r + 1
  have h (x : R3) (hx : R ≤ ‖x‖) := hr x (show r < ‖x‖ by unfold R at hx; linarith)
  have hs : ContinuousOn (fun x => |f x| / g x) (sphere 0 R) := by
    intro x hx
    have ha := (h x (mem_sphere_zero_iff_norm.mp hx).ge).2
    exact (ha.1.smooth.continuousAt.abs.div ha.2.smooth.continuousAt
      ha.2.positive.ne').continuousWithinAt
  obtain ⟨b,hb⟩ := (isCompact_sphere (0:R3) R).bddAbove_image hs
  have hb' : 0 < max b 1 := lt_max_of_lt_right zero_lt_one
  have h0 (x : R3) (hx : ‖x‖ = R) : |f x| ≤ max b 1 * g x :=
    (div_le_iff₀ (h x hx.ge).2.2.positive).mp
      ((hb ⟨x,mem_sphere_zero_iff_norm.mpr hx,rfl⟩).trans (le_max_left _ _))
  refine ⟨_,hb',?_⟩
  filter_upwards [ADM.eventually_gt R] with x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T,_,hT⟩ := ADM.eventually_iff.mp
    (ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa)))
  rw [add_comm]
  exact compare_annulus hb' hε.le (fun y hy => (h y hy).1)
    (fun y hy => (h y hy).2.1) (fun y hy => (h y hy).2.2)
    h0 (R:=max (T+1) ‖x‖) (fun y hy => (hT y (by
      rw [hy]
      exact lt_max_of_lt_left (by linarith))).le) hx.le (le_max_right _ _)

end StationaryEnds.Completion.Coupled.Ernst
