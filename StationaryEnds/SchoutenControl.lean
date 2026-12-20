module

public import StationaryEnds.PunctureBarrier
public import StationaryEnds.SchoutenBound
public import StationaryEnds.VacuumEnd.SchoutenExtension

/-!
# Bounds for the reciprocal conformal factor

A smooth conformal immersion on a punctured three-ball has a reciprocal
scale whose coordinate Hessian satisfies the one-sided barrier estimate.
Only continuity of the map at the missing point is required. The multiplier
and its derivatives need not have a priori limits.
-/

@[expose] public section

namespace StationaryEnds.Comparison

open Filter Topology Set Matrix ADM
open scoped ContDiff

noncomputable section

variable {q qi q' qi' : Coefficients} {x : Coord} {F : Coord → Coord} {c : Coord → ℝ}

/-- Smooth completed metrics in the chosen orthonormal frames and a punctured
conformal map. The multiplier at the origin is deliberately unrestricted. -/
structure Transition (q qi q' qi' : Coefficients) (F : Coord → Coord) (c : Coord → ℝ) : Prop where
  source : SmoothMetric q qi
  frame : q 0 = 1
  target : SmoothMetric q' qi'
  frame' : q' 0 = 1
  vertex : F 0 = 0
  tends : Tendsto F (𝓝[≠] 0) (𝓝[≠] 0)
  regular : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 4 F x
  positive : ∀ᶠ x in 𝓝[≠] 0, 0 < c x
  pull : pullMetric F q' =ᶠ[𝓝[≠] 0] confMetric c q

/-- Local information at one punctured point. -/
structure LocalData (q qi q' qi' : Coefficients) (F : Coord → Coord) (c : Coord → ℝ)
    (x : Coord) : Prop where
  source : MetricC3 q qi x
  target : MetricC3 q' qi' (F x)
  regular : ContDiffAt ℝ 3 F x
  scale : ContDiffAt ℝ 3 c x
  positive : 0 < c x
  pull : pullMetric F q' =ᶠ[𝓝 x] confMetric c q

theorem pd_reciprocal (hc : DifferentiableAt ℝ c x) (hn : c x ≠ 0) (i : Fin 3) :
    pd i (fun y => (c y)⁻¹) x = -2 * ((c x)⁻¹ * confPhi c i x) := by
  rw [pd_inv_fun hc hn, confPhi]
  field_simp

theorem pd2_reciprocal (hc : ContDiffAt ℝ 3 c x) (hn : c x ≠ 0) (i : Fin 3) :
    pd i (pd i (fun y => (c y)⁻¹)) x =
      2 * (c x)⁻¹ * (2 * confPhi c i x ^ 2 - pd i (confPhi c i) x) := by
  have he : pd i (fun y => (c y)⁻¹) =ᶠ[𝓝 x] fun y => -2 * ((c y)⁻¹ * confPhi c i y) := by
    filter_upwards [hc.eventually (by norm_num), hc.continuousAt.eventually_ne hn] with y hy hn
    exact pd_reciprocal (hy.differentiableAt (by norm_num)) hn i
  have hd := hc.differentiableAt (by norm_num)
  have hi : DifferentiableAt ℝ (fun y => (c y)⁻¹) x := hd.inv hn
  have hp := (contDiffAt_confPhi hc hn i).differentiableAt (by norm_num)
  rw [pd_congr he, pd_const_mul (f := fun y => (c y)⁻¹ * confPhi c i y) (hi.mul hp), pd_mul hi hp, pd_reciprocal hd hn]
  ring

theorem LocalData.lower {K : ℝ} (h : LocalData q qi q' qi' F c x)
    (hK : 0 < K) (ha : Control q qi x K) (hb : Control q' qi' (F x) K) :
    LowerHessian (fun y => (c y)⁻¹) (2 * growth K) x := by
  have hc := h.positive
  have hn := hc.ne'
  have hd := h.scale.differentiableAt (by norm_num)
  refine ⟨(inv_pos.mpr hc).le, hd.inv hn, fun i => ⟨?_, ?_⟩⟩
  · exact (contDiffAt_pd (h.scale.inv hn) (m := 2) (by norm_num) i).differentiableAt (by norm_num)
  · rw [pd2_reciprocal h.scale hn, scale_equation h.source h.target h.regular h.scale hn h.pull]
    have hb := diagonal_bound hK h.source.metricNear ha hb hc h.pull.self_of_nhds i
    have he := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hc).le
    have hm : (c x)⁻¹ * (growth K * (1 + c x)) = growth K * (1 + (c x)⁻¹) := by
      field_simp
      ring
    rw [mul_add, hm] at he
    linarith

namespace Transition

variable (h : Transition q qi q' qi' F c)
include h

theorem data : ∀ᶠ x in 𝓝[≠] 0, LocalData q qi q' qi' F c x := by
  filter_upwards [h.source.metricC3.eventually.filter_mono nhdsWithin_le_nhds,
    h.tends.eventually (h.target.metricC3.eventually.filter_mono nhdsWithin_le_nhds),
    h.regular, h.positive, punctured_local_eq h.pull] with x ha hb hf hc he
  exact ⟨ha, hb, hf.of_le (by norm_num), regular_multiplier ha hb hf he, hc, he⟩

theorem uniform :
    ∃ K > 0, ∀ᶠ x in 𝓝[≠] 0, Control q qi x K ∧ Control q' qi' (F x) K := by
  obtain ⟨A, ha, hA⟩ := controlled h.source h.frame
  obtain ⟨B, hb, hB⟩ := controlled h.target h.frame'
  refine ⟨max A B, by positivity, ?_⟩
  filter_upwards [hA.filter_mono nhdsWithin_le_nhds,
    h.tends.eventually (hB.filter_mono nhdsWithin_le_nhds)] with x hx hy
  exact ⟨hx.mono (le_max_left _ _), hy.mono (le_max_right _ _)⟩

theorem reciprocal :
    ∃ K > 0, ∀ᶠ x in 𝓝[≠] 0, |(c x)⁻¹| ≤ K ∧ ∀ i, |pd i (fun y => (c y)⁻¹) x| ≤ K := by
  obtain ⟨K, hK, hk⟩ := h.uniform
  apply bounded_of_lower_hessian (mul_pos (by norm_num : (0 : ℝ) < 2) (growth_pos hK))
  filter_upwards [hk, h.data] with x hh hd
  exact hd.lower hK hh.1 hh.2

end Transition

end

end StationaryEnds.Comparison
