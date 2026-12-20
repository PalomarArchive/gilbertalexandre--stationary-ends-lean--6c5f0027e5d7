module

public import StationaryEnds.Completeness.StraightenArc

/-!
# Extending the transition between two tubes

The local transition fixes the time axis, so its differential fixes the
axis direction. Smoothly freeze its time argument while translating
both its input and output by the same amount along that direction.
The resulting map fixes the entire axis and its differential there
is the original differential at the frozen time.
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


open Blowdown

lemma freeze_time {U : Set ℝ} (h : U ∈ 𝓝 s) :
    ∃ d : ℝ → ℝ, ContDiff ℝ ∞ d ∧ d =ᶠ[𝓝 s] 0 ∧ ∀ t, t + d t ∈ U := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨f,hf,hb,hc,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_ball (x := s) (ε := r)) isClosed_closedBall (closedBall_subset_ball (half_lt_self hr))
  let d := fun t => s + f t * (t-s) - t
  refine ⟨d,(contDiff_const.add (hf.mul (contDiff_id.sub contDiff_const))).sub contDiff_id,?_,?_⟩
  · filter_upwards [closedBall_mem_nhds s (half_pos hr)] with t ht
    simp [d,(he t).mp ht]
  intro t
  apply hs
  by_cases ht : t ∈ ball s r
  · have hm := (convex_ball s r).lineMap_mem (mem_ball_self hr) ht (hb (mem_range_self t))
    rw [AffineMap.lineMap_apply_module',smul_eq_mul] at hm
    rwa [show t + d t = f t * (t-s) + s by unfold d; ring]
  have hz : f t = 0 := Function.notMem_support.mp (by rwa [hc])
  simpa [d,hz] using mem_ball_self (x := s) hr

variable {f : E3 → E3} {d : ℝ → ℝ}

def recenter (d : ℝ → ℝ) (z : E3) := z + d (clock z) • axes 0

def adjusted (f : E3 → E3) (d : ℝ → ℝ) (z : E3) := f (recenter d z) - d (clock z) • axes 0

lemma recenter_axis (d : ℝ → ℝ) (t : ℝ) :
    recenter d (axis t) = axis (t + d t) := by
  rw [recenter,clock_axis,axis,axis,add_smul]

lemma adjusted_axis (h : f (axis (t+d t)) = axis (t+d t)) :
    adjusted f d (axis t) = axis t := by
  rw [adjusted,recenter_axis,h,clock_axis,axis,axis,add_smul,add_sub_cancel_right]

lemma adjusted_chart (hd : ContDiff ℝ ∞ d) (hf : LocalChart f (axis (t+d t)))
    (he : f ∘ axis =ᶠ[𝓝 (t+d t)] axis) : LocalChart (adjusted f d) (axis t) := by
  let k := fun z => d (clock z) • axes 0
  have hk : ContDiff ℝ ∞ k := (hd.comp clock.contDiff).smul contDiff_const
  have hr : ContDiff ℝ ∞ (recenter d) := contDiff_id.add hk
  have h₀ := (hf.at_point.differentiableAt (by simp)).hasFDerivAt
  have ha := h₀.comp_hasDerivAt (t+d t) (tangent_axis _)
  have hl := ha.unique ((tangent_axis _).congr_of_eventuallyEq he)
  rw [← recenter_axis] at hf hl
  constructor
  · filter_upwards [hr.continuous.continuousAt.eventually hf.smooth] with z hz
    exact (hz.comp z hr.contDiffAt).sub hk.contDiffAt
  have hm := (hd.comp clock.contDiff).differentiable (by simp) (axis t)
  have hu := hm.hasFDerivAt.smul_const (axes 0)
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) (axis t)).add hu
  have h₂ := (hf.at_point.differentiableAt (by simp)).hasFDerivAt
  have hh := (h₂.comp (axis t) h₁).sub hu
  have he' : fderiv ℝ (adjusted f d) (axis t) = fderiv ℝ f (recenter d (axis t)) := by
    refine hh.fderiv.trans ?_
    refine ContinuousLinearMap.ext fun z => ?_
    simp [hl]
  rw [he']
  exact hf.regular

lemma extend_transition (hf : LocalChart f (axis s)) (he : f ∘ axis =ᶠ[𝓝 s] axis) :
    ∃ H : E3 → E3, H =ᶠ[𝓝 (axis s)] f ∧ ∀ t, H (axis t) = axis t ∧ LocalChart H (axis t) := by
  have hh := (smooth_axis.continuous.continuousAt.eventually hf.nearby).and
    (eventually_eventually_nhds.mpr he)
  obtain ⟨d,hd,h₀,h⟩ := freeze_time hh
  refine ⟨adjusted f d,?_,fun t => ⟨adjusted_axis (h t).2.self_of_nhds,
    adjusted_chart hd (h t).1 (h t).2⟩⟩
  have hc : Tendsto clock (𝓝 (axis s)) (𝓝 s) := by
    simpa only [clock_axis] using clock.continuous.tendsto (axis s)
  filter_upwards [hc.eventually h₀] with z hz
  simp [adjusted,recenter,show d (clock z) = 0 from hz]

lemma match_charts {F H : E3 → X} (hF : Coordinates A F (axis s))
    (hH : Coordinates A H (axis s)) (he : F ∘ axis =ᶠ[𝓝 s] H ∘ axis) :
    ∃ L : E3 → E3, H ∘ L =ᶠ[𝓝 (axis s)] F ∧ ∀ t, L (axis t) = axis t ∧ LocalChart L (axis t) := by
  obtain ⟨b,_,_,hb,hb',hl⟩ := hH.inverse
  have hp : F (axis s) = H (axis s) := he.self_of_nhds
  have hc : (b ∘ F) ∘ axis =ᶠ[𝓝 s] axis :=
    (he.fun_comp b).trans (hb.comp_tendsto smooth_axis.continuous.continuousAt)
  obtain ⟨L,hL,h⟩ := extend_transition (hl hF hp) hc
  have hu : Tendsto F (𝓝 (axis s)) (𝓝 (H (axis s))) := hp ▸ hF.continuous
  exact ⟨L,(hL.fun_comp H).trans (hb'.comp_tendsto hu),h⟩

end StationaryEnds.Completeness.Full
