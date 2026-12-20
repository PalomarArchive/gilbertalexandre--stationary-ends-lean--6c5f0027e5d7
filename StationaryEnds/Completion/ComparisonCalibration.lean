module

public import StationaryEnds.Completion.ComparisonAction
public import StationaryEnds.Completion.ComparisonPaths

/-!
# Minimization of the short geodesic

The endpoint formula calibrates arbitrary C¹ competitors by a smoothed
square root of the action. A length barrier handles competitors leaving
the coordinate neighborhood.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison.LocalDistance

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open MeasureTheory
open scoped ContDiff ENNReal

set_option maxSynthPendingDepth 7

variable {g : Point → Form} {V : Pair → VProfile} {U : Set Point}
    {x y z : Point} {p : Pair} {u : ℝ → Point} {δ t : ℝ}

theorem Segment.nonneg (h : Segment g V p) : 0 ≤ action g V p :=
  h.regLeft.nonneg _

theorem Segment.end_energy (h : Segment g V p) :
    g p.2 (speed V p 1) (speed V p 1) = action g V p := by
  simpa only [h.finish] using h.energy 1 (right_mem_Icc.mpr zero_le_one)

theorem action_zero (g : Point → Form) (h : V (x,x) = 0) : action g V (x,x) = 0 := by
  simp [action,speed,clipped,h]

def test (g : Point → Form) (V : Pair → VProfile) (x : Point) (δ : ℝ)
    (u : ℝ → Point) (t : ℝ) := √(action g V (x,u t) + δ)

theorem test_c1 (hu : ContDiff ℝ 1 u) (h : Segment g V (x,u t)) (hd : 0 < δ) :
    ContDiffAt ℝ 1 (test g V x δ u) t := by
  have hh : ContDiffAt ℝ 1 (fun r => action g V (x,u r)) t :=
    ContDiffAt.comp (f:=fun r => (x,u r)) (g:=action g V) t h.action_c1
      (contDiffAt_const.prodMk hu.contDiffAt)
  exact (hh.add contDiffAt_const).sqrt (add_pos_of_nonneg_of_pos h.nonneg hd).ne'

theorem test_bound (hu : ContDiff ℝ 1 u) (h : ∀ᶠ p in 𝓝 (x,u t), Segment g V p)
    (hd : 0 < δ) : deriv (test g V x δ u) t ≤ density g u t := by
  have hs := h.self_of_nhds
  have ht : HasDerivAt (fun r => (x,u r)) (0,deriv u t) t :=
    (hasDerivAt_const _ x).prodMk ((hu.differentiable (by simp) t).hasDerivAt)
  have he := ((action_deriv h).comp_hasDerivAt t ht).add_const δ
  have ha := add_pos_of_nonneg_of_pos hs.nonneg hd
  have hh := (he.sqrt ha.ne').deriv
  change deriv (test g V x δ u) t = boundary g V (x,u t) (0,deriv u t) /
      (2 * √(action g V (x,u t) + δ)) at hh
  rw [hh,boundary_apply,div_le_iff₀ (by positivity)]
  simp only [map_zero,sub_zero]
  have hc := hs.regRight.cauchy (speed V (x,u t) 1) (deriv u t)
  rw [hs.end_energy] at hc
  have hb : g (u t) (speed V (x,u t) 1) (deriv u t) ≤
      √(action g V (x,u t) + δ) * density g u t :=
    (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right hd.le)) (Real.sqrt_nonneg _)))
  rw [mul_left_comm,mul_comm (density g u t)]
  linarith

theorem calibrate (h : Arc U x y u) (hg : ContinuousOn g U)
    (hs : ∀ t ∈ Time, ∀ᶠ p in 𝓝 (x,u t), Segment g V p) (hz : V (x,x) = 0) :
    √(action g V (x,y)) ≤ length g u := by
  have hh (δ : ℝ) (hd : 0 < δ) :
      √(action g V (x,y) + δ) - √δ ≤ length g u := by
    let T := test g V x δ u
    have ht (t : ℝ) (hrt : t ∈ Time) : ContDiffAt ℝ 1 T t :=
      test_c1 h.c1 (hs t hrt).self_of_nhds hd
    have hc : ContinuousOn (deriv T) Time := fun t hrt =>
      ((ht t hrt).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt
    have hi : IntervalIntegrable (deriv T) volume 0 1 :=
      hc.intervalIntegrable_of_Icc zero_le_one
    have hl := intervalIntegral.integral_mono_on zero_le_one hi
      ((h.density_cont hg).intervalIntegrable_of_Icc zero_le_one)
      (fun t hrt => test_bound h.c1 (hs t hrt) hd)
    rw [intervalIntegral.integral_deriv_eq_sub (fun t hrt =>
      (ht t (by rwa [uIcc_of_le zero_le_one] at hrt)).differentiableAt (by simp)) hi] at hl
    simpa only [T,test,h.start,h.finish,action_zero g hz,zero_add,length] using hl
  have ht : Tendsto (fun δ => √(action g V (x,y) + δ) - √δ) (𝓝[>] (0:ℝ))
      (𝓝 (√(action g V (x,y)))) := by
    have hc : Continuous (fun δ => √(action g V (x,y) + δ) - √δ) := by fun_prop
    simpa only [add_zero,Real.sqrt_zero,sub_zero] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using hh δ hδ

theorem Segment.length_eq (h : Segment g V p) :
    length g (path V p) = √(action g V p) := by
  have he : ∀ t ∈ uIcc (0:ℝ) 1, density g (path V p) t = √(action g V p) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [density,(path_deriv V p t).deriv,h.energy t ht]
  rw [length,intervalIntegral.integral_congr he]
  simp

theorem Segment.distance_formula (h : Segment g V p)
    (hg : ContinuousOn g U) (hp : MapsTo (path V p) Time U)
    (hz : V (p.1,p.1) = 0) (hδ : √(action g V p) < δ)
    (hb : ∀ {u : ℝ → Point}, Arc U p.1 p.2 u → length g u < δ →
      ∀ t ∈ Time, ∀ᶠ z in 𝓝 (p.1,u t), Segment g V z) :
    distance g U p.1 p.2 = ENNReal.ofReal √(action g V p) := by
  apply le_antisymm
  · have hu : Arc U p.1 p.2 (path V p) :=
      ⟨path_c1 _ _,path_start _ _,h.finish,hp⟩
    exact iInf_le_of_le (path V p) (iInf_le_of_le hu (by rw [h.length_eq]))
  · refine le_iInf fun u => le_iInf fun hu => ENNReal.ofReal_le_ofReal ?_
    rcases lt_or_ge (length g u) δ with hl|hl
    · exact calibrate hu hg (hb hu hl) hz
    exact hδ.le.trans hl

theorem distance_action
    (h : ∀ᶠ w in 𝓝 z, Regular g w) (hg : ContinuousOn g U) (hU : U ∈ 𝓝 z)
    (hz : ∀ᶠ y in 𝓝 z, V (y,y) = 0)
    (hs : ∀ᶠ p in 𝓝 (z,z), Segment g V p) :
    ∀ᶠ p in 𝓝 (z,z), distance g U p.1 p.2 = ENNReal.ofReal √(action g V p) := by
  have ht := hs.self_of_nhds
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hs.eventually_nhds
  obtain ⟨ε,hε,hb⟩ := local_barrier h hg (show ∀ᶠ w in 𝓝 z, w ∈ B from hB)
  have hh : ∀ᶠ p in 𝓝 (z,z), √(action g V p) < ε :=
    ht.action_c1.continuousAt.sqrt.eventually (gt_mem_nhds
      (show √(action g V (z,z)) < ε by rwa [action_zero _ hz.self_of_nhds,Real.sqrt_zero]))
  have hp := near_path ht.smooth.continuousAt hz.self_of_nhds
    (P := fun v => v.1 ∈ U) (continuous_fst.continuousAt.eventually hU)
  filter_upwards [hs,hh,hp,continuous_fst.continuousAt.eventually hA,
      continuous_fst.continuousAt.eventually hz,continuous_fst.continuousAt.eventually hb]
      with p hs' hh' hp' ha hz' hb'
  refine hs'.distance_formula hg (fun t ht => hp' t ht) hz' hh' ?_
  intro u hu hu' t ht
  exact hAB (show (p.1,u t) ∈ A ×ˢ B from ⟨ha,hb' hu hu' t ht⟩)

/-- On a neighborhood of the diagonal the intrinsic distance is finite
and its square is the C² action of a jointly C¹ family of geodesics. -/
structure Model (g : Point → Form) (U : Set Point) (z : Point) (V : Pair → VProfile) : Prop where
  regular : ∀ᶠ y in 𝓝 z, Regular g y
  continuous : ContinuousOn g U
  diagonal : ∀ᶠ y in 𝓝 z, V (y,y) = 0
  linear : HasFDerivAt V ((ContinuousLinearMap.snd ℝ Point VProfile).comp datum) (z,z)
  geodesics : ∀ᶠ p in 𝓝 (z,z), Segment g V p
  represents : ∀ᶠ p in 𝓝 (z,z), distance g U p.1 p.2 = ENNReal.ofReal √(action g V p)

theorem model (h : ∀ᶠ w in 𝓝 z, Regular g w) (hg : ContinuousOn g U) (hU : U ∈ 𝓝 z) :
    ∃ V, Model g U z V := by
  obtain ⟨V,hz,hd,hs⟩ := segments h
  exact ⟨V,h,hg,hz,hd,hs,distance_action h hg hU hz hs⟩

theorem Model.small (h : Model g U z V) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 z, distance g U z y < ENNReal.ofReal ε := by
  have ht : ∀ᶠ p in 𝓝 (z,z), √(action g V p) < ε :=
    h.geodesics.self_of_nhds.action_c1.continuousAt.sqrt.eventually (gt_mem_nhds
      (show √(action g V (z,z)) < ε by
        rwa [action_zero _ h.diagonal.self_of_nhds,Real.sqrt_zero]))
  have hi : Tendsto (fun y => (z,y)) (𝓝 z) (𝓝 (z,z)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hi.eventually ht,hi.eventually h.represents] with y hy hy'
  exact hy'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff he).mpr hy)

end StationaryEnds.Comparison.LocalDistance
