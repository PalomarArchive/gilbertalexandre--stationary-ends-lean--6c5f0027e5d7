module

public import StationaryEnds.RiemannianAppendix.ExteriorInversion

/-!
# Smooth exterior coordinates with a Euclidean limiting metric

We assemble the chart from a smooth chain as in Proposition 17, with no
hypotheses on the transitions, connectedness of individual spheres, or
global injectivity of the interpolating map. The metric estimate is for
the pullback by the actual inverse, in bilinear operator norm.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

def flatMetric : Bil3 := innerSL ℝ

theorem flatMetric_apply (v w : E3) : flatMetric v w = inner ℝ v w := rfl

/-- Polarization with the sharp norm constant. -/
theorem norm_le_of_quadratic {M : Bil3} {ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ v w, M v w = M w v)
    (h : ∀ v, |M v v| ≤ ε * ‖v‖ ^ 2) : ‖M‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε
  intro w hw
  have h1 := abs_le.mp (h (v+w))
  have h2 := abs_le.mp (h (v-w))
  simp only [map_add, map_sub, add_apply, sub_apply, hs w v] at h1 h2
  have hp := parallelogram_law_with_norm ℝ v w
  rw [hv,hw] at hp
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [congrArg (ε * ·) hp]

theorem ChartEstimate.inverse_bound {g : E3 → Bil3} {e : OpenPartialHomeomorph E3 E3}
    {y : E3} (hy : y ∈ e.target) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : ChartEstimate g e (e.symm y) ε)
    (hs : ∀ v w, g (e.symm y) v w = g (e.symm y) w v)
    (he : DifferentiableAt ℝ e (e.symm y)) (hi : DifferentiableAt ℝ e.symm y) :
    ‖scaledPullback g 1 e.symm y - flatMetric‖ ≤ ε := by
  have hlocal : e ∘ e.symm =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have hid := hlocal.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y he hi, fderiv_id] at hid
  refine norm_le_of_quadratic hε ?_ ?_
  · intro v w
    simp only [sub_apply, scaledPullback_apply, flatMetric_apply]
    rw [hs,real_inner_comm]
  · intro v
    have hv : fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y v) = v := DFunLike.congr_fun hid v
    have h := hm (fderiv ℝ e.symm y v)
    rw [hv] at h
    simpa only [sub_apply, scaledPullback_apply, one_pow, inv_one, one_mul, flatMetric_apply,
      real_inner_self_eq_norm_sq] using h

/-- A global smooth exterior chart. The two limits are taken in their
respective physical and model coordinates. -/
structure AsymptoticCoordinates (g : E3 → Bil3) (r : E3 → ℝ) where
  e : OpenPartialHomeomorph E3 E3
  R : ℝ
  pos : 0 < R
  source : {x | 3 * R ≤ r x} ⊆ e.source
  source_outer : e.source ⊆ {x | R < r x}
  target : e.target = {y | 2 * R < ‖y‖}
  smooth : ∀ x ∈ e.source, ContDiffAt ℝ ∞ e x
  inverse : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y
  radial : Tendsto (fun x => ‖e x‖ / r x) (cocompact E3) (𝓝 1)
  metric : Tendsto (fun y => scaledPullback g 1 e.symm y) (cocompact E3) (𝓝 flatMetric)

namespace AlignedChain

variable {g : E3 → Bil3} (B : AlignedChain g)

theorem metric_symm {x : E3} (hx : 5 / 4 * B.A.S₀ ≤ B.A.r x) (v w : E3) :
    g x v w = g x w v := by
  let j := B.atlas.bandIndex x
  have hS := B.A.S_pos j
  have h1 : 5 / 4 ≤ B.A.r x / B.A.S j := (le_div_iff₀ hS).mpr (B.atlas.le_of_bandIndex x hx)
  have h2 : B.A.r x / B.A.S j < 5 / 2 := (div_lt_iff₀ hS).mpr (B.atlas.lt_bandIndex x)
  have hx' := (B.bands j x (by linarith) h2.le).1
  have hrad := abs_le.mp ((B.A.radial_at j x hx').trans (B.A.small j))
  have h := B.smooth.charts j
  have hm := h.near ((B.A.e j).F.symm x) (by linarith) (by linarith)
  have hs := hm.symm (fderiv ℝ (B.A.e j).F.symm x v) (fderiv ℝ (B.A.e j).F.symm x w)
  rw [scaledPullback_apply, scaledPullback_apply, h.inv_deriv hx', h.inv_deriv hx',
    (B.A.e j).F.right_inv hx'] at hs
  exact mul_left_cancel₀ (by positivity : (B.A.S j ^ 2)⁻¹ ≠ 0) hs

theorem radial_limit :
    Tendsto (fun x => ‖B.atlas.glued x‖ / B.A.r x) (cocompact E3) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ := B.atlas.glued_norm_ratio (half_pos hε)
  filter_upwards [B.A.proper_r.eventually_ge_atTop R,
    B.A.proper_r.eventually (eventually_gt_atTop 0)] with x hx hx'
  rw [Real.dist_eq, div_sub_one hx'.ne', abs_div, abs_of_pos hx', div_lt_iff₀ hx']
  exact (hR x hx).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hx')

/-- The asymptotic coordinate map, including the inverse pullback estimate
in tensor norm. -/
theorem coordinates_eq :
    ∃ c : AsymptoticCoordinates g B.A.r, (c.e : E3 → E3) = B.atlas.glued ∧
      ∀ x ∈ c.e.source, ‖c.e x‖ ≤ 2 * B.A.r x := by
  obtain ⟨R₁,hR₁,h₁⟩ := B.regular_and_close (by norm_num : (0:ℝ) < 1)
  obtain ⟨R₂,h₂⟩ := B.atlas.glued_norm_ratio (by norm_num : (0:ℝ) < 1/100)
  let R := max R₁ (max R₂ (5 / 4 * B.A.S₀))
  have hp : 0 < R := hR₁.trans_le (le_max_left _ _)
  have hR₂ : R₂ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₀ : 5 / 4 * B.A.S₀ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have h : RegularExterior B.A.r B.atlas.glued R :=
    ⟨hp,B.A.continuous_r,B.A.proper_r,fun x hx => (h₁ x ((le_max_left _ _).trans hx)).1,
      fun x hx => h₂ x (hR₂.trans hx)⟩
  obtain ⟨y₀,hy₀,hu⟩ := B.single_value h
  obtain ⟨e,he,hs,ht,he',hi⟩ := h.invert hy₀ hu
  refine ⟨⟨e,R,hp,?_,?_,ht,he',hi,?_,?_⟩,he,?_⟩
  · intro x hx
    change 3 * R ≤ B.A.r x at hx
    rw [hs]
    have hx' : R < B.A.r x := by linarith
    exact ⟨hx',by linarith [(abs_le.mp (h.radial x hx'.le)).1]⟩
  · rw [hs]
    exact fun _ hx => hx.1
  · rw [he]
    exact B.radial_limit
  · rw [Metric.tendsto_nhds (a:=flatMetric)]
    intro ε hε
    obtain ⟨D,hD,hsmall⟩ := B.regular_and_close (half_pos hε)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (2 * R)),
      tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * D)] with y hy hy'
    have hyt : y ∈ e.target := by rw [ht]; exact hy
    have hxs := e.map_target hyt
    have hxR : R < B.A.r (e.symm y) := by rw [hs] at hxs; exact hxs.1
    have hnear := h.radial _ hxR.le
    rw [← he, e.right_inv hyt] at hnear
    have hxD : D ≤ B.A.r (e.symm y) := by linarith [(abs_le.mp hnear).2]
    have hm := (hsmall _ hxD).2
    rw [← he] at hm
    rw [dist_eq_norm _ flatMetric]
    exact (ChartEstimate.inverse_bound hyt (half_pos hε).le hm
      (B.metric_symm (hR₀.trans hxR.le)) ((he' _ hxs).differentiableAt (by simp))
      ((hi _ hyt).differentiableAt (by simp))).trans_lt (half_lt_self hε)
  · intro x hx
    change x ∈ e.source at hx
    rw [hs] at hx
    change ‖e x‖ ≤ _
    rw [he]
    linarith [(abs_le.mp (h.radial x hx.1.le)).2, hx.1]

theorem coordinates : Nonempty (AsymptoticCoordinates g B.A.r) :=
  ⟨B.coordinates_eq.choose⟩

end AlignedChain


theorem ShellChain.Smooth.coordinates {A : ShellChain} {g : E3 → Bil3} {σ : ℕ → ℝ}
    (h : A.Smooth g σ) : Nonempty (AsymptoticCoordinates g A.r) := by
  obtain ⟨B,n,he⟩ := h.align
  have hc := B.coordinates
  rw [he] at hc
  exact hc

end StationaryEnds.RiemannianAppendix
