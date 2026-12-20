module

public import StationaryEnds.RiemannianAppendix.AnnularBlend

/-!
# Local invertibility and the metric in glued coordinates

The scale cancels in the comparison of the physical metric with the
Euclidean metric of the interpolated coordinates. On the whole exterior
the differential is invertible and the relative error tends to zero.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

/-- Smooth with invertible derivative, for a map between three-dimensional
open sets. -/
def RegularAt (f : E3 → E3) (x : E3) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ Function.Injective (fderiv ℝ f x)

/-- In the coordinates `f`, the relative quadratic error compared with
Euclidean space is at most `ε`. -/
def ChartEstimate (g : E3 → Bil3) (f : E3 → E3) (x : E3) (ε : ℝ) : Prop :=
  ∀ v, |g x v v - ‖fderiv ℝ f x v‖ ^ 2| ≤ ε * ‖fderiv ℝ f x v‖ ^ 2

theorem near_rotation {L : E3 →L[ℝ] E3} {Q : Ortho3} {δ : ℝ}
    (h : ‖L - asCLM Q‖ ≤ δ) (hd : δ ≤ 1 / 2) (v : E3) :
    ‖v‖ ≤ 2 * ‖L v‖ ∧ |‖L v‖ ^ 2 - ‖v‖ ^ 2| ≤ 3 * δ * ‖v‖ ^ 2 := by
  have hb := (L - asCLM Q).le_of_opNorm_le h v
  rw [sub_apply, asCLM_apply] at hb
  have ha := (abs_norm_sub_norm_le _ _).trans hb
  rw [LinearIsometryEquiv.norm_map] at ha
  have h0 := mul_le_mul_of_nonneg_right hd (norm_nonneg v)
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  refine ⟨by linarith,?_⟩
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖L v‖ + ‖v‖), mul_comm (‖L v‖ + ‖v‖)]
  have hh : ‖L v‖ + ‖v‖ ≤ 3 * ‖v‖ := by linarith [norm_nonneg v]
  calc
    _ ≤ (δ * ‖v‖) * (3 * ‖v‖) := mul_le_mul ha hh (by positivity) ((abs_nonneg _).trans ha)
    _ = _ := by ring

theorem scaled_comparison {S ε δ : ℝ} (hS : 0 < S) (hε : 0 ≤ ε)
    {L : E3 →L[ℝ] E3} {Q : Ortho3} (h : ‖L - asCLM Q‖ ≤ δ) (hd : δ ≤ 1 / 2)
    (v : E3) {a : ℝ} (ha : |(S ^ 2)⁻¹ * a - ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2) :
    |a - ‖S • L v‖ ^ 2| ≤ 4 * (ε + 3 * δ) * ‖S • L v‖ ^ 2 := by
  have hd' := (norm_nonneg _).trans h
  obtain ⟨h1,h2⟩ := near_rotation h hd v
  have h3 : |(S ^ 2)⁻¹ * a - ‖L v‖ ^ 2| ≤ (ε + 3 * δ) * ‖v‖ ^ 2 := by
    rw [abs_sub_comm] at h2
    exact (abs_sub_le _ (‖v‖ ^ 2) _).trans (by rw [add_mul]; exact add_le_add ha h2)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (by positivity : 0 ≤ ε + 3 * δ)
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg S)
  rw [← abs_of_nonneg (sq_nonneg S), ← abs_mul, abs_of_nonneg (sq_nonneg S), mul_sub, mul_inv_cancel_left₀
    (by positivity : S ^ 2 ≠ 0)] at h5
  rw [norm_smul, Real.norm_of_nonneg hS.le, mul_pow]
  linarith

namespace SmoothAnnulus

variable {g : E3 → Bil3} {S ε : ℝ} {e : ShellChart} (h : SmoothAnnulus g S ε e)
include h

theorem inv_deriv {x : E3} (hx : x ∈ e.F.target) (v : E3) :
    fderiv ℝ e.F (e.F.symm x) (fderiv ℝ e.F.symm x v) = v := by
  have he : e.F ∘ e.F.symm =ᶠ[𝓝 x] id := by
    filter_upwards [e.F.open_target.mem_nhds hx] with y hy
    exact e.F.right_inv hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((h.forward _ (e.F.map_target hx)).differentiableAt (by simp))
    ((h.inverse x hx).differentiableAt (by simp)), fderiv_id] at hd
  exact DFunLike.congr_fun hd v

theorem model_estimate {x : E3} (hx : x ∈ e.F.target) (hS : 0 < S)
    (hl : 1/8 < ‖e.F.symm x‖) (hu : ‖e.F.symm x‖ < 16)
    {f : E3 → E3} (hf : ContDiffAt ℝ ∞ (f ∘ e.F) (e.F.symm x))
    {L : E3 →L[ℝ] E3} (hL : fderiv ℝ (f ∘ e.F) (e.F.symm x) = S • L)
    {Q : Ortho3} {δ : ℝ} (hq : ‖L - asCLM Q‖ ≤ δ) (hd : δ ≤ 1 / 2) :
    RegularAt f x ∧ ChartEstimate g f x (4 * (ε + 3 * δ)) := by
  have he : f =ᶠ[𝓝 x] (f ∘ e.F) ∘ e.F.symm := by
    filter_upwards [e.F.open_target.mem_nhds hx] with y hy
    simp only [Function.comp_apply, e.F.right_inv hy]
  have hdf := he.fderiv_eq (𝕜 := ℝ)
  have hinv := h.inverse _ hx
  rw [fderiv_comp x (hf.differentiableAt (by simp)) (hinv.differentiableAt (by simp)), hL] at hdf
  have hdf' : ∀ v, fderiv ℝ f x v = S • L (fderiv ℝ e.F.symm x v) := fun v =>
    DFunLike.congr_fun hdf v
  refine ⟨⟨(hf.comp _ hinv).congr_of_eventuallyEq he, ?_⟩,?_⟩
  · intro v w hEq
    have hw : fderiv ℝ f x (v-w) = 0 := by rw [map_sub,hEq,sub_self]
    rw [hdf', smul_eq_zero, or_iff_right hS.ne'] at hw
    have hnorm := (near_rotation hq hd (fderiv ℝ e.F.symm x (v-w))).1
    rw [hw,norm_zero,mul_zero] at hnorm
    have hzero := h.inv_deriv hx (v-w)
    rw [norm_le_zero_iff.mp hnorm, map_zero] at hzero
    exact sub_eq_zero.mp hzero.symm
  · intro v
    have hm := h.near _ hl hu
    have hquadr := hm.quad (fderiv ℝ e.F.symm x v)
    rw [scaledPullback_apply, h.inv_deriv hx, e.F.right_inv hx] at hquadr
    rw [hdf']
    exact scaled_comparison hS hm.nonneg hq hd _ hquadr

end SmoothAnnulus


namespace AlignedChain

variable {g : E3 → Bil3} (B : AlignedChain g)

theorem estimate_at_scale {C : ℝ} (hC : 0 ≤ C)
    (hα : ∀ u, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 → ‖fderiv ℝ shellCutoff u‖ ≤ C)
    (j : ℕ) (hd : B.d j + C * B.η j ≤ 1/2)
    {x : E3} (hl : 5 / 4 ≤ B.A.r x / B.A.S j) (hu : B.A.r x / B.A.S j < 5 / 2) :
    RegularAt B.atlas.glued x ∧
      ChartEstimate g B.atlas.glued x (4 * (B.σ j + 3 * (B.d j + C * B.η j))) := by
  have hx := (B.bands j x (by linarith) hu.le).1
  let u := (B.A.e j).F.symm x
  have hr := abs_le.mp ((B.A.radial_at j x hx).trans (B.A.small j))
  have hl' : 1 / 8 < ‖u‖ := by unfold u; linarith
  have hu' : ‖u‖ < 16 := by unfold u; linarith
  have hm := (B.smooth.charts j).model_estimate hx (B.A.S_pos j) hl' hu' (f := B.atlas.glued)
  rcases B.local_model j hl hu with h | ⟨hl'',hu'',h⟩
  · refine hm (((asCLM (B.Q j)).contDiff.contDiffAt.const_smul (B.A.S j)).congr_of_eventuallyEq h)
      ?_ (Q := B.Q j) (L := asCLM (B.Q j)) ?_ hd
    · rw [h.fderiv_eq, fderiv_const_smul (asCLM (B.Q j)).differentiableAt,
        ContinuousLinearMap.fderiv]
    · rw [sub_self,norm_zero]
      exact add_nonneg (B.fits.d_nonneg j) (mul_nonneg hC (B.fits.η_nonneg j))
  · have hs := B.blend_smooth j hl'' hu''
    refine hm ((hs.const_smul (B.A.S j)).congr_of_eventuallyEq h)
      ?_ (B.derivative_blend j hl'' hu'' (hα u (by unfold u; linarith) hu'')) hd
    rw [h.fderiv_eq, fderiv_const_smul (hs.differentiableAt (by simp))]

/-- On a full exterior the glued map is smooth with invertible derivative
and the metric error is uniformly small in its coordinates. -/
theorem regular_and_close {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ B.A.r x →
      RegularAt B.atlas.glued x ∧ ChartEstimate g B.atlas.glued x ε := by
  obtain ⟨C,hC,hα⟩ := bound_shellCutoff
  let δ := fun j => B.d j + C * B.η j
  have hδ : Tendsto δ atTop (𝓝 0) := by
    convert B.fits.d_limit.add (B.fits.η_limit.const_mul C) using 1
    simp
  have htotal : Tendsto (fun j => 4 * (B.σ j + 3 * δ j)) atTop (𝓝 0) := by
    convert (B.smooth.limit.add (hδ.const_mul 3)).const_mul 4 using 1
    simp
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((hδ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (htotal.eventually (gt_mem_nhds hε)))
  have hS₀ := B.A.hS₀
  have hSJ := B.A.S_pos J
  refine ⟨5/2 * B.A.S J + 5/4 * B.A.S₀, by positivity, ?_⟩
  intro x hx
  let j := B.atlas.bandIndex x
  have hj : J < j := B.atlas.bandIndex_gt x (show 5/2 * B.A.S J ≤ B.A.r x by linarith)
  have h1 := B.atlas.le_of_bandIndex x (show 5/4 * B.A.S₀ ≤ B.A.r x by linarith)
  have hl := (le_div_iff₀ (B.A.S_pos j)).mpr h1
  have hu := (div_lt_iff₀ (B.A.S_pos j)).mpr (B.atlas.lt_bandIndex x)
  obtain ⟨hd,hsmall⟩ := hJ j hj.le
  obtain ⟨hreg,hm⟩ := B.estimate_at_scale hC hα j hd.le hl hu
  exact ⟨hreg, fun v => (hm v).trans (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _))⟩

end AlignedChain

end StationaryEnds.RiemannianAppendix
