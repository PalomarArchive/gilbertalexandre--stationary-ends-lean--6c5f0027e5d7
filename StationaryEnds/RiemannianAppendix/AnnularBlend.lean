module

public import StationaryEnds.RiemannianAppendix.AnnularAlignment

/-!
# Quantitative gluing on the model shell

In the coordinates of one annulus the transition correction is the product
of a fixed smooth cutoff with the difference from a rotation. Its derivative
is uniformly small, including at the edges of the interpolation band.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

def shellCutoff (u : E3) : ℝ := gluingCutoff ‖u‖

theorem smooth_shellCutoff {u : E3} (hu : 0 < ‖u‖) : ContDiffAt ℝ ∞ shellCutoff u :=
  (contDiff_gluingCutoff (n := ⊤)).contDiffAt.comp u
    (contDiffAt_id.norm ℝ (norm_pos_iff.mp hu))

theorem bound_shellCutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 → ‖fderiv ℝ shellCutoff u‖ ≤ C := by
  have hc : IsCompact {u : E3 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3} := by
    simpa only [closedAnnulus, dist_zero_right] using isCompact_closedAnnulus (0 : E3) 1 3
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ shellCutoff)
    (fun _ hu => ((smooth_shellCutoff (zero_lt_one.trans_le hu.1)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt)
  exact ⟨max 0 C, le_max_left _ _, fun u hl hu => (hC u ⟨hl,hu⟩).trans (le_max_right _ _)⟩

namespace DyadicAnnularAtlas

variable {X : Type*} [TopologicalSpace X] (A : DyadicAnnularAtlas X)

theorem bandIndex_eq {j : ℕ} {x : X} (hl : 5 / 4 ≤ A.r x / A.S j)
    (hu : A.r x / A.S j < 5 / 2) : A.bandIndex x = j := by
  classical
  rw [div_lt_iff₀ (A.S_pos _)] at hu
  refine le_antisymm (Nat.find_min' (A.exists_scale_above x) hu) ?_
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    rw [le_div_iff₀ (A.S_pos _), A.S_succ] at hl
    exact A.bandIndex_gt x (by linarith)

/-- The constant-cutoff formula holds across both sides of the seam. -/
theorem gap {j : ℕ} {x : X} (hε : ∀ k, A.ε k ≤ 1 / 8)
    (hl : 19 / 16 ≤ A.r x / A.S j) (hu : A.r x / A.S j ≤ 13 / 8) :
    A.glued x = A.S j • A.z j x := by
  by_cases h : 5 / 4 ≤ A.r x / A.S j
  · rw [glued, A.bandIndex_eq h (by linarith)]
    exact A.bandFormula_eq_of_low (hε _) (by linarith) hu
  cases j with
  | zero =>
    have h0 : A.bandIndex x = 0 := by
      classical
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (A.exists_scale_above x)
        ((div_lt_iff₀ (A.S_pos 0)).mp (by linarith)))
    rw [glued, h0]
    exact A.bandFormula_eq_of_low (hε _) (by linarith) hu
  | succ j =>
    have he : A.r x / A.S (j+1) = A.r x / A.S j / 2 := by rw [A.S_succ, div_div, mul_comm]
    rw [he] at hl h
    have h1 : 19 / 8 ≤ A.r x / A.S j := by linarith
    have h2 : A.r x / A.S j < 5 / 2 := by linarith
    rw [glued, A.bandIndex_eq (by linarith) h2]
    exact A.bandFormula_eq_of_high (hε _) h1 h2.le

end DyadicAnnularAtlas


namespace AlignedChain

variable {g : E3 → Bil3} (B : AlignedChain g)

/-- Interpolant divided by `Sⱼ`, as a function on the model space. -/
def blend (j : ℕ) (u : E3) : E3 :=
  B.Q j u + shellCutoff u • B.Q (j+1) (B.A.T j u - B.O j u)

/-- The physical band formula in the coordinates of the first chart. -/
theorem band_model (j : ℕ) {u : E3} (hu : u ∈ (B.A.e j).F.source) :
    B.atlas.bandFormula j ((B.A.e j).F u) = B.A.S j • B.blend j u := by
  have he : B.z j ((B.A.e j).F u) = B.Q j u := by
    rw [z, (B.A.e j).F.left_inv hu]
  have he' : B.Q (j+1) (B.A.T j u) = (2:ℝ) • B.z (j+1) ((B.A.e j).F u) := by
    change B.Q (j+1) ((2:ℝ) • _) = _
    rw [map_smul]
    rfl
  change (1 - gluingCutoff ‖B.z j ((B.A.e j).F u)‖) • (B.A.S j • B.z j ((B.A.e j).F u)) +
    gluingCutoff ‖B.z j ((B.A.e j).F u)‖ • (B.A.S (j+1) • B.z (j+1) ((B.A.e j).F u)) = _
  rw [he, LinearIsometryEquiv.norm_map, B.A.S_succ, mul_comm 2, mul_smul, ← he', blend,
    map_sub, B.Q_succ, shellCutoff, sub_smul, one_smul, smul_add,
    smul_comm (B.A.S j) (gluingCutoff ‖u‖), smul_sub, smul_sub]
  abel

theorem blend_smooth (j : ℕ) {u : E3} (hl : 29 / 20 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    ContDiffAt ℝ ∞ (B.blend j) u := by
  have hT := B.smooth.smooth_T j (by linarith : 7/10 ≤ ‖u‖) hu
  have hQ : ∀ j, ContDiff ℝ ∞ (B.Q j) := fun j => (asCLM (B.Q j)).contDiff
  have hO : ContDiff ℝ ∞ (B.O j) := (asCLM (B.O j)).contDiff
  exact (hQ j).contDiffAt.add ((smooth_shellCutoff (by linarith : 0 < ‖u‖)).smul
    ((hQ (j+1)).contDiffAt.comp u (hT.sub hO.contDiffAt)))

theorem derivative_blend (j : ℕ) {u : E3} (hl : 29 / 20 ≤ ‖u‖) (hu : ‖u‖ ≤ 3)
    {C : ℝ} (hC : ‖fderiv ℝ shellCutoff u‖ ≤ C) :
    ‖fderiv ℝ (B.blend j) u - asCLM (B.Q j)‖ ≤ B.d j + C * B.η j := by
  let f := fun v => B.A.T j v - B.O j v
  let D := fderiv ℝ (B.A.T j) u - asCLM (B.O j)
  have hf : HasFDerivAt f D u := ((B.smooth.smooth_T j (by linarith : 7/10 ≤ ‖u‖)
    hu).differentiableAt (by simp)).hasFDerivAt.sub (asCLM (B.O j)).hasFDerivAt
  have hα := (smooth_shellCutoff (by linarith : 0 < ‖u‖)).differentiableAt (by simp)
  let M := asCLM (B.Q (j+1))
  have hD : ‖M.comp D‖ ≤ B.d j := by
    refine (M.opNorm_comp_le D).trans ?_
    rw [show ‖M‖ = 1 from LinearIsometry.norm_toContinuousLinearMap _,one_mul]
    exact B.fits.deriv j u (by linarith) hu
  have hL : ‖shellCutoff u • M.comp D‖ ≤ B.d j := by
    rw [norm_smul, shellCutoff, Real.norm_of_nonneg (gluingCutoff_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gluingCutoff_le_one _)).trans hD
  have hR : ‖(fderiv ℝ shellCutoff u).smulRight (M (f u))‖ ≤ C * B.η j := by
    have hC' := (norm_nonneg _).trans hC
    have hη' := B.fits.η_nonneg j
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro v
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, asCLM_apply,
      LinearIsometryEquiv.norm_map, mul_right_comm C]
    exact mul_le_mul ((fderiv ℝ shellCutoff u).le_of_opNorm_le hC v)
      (B.fits.zero j u hl hu) (norm_nonneg _) (by positivity)
  have hd := (asCLM (B.Q j)).hasFDerivAt.add (hα.hasFDerivAt.smul (M.hasFDerivAt.comp u hf))
  have he : fderiv ℝ (B.blend j) u = _ := hd.fderiv
  rw [he, add_sub_cancel_left]
  exact (norm_add_le _ _).trans (add_le_add hL hR)

/-- Locally the glued map in the `j`-th model is either the aligned chart
or the interpolant. In particular the distance function never enters the
differentiated formula. -/
theorem local_model (j : ℕ) {x : E3} (hl : 5 / 4 ≤ B.A.r x / B.A.S j)
    (hu : B.A.r x / B.A.S j < 5 / 2) :
    let u := (B.A.e j).F.symm x
    (B.atlas.glued ∘ (B.A.e j).F =ᶠ[𝓝 u] (B.A.S j) • (asCLM (B.Q j) : E3 → E3)) ∨
    (29 / 20 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 ∧ B.atlas.glued ∘ (B.A.e j).F =ᶠ[𝓝 u]
      (B.A.S j) • B.blend j) := by
  intro u
  have hx := (B.bands j x (by linarith) hu.le).1
  have hs : u ∈ (B.A.e j).F.source := (B.A.e j).F.map_target hx
  have hF : (B.A.e j).F u = x := (B.A.e j).F.right_inv hx
  have hc := (B.A.continuous_r.continuousAt.comp (x := u)
    ((B.smooth.charts j).forward u hs).continuousAt).div_const (B.A.S j)
  have hc' : Tendsto (fun w => B.A.r ((B.A.e j).F w) / B.A.S j) (𝓝 u)
      (𝓝 (B.A.r x / B.A.S j)) := by rw [← hF]; exact hc
  have hsrc := (B.A.e j).F.open_source.mem_nhds hs
  rcases le_or_gt (B.A.r x / B.A.S j) (3/2) with h | h
  · left
    have hε : ∀ k, B.atlas.ε k ≤ 1/8 := fun k => (B.A.small k).trans (by norm_num)
    filter_upwards [hsrc, hc'.eventually (Ioo_mem_nhds
      (by linarith : 19/16 < B.A.r x / B.A.S j) (by linarith : B.A.r x / B.A.S j < 13/8))]
      with w hw hh
    have he := B.atlas.gap (j := j) (x := (B.A.e j).F w) hε hh.1.le hh.2.le
    change B.atlas.glued ((B.A.e j).F w) = B.A.S j • B.Q j w
    rw [he]
    change B.A.S j • B.Q j ((B.A.e j).F.symm ((B.A.e j).F w)) = _
    rw [(B.A.e j).F.left_inv hw]
  · obtain ⟨hl',hu'⟩ := B.ratio_bounds j h.le hu.le
    refine Or.inr ⟨hl',hu',?_⟩
    filter_upwards [hsrc, hc'.eventually (Ioo_mem_nhds h hu)] with w hw hh
    have hi := B.atlas.bandIndex_eq (j := j) (x := (B.A.e j).F w)
      (le_trans (by norm_num) hh.1.le) hh.2
    rw [Function.comp_apply, DyadicAnnularAtlas.glued, hi]
    exact B.band_model j hw


end AlignedChain

end StationaryEnds.RiemannianAppendix
