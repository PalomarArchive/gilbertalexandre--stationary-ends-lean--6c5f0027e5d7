module

public import StationaryEnds.RiemannianAppendix.TubeSeparation
public import StationaryEnds.RiemannianAppendix.PuncturedLift

/-!
# Truncating an exterior circle map without changing its periods

On a far Euclidean annulus the map has a real determination. A
bump function applied to this determination makes the phase
constant at infinity while leaving all boundary restrictions fixed.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown

namespace Cut.Stokes.Region

variable {n : ℕ} (R : Region n) {θ : E3 → Circle} {r : ℝ}

theorem ball_bound : ∃ r > (0:ℝ), ∀ x : E3, R.depth x ≤ 2 → ‖x‖ < r := by
  obtain ⟨d,hd⟩ := (R.compact_depth (by norm_num : (2:ℝ) < 3)).isBounded.subset_ball 0
  refine ⟨max 1 d,lt_of_lt_of_le one_pos (le_max_left _ _),fun x hx => ?_⟩
  have h : x ∈ ball (0:E3) d := hd hx
  rw [mem_ball,dist_zero_right] at h
  exact h.trans_le (le_max_right _ _)

theorem truncate (hr : 0 < r) (hb : ∀ x : E3, R.depth x ≤ 2 → ‖x‖ < r) (h : R.Outside θ) :
    ∃ ψ : E3 → Circle, R.Outside ψ ∧ (∀ x, R.depth x ≤ 2 → ψ x = θ x) ∧
      ∀ x, r+2 < ‖x‖ → differential ψ x = 0 := by
  have hc : ContinuousOn θ {x | -2 < R.depth x} := fun x hx =>
    (h x hx).continuousAt.continuousWithinAt
  have ha (x : E3) (hx : r ≤ ‖x‖) : -2 < R.depth x :=
    lt_trans (by norm_num : (-2:ℝ) < 2) (lt_of_not_ge fun hm => hx.not_gt (hb x hm))
  obtain ⟨u,hu,he⟩ := RealLift.annulus (Homeomorph.refl E3) hr (show r ≤ r+4 by linarith)
    hc (fun x hx => ha x hx.1)
  let b : ContDiffBump (0:E3) := ⟨r+1,r+2,by positivity,by linarith⟩
  let ψ : E3 → Circle := fun x => if ‖x‖ ≤ r then θ x else ((b x * u x:ℝ):Circle)
  have near (x : E3) (hx : ‖x‖ < r+1) : ψ x = θ x := by
    dsimp only [ψ]
    split
    · rfl
    rename_i h'
    have hh : x ∈ closedBall (0:E3) b.rIn := by rw [mem_closedBall,dist_zero_right]; exact hx.le
    rw [b.one_of_mem_closedBall hh,one_mul]
    exact he _ (show ‖x‖ ∈ Icc r (r+4) from ⟨le_of_not_ge h',by linarith⟩)
  have far (x : E3) (hx : r+2 < ‖x‖) : ψ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt (lt_mem_nhds hx)] with y hy
    change r+2 < ‖y‖ at hy
    have hh : b.rOut ≤ dist y 0 := by rw [dist_zero_right]; exact hy.le
    rw [show ψ y = ((b y*u y:ℝ):Circle) from ite_eq_right (by linarith : ¬ ‖y‖ ≤ r),
      b.zero_of_le_dist hh,zero_mul,AddCircle.coe_zero]
  refine ⟨ψ,?_,fun x hx => near x (by linarith [hb x hx]),?_⟩
  · intro x hx
    rcases lt_or_ge ‖x‖ (r+1) with hi|hi
    · refine (h x hx).congr ?_
      filter_upwards [continuous_norm.continuousAt (gt_mem_nhds hi)] with y hy
      exact (near y hy).symm
    rcases lt_or_ge (r+2) ‖x‖ with hi'|hi'
    · exact (smooth_const 0 x).congr (far x hi').symm
    have hn : {y : E3 | ‖y‖ ∈ Icc r (r+4)} ∈ 𝓝 x :=
      continuous_norm.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hc' : ContinuousAt u x := hu.continuousAt hn
    have hu' := (h _ hx).lift hc' (show ∀ᶠ y in 𝓝 x, (u y:Circle) = θ y from
      (show ∀ᶠ y in 𝓝 x, ‖y‖ ∈ Icc r (r+4) from hn).mono fun y hy => he _ hy)
    refine ⟨fun y => b y * u y,(b.contDiff (n := 2)).contDiffAt.mul hu',?_⟩
    filter_upwards [continuous_norm.continuousAt (lt_mem_nhds (by linarith : r < ‖x‖))] with y hy
    exact (ite_eq_right (not_le_of_gt hy)).symm
  intro x hx
  have hh : ∀ᶠ y in 𝓝 x, ((0:ℝ):Circle) = ψ y :=
    (far x hx).mono fun y hy => by rw [hy,AddCircle.coe_zero]
  rw [differential_eq continuousAt_const hh,fderiv_const_apply]

end Cut.Stokes.Region

end StationaryEnds.RiemannianAppendix
