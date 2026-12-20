module

public import StationaryEnds.RiemannianAppendix.PhaseStep

/-!
# Finite subdivisions for the splitting of a transition phase

A smooth bounded radial map fixes the entire inner ball and never
brings an exterior point into it. Uniform continuity on a compact
ball and on a closed collar then gives one number of steps for all
endpoints of the contraction.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Stokes.Region

theorem bounded_radial {r : ℝ} (hr : 0 < r) :
    ∃ p : E3 → E3, ContDiff ℝ 2 p ∧ (∀ x, ‖p x‖ ≤ r + 1) ∧
      (∀ x, ‖x‖ < r → p x = x) ∧ ∀ x, r ≤ ‖x‖ → r ≤ ‖p x‖ := by
  let b : ContDiffBump (0:E3) := ⟨r,r+1,hr,by linarith⟩
  let p := fun x : E3 => (b x + (1 - b x) * (r / ‖x‖)) • x
  have he (x) (hx : ‖x‖ < r) : p x = x := by
    have hh : x ∈ closedBall (0:E3) b.rIn := by rw [mem_closedBall,dist_zero_right]; exact hx.le
    simp [p,b.one_of_mem_closedBall hh]
  have hn (x : E3) (hx : r ≤ ‖x‖) : ‖p x‖ = b x * ‖x‖ + (1 - b x) * r := by
    have hp := hr.trans_le hx
    have hh : 0 ≤ b x + (1 - b x) * (r / ‖x‖) :=
      add_nonneg b.nonneg (mul_nonneg (sub_nonneg.mpr b.le_one) (div_nonneg hr.le hp.le))
    unfold p
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh,add_mul,
      mul_assoc,div_mul_cancel₀ _ hp.ne']
  refine ⟨p,?_,?_,he,fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < r
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt (gt_mem_nhds hx)] with y hy
      exact he y hy
    have hp := hr.trans_le (le_of_not_gt hx)
    have hb := (b.contDiff (n := 2)).contDiffAt (x := x)
    have hnorm : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖) x :=
      contDiffAt_id.norm ℝ (norm_pos_iff.mp hp)
    exact (hb.add ((contDiffAt_const.sub hb).mul
      (contDiffAt_const.div hnorm hp.ne'))).smul contDiffAt_id
  · intro x
    rcases lt_or_ge ‖x‖ r with hx|hx
    · rw [he x hx]
      linarith
    rw [hn x hx]
    rcases le_total ‖x‖ (r+1) with h|h
    · nlinarith [b.nonneg (x := x),b.le_one (x := x)]
    have hh : b.rOut ≤ dist x 0 := by rw [dist_zero_right]; exact h
    rw [b.zero_of_le_dist hh]
    linarith
  rw [hn x hx]
  nlinarith [b.nonneg (x := x)]

variable {n : ℕ} {R : Region n} {θ : E3 → Circle}

theorem Transition.uniform (h : R.Transition θ) (M : ℝ) :
    ∃ δ > (0:ℝ), ∀ x ∈ closedBall (0:E3) M, ∀ y ∈ closedBall (0:E3) M,
      dist y x < δ → |R.depth y - R.depth x| < 1/4 ∧
        (|R.depth x| < 3/2 → θ y - θ x ≠ seam) := by
  let K := closedBall (0:E3) M
  let L := {z ∈ K | |R.depth z| ≤ 2}
  have hc : IsCompact K := isCompact_closedBall _ _
  have hc' : IsCompact L := hc.inter_right (isClosed_le R.depth_continuous.abs continuous_const)
  have hθ : ContinuousOn θ L := fun x hx =>
    (h x (hx.2.trans_lt (by norm_num))).continuousAt.continuousWithinAt
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous R.depth_continuous.continuousOn) (1/4) (by norm_num)
  obtain ⟨e,he,he'⟩ := Metric.uniformContinuousOn_iff.mp
    (hc'.uniformContinuousOn_of_continuous hθ) _ (dist_pos.mpr seam_ne)
  refine ⟨min d e,lt_min hd he,fun x hx y hy hdist => ?_⟩
  have h₁ := hd' y hy x hx (lt_min_iff.mp hdist).1
  rw [Real.dist_eq] at h₁
  refine ⟨h₁,fun hh heq => ?_⟩
  have hx' : x ∈ L := ⟨hx,by linarith⟩
  have hy' : y ∈ L := ⟨hy,abs_le.mpr (by
    have ha := abs_lt.mp h₁
    have hb := abs_lt.mp hh
    constructor <;> linarith)⟩
  have h₂ := he' y hy' x hx' (lt_min_iff.mp hdist).2
  rw [← dist_sub_right (θ y) (θ x) (θ x),heq,sub_self] at h₂
  exact lt_irrefl _ h₂

theorem Transition.split_bounded (h : R.Transition θ) {p : E3 → E3}
    (hp : ContDiff ℝ 2 p) {M : ℝ} (hM : 0 < M) (hb : ∀ x, ‖p x‖ ≤ M) :
    Nonempty (R.Splitting θ p) := by
  obtain ⟨δ,hδ,hs⟩ := h.uniform M
  obtain ⟨N,hN⟩ := exists_nat_gt (M / δ)
  have hN' : 0 < (N:ℝ) := (div_pos hM hδ).trans hN
  let y (i : ℕ) (x : E3) := ((i:ℝ) / N) • p x
  have hy (i : ℕ) : ContDiff ℝ 2 (y i) := by unfold y; fun_prop
  have bound (i : ℕ) (hi : i ≤ N) (x : E3) : y i x ∈ closedBall (0:E3) M := by
    rw [mem_closedBall,dist_zero_right]
    dsimp only [y]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hN').mpr
      (by exact_mod_cast hi))).trans (hb x)
  have step (i : ℕ) (hi : i+1 ≤ N) : R.Step θ (y i) (y (i+1)) := by
    have hd (x : E3) : dist (y (i+1) x) (y i x) < δ := by
      rw [dist_eq_norm]
      dsimp only [y]
      rw [← sub_smul,← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),one_div,inv_mul_lt_iff₀ hN']
      exact (hb x).trans_lt ((div_lt_iff₀ hδ).mp hN)
    have hh (x) := hs _ (bound i (by omega) x) _ (bound (i+1) hi x) (hd x)
    exact ⟨hy _,hy _,fun x => (hh x).1,fun x => (hh x).2⟩
  have H (i : ℕ) (hi : i ≤ N) : Nonempty (R.Splitting θ (y i)) := by
    induction i with
    | zero =>
      refine ⟨⟨fun _ => θ 0,fun _ => 0,fun _ _ => smooth_const _ _,
        fun _ _ => smooth_const _ _,?_⟩⟩
      intro x _
      simp [y]
    | succ i ih =>
      obtain ⟨S⟩ := ih (by omega)
      exact ⟨S.advance h (step i hi)⟩
  have he : y N = p := by
    funext x
    simp [y,hN'.ne']
  exact he ▸ H N le_rfl

end Cut.Stokes.Region

end StationaryEnds.RiemannianAppendix
