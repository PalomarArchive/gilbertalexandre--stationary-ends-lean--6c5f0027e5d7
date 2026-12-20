module

public import StationaryEnds.Completion.PuncturedGreen

/-!
# Hölder gain at a puncture by interpolation

The source has a limit with error O(√r), and its derivative may grow
as fast as r⁻³. Interpolating on each ball of radius r/2 gives a uniform
1/7-Hölder bound. The traced Poisson solution then agrees with the given
bounded solution on the punctured ball.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Punctured

variable {f : Scalar} {x y : R3} {C c : ℝ}

/-- A loss of three powers in the derivative estimate still permits a
positive Hölder exponent when the values decay like the square root. -/
theorem interpolate_seventh {b d r : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hc : 0 ≤ C) (h1 : b ≤ 2*C*Real.sqrt r) (h2 : b*r^3 ≤ 8*C*d) :
    b ≤ 4*C*d^(1/7:ℝ) := by
  have h3 : b^2 ≤ (2*C)^2 * r := by
    have h := pow_le_pow_left₀ hb h1 2
    rwa [mul_pow, Real.sq_sqrt hr] at h
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h3 3
  rw [mul_pow, ← pow_mul, ← pow_mul] at h4
  have h5 : (d^(1/7:ℝ))^7 = d := by
    rw [← Real.rpow_mul_natCast hd]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by positivity)
  rw [mul_pow, h5]
  calc
    _ = b^6*b := by ring
    _ ≤ (2*C)^6 * r^3 * b := mul_le_mul_of_nonneg_right h4 hb
    _ = (2*C)^6 * (b*r^3) := by ring
    _ ≤ (2*C)^6 * (8*C*d) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by
      ring_nf
      linarith [show 0 ≤ C^7*d by positivity]

theorem near_lipschitz (hf : DifferentiableOn ℝ f (punct 1))
    (hd : ∀ z ∈ punct 1, ‖fderiv ℝ f z‖ * ‖z‖^3 ≤ C)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : dist x y < ‖x‖/2) :
    |f x - f y| * ‖x‖^3 ≤ 8*C*dist x y := by
  have hp : 0 < ‖x‖ := by linarith [dist_nonneg (x := x) (y := y)]
  let A := B ∩ ball x (‖x‖/2)
  have hmem (z : R3) (hz : z ∈ A) : z ∈ punct 1 ∧ ‖x‖/2 ≤ ‖z‖ := by
    have h1 : dist x z < ‖x‖/2 := by rw [dist_comm]; exact mem_ball.mp hz.2
    rw [dist_eq_norm] at h1
    have ht := norm_sub_norm_le x z
    have h2 : ‖x‖/2 ≤ ‖z‖ := by linarith
    exact ⟨⟨hz.1,norm_pos_iff.mp (by linarith)⟩, h2⟩
  have hder (z : R3) (hz : z ∈ A) : ‖fderiv ℝ f z‖ ≤ 8*C/‖x‖^3 := by
    obtain ⟨hz',hb⟩ := hmem z hz
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 3)
      (norm_nonneg (fderiv ℝ f z))
    linarith [hd z hz']
  have hLip := ((convex_ball (0:R3) 1).inter (convex_ball x (‖x‖/2))).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => hf.differentiableAt ((isOpen_punct _).mem_nhds (hmem _ hz).1)) hder
    (show y ∈ A from ⟨hy,mem_ball.mpr (by rwa [dist_comm])⟩)
    (show x ∈ A from ⟨hx,mem_ball_self (by positivity)⟩)
  rw [Real.norm_eq_abs, ← dist_eq_norm, div_mul_eq_mul_div] at hLip
  exact (le_div_iff₀ (by positivity)).mp hLip

theorem holder_aux (hf : DifferentiableOn ℝ f (punct 1)) (hC : 0 ≤ C)
    (hv : ∀ z ∈ B, |f z - c| ≤ C * Real.sqrt ‖z‖)
    (hd : ∀ z ∈ punct 1, ‖fderiv ℝ f z‖ * ‖z‖^3 ≤ C)
    (hx : x ∈ B) (hy : y ∈ B) (hyx : ‖y‖ ≤ ‖x‖) :
    |f x - f y| ≤ 4*C*dist x y ^ (1/7:ℝ) := by
  have h1 : |f x - f y| ≤ 2*C*Real.sqrt ‖x‖ := by
    have h := abs_sub_le (f x) c (f y)
    rw [abs_sub_comm c] at h
    linarith [hv x hx, hv y hy, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyx) hC]
  refine interpolate_seventh (abs_nonneg _) dist_nonneg (norm_nonneg _) hC h1 ?_
  rcases lt_or_ge (dist x y) (‖x‖/2) with h|h
  · exact near_lipschitz hf hd hx hy h
  have hx1 := (mem_ball_zero_iff.mp hx).le
  have hs : Real.sqrt ‖x‖ ≤ 1 := by simpa using Real.sqrt_le_sqrt hx1
  have h2 := h1.trans (mul_le_of_le_one_right (by positivity) hs)
  have h3 : ‖x‖^3 ≤ ‖x‖ := pow_le_of_le_one (norm_nonneg _) hx1 (by decide)
  refine (mul_le_mul h2 h3 (by positivity) (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left h hC, mul_nonneg hC (dist_nonneg (x := x) (y := y))]

theorem source_of_decay (hf : DifferentiableOn ℝ f (punct 1)) (hC : 0 ≤ C)
    (hv : ∀ z ∈ B, |f z - c| ≤ C * Real.sqrt ‖z‖)
    (hd : ∀ z ∈ punct 1, ‖fderiv ℝ f z‖ * ‖z‖^3 ≤ C) :
    Green.Source (1/7) (|c|+4*C) f := by
  refine ⟨by norm_num, by norm_num, by positivity, ?_, ?_⟩
  · intro z hz
    have hs : Real.sqrt ‖z‖ ≤ 1 := by simpa using Real.sqrt_le_sqrt (mem_ball_zero_iff.mp hz).le
    have h := abs_add_le (f z - c) c
    rw [sub_add_cancel] at h
    linarith [(hv z hz).trans (mul_le_of_le_one_right hC hs)]
  · intro x hx y hy
    refine le_trans (b := 4*C*dist x y ^ (1/7:ℝ)) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg c)) (by positivity))
    rcases le_total ‖y‖ ‖x‖ with h|h
    · exact holder_aux hf hC hv hd hx hy h
    rw [abs_sub_comm,dist_comm]
    exact holder_aux hf hC hv hd hy hx h

/-- The missing value is prescribed by the limit of Δu. -/
noncomputable def fill (f : Scalar) (c : ℝ) : Scalar := by
  classical
  exact fun x => if x = 0 then c else f x

theorem fill_eq (f : Scalar) (c : ℝ) {R : ℝ} : EqOn (fill f c) f (punct R) :=
  fun _ hx => ite_eq_right hx.2

theorem fill_zero (f : Scalar) (c : ℝ) : fill f c 0 = c := ite_eq_left rfl

theorem fill_source (hf : DifferentiableOn ℝ f (punct 1)) (hC : 0 ≤ C)
    (hv : ∀ z ∈ punct 1, |f z - c| ≤ C * Real.sqrt ‖z‖)
    (hd : ∀ z ∈ punct 1, ‖fderiv ℝ f z‖ * ‖z‖^3 ≤ C) :
    Green.Source (1/7) (|c|+4*C) (fill f c) := by
  refine source_of_decay (hf.congr (fill_eq f c)) hC ?_ ?_
  · intro z hz
    by_cases h0 : z = 0
    · rw [h0,fill_zero,sub_self,abs_zero]
      positivity
    rw [fill_eq f c (show z ∈ punct 1 from ⟨hz,h0⟩)]
    exact hv z ⟨hz,h0⟩
  · intro z hz
    have he : fill f c =ᶠ[𝓝 z] f :=
      (isOpen_punct _).eventually_mem hz |>.mono fun _ h => fill_eq f c h
    rw [he.fderiv_eq]
    exact hd z hz

/-- The second gain gives a genuine C²,μ representative of the function
itself. Boundedness rules out any extra harmonic singularity. -/
theorem zero_trace_completion {u : Scalar} {N : ℝ}
    (hu : ContDiffOn ℝ 2 u (punct 1)) (hc : ContinuousOn u shell)
    (ho : EqOn u (fun _ => 0) (sphere (0:R3) 1))
    (hb : ∀ y ∈ shell, |u y| ≤ N)
    (hf : DifferentiableOn ℝ (lapl u) (punct 1)) (hC : 0 ≤ C)
    (hv : ∀ z ∈ punct 1, |lapl u z - c| ≤ C * Real.sqrt ‖z‖)
    (hd : ∀ z ∈ punct 1, ‖fderiv ℝ (lapl u) z‖ * ‖z‖^3 ≤ C) :
    ∃ w : Scalar, EqOn u w (punct 1) ∧ ContDiffOn ℝ 2 w B ∧
      cjNorm (1/7) 2 B w ≠ ⊤ ∧ lapl w 0 = c := by
  have hs := fill_source hf hC hv hd
  have he := hs.zero_solves
  let w := Green.zeroSolution (fill (lapl u) c)
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn he.continuous
  have h0 : (0:R3) ∈ B := mem_ball_self zero_lt_one
  refine ⟨w, ?_, he.regular, ?_, (he.lapl_eq h0).trans (fill_zero _ _)⟩
  · refine (punctured_unique (M := N+A) hu hc he.regular he.continuous
      (fun _ hx => ((he.lapl_eq hx.1).trans (fill_eq _ _ hx)).symm)
      (ho.trans he.trace.symm) ?_).mono closed_of_punct
    intro y hy
    exact (abs_sub _ _).trans (add_le_add (hb _ hy)
      (by rw [← Real.norm_eq_abs]; exact hA _ hy.1))
  · exact ((hs.const_mul (-3 * I0)⁻¹).schauder.trans_lt ENNReal.ofReal_lt_top).ne

end Punctured

end StationaryEnds.Completion.Coupled
