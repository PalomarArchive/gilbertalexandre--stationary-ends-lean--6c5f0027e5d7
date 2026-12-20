module

public import StationaryEnds.RiemannianAppendix.SpinPotential

/-!
# Local angular curvature

The Euclidean solid angle is the curvature of a local orthonormal
frame. Correct its density by the curl of the difference of the two
connections in the physical and Euclidean metrics.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Surface Blowdown

variable {x : E3} {N : E3 → E3} {Q : Surface.Frame}
    {g : E3 → Bil3} {u : E3 → ℝ}

lemma form_curl {A : Stokes.Form E3} (hA : DifferentiableAt ℝ A x) (v w : E3) :
    curl (fun y a => A y a) x v w = fderiv ℝ A x v w - fderiv ℝ A x w v := by
  simp [curl,fderiv_clm_apply hA (differentiableAt_const _)]

lemma flat_connection (hQ : DifferentiableAt ℝ Q x)
    (hq : ∀ᶠ y in 𝓝 x, Surface.Reference (N y) (Q y)) (v : E3) :
    connection Round.flatConn Q x v = -alpha N (first Q) x v := by
  have h := perpendicular_pair Round.flatConn hQ.fst hQ.snd (hq.mono fun _ h => h.ab) v
  change ⟪(Q x).1,Round.flatConn.covD (second Q) x v⟫ = _
  rw [← neg_neg ⟪_,_⟫]
  congr 1
  change -flatMetric (Q x).1 (Round.flatConn.covD (fun y => (Q y).2) x v) = _
  rw [← h]
  simp [alpha,first,hq.self_of_nhds.second_eq,Round.flatConn,MetricConnection.covD]
  rfl

lemma angular_curvature (hN : ContDiffAt ℝ ∞ N x) (hQ : ContDiffAt ℝ ∞ Q x)
    (hq : ∀ᶠ y in 𝓝 x, Surface.Reference (N y) (Q y)) (v w : E3) :
    fderiv ℝ (connection Round.flatConn Q) x v w -
      fderiv ℝ (connection Round.flatConn Q) x w v = omega N x v w := by
  have hm : ContDiffAt ℝ 2 (first Q) x := hQ.fst.of_le (by simp)
  have hp : ∀ᶠ y in 𝓝 x, Pair (N y) (first Q y) := by
    filter_upwards [hq] with y hy
    have hh : ⟪(Q y).1,(Q y).1⟫ = 1 := hy.aa
    rw [real_inner_self_eq_norm_sq] at hh
    exact ⟨hy.unit,by change ‖(Q y).1‖ = 1; nlinarith [norm_nonneg (Q y).1],hy.first⟩
  have he (a : E3) : (fun y => connection Round.flatConn Q y a) =ᶠ[𝓝 x]
      -(fun y => alpha N (first Q) y a) := by
    filter_upwards [(hQ.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      hq.eventually_nhds] with y hy hr
    exact flat_connection (hy.differentiableAt (by simp)) hr a
  have ha := (form_smooth Round.flatConn hQ).differentiableAt (by simp)
  rw [← form_curl ha,curl,(he w).fderiv_eq,(he v).fderiv_eq,fderiv_neg,fderiv_neg,
    neg_apply,neg_apply]
  linarith [alpha_curl (hN.differentiableAt (by simp)) hm hp v w]

lemma normal_coord (hd : fderiv ℝ u x ≠ 0) (i : Fin 3) :
    fderiv ℝ u x (ev i) = ‖fderiv ℝ u x‖ * Surface.normal u x i := by
  rw [← ev_right,normal_dot,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hd)]

lemma metric_curl_factor {A : Stokes.Form E3} (ha : DifferentiableAt ℝ A x)
    (hu : ContDiffAt ℝ 2 u x) (hd : fderiv ℝ u x ≠ 0) :
    cyclic (wedge u (fun x v => A x v)) x (ev 0) (ev 1) (ev 2) =
      -‖fderiv ℝ u x‖ * Surface.curl (Surface.normal u) A x := by
  have hg (v : E3) : DifferentiableAt ℝ (fun y => A y v) x :=
    ha.clm_apply (differentiableAt_const _)
  rw [wedge_derivative hu hg,Surface.curl]
  simp only [form_curl ha,normal_coord hd]
  ring

lemma flat_factor (hd : fderiv ℝ u x ≠ 0) (hQ : ContDiffAt ℝ ∞ Q x)
    (hu : ContDiffAt ℝ ∞ u x)
    (hq : ∀ᶠ y in 𝓝 x, Surface.Reference (Surface.normal u y) (Q y)) :
    wedgeArea u (Surface.normal u) x (ev 0) (ev 1) (ev 2) =
      ‖fderiv ℝ u x‖ * Surface.curl (Surface.normal u) (connection Round.flatConn Q) x := by
  simp only [wedgeArea,Surface.curl,angular_curvature (normal_smooth hu hd) hQ hq,
    normal_coord hd]
  ring

lemma gradient_sq_pos (C : MetricConnection g) (hd : fderiv ℝ u x ≠ 0) :
    0 < C.gradientSq u x := by
  apply C.pos
  intro he
  apply hd
  ext v
  rw [← C.gradient_pair,he,map_zero,zero_apply]

lemma unit_near (hu : ContDiffAt ℝ ∞ u x) (hd : fderiv ℝ u x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ‖Surface.normal u y‖ = 1 :=
  ((hu.continuousAt_fderiv (by simp)).eventually_ne hd).mono fun _ h =>
    Surface.normal_unit h

lemma angle_point (C : MetricConnection g) (hu : ContDiffAt ℝ ∞ u x)
    (hd : fderiv ℝ u x ≠ 0) :
    wedgeArea u (Surface.normal u) x (ev 0) (ev 1) (ev 2) +
      ‖fderiv ℝ u x‖ * Surface.curl (Surface.normal u)
        (Surface.transgression C (Surface.normal u)) x =
    ‖fderiv ℝ u x‖ * Surface.density (g x) (Surface.normal u) x * C.levelCurvature u x := by
  let n := Surface.normal u
  let Q := reference n (seed (n x))
  have hn : ContDiffAt ℝ ∞ n x := Surface.normal_smooth hu hd
  have hq : ContDiffAt ℝ ∞ Q x := reference_smooth hn (seed_ne n x)
  have hh : ∀ᶠ y in 𝓝 x, Surface.Reference (n y) (Q y) :=
    (local_ref (hn.of_le (by simp)) (unit_near hu hd) (seed_ne n x)).mono fun _ h => h.2
  have he : Surface.curl n (Surface.transgression C n) x =
      Surface.curl n (difference C Q) x := by
    rw [Surface.curl,Surface.curl,
      (transgression_germ C (hn.of_le (by simp)) (unit_near hu hd) (seed_ne n x)).fderiv_eq]
  rw [flat_factor hd hq hu hh,he,curl_difference C hq hh.self_of_nhds,
    lifted_curvature C hu (gradient_sq_pos C hd) hq hh]
  change _ = ‖fderiv ℝ u x‖ * areaRatio (g x) (Q x) * C.levelCurvature u x
  ring

end Spin

end StationaryEnds.RiemannianAppendix.Cut
