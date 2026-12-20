module

public import StationaryEnds.Completion.SurfaceCalculus

/-!
# Logarithmic potentials of a surface chord

Regularizing the logarithm separates its Laplacian into a symmetric
concentrating kernel and a bounded curvature correction.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {x y : E3}

def chord (x y : E3) := ‖x-y‖ ^ 2
def height (N : E3 → E3) (x y : E3) := ⟪N x,x-y⟫

theorem chord_swap (x y : E3) : chord x y = chord y x := by
  rw [chord,chord,norm_sub_rev]

theorem chord_nn (x y : E3) : 0 ≤ chord x y := sq_nonneg _

theorem chord_pos (hx : x ≠ y) : 0 < chord x y := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
  (sub_ne_zero.mpr hx))

theorem chord_smooth (y : E3) : ContDiff ℝ ∞ (fun x => chord x y) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

theorem chord_deriv (x y : E3) :
    HasFDerivAt (fun z => chord z y) ((2:ℝ) • innerSL ℝ (x-y)) x := by
  apply ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.congr_fderiv
  ext v
  simp

variable {φ : ℝ → ℝ}

theorem radial_deriv (h : DifferentiableAt ℝ φ (chord x y)) :
    HasFDerivAt (fun z => φ (chord z y))
      (deriv φ (chord x y) • ((2:ℝ) • innerSL ℝ (x-y))) x :=
  h.hasDerivAt.comp_hasFDerivAt x (chord_deriv x y)

theorem radial_hessian (h : ContDiffAt ℝ 2 φ (chord x y)) (v : E3) :
    fderiv ℝ (fderiv ℝ (fun z => φ (chord z y))) x v v =
      4 * deriv (deriv φ) (chord x y) * ⟪v,x-y⟫^2 +
      2 * deriv φ (chord x y) * ‖v‖^2 := by
  have he : fderiv ℝ (fun z => φ (chord z y)) =ᶠ[𝓝 x]
      fun z => deriv φ (chord z y) • ((2:ℝ) • innerSL ℝ (z-y)) := by
    filter_upwards [(chord_smooth y).continuous.continuousAt.eventually
      (h.eventually (by simp))] with z hz
    exact (radial_deriv (hz.differentiableAt (by simp))).fderiv
  have hd : ContDiffAt ℝ 1 (deriv φ) (chord x y) :=
    (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))
  have ha := radial_deriv (hd.differentiableAt one_ne_zero)
  have hb : HasFDerivAt (fun z => (2:ℝ) • innerSL ℝ (z-y)) ((2:ℝ) •
      ((innerSL ℝ (E := E3)).comp (ContinuousLinearMap.id ℝ E3))) x := ((innerSL ℝ (E := E3)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).const_smul (2:ℝ)
  rw [he.fderiv_eq,(ha.fun_smul hb).fderiv]
  simp [innerSL_apply_apply,real_inner_comm v]
  rw [show ((innerSL ℝ) v) v = ‖v‖^2 from real_inner_self_eq_norm_sq v,inner_sub_right]
  ring

theorem Embedded.laplace_radial (B : Embedded S N) (hx : x ∈ S)
    (h : ContDiffAt ℝ 2 φ (chord x y)) :
    laplace N (fun z => φ (chord z y)) x =
      4 * deriv (deriv φ) (chord x y) * (chord x y - height N x y ^ 2) +
      2 * deriv φ (chord x y) * (2 - H N x * height N x y) := by
  have hf : ContDiffAt ℝ 2 (fun z => φ (chord z y)) x :=
    h.comp x ((chord_smooth y).contDiffAt.of_le (by simp))
  rw [B.laplace_trace hx hf,(radial_deriv (h.differentiableAt (by simp))).fderiv]
  simp only [radial_hessian h,Finset.sum_add_distrib,← Finset.mul_sum,project_pair (B.unit hx),
    project_trace (B.unit hx),smul_apply,smul_eq_mul,innerSL_apply_apply]
  unfold height chord
  rw [real_inner_comm (N x)]
  ring

def profile (V : ℝ → ℝ) (t s : ℝ) := Real.log (s+t) / 2 + V s

def source (t : ℝ) (x y : E3) := 2 * t / (chord x y + t)^2

def defect (N : E3 → E3) (V : ℝ → ℝ) (t : ℝ) (x y : E3) :=
  H N x * (height N x y / (chord x y + t)) - 2 * (height N x y / (chord x y + t))^2 -
  (4 * deriv (deriv V) (chord x y) * (chord x y - height N x y ^ 2) +
    2 * deriv V (chord x y) * (2 - H N x * height N x y))

variable {V : ℝ → ℝ} {s t : ℝ}

theorem deriv_smooth (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (deriv V) :=
  (hV.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
    (contDiff_const (c := (1:ℝ)))

theorem profile_deriv (hV : ContDiff ℝ ∞ V) (hs : 0 < s+t) :
    HasDerivAt (profile V t) ((s+t)⁻¹ / 2 + deriv V s) s := by
  have hd := (((hasDerivAt_id' s).add_const t).log hs.ne').div_const 2
  rw [one_div] at hd
  exact hd.fun_add ((hV.differentiable (by simp) s).hasDerivAt)

theorem profile_second (hV : ContDiff ℝ ∞ V) (hs : 0 < s+t) :
    deriv (deriv (profile V t)) s = -1/(s+t)^2 / 2 + deriv (deriv V) s := by
  have he : deriv (profile V t) =ᶠ[𝓝 s] fun z => (z+t)⁻¹ / 2 + deriv V z := by
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually
      (lt_mem_nhds hs)] with z hz
    exact (profile_deriv hV hz).deriv
  rw [he.deriv_eq]
  exact ((((hasDerivAt_id' s).add_const t).inv hs.ne').div_const 2).fun_add
    (((deriv_smooth hV).differentiable (by simp) s).hasDerivAt)
    |>.deriv

theorem profile_smooth (hV : ContDiff ℝ ∞ V) (hs : 0 < s+t) :
    ContDiffAt ℝ ∞ (profile V t) s :=
  (((contDiffAt_id.add contDiffAt_const).log hs.ne').div_const _).add hV.contDiffAt

theorem Embedded.laplace_profile (B : Embedded S N) (hx : x ∈ S)
    (hV : ContDiff ℝ ∞ V) (y : E3) (ht : 0 < t) :
    laplace N (fun z => profile V t (chord z y)) x =
      source t x y - defect N V t x y := by
  have h := add_pos_of_nonneg_of_pos (chord_nn x y) ht
  rw [B.laplace_radial hx ((profile_smooth hV h).of_le (by simp)),
    profile_second hV h,(profile_deriv hV h).deriv,source,defect]
  field_simp
  ring

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
