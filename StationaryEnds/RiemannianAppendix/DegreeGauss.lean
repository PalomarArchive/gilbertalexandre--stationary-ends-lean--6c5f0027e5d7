module

public import StationaryEnds.RiemannianAppendix.DegreeForms
public import StationaryEnds.Completion.SurfaceCalculus

/-!
# The Gaussian curvature as the signed Jacobian of the normal map
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

open Degree

variable {S : Set E3} {N : E3 → E3} {x : E3}

/-- The second elementary symmetric function in Cartesian coordinates. -/
private theorem second_symmetric (A : Fin 3 → E3) :
    ((∑ i : Fin 3, ⟪ev i,A i⟫)^2 -
      ∑ i : Fin 3, ∑ j : Fin 3, ⟪ev i,A j⟫ * ⟪ev j,A i⟫) / 2 =
      Degree.triple (ev 0) (A 1) (A 2) + Degree.triple (ev 1) (A 2) (A 0) + Degree.triple (ev 2) (A 0) (A 1) := by
  simp [Fin.sum_univ_three,Degree.triple,ev,EuclideanSpace.inner_single_left]
  ring

private theorem second_tangent {p : E3} (hp : ‖p‖ = 1) (A : Fin 3 → E3)
    (hA : ∀ i, ⟪p,A i⟫ = 0) :
    Degree.triple (ev 0) (A 1) (A 2) + Degree.triple (ev 1) (A 2) (A 0) + Degree.triple (ev 2) (A 0) (A 1) =
      p 0 * Degree.triple p (A 1) (A 2) + p 1 * Degree.triple p (A 2) (A 0) +
        p 2 * Degree.triple p (A 0) (A 1) := by
  rw [projected_area _ hp (hA 1) (hA 2),projected_area _ hp (hA 2) (hA 0),
    projected_area _ hp (hA 0) (hA 1)]
  simp only [height2,ev_left]

private theorem erase_normal (p v : E3) (A : Fin 3 → E3) :
    p 0 * Degree.triple p (A 1-p 1 • v) (A 2-p 2 • v) +
    p 1 * Degree.triple p (A 2-p 2 • v) (A 0-p 0 • v) +
    p 2 * Degree.triple p (A 0-p 0 • v) (A 1-p 1 • v) =
      p 0 * Degree.triple p (A 1) (A 2) + p 1 * Degree.triple p (A 2) (A 0) +
        p 2 * Degree.triple p (A 0) (A 1) := by
  simp only [Degree.triple,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem Embedded.gauss_triple (B : Embedded S N) (hx : x ∈ S) :
    gauss N x =
      N x 0 * Degree.triple (N x) (fderiv ℝ N x (ev 1)) (fderiv ℝ N x (ev 2)) +
      N x 1 * Degree.triple (N x) (fderiv ℝ N x (ev 2)) (fderiv ℝ N x (ev 0)) +
      N x 2 * Degree.triple (N x) (fderiv ℝ N x (ev 0)) (fderiv ℝ N x (ev 1)) := by
  let A : Fin 3 → E3 := fun i => fderiv ℝ N x (project N x (ev i))
  have hA (i : Fin 3) : ⟪N x,A i⟫ = 0 := B.normal_deriv hx _
  refine (second_symmetric A).trans ((second_tangent (B.unit hx) A hA).trans ?_)
  simp only [A,project,ev_left,map_sub,map_smul]
  exact erase_normal (N x) (fderiv ℝ N x (N x)) (fun i => fderiv ℝ N x (ev i))

private theorem bundled_deriv {d : E3} {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    (h : ContDiffAt ℝ 2 N x) (u v : E3) :
    fderiv ℝ (oneForm d b N) x u v = fderiv ℝ (fun y => form2 d b N y v) x u := by
  have hc := (oneForm_smooth d hb h).differentiableAt one_ne_zero
  have h' := hc.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  have H := DFunLike.congr_fun h'.fderiv u
  exact (by simpa only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,
    zero_add,ContinuousLinearMap.flip_apply,oneForm_apply] using H.symm)

theorem Embedded.curl_oneForm (B : Embedded S N) (hx : x ∈ S)
    {d : E3} (hd : ‖d‖ = 1) {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) :
    curl N (oneForm d b N) x = multiplier 2 b (height2 d (N x)) * gauss N x := by
  have h : ContDiffAt ℝ 2 N x := (B.smooth hx).of_le (by simp)
  rw [curl,B.gauss_triple hx]
  simp only [bundled_deriv hb h,form2_derivative hd hb h (B.near hx)]
  ring

end StationaryEnds.RiemannianAppendix.Cut.Surface
