module

public import StationaryEnds.RiemannianAppendix.TerminalDirections

/-!
# The Jacobian of radial contraction in the initial tangent space
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

theorem det_rank_one (a : ℝ) (q : E3 →L[ℝ] ℝ) (v : E3) :
    (a • ContinuousLinearMap.id ℝ E3 + q.smulRight v).det = a^2 * (a + q v) := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := a • ContinuousLinearMap.id ℝ E3 + q.smulRight v
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_three]
  have h (i j : Fin 3) : LinearMap.toMatrix e e L.toLinearMap i j =
      a * (if j = i then 1 else 0) + q (e j) * e.repr v i := by
    rw [LinearMap.toMatrix_apply]
    change e.repr (a • e j + q (e j) • v) i = _
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  have hv := congrArg q (e.sum_repr v)
  simp only [Fin.sum_univ_three] at hv
  simp only [h]
  rw [← hv]
  norm_num
  ring

namespace RadialMap

/-- The shifted radius interpolates between `r₀` and the old radius. -/
def radius (l r₀ r : ℝ) := l * r + (1-l)*r₀

def scale (l r₀ : ℝ) (v : E3) := radius l r₀ ‖v‖ / ‖v‖

def shrink (l r₀ : ℝ) (v : E3) := scale l r₀ v • v

variable {r₀ l : ℝ} {v : E3}

theorem scale_mem (hr₀ : 0 ≤ r₀) (hl : l ∈ Ioo (0:ℝ) 1) (hv : r₀ < ‖v‖) :
    scale l r₀ v ∈ Ioo (0:ℝ) 1 := by
  have hn := hr₀.trans_lt hv
  constructor
  · exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hl.1 hn)
      (mul_nonneg (sub_nonneg.mpr hl.2.le) hr₀)) hn
  · rw [scale,div_lt_one hn,radius]
    linarith [mul_pos (sub_pos.mpr hl.2) (sub_pos.mpr hv)]

theorem norm_shrink (hr₀ : 0 ≤ r₀) (hl : l ∈ Ioo (0:ℝ) 1) (hv : r₀ < ‖v‖) :
    ‖shrink l r₀ v‖ = radius l r₀ ‖v‖ := by
  rw [shrink,norm_smul,Real.norm_of_nonneg (scale_mem hr₀ hl hv).1.le,scale,
    div_mul_cancel₀ _ (hr₀.trans_lt hv).ne']

theorem shrink_inj (hr₀ : 0 ≤ r₀) (hl : l ∈ Ioo (0:ℝ) 1) :
    InjOn (shrink l r₀) {v | r₀ < ‖v‖} := by
  intro v hv w hw he
  have h := congrArg norm he
  rw [norm_shrink hr₀ hl hv,norm_shrink hr₀ hl hw,radius,radius] at h
  have heq := mul_left_cancel₀ hl.1.ne' (add_right_cancel h)
  have he' : scale l r₀ v = scale l r₀ w := by rw [scale,scale,heq]
  rw [shrink,shrink,←he'] at he
  exact smul_right_injective _ (scale_mem hr₀ hl hv).1.ne' he

theorem scale_diff (l r₀ : ℝ) (hv : v ≠ 0) : DifferentiableAt ℝ (scale l r₀) v := by
  unfold scale radius
  have hn := norm_ne_zero_iff.mpr hv
  have h : DifferentiableAt ℝ (fun w : E3 => ‖w‖) v := differentiableAt_id.norm ℝ hv
  simp only [div_eq_mul_inv]
  exact ((h.const_mul l).add_const _).mul (h.inv hn)

theorem shrink_diff (l r₀ : ℝ) (hv : v ≠ 0) :
    DifferentiableAt ℝ (shrink l r₀) v :=
  (scale_diff l r₀ hv).smul (differentiableAt_id)

theorem scale_deriv (l r₀ : ℝ) (hv : v ≠ 0) :
    scale l r₀ v + fderiv ℝ (scale l r₀) v v = l := by
  have h := (scale_diff l r₀ hv).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const v
  have h' : HasDerivAt (fun s : ℝ => scale l r₀ (s • v))
      (fderiv ℝ (scale l r₀) v v) 1 := by
    simpa [Function.comp_def] using
      (show HasFDerivAt (scale l r₀) (fderiv ℝ (scale l r₀) v) ((fun s : ℝ => s • v) 1) by
        simpa).comp_hasDerivAt 1 hline
  have hd : HasDerivAt (fun s : ℝ => scale l r₀ (s • v) * s) l 1 := by
    have hh := ((hasDerivAt_id' (1:ℝ)).const_mul l).add_const ((1-l)*r₀/‖v‖)
    rw [mul_one] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
    have hn := norm_ne_zero_iff.mpr hv
    simp only [scale,radius,norm_smul,Real.norm_of_nonneg (le_of_lt hs)]
    field_simp
  simpa [add_comm] using (h'.mul (hasDerivAt_id' (1:ℝ))).unique hd

theorem shrink_det (l r₀ : ℝ) (hv : v ≠ 0) :
    (fderiv ℝ (shrink l r₀) v).det = scale l r₀ v ^ 2 * l := by
  have he := ((scale_diff l r₀ hv).hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) v)).fderiv
  unfold shrink
  change (fderiv ℝ (scale l r₀ • (id : E3 → E3)) v).det = _
  rw [he,det_rank_one,id_eq,scale_deriv l r₀ hv]

end RadialMap
end StationaryEnds.RiemannianAppendix
