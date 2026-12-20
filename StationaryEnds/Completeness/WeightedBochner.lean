module

public import StationaryEnds.RiemannianAppendix.MetricLaplacian

/-!
# Local maximum calculation for the Bochner estimate

Differentiate the weighted energy at the positive maximum, evaluate
the mixed term by the vanishing first variation, and use the
nonpositive Hessian trace. The cutoff need only be a smooth support
near this maximum.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g) {H F e : E3 → ℝ} {x : E3}

lemma const_sub_deriv (hf : ContDiff ℝ ∞ F) (c : ℝ) :
    fderiv ℝ (fun y => c - F y) = -fderiv ℝ F := by
  funext y
  have hd := ((hf.differentiable (by simp) y).hasFDerivAt).const_sub c
  exact hd.fderiv

lemma const_sub_laplace (hf : ContDiff ℝ ∞ F) (c : ℝ) (x : E3) :
    C.laplace (fun y => c - F y) x = -C.laplace F x := by
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  have hs : ContDiff ℝ ∞ (fun y => c - F y) := contDiff_const.sub hf
  rw [C.laplace_frame _ _ hw,C.laplace_frame _ _ hw,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.hessian_eq hs.contDiffAt,C.hessian_eq hf.contDiffAt,const_sub_deriv hf,
    fderiv_neg]
  simp only [neg_apply,Pi.neg_apply]
  ring

lemma const_sub_gradientSq (hf : ContDiff ℝ ∞ F) (c : ℝ) (x : E3) :
    C.gradientSq (fun y => c - F y) x = C.gradientSq F x := by
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  rw [C.gradientSq_frame _ _ hw,C.gradientSq_frame _ _ hw,const_sub_deriv hf]
  simp

lemma sq_deriv (hh : ContDiffAt ℝ ∞ H x) (v : E3) :
    fderiv ℝ (H^2) x v = 2 * H x * fderiv ℝ H x v := by
  have h := hh.differentiableAt (by simp)
  rw [sq,fderiv_mul h h]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

lemma weighted_cross (hh : ContDiffAt ℝ ∞ H x) (he : ContDiffAt ℝ ∞ e x)
    (hp : 0 < H x) (hm : IsLocalMax (H^2 * e) x) :
    g x (C.gradient (H^2) x) (C.gradient e x) = -4 * e x * C.gradientSq H x := by
  have hd (v : E3) : H x * fderiv ℝ e x v = -2 * e x * fderiv ℝ H x v := by
    have hz := congrArg (fun L : E3 →L[ℝ] ℝ => L v) hm.fderiv_eq_zero
    have hs : ContDiffAt ℝ ∞ (H^2) x := hh.pow 2
    rw [fderiv_mul (hs.differentiableAt (by simp))
      (he.differentiableAt (by simp))] at hz
    simp only [add_apply,smul_apply,smul_eq_mul,Pi.pow_apply,zero_apply,sq_deriv hh] at hz
    apply mul_left_cancel₀ hp.ne'
    linarith only [hz]
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  rw [C.gradient_product _ _ _ hw,C.gradientSq_frame _ _ hw,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_deriv hh]
  linear_combination 2 * fderiv ℝ H x (W (axes i)) * hd (W (axes i))

lemma weighted_maximum (hh : ContDiffAt ℝ ∞ H x) (he : ContDiffAt ℝ ∞ e x)
    (hp : 0 < H x) (hm : IsLocalMax (H^2 * e) x) :
    H x ^ 2 * C.laplace e x ≤ -2 * H x * e x * C.laplace H x +
      6 * e x * C.gradientSq H x := by
  have hn : C.laplace (H^2 * e) x ≤ 0 := C.laplace_nonpos ((hh.pow 2).mul he) hm
  have hs : ContDiffAt ℝ ∞ (H^2) x := hh.pow 2
  rw [C.laplace_mul hs he,C.laplace_sq hh,weighted_cross C hh he hp hm,
    Pi.pow_apply] at hn
  linarith

lemma weighted_bochner {a : ℝ} (hh : ContDiffAt ℝ ∞ H x) (he : ContDiffAt ℝ ∞ e x)
    (hp : 0 < H x) (hm : IsLocalMax (H^2 * e) x) (hpos : 0 < e x)
    (hb : 2 / 3 * e x ^ 2 ≤ C.laplace e x) (hu : H x ≤ a ^ 2)
    (hc : -6 ≤ C.laplace H x) (hv : C.gradientSq H x ≤ 4 * a ^ 2) :
    H x ^ 2 * e x ≤ 54 * a ^ 2 := by
  have hd := (mul_le_mul_of_nonneg_left hb (sq_nonneg (H x))).trans
    (weighted_maximum C hh he hp hm)
  have he' : 2 / 3 * H x ^ 2 * e x ≤ -2 * H x * C.laplace H x + 6 * C.gradientSq H x := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hd]
  linarith only [he',mul_le_mul_of_nonneg_left hc hp.le,hu,hv]

end StationaryEnds.Completeness
