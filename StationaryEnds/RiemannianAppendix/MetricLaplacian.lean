module

public import StationaryEnds.RiemannianAppendix.LeviCivita
public import StationaryEnds.RiemannianAppendix.MetricHessian
public import StationaryEnds.RiemannianAppendix.GeodesicComparison
public import StationaryEnds.Completion.BernsteinMaximum

/-!
# The metric Laplacian in orthonormal frames

We take the trace of the covariant derivative of the metric gradient.
At every point it is the sum of Hessian entries in any orthonormal
basis, independently of how that basis is extended.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Filter Topology Set Metric Blowdown
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {g : E3 → Bil3} (C : MetricConnection g) {x : E3}
    {f h : E3 → ℝ} {W : Frame}

def laplace (f : E3 → ℝ) (x : E3) :=
  LinearMap.trace ℝ E3 (C.covD (C.gradient f) x).toLinearMap

theorem laplace_frame (f : E3 → ℝ) (x : E3) {W : Frame} (hw : OrthonormalAt (g x) W) :
    C.laplace f x = ∑ i, C.hessian f x (W (axes i)) (W (axes i)) := by
  have hs : Function.Surjective W.toLinearMap := frame_onto hw
  let A := LinearEquiv.ofBijective W.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  let b := axes.map A
  have he (i : Fin 3) (z : E3) : b.repr z i = g x z (W (axes i)) := by
    obtain ⟨v,rfl⟩ := A.surjective z
    rw [show b = axes.map A from rfl,Module.Basis.map_repr,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply,C.symm]
    change _ = g x (W (axes i)) (W v)
    rw [frame_pairing hw]
    exact (OrthonormalBasis.coe_toBasis_repr_apply _ _ _).trans
      (OrthonormalBasis.repr_apply_apply _ _ _)
  rw [laplace,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,he]
  rfl

theorem hessian_nonpos (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMax f x) (v : E3) :
    C.hessian f x v v ≤ 0 := by
  rw [C.hessian_eq hf,hm.fderiv_eq_zero,zero_apply,sub_zero]
  exact Completion.Bernstein.directional_nonpos (hf.of_le (by simp)) hm v

theorem laplace_nonpos (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMax f x) :
    C.laplace f x ≤ 0 := by
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  rw [C.laplace_frame f x hw]
  exact Finset.sum_nonpos fun i _ => C.hessian_nonpos hf hm _

theorem gradient_product (f h : E3 → ℝ) (x : E3) (hw : OrthonormalAt (g x) W) :
    g x (C.gradient f x) (C.gradient h x) =
      ∑ i, fderiv ℝ f x (W (axes i)) * fderiv ℝ h x (W (axes i)) := by
  rw [C.gradient_pair]
  conv_lhs => rw [← frame_resolution hw (C.gradient h x),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,C.symm,C.gradient_pair,mul_comm]

theorem gradientSq_frame (f : E3 → ℝ) (x : E3) (hw : OrthonormalAt (g x) W) :
    C.gradientSq f x = ∑ i, (fderiv ℝ f x (W (axes i)))^2 := by
  simp only [gradientSq,C.gradient_product f f x hw,sq]

theorem hessian_mul (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x) (u v : E3) :
    C.hessian (f*h) x u v = f x * C.hessian h x u v + h x * C.hessian f x u v +
      fderiv ℝ f x u * fderiv ℝ h x v + fderiv ℝ h x u * fderiv ℝ f x v := by
  have df := hf.differentiableAt (by simp)
  have dh := hh.differentiableAt (by simp)
  have hd := ((along_at df u).smul
    (along_at ((hh.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)) u)).add
    ((along_at dh u).smul
      (along_at ((hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)) u))
  have hp : ContDiffAt ℝ ∞ (f*h) x := hf.mul hh
  have hd' := along_at ((hp.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)) u
  have hc : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const (y:=x)).add (continuous_id.smul
      (continuous_const (y:=u)))).tendsto (0:ℝ)
  have he := hd'.unique (hd.congr_of_eventuallyEq (by
    filter_upwards [hc.eventually ((hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)),
      hc.eventually ((hh.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))]
      with t ht ht'
    exact fderiv_mul (ht.differentiableAt one_ne_zero) (ht'.differentiableAt one_ne_zero)))
  rw [C.hessian_eq hp,C.hessian_eq hf,C.hessian_eq hh,he,fderiv_mul df dh]
  simp only [zero_smul,add_zero,add_apply,smul_apply,smul_eq_mul]
  ring

theorem laplace_mul (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x) :
    C.laplace (f*h) x = f x * C.laplace h x + h x * C.laplace f x +
      2 * g x (C.gradient f x) (C.gradient h x) := by
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  rw [C.laplace_frame _ _ hw,C.laplace_frame _ _ hw,C.laplace_frame _ _ hw,
    C.gradient_product _ _ _ hw]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.hessian_mul hf hh]
  ring

theorem laplace_sq (hf : ContDiffAt ℝ ∞ f x) :
    C.laplace (f^2) x = 2 * f x * C.laplace f x + 2 * C.gradientSq f x := by
  rw [sq,C.laplace_mul hf hf,gradientSq]
  ring

def ernstEnergy (v w : E3 → ℝ) (x : E3) :=
  (C.gradientSq v x + C.gradientSq w x) / (2 * (v x)^2)

def logLapse (v : E3 → ℝ) (x : E3) := Real.log (v x) / 2

theorem ernstEnergy_smooth {v w : E3 → ℝ} (hv : ContDiffAt ℝ ∞ v x)
    (hw : ContDiffAt ℝ ∞ w x) (hp : 0 < v x) :
    ContDiffAt ℝ ∞ (C.ernstEnergy v w) x :=
  ((C.gradientSq_smooth hv).add (C.gradientSq_smooth hw)).div
    (contDiffAt_const.mul (hv.pow 2)) (by positivity)

theorem ernstEnergy_nonneg (v w : E3 → ℝ) (x : E3) : 0 ≤ C.ernstEnergy v w x :=
  div_nonneg (add_nonneg (C.gradientSq_nonneg _ _) (C.gradientSq_nonneg _ _)) (by positivity)

theorem logLapse_smooth {v : E3 → ℝ} (hv : ContDiffAt ℝ ∞ v x) (hp : 0 < v x) :
    ContDiffAt ℝ ∞ (logLapse v) x := (hv.log hp.ne').div_const 2

theorem logLapse_deriv {v : E3 → ℝ} (hv : ContDiffAt ℝ ∞ v x) (hp : 0 < v x) (u : E3) :
    fderiv ℝ (logLapse v) x u = fderiv ℝ v x u / (2 * v x) := by
  have he : logLapse v = (1/2:ℝ) • (fun z => Real.log (v z)) := by
    ext z
    simp only [logLapse,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,(((hv.differentiableAt (by simp)).hasFDerivAt.log hp.ne').const_smul
    (1/2:ℝ)).fderiv,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul]
  field_simp

theorem logLapse_bound {v : E3 → ℝ} (w : E3 → ℝ)
    (hv : ContDiffAt ℝ ∞ v x) (hp : 0 < v x) :
    C.gradientSq (logLapse v) x ≤ C.ernstEnergy v w x := by
  have he : C.gradientSq (logLapse v) x = C.gradientSq v x / (2 * v x)^2 := by
    obtain ⟨W,hw⟩ := C.exists_orthonormal x
    rw [C.gradientSq_frame _ _ hw,C.gradientSq_frame _ _ hw,Finset.sum_div]
    simp only [logLapse_deriv hv hp,div_pow]
  rw [he,ernstEnergy]
  field_simp
  linarith [C.gradientSq_nonneg v x,C.gradientSq_nonneg w x]

end StationaryEnds.RiemannianAppendix.MetricConnection
