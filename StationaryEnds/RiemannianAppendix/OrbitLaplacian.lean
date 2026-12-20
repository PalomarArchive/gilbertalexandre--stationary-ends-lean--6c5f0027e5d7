module

public import StationaryEnds.RiemannianAppendix.OrbitRicci

/-!
# Intrinsic form of the Ernst equations

The trace in the physical coordinate Laplacian and the contraction of
two differentials are converted to metric derivatives by raising the
index with the literal inverse of the coordinate metric.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Filter Topology Set Metric Blowdown Elliptic
open Completion.Coupled.Ernst Completion.Coupled.Ernst.Components
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6

variable {g : E3 → Bil3} (C : MetricConnection g) {x : E3}
    {f v w : E3 → ℝ}

include C in
theorem raise_index (x u : E3) (i : Fin 3) :
    u i = ∑ j, (chartMetric g x)⁻¹ i j * g x u (ev j) := by
  have hh : chartMetric g x *ᵥ vec u = fun j => g x u (ev j) := by
    ext j
    rw [C.symm x u,linear_expansion (g x (ev j)) u]
    simp only [chartMetric,Matrix.mulVec,dotProduct,Matrix.of_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have he := Matrix.nonsing_inv_mul (chartMetric g x) (C.chart_positive x).det_pos.ne'.isUnit
  have h := congrArg (fun a => (a *ᵥ vec u) i) he
  simp only [Matrix.one_mulVec,← Matrix.mulVec_mulVec,hh] at h
  exact h.symm

theorem gradient_coordinates (v w : E3 → ℝ) (x : E3) :
    g x (C.gradient v x) (C.gradient w x) =
      invQuad (chartMetric g x)⁻¹ (grad (inCoords v) (vec x)) (grad (inCoords w) (vec x)) := by
  rw [C.gradient_pair,linear_expansion _ (C.gradient w x),invQuad]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.raise_index x (C.gradient w x),smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [grad,pd_inCoords,inCoords,coordMap_vec,dd,C.gradient_pair]
  ring

theorem laplace_coordinates (hf : ContDiffAt ℝ ∞ f x) :
    C.laplace f x = covLap (inCoords (chartMetric g))
      (inCoords (fun y => (chartMetric g y)⁻¹)) (inCoords f) (vec x) := by
  rw [laplace,LinearMap.trace_eq_matrix_trace ℝ axes,Matrix.trace,covLap_inCoords,metricLapl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,axes_repr,axes_eq,C.raise_index]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * C.hessian f x (ev i) (ev j) = _
  rw [coordMap_vec,C.hessian_eq hf,dd_dd_eq (hf.of_le (by simp)),C.connection_eq,
    linear_expansion (fderiv ℝ f x) (physicalConnection _ _ _ _)]
  simp only [physicalConnection_entry,smul_eq_mul,dd]

theorem laplace_norm (h : StationaryAt (chartMetric g) v w x) :
    C.laplace v x = (v x)⁻¹ * (C.gradientSq v x - C.gradientSq w x) := by
  rw [C.laplace_coordinates h.norm,h.orbit.norm,gradientSq,gradientSq,
    C.gradient_coordinates,C.gradient_coordinates]
  rfl

theorem laplace_twist (h : StationaryAt (chartMetric g) v w x) :
    C.laplace w x = 2 * (v x)⁻¹ * g x (C.gradient v x) (C.gradient w x) := by
  rw [C.laplace_coordinates h.potential,h.orbit.twist,C.gradient_coordinates]
  rfl

theorem hessian_logLapse (hv : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y) (hp : 0 < v x) (a b : E3) :
    C.hessian (logLapse v) x a b = C.hessian v x a b / (2 * v x) -
      fderiv ℝ v x a * fderiv ℝ v x b / (2 * (v x)^2) := by
  have hs := hv.self_of_nhds
  have h := logLapse_smooth hs hp
  have hd := ((along_at ((h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)) a).clm_apply
    (hasDerivAt_const _ b))
  have hd' := ((along_at ((hs.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)) a).clm_apply
    (hasDerivAt_const _ b)).div ((along_at (hs.differentiableAt (by simp)) a).const_mul 2)
    (by simp [hp.ne'])
  have hc : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const (y:=x)).add (continuous_id.smul
      (continuous_const (y:=a)))).tendsto (0:ℝ)
  have he := hd.unique (hd'.congr_of_eventuallyEq (by
    filter_upwards [hc.eventually hv,hc.eventually
      (hs.continuousAt.eventually (lt_mem_nhds hp))] with t ht ht'
    exact logLapse_deriv ht ht' b))
  simp only [zero_smul,add_zero,map_zero] at he
  rw [C.hessian_eq h,C.hessian_eq hs,he,logLapse_deriv hs hp]
  field_simp
  ring

theorem laplace_logLapse (h : ∀ᶠ y in 𝓝 x, StationaryAt (chartMetric g) v w y) :
    C.laplace (logLapse v) x = -(C.gradientSq w x) / (2 * (v x)^2) := by
  have he := h.self_of_nhds
  have hp := he.lapse
  obtain ⟨W,hw⟩ := C.exists_orthonormal x
  rw [C.laplace_frame _ _ hw]
  simp only [C.hessian_logLapse (h.mono fun _ hy => hy.norm) hp,
    Finset.sum_sub_distrib,← Finset.sum_div,← C.laplace_frame v x hw,← sq,
    ← C.gradientSq_frame v x hw,C.laplace_norm he]
  field_simp
  ring

end StationaryEnds.RiemannianAppendix.MetricConnection
