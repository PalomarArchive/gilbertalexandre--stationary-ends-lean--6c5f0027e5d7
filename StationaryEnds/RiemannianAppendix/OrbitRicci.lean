module

public import StationaryEnds.RiemannianAppendix.MetricLaplacian
public import StationaryEnds.Completion.FlatGeometry
public import StationaryEnds.Completion.StationaryOrbit

/-!
# The orbit Ricci equation for the intrinsic connection

The coordinate Christoffel field agrees with the metric connection
by uniqueness. Tracing the actual curvature endomorphism then gives
the intrinsic Ricci formula for the original stationary equations.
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

theorem axes_eq (i : Fin 3) : axes i = ev i := by
  simp [axes,ev]

theorem axes_repr (v : E3) (i : Fin 3) : axes.repr v i = v i := by
  simp [axes]

theorem chart_gram (g : E3 → Bil3) (x : E3) : chartMetric g x = gram (g x) := by
  simp only [chartMetric,gram,axes_eq]

include C in
theorem chart_positive (x : E3) : (chartMetric g x).PosDef := by
  rw [chart_gram]
  exact C.gram_positive x

include C in
theorem metricC3 (x : E3) :
    MetricC3 (inCoords (chartMetric g)) (inCoords (fun y => (chartMetric g y)⁻¹)) (vec x) := by
  apply metricC3_inCoords
  · intro i j
    exact (((C.smooth.contDiffAt.clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).of_le (by simp))
  · exact Eventually.of_forall fun y =>
      Matrix.mul_nonsing_inv _ (C.chart_positive y).det_pos.ne'.isUnit
  · exact Eventually.of_forall fun y => (C.chart_positive y).isHermitian

theorem connection_eq : C.Γ = physicalConnection (chartMetric g) := by
  let Q := chartMetric g
  let Γ := physicalConnection Q
  have ht (x u v : E3) : Γ x u v = Γ x v u := by
    have he : Γ x = (Γ x).flip := by
      refine linear_ext fun i => linear_ext fun j => ?_
      ext k
      rw [ContinuousLinearMap.flip_apply]
      unfold Γ
      rw [physicalConnection_entry,physicalConnection_entry]
      have hs := (C.metricC3 x).chrArr_symm k i j
      simp only [chrArr,christoffel_inCoords] at hs
      exact hs
    exact DFunLike.congr_fun (DFunLike.congr_fun he u) v
  have hd (x : E3) : DifferentiableAt ℝ (physicalForm Q) x := by
    rw [chartMetric_field]
    exact C.smooth.differentiable (by simp) _
  have hm (x u v w : E3) :
      fderiv ℝ g x u v w = g x (Γ x u v) w + g x v (Γ x u w) := by
    have hh := physical_compatible (hd x) (C.metricC3 x) u
    rw [chartMetric_field] at hh
    rw [hh]
    rfl
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  apply C.ext_vec
  intro w
  have hk := C.koszul x u v w
  rw [hm,hm,hm,ht x v u,ht x w u,ht x w v,C.symm x v (Γ x u w)] at hk
  change _ = g x (Γ x u v) w
  linarith

theorem curvature_form (x a b c : E3) :
    C.curvature x a b c = Completion.Frame.curvature C.Γ x a b c := rfl

theorem curvature_coordinates (x : E3) (k l i j : Fin 3) :
    C.curvature x (ev i) (ev j) (ev l) k =
      riemann (inCoords (chartMetric g)) (inCoords (fun y => (chartMetric g y)⁻¹))
        k l i j (vec x) := by
  have hd := C.smoothΓ.differentiable (by simp) x
  rw [C.connection_eq] at hd
  rw [C.curvature_form,C.connection_eq,christoffel_curvature hd,riemann_inCoords]
  rfl

include C in
theorem trace_frame (A : E3 →ₗ[ℝ] E3) {W : Frame} (hw : OrthonormalAt (g x) W) :
    LinearMap.trace ℝ E3 A = ∑ i, g x (A (W (axes i))) (W (axes i)) := by
  have hs : Function.Surjective W.toLinearMap := frame_onto hw
  let L := LinearEquiv.ofBijective W.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  let b := axes.map L
  have he (i : Fin 3) (z : E3) : b.repr z i = g x z (W (axes i)) := by
    obtain ⟨v,rfl⟩ := L.surjective z
    rw [show b = axes.map L from rfl,Module.Basis.map_repr,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply,C.symm]
    change _ = g x (W (axes i)) (W v)
    rw [frame_pairing hw]
    exact (OrthonormalBasis.coe_toBasis_repr_apply _ _ _).trans
      (OrthonormalBasis.repr_apply_apply _ _ _)
  rw [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,he]
  rfl

def ricciPair (x a b : E3) : ℝ :=
  LinearMap.trace ℝ E3 ((ContinuousLinearMap.apply ℝ E3 b).comp
    ((Completion.Frame.curvature C.Γ x).flip a)).toLinearMap

theorem ricciPair_self (x a : E3) : C.ricciPair x a a = C.ricci x a := rfl

theorem ricciPair_frame (a b : E3) {W : Frame} (hw : OrthonormalAt (g x) W) :
    C.ricciPair x a b = ∑ i, g x (C.curvature x (W (axes i)) a b) (W (axes i)) :=
  C.trace_frame _ hw

theorem ricciPair_axes (x a b : E3) :
    C.ricciPair x a b = ∑ k, C.curvature x (ev k) a b k := by
  rw [ricciPair,LinearMap.trace_eq_matrix_trace ℝ axes,Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,axes_repr,axes_eq]
  rfl

theorem ricciPair_component (x : E3) (i j : Fin 3) :
    C.ricciPair x (ev i) (ev j) =
      StationaryEnds.ricci (inCoords (chartMetric g)) (inCoords (fun y => (chartMetric g y)⁻¹))
        j i (vec x) := by
  rw [C.ricciPair_axes,StationaryEnds.ricci]
  exact Finset.sum_congr rfl fun _ _ => C.curvature_coordinates _ _ _ _ _

theorem ricciPair_expansion (x a b : E3) :
    C.ricciPair x a b = ∑ i, ∑ j, a i * (b j * C.ricciPair x (ev i) (ev j)) := by
  have he (k : Fin 3) : C.curvature x (ev k) a b k =
      ∑ i, ∑ j, a i * (b j * C.curvature x (ev k) (ev i) (ev j) k) := by
    simp only [C.curvature_form]
    change EuclideanSpace.proj k (Completion.Frame.curvature C.Γ x (ev k) a b) = _
    rw [linear_expansion _ a,sum_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply,map_smul,smul_eq_mul,linear_expansion _ b,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul]
    rfl
  simp only [C.ricciPair_axes,he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem ricciPair_orbit (h : StationaryAt (chartMetric g) v w x) (a b : E3) :
    C.ricciPair x a b = (fderiv ℝ v x a * fderiv ℝ v x b +
      fderiv ℝ w x a * fderiv ℝ w x b) / (2 * v x ^ 2) := by
  rw [C.ricciPair_expansion]
  simp only [C.ricciPair_component,h.orbit.ric,pd_inCoords]
  rw [linear_expansion (fderiv ℝ v x) a,linear_expansion (fderiv ℝ v x) b,
    linear_expansion (fderiv ℝ w x) a,linear_expansion (fderiv ℝ w x) b]
  simp only [inCoords,coordMap_vec,dd,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ricci_orbit (h : StationaryAt (chartMetric g) v w x) (u : E3) :
    C.ricci x u = ((fderiv ℝ v x u)^2 + (fderiv ℝ w x u)^2) / (2 * v x ^ 2) := by
  rw [← C.ricciPair_self,C.ricciPair_orbit h]
  simp only [sq]

theorem ricci_nonneg (h : StationaryAt (chartMetric g) v w x) (u : E3) :
    0 ≤ C.ricci x u := by
  rw [C.ricci_orbit h]
  positivity

theorem ricci_bound (h : StationaryAt (chartMetric g) v w x) (u : E3) :
    2 * (fderiv ℝ (logLapse v) x u)^2 ≤ C.ricci x u := by
  have hp := h.lapse
  rw [logLapse_deriv h.norm hp,C.ricci_orbit h]
  field_simp
  nlinarith [sq_nonneg (fderiv ℝ w x u)]

end StationaryEnds.RiemannianAppendix.MetricConnection
