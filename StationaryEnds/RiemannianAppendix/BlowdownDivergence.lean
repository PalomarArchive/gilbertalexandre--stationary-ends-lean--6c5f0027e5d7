module

public import StationaryEnds.RiemannianAppendix.FlowJacobian
public import StationaryEnds.RiemannianAppendix.OrbitRicci

/-!
# Weighted divergence for the physical metric

Translation flows identify the logarithmic derivative of the metric
volume density. A Cartesian integration by parts then yields the compact
support divergence identity with the physical volume factor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open Evolutions MetricConnection

variable {g : E3 → Bil3} (C : MetricConnection g) {x : E3} {f : E3 → ℝ} {V : E3 → E3}

def translate (v : E3) : FullFlow (fun _ => v) where
  map p := p.1 + p.2 • v
  smooth := by fun_prop
  zero := by simp
  solve u t := by simpa using (((hasDerivAt_id' t).smul_const v).const_add u)

lemma translate_det (v x : E3) (t : ℝ) : ((translate v).spaceD x t).det = 1 := by
  change (fderiv ℝ (fun y : E3 => y + t • v) x).det = _
  rw [fderiv_add_const,fderiv_fun_id]
  change LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3) = _
  simp

include C in
theorem density_smooth : ContDiff ℝ ∞ (fun x => density (g x)) := by
  apply ContDiff.sqrt
  · have h (i j : Fin 3) : ContDiff ℝ ∞ (fun x => g x (axes i) (axes j)) :=
      (C.smooth.clm_apply contDiff_const).clm_apply contDiff_const
    simp only [Matrix.det_fin_three,gram,Matrix.of_apply]
    fun_prop
  exact fun x => (C.gram_positive x).det_pos.ne'

theorem density_deriv (x v : E3) :
    fderiv ℝ (fun y => density (g y)) x v =
      density (g x) * LinearMap.trace ℝ E3 (C.Γ x v).toLinearMap := by
  obtain ⟨W,hW⟩ := C.exists_orthonormal x
  have hd := (translate v).volumeJac_deriv_zero contDiff_const C x hW
  have he : (translate v).volumeJac g x = fun t => density (g (x+t • v)) / density (g x) := by
    funext t
    rw [FullFlow.volumeJac,translate_det,abs_one,one_mul]
    rfl
  rw [he] at hd
  have hh := (MetricConnection.along ((density_smooth C).differentiable
    (by simp)) x v).div_const (density (g x))
  have hh' := hh.unique hd
  have htr : C.covD (fun _ => v) x = C.Γ x v := by simp [covD]
  rw [htr,div_eq_iff (FullFlow.density_pos C x).ne'] at hh'
  rw [hh',C.trace_frame _ hW,mul_comm]
  rfl

def eucDiv (V : E3 → E3) (x : E3) := LinearMap.trace ℝ E3 (fderiv ℝ V x).toLinearMap

def metricDiv (V : E3 → E3) (x : E3) := LinearMap.trace ℝ E3 (C.covD V x).toLinearMap

lemma eucDiv_mul (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) :
    eucDiv (fun y => f y • V y) x = f x * eucDiv V x + fderiv ℝ f x (V x) := by
  rw [show (fun y => f y • V y) = f • V from rfl,eucDiv,
    (hf.hasFDerivAt.smul hV.hasFDerivAt).fderiv]
  change LinearMap.trace ℝ E3 (f x • (fderiv ℝ V x).toLinearMap +
    (fderiv ℝ f x).toLinearMap.smulRight (V x)) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  rfl

lemma div_weighted (hV : DifferentiableAt ℝ V x) :
    eucDiv (fun y => density (g y) • V y) x = density (g x) * metricDiv C V x := by
  rw [eucDiv_mul ((density_smooth C).differentiable (by simp) x) hV,
    density_deriv C,metricDiv,covD]
  change _ = density _ * LinearMap.trace ℝ E3
    ((fderiv ℝ V x).toLinearMap + (C.Γ x (V x)).toLinearMap)
  rw [map_add,mul_add]
  rfl

lemma div_mul (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) :
    metricDiv C (fun y => f y • V y) x = f x * metricDiv C V x + fderiv ℝ f x (V x) := by
  have he : C.covD (fun y => f y • V y) x =
      f x • C.covD V x + (fderiv ℝ f x).smulRight (V x) := by
    rw [show (fun y => f y • V y) = f • V from rfl,covD,covD,
      (hf.hasFDerivAt.smul hV.hasFDerivAt).fderiv,show (f • V) x = f x • V x from rfl,
      map_smul,smul_add]
    abel
  rw [metricDiv,he]
  change LinearMap.trace ℝ E3 (f x • (C.covD V x).toLinearMap +
    (fderiv ℝ f x).toLinearMap.smulRight (V x)) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  rfl

lemma directional (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : E3) :
    Integrable (fun x => fderiv ℝ f x v) ∧ (∫ x, fderiv ℝ f x v) = 0 := by
  have hi := ((hf.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
    (continuous_const (y := v))).integrable_of_hasCompactSupport (μ := volume)
      ((hc.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L v) rfl)
  refine ⟨hi,?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ => (1:ℝ))
    (g := f) (μ := volume) (v := v) (by simp) (by simpa)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa using h

lemma eucDiv_axes (hV : DifferentiableAt ℝ V x) :
    eucDiv V x = ∑ i : Fin 3, fderiv ℝ (fun y => V y i) x (axes i) := by
  rw [eucDiv,LinearMap.trace_eq_matrix_trace ℝ axes,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,axes_repr]
  exact (DFunLike.congr_fun ((EuclideanSpace.proj i).hasFDerivAt.comp x
    hV.hasFDerivAt).fderiv (axes i)).symm

theorem eucDiv_zero (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    Integrable (eucDiv V) ∧ (∫ x, eucDiv V x) = 0 := by
  have h (i : Fin 3) := directional (f := fun x => V x i) ((contDiff_piLp 2).mp hV i)
    (hc.comp_left (g := fun x : E3 => x i) rfl) (axes i)
  have he : eucDiv V = fun x => ∑ i : Fin 3, fderiv ℝ (fun y => V y i) x (axes i) :=
    funext fun x => eucDiv_axes (hV.differentiable (by simp) x)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_eq_zero fun i _ => (h i).2

theorem divergence_zero (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    Integrable (fun x => density (g x) * metricDiv C V x) ∧
    (∫ x, density (g x) * metricDiv C V x) = 0 := by
  have he : eucDiv (fun x => density (g x) • V x) =
      fun x => density (g x) * metricDiv C V x :=
    funext fun x => div_weighted C (hV.differentiable (by simp) x)
  rw [← he]
  exact eucDiv_zero (V := (fun x => density (g x)) • V)
    ((density_smooth C).smul hV) (hc.smul_left (f := fun x => density (g x)))

end StationaryEnds.RiemannianAppendix.Blowdown
