module

public import StationaryEnds.Completion.AnalyticEnd
public import StationaryEnds.Completion.CompactAdapter

/-!
# Cofinality and orientation in compact coordinates

Translate a smooth Kelvin chart and its actual inverse to ordinary
coordinates. The derivative of the outgoing displacement tends to zero.
The full chart therefore reverses orientation exactly once.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Eikonal StationaryEnds.Punctured
open scoped ContDiff

theorem coordMap_beyond : Tendsto coordMap beyond ADM.infinity := by
  rw [ADM.infinity,tendsto_comap_iff]
  have he : (fun x : R3 => ‖x‖) ∘ coordMap = eucR := funext norm_toLp_eq_eucR
  rw [he]
  exact tendsto_comap

theorem vec_infinity : Tendsto vec ADM.infinity beyond := by
  rw [beyond,tendsto_comap_iff]
  have he : eucR ∘ vec = fun x => ‖x‖ := funext fun _ => (norm_eq_eucR_ofLp _).symm
  rw [he]
  exact tendsto_comap

theorem coordMap_puncture : Tendsto coordMap puncture (𝓝[≠] 0) := by
  have hp := (coordMap.continuous.continuousAt (x := 0)).tendsto
  rw [map_zero] at hp
  exact tendsto_nhdsWithin_iff.mpr ⟨hp.mono_left nhdsWithin_le_nhds,
    puncture_nonzero.mono fun _ hz => coordMap_ne_zero hz⟩

theorem vec_puncture : Tendsto vec (𝓝[≠] 0) puncture := by
  have hp := (coordMap.symm.continuous.continuousAt (x := 0)).tendsto
  rw [map_zero] at hp
  refine tendsto_nhdsWithin_iff.mpr ⟨hp.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact fun he => hx ((congrArg coordMap he).trans (map_zero coordMap))

variable {Y : R3 → R3}

theorem radialChange_coord (Y : R3 → R3) :
    radialChange Y = ADM.inCoords (Y ∘ ADM.invert) := by
  funext z
  apply coordMap.injective
  rw [radialChange_apply]
  rfl

namespace ChartChange

variable (d : KelvinDiffeo ∞ (Y ∘ ADM.invert))
include d

theorem forward : Tendsto (radialChange Y) puncture beyond := by
  rw [radialChange_coord]
  have h : Tendsto (Y ∘ ADM.invert) (𝓝[≠] 0) ADM.infinity := d.forward.le
  exact vec_infinity.comp (h.comp coordMap_puncture)

theorem backward : Tendsto (ADM.inCoords d.chart.symm) beyond puncture := by
  have h : Tendsto d.chart.symm ADM.infinity (𝓝[≠] 0) := d.backward.le
  exact vec_puncture.comp (h.comp coordMap_beyond)

theorem source : ∀ᶠ x in puncture, coordMap x ∈ d.chart.source := by
  rw [d.source]
  exact coordMap_punct d.positive

theorem target : ∀ᶠ x in beyond, coordMap x ∈ d.chart.target :=
  coordMap_beyond.eventually d.target

theorem smooth : ∀ᶠ x in puncture, ContDiffAt ℝ ∞ (radialChange Y) x := by
  rw [radialChange_coord]
  exact (source d).mono fun _ hx => ADM.smooth_inCoords (d.smooth _ hx)

theorem smooth_inv : ∀ᶠ x in beyond, ContDiffAt ℝ ∞ (ADM.inCoords d.chart.symm) x :=
  (target d).mono fun _ hx => ADM.smooth_inCoords (d.smooth_inverse _ hx)

theorem left : ADM.inCoords d.chart.symm ∘ radialChange Y =ᶠ[puncture] id := by
  filter_upwards [source d] with x hx
  apply coordMap.injective
  change d.chart.symm (coordMap (radialChange Y x)) = coordMap x
  rw [radialChange_apply]
  have he := d.chart.left_inv hx
  rw [d.chart_eq] at he
  exact he

theorem right : radialChange Y ∘ ADM.inCoords d.chart.symm =ᶠ[beyond] id := by
  filter_upwards [target d] with x hx
  apply coordMap.injective
  rw [Function.comp_apply,radialChange_apply]
  have he := d.chart.right_inv hx
  rw [d.chart_eq] at he
  exact he

end ChartChange

/-- Orientation of the full inverted chart in coordinates. -/
def Opposite (Y : R3 → R3) : Prop :=
  ∀ᶠ z in puncture, (jacMat (radialChange Y) z).det =
    (-1 : ℝ) * |(jacMat (radialChange Y) z).det|

theorem opposite_id : Opposite id := by
  have he : radialChange id = kelvin := rfl
  exact puncture_nonzero.mono fun x hx => by rw [he]; exact kelvin_sign x hx

theorem jacobian_limit (hd : ∀ᶠ x in ADM.infinity, DifferentiableAt ℝ Y x)
    (ht : Tendsto (fderiv ℝ Y) ADM.infinity (𝓝 (ContinuousLinearMap.id ℝ R3))) :
    Tendsto (jacMat (ADM.inCoords Y)) beyond (𝓝 (1:Mat3)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let L := ContinuousLinearMap.apply ℝ R3 (ev j)
  have hh := ((cproj i).continuous.tendsto _).comp
    ((L.continuous.tendsto _).comp (ht.comp coordMap_beyond))
  have he : cproj i (L (ContinuousLinearMap.id ℝ R3)) = (1:Mat3) i j := by
    simp [L,cproj_apply,ev,Matrix.one_apply]
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [coordMap_beyond.eventually hd] with x hx
  have h := ofLpL.hasFDerivAt.comp x (hx.hasFDerivAt.comp x toLpL.hasFDerivAt)
  rw [jacMat_apply_eq (show DifferentiableAt ℝ (ADM.inCoords Y) x from h.differentiableAt),
    show fderiv ℝ (ADM.inCoords Y) x = _ from h.fderiv]
  simp [L,Function.comp_def,cproj_apply,ev,toLpL_apply,ofLpL_apply,PiLp.toLp_single]

theorem opposite_of_derivative (hd : ∀ᶠ x in ADM.infinity, DifferentiableAt ℝ Y x)
    (ht : Tendsto (fderiv ℝ Y) ADM.infinity (𝓝 (ContinuousLinearMap.id ℝ R3))) :
    Opposite Y := by
  have hdet := (continuous_id.matrix_det.tendsto (1:Mat3)).comp (jacobian_limit hd ht)
  have hp : ∀ᶠ z in beyond, 0 < (jacMat (ADM.inCoords Y) z).det :=
    hdet.eventually (lt_mem_nhds (by simp))
  filter_upwards [puncture_nonzero, kelvin_out.eventually hp,
    kelvin_out.eventually (coordMap_beyond.eventually hd)] with x hx hh hy
  have ha : DifferentiableAt ℝ (ADM.inCoords Y) (kelvin x) :=
    ofLpL.differentiableAt.comp _ (hy.comp _ toLpL.differentiableAt)
  have hb := (contDiffAt_kelvin (k := 1) (radS_pos hx).ne').differentiableAt one_ne_zero
  have hj : jacMat (radialChange Y) x = jacMat (ADM.inCoords Y) (kelvin x) * jacMat kelvin x := by
    ext i j
    change pd j (fun y => ADM.inCoords Y (kelvin y) i) x = _
    rw [pd_comp (f := fun y => ADM.inCoords Y y i) (differentiableAt_pi.mp ha i) hb, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hj,det_mul,abs_mul,abs_of_pos hh]
  linear_combination (jacMat (ADM.inCoords Y) (kelvin x)).det * kelvin_sign x hx

theorem opposite_displaced {Γ : R3 → Acceleration} {d : R3 → R3}
    (h : Straightens 6 Γ d) : Opposite (displaced d) := by
  have hd : ∀ᶠ x in ADM.infinity, DifferentiableAt ℝ d x :=
    h.decay.smooth.mono fun _ hx => hx.differentiableAt (by simp)
  apply opposite_of_derivative (hd.mono fun _ hx => differentiableAt_id.add hx)
  have ht : Tendsto (fun x => ContinuousLinearMap.id ℝ R3 + fderiv ℝ d x)
      ADM.infinity (𝓝 (ContinuousLinearMap.id ℝ R3)) := by
    simpa only [add_zero] using! (h.decay.derivative.tendsToZero (by norm_num)).const_add
      (ContinuousLinearMap.id ℝ R3)
  exact ht.congr' (hd.mono fun x hx => ((hasFDerivAt_id x).add hx.hasFDerivAt).fderiv.symm)

end Ernst

end StationaryEnds.Completion.Coupled
