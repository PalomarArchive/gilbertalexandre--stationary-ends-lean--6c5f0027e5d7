module

public import StationaryEnds.Completion.PuncturedCompletion
public import StationaryEnds.BianchiAndClosure

/-!
# Physical orbit coordinates

Relate the Euclidean derivatives used in the ball estimates to the
coordinate derivatives of the curvature and conservation identities.
Differentiate the inverse on the punctured ball by the adjugate formula.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Punctured

abbrev Coords := Fin 3 → ℝ

/-- Identify the coordinate and Euclidean norms for differential operations. -/
noncomputable def coordMap : Coords ≃L[ℝ] R3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

noncomputable def inCoords {α : Type*} (f : R3 → α) (z : Coords) : α :=
  f (coordMap z)

/-- The orbit equations in the inverted coordinates, written for the
physical metric and potentials before factoring out the powers of radius. -/
structure CoordinateOrbit (G I : MetricField) (U : Pair) (z : Coords) : Prop where
  ric : ∀ i j, ricci (confMetric invSq (inCoords G)) (confInv invSq (inCoords I)) i j z =
    stressT minkowski21L (ernstY (inCoords (U 0)) (inCoords (U 1))) i j z
  lap : ∀ k, covLap (confMetric invSq (inCoords G)) (confInv invSq (inCoords I))
    (fun y => Real.sqrt (sqR y) * inCoords (U k) y) z =
      2 * curvedTrace (confInv invSq (inCoords I)) minkowski21L
        (ernstY (inCoords (U 0)) (inCoords (U 1))) z *
        (Real.sqrt (sqR z) * inCoords (U k) z)

theorem coordMap_vec (x : R3) : coordMap (vec x) = x := rfl

theorem vec_coordMap (z : Coords) : vec (coordMap z) = z := rfl

theorem coordMap_apply (z : Coords) (i : Fin 3) : (coordMap z) i = z i := rfl

theorem sqR_coordMap (z : Coords) : sqR z = ‖coordMap z‖^2 :=
  (EuclideanSpace.real_norm_sq_eq _).symm

theorem coordMap_single (i : Fin 3) : coordMap (Pi.single i 1) = ev i := rfl

theorem pd_inCoords (f : Scalar) (i : Fin 3) :
    pd i (inCoords f) = inCoords (dd i f) := by
  ext z
  change fderiv ℝ (f ∘ coordMap) z (Pi.single i 1) = _
  rw [coordMap.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (coordMap z) (coordMap (Pi.single i 1)) = _
  rw [coordMap_single]
  rfl

theorem dMat_inCoords (G : MetricField) (z : Coords) (a i j : Fin 3) :
    dMat (inCoords G) a z i j = metricD G a i j (coordMap z) := by
  change pd a (inCoords (fun x => G x i j)) z = _
  rw [pd_inCoords]
  rfl

theorem covLap_inCoords (G I : MetricField) (f : Scalar) (z : Coords) :
    covLap (inCoords G) (inCoords I) (inCoords f) z =
      metricLapl G I f (coordMap z) := by
  simp only [covLap, covLapAt, covHessAt, pd_inCoords, chrAt, dMat_inCoords,
    metricLapl, connection, smul_eq_mul]
  rfl

theorem eulerMat_inCoords (G : MetricField) :
    eulerMat (inCoords G) = inCoords (metricEuler G) := by
  ext z i j
  simp only [eulerMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dMat_inCoords]
  change ∑ a, z a * fderiv ℝ (fun x => G x i j) (coordMap z) (ev a) =
    fderiv ℝ (fun x => G x i j) (coordMap z) (coordMap z)
  have hz : ∑ a, z a • ev a = coordMap z := by
    ext b
    simp [coordMap_apply, ev, Pi.single_apply]
  simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, hz]

variable {G I : MetricField} {U : Pair} {z : Coords}

theorem contDiffAt_inv_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Mat3} {x : E} {n : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x)
    (h : (M x).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ n (fun y => (M y)⁻¹ i j) x := by
  have hdet : ContDiffAt ℝ n (fun y => (M y).det) x := by
    simp only [Matrix.det_fin_three]
    fun_prop
  have hadj : ContDiffAt ℝ n (fun y => (M y).adjugate i j) x := by
    simp only [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact (hdet.inv h).mul hadj

theorem metricC3_inCoords
    (hg : ∀ i j, ContDiffAt ℝ 3 (fun x => G x i j) (coordMap z))
    (hi : ∀ᶠ y in 𝓝 (coordMap z), G y * I y = 1)
    (hs : ∀ᶠ y in 𝓝 (coordMap z), (G y)ᵀ = G y) :
    MetricC3 (inCoords G) (inCoords I) z where
  smooth i j := (hg i j).comp z coordMap.contDiff.contDiffAt
  smoothInv i j := by
    have hm := contDiffAt_inv_entries hg (isUnit_det_of_right_inverse hi.self_of_nhds).ne_zero i j
    have hm' : ContDiffAt ℝ 3 (fun y => I y i j) (coordMap z) :=
      hm.congr_of_eventuallyEq (hi.mono fun _ hy =>
        congrArg (fun M : Mat3 => M i j) (Matrix.inv_eq_right_inv hy).symm)
    exact hm'.comp z coordMap.contDiff.contDiffAt
  inv := coordMap.continuous.continuousAt.eventually hi
  symm := coordMap.continuous.continuousAt.eventually hs

theorem ernstPF_inCoords (U : Pair) (z : Coords) :
    ernstPF (inCoords (U 0)) (inCoords (U 1)) z = energy U (coordMap z) := by
  simp only [ernstPF, inCoords, energy, Fin.sum_univ_two, sq]

theorem pd_ernstPF_inCoords
    (hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z) (i : Fin 3) :
    pd i (ernstPF (inCoords (U 0)) (inCoords (U 1))) z =
      2 * current U (coordMap z) i := by
  rw [pd_ernstPF' ((hu 0).differentiableAt (by norm_num))
    ((hu 1).differentiableAt (by norm_num)), pd_inCoords, pd_inCoords]
  simp only [inCoords, current, Fin.sum_univ_two]

theorem ernstPiF_inCoords
    (hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z) :
    ernstPiF (inCoords (U 0)) (inCoords (U 1)) z = matterP U (coordMap z) := by
  simp only [ernstPiF, pd_ernstPF_inCoords hu, ernstPF_inCoords, matterP,
    density, sqR_coordMap, coordMap_apply, Finset.mul_sum, mul_left_comm (2 : ℝ)]

theorem ernstHF_inCoords
    (hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z) :
    ernstHF (inCoords (U 0)) (inCoords (U 1)) z = matterH U (coordMap z) := by
  ext i j
  simp only [ernstHF, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    pd_ernstPF_inCoords hu, pd_inCoords, ernstPF_inCoords, matterH, of_apply,
    density, sqR_coordMap, Fin.sum_univ_two, inCoords]
  ring

end Ernst

end StationaryEnds.Completion.Coupled
