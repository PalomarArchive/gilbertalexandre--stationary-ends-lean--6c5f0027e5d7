module

public import StationaryEnds.Completion.RayGauge

/-!
# Radial equations in three Cartesian components

The second-order equation uses the weighted Laplacian and has no
singular trace quotient. The conformal metric and the stress still
refer to physical fields on the entire punctured ball.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Matrix Punctured Ernst

namespace KelvinBounds

variable {R : ℝ} {G : MetricField} {U : Pair}

/-- The two equations for the metric, including the initial data, and
the two second-order equations for the potentials. -/
def CartesianSystem (R : ℝ) (g : Coords → Mat3) (u : Fin 2 → Coords → ℝ) : Prop :=
  ∀ x ∈ punct R,
    let z := Ernst.vec x
    let W := eulerMat g
    let P := ernstPiF (u 0) (u 1) z
    let H := ernstHF (u 0) (u 1) z
    eulerMat W z - W z = rhsW (sqR z) P z (g z) (g z)⁻¹ H (W z) ∧
    (∀ i j, IntervalIntegrable (fun t : ℝ => W (t • z) i j / t) volume 0 1 ∧
      g z i j = (1:Mat3) i j + ∫ t in (0:ℝ)..1, W (t • z) i j / t) ∧
    ∀ k, sqR z * covLap g (fun y => (g y)⁻¹) (u k) z =
      (4 * sqR z * (P + sqR z * ((g z)⁻¹ * H).trace) -
        1/2 * ((g z)⁻¹ * W z).trace) * u k z

theorem cartesian_iff (h : KelvinBounds R G U) :
    CartesianSystem R (inCoords G) (fun k => inCoords (U k)) ↔ RayEquations R G U := by
  have haux (x : R3) (hx : x ∈ punct R) (k : Fin 2) :
      sqR (vec x) *
          covLap (inCoords G) (fun y => (inCoords G y)⁻¹) (inCoords (U k)) (vec x) =
        (4 * sqR (vec x) * (ernstPiF (inCoords (U 0)) (inCoords (U 1)) (vec x) +
          sqR (vec x) * ((G x)⁻¹ * ernstHF (inCoords (U 0)) (inCoords (U 1)) (vec x)).trace) -
          1/2 * ((G x)⁻¹ * metricEuler G x).trace) * U k x ↔
      metricLapl G (fun y => (G y)⁻¹) (U k) x =
        (2 * Ernst.stressTrace U (fun y => (G y)⁻¹) x -
          ((G x)⁻¹ * metricEuler G x).trace / (2*‖x‖^2)) * U k x := by
    have hu := h.regular_potential hx
    have hs := (mem_punct.mp hx).1
    rw [sqR_coordMap,ernstPiF_inCoords hu,ernstHF_inCoords hu,
      show (fun y => (inCoords G y)⁻¹) = inCoords (fun y => (G y)⁻¹) from rfl,
      covLap_inCoords,coordMap_vec,Ernst.stressTrace]
    rw [← mul_right_inj' (show ‖x‖^2 ≠ 0 from by positivity)]
    field_simp
    ring_nf
  have he (x : R3) (hx : x ∈ punct R) :
      eulerMat (eulerMat (inCoords G)) (vec x) - eulerMat (inCoords G) (vec x) =
        rhsW (sqR (vec x)) (ernstPiF (inCoords (U 0)) (inCoords (U 1)) (vec x))
          (vec x) (G x) (G x)⁻¹ (ernstHF (inCoords (U 0)) (inCoords (U 1)) (vec x))
          (eulerMat (inCoords G) (vec x)) ↔
      ∀ i j, euler (fun y => metricEuler G y i j) x - metricEuler G x i j =
        drive (matterP U) (matterH U) G (fun y => (G y)⁻¹) (metricEuler G) x i j := by
    have hu := h.regular_potential hx
    rw [sqR_coordMap,ernstPiF_inCoords hu,ernstHF_inCoords hu,
      eulerMat_inCoords,eulerMat_inCoords,coordMap_vec]
    exact ⟨fun H i j => congrArg (fun A : Mat3 => A i j) H, Matrix.ext⟩
  constructor
  · intro hs
    refine ⟨fun x hx => (he x hx).mp (hs x hx).1,?_,?_⟩
    · intro x hx
      have hw := (hs x hx).2.1
      rw [eulerMat_inCoords] at hw
      exact hw
    intro k x hx
    apply (haux x hx k).mp
    have hw := (hs x hx).2.2 k
    rw [eulerMat_inCoords] at hw
    exact hw
  rintro ⟨hm,hi,hp⟩ x hx
  refine ⟨(he x hx).mpr (hm x hx),?_,?_⟩
  · rw [eulerMat_inCoords]
    exact hi x hx
  intro k
  rw [eulerMat_inCoords]
  exact (haux x hx k).mpr (hp k x hx)

end KelvinBounds

end StationaryEnds.Completion.Coupled
