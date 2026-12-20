module

public import StationaryEnds.Completion.PhysicalOrbitCoordinates
public import StationaryEnds.Completion.KelvinEntry

/-!
# From the physical orbit equations to the punctured system

Contract the physical Ricci equation in radial gauge and transform the
Laplacian of each physical potential. The powers of radius cancel only
away from the added point.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Punctured

theorem physical_trace {uM uJ : Coords → ℝ} {z : Coords} {gi : Coords → Mat3}
    (hz : z ≠ 0) (hgi : gi z *ᵥ z = z) (hig : z ᵥ* gi z = z) :
    ∑ a, ∑ b, confInv invSq gi z a b * ernstStress uM uJ z a b =
      sqR z ^ 2 * (2 * (ernstPiF uM uJ z + sqR z * (gi z * ernstHF uM uJ z).trace)) := by
  have e : ∑ a, ∑ b, confInv invSq gi z a b * ernstStress uM uJ z a b =
      sqR z ^ 2 * ∑ a, ∑ b, gi z a b * ernstStress uM uJ z a b := by
    simp only [confInv, Matrix.smul_apply, smul_eq_mul, invSq, inv_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hs : (ernstStress uM uJ z)ᵀ = ernstStress uM uJ z := by
    ext a b
    exact ernstStress_symm _ _ z b a
  rw [e, sum_sum_mul_eq_trace, hs, ernstStress,
    trace_radialT (sqR_pos hz).ne' (sqR_eq_dot z).symm hgi hig]
  congr 3
  rw [ernstPiF]
  congr 2
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

variable {G I : MetricField} {U : Pair} {z : Coords}

theorem inverse_gauge (hg : MetricC3 (inCoords G) (inCoords I) z)
    (hG : inCoords G z *ᵥ z = z) :
    inCoords I z *ᵥ z = z ∧ z ᵥ* inCoords I z = z := by
  have h := hg.inv_mulVec_self hG
  exact ⟨h, by
    conv_lhs => rw [← hg.metricNear.inv_symm, Matrix.vecMul_transpose]
    exact h⟩

theorem curvedTrace_inCoords (hg : MetricC3 (inCoords G) (inCoords I) z)
    (hG : inCoords G z *ᵥ z = z) (hz : z ≠ 0)
    (hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z) :
    curvedTrace (confInv invSq (inCoords I)) minkowski21L
      (ernstY (inCoords (U 0)) (inCoords (U 1))) z =
      sqR z^2 * stressTrace U I (coordMap z) := by
  obtain ⟨hi,hi'⟩ := inverse_gauge hg hG
  simp only [curvedTrace, stressT_ernstY hz (hu 0) (hu 1)]
  rw [physical_trace hz hi hi', ernstPiF_inCoords hu, ernstHF_inCoords hu, sqR_coordMap]
  rfl

namespace CoordinateOrbit

theorem potential (he : CoordinateOrbit G I U z)
    (hg : MetricC3 (inCoords G) (inCoords I) z)
    (hG : ∀ᶠ x in 𝓝 z, inCoords G x *ᵥ x = x) (hz : z ≠ 0)
    (hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z) (k : Fin 2) :
    metricLapl G I (U k) (coordMap z) =
      (2 * stressTrace U I (coordMap z) -
        (I (coordMap z) * metricEuler G (coordMap z)).trace / (2 * ‖coordMap z‖^2)) *
        U k (coordMap z) := by
  have h := he.lap k
  rw [hg.covLap_phys_rad_mul hG hz (hu k),
    curvedTrace_inCoords hg hG.self_of_nhds hz hu, covLap_inCoords, eulerMat_inCoords] at h
  rw [← sqR_coordMap]
  have hs := sqR_pos hz
  have hr := Real.sqrt_pos.mpr hs
  apply mul_left_cancel₀ (show sqR z^2 * Real.sqrt (sqR z) ≠ 0 by positivity)
  simp only [inCoords] at h
  linear_combination h

theorem radial (he : CoordinateOrbit G I U z)
    (hg : MetricC3 (inCoords G) (inCoords I) z)
    (hG : ∀ᶠ x in 𝓝 z, inCoords G x *ᵥ x = x) (hz : z ≠ 0)
    (hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z) (i j : Fin 3) :
    euler (fun y => metricEuler G y i j) (coordMap z) - metricEuler G (coordMap z) i j =
      drive (matterP U) (matterH U) G I (metricEuler G) (coordMap z) i j := by
  have h := hg.KopR_ricci_phys hG hz
  have ht : Matrix.of (fun i j =>
      ricci (StationaryEnds.confMetric invSq (inCoords G)) (confInv invSq (inCoords I)) i j z) =
      ernstStress (inCoords (U 0)) (inCoords (U 1)) z := by
    ext a b
    exact (he.ric a b).trans (stressT_ernstY hz (hu 0) (hu 1) a b)
  obtain ⟨hi,hi'⟩ := inverse_gauge hg hG.self_of_nhds
  rw [ht, KopR_ernstStress hz hi hi', ernstPiF_inCoords hu, ernstHF_inCoords hu,
    eulerMat_inCoords, eulerMat_inCoords, sqR_coordMap] at h
  have hh := congrArg (fun M : Mat3 => M i j) h
  simp only [drive, rhsW, vec_coordMap, inCoords, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul] at hh ⊢
  change metricEuler (metricEuler G) (coordMap z) i j - _ = _
  linear_combination 2 * hh

end CoordinateOrbit

end Ernst

namespace KelvinBounds

open Ernst Matrix Punctured

variable {R : ℝ} {x : R3} {G : MetricField} {U : Pair}

theorem symm (h : KelvinBounds R G U) (hx : x ∈ punct R) :
    (G x)ᵀ = G x := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (h.positive x hx).isHermitian

theorem metricC3 (h : KelvinBounds R G U) (hx : x ∈ punct R) :
    MetricC3 (inCoords G) (inCoords (fun y => (G y)⁻¹)) (vec x) := by
  have hn := (isOpen_punct _).mem_nhds hx
  exact metricC3_inCoords (fun i j => (h.smoothMetric _ hx i j).of_le (by norm_num))
    ((eventually_mem_set.mpr hn).mono fun _ hy => h.metric.inverse _ hy)
    ((eventually_mem_set.mpr hn).mono fun _ hy => h.symm hy)

theorem gauge_near (h : KelvinBounds R G U) (hx : x ∈ punct R) :
    ∀ᶠ z in 𝓝 (vec x), inCoords G z *ᵥ z = z := by
  have hn : ∀ᶠ y in 𝓝 (coordMap (vec x)), y ∈ punct R :=
    (isOpen_punct _).mem_nhds hx
  filter_upwards [coordMap.continuous.continuousAt.eventually hn] with z hz
  exact h.radial _ hz

theorem regular_potential (h : KelvinBounds R G U) (hx : x ∈ punct R) (k : Fin 2) :
    ContDiffAt ℝ 2 (inCoords (U k)) (vec x) :=
  (((h.potentials k).regular.contDiffAt ((isOpen_punct _).mem_nhds hx)).of_le
    (show (2:WithTop ℕ∞) ≤ 3 by norm_num)).comp (vec x) coordMap.contDiff.contDiffAt

theorem vec_ne_zero (hx : x ∈ punct R) : vec x ≠ 0 :=
  fun he => hx.2 (show x = 0 from
    (congrArg coordMap he).trans (map_zero coordMap))

/-- Derive the full punctured system from the physical Ricci and
potential equations, including the quotient by twice the squared radius. -/
theorem punctured (h : KelvinBounds R G U)
    (ho : ∀ y ∈ punct R, CoordinateOrbit G (fun t => (G t)⁻¹) U (vec y)) :
    PuncturedSystem R U G (fun t => (G t)⁻¹) where
  radius := h.radius
  metric := h.metric
  potentials := h.potentials
  radial y hy := (ho y hy).radial (h.metricC3 hy) (h.gauge_near hy)
    (vec_ne_zero hy) (h.regular_potential hy)
  potential k y hy := (ho y hy).potential (h.metricC3 hy) (h.gauge_near hy)
    (vec_ne_zero hy) (h.regular_potential hy) k

end KelvinBounds

end StationaryEnds.Completion.Coupled
