module

public import StationaryEnds.Completion.RayGauge
public import StationaryEnds.Completion.KelvinOrbit

/-!
# Radial equivalence before the coordinate change

The Jacobian has an inverse obtained from the two metric tensors, so
Ricci minus stress vanishes in one chart precisely when it vanishes in
the other. The same coordinate change transfers both scalar equations.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Matrix Punctured Ernst

namespace Ernst


theorem tensor_cancel_jacobian {J K A B : Mat3} (hJK : J * K = 1)
    (h : ∀ i j, ∑ a, ∑ b, J a i * J b j * A a b =
      ∑ a, ∑ b, J a i * J b j * B a b) : A = B := by
  have e (M : Mat3) (i j : Fin 3) :
      (Jᵀ * M * J) i j = ∑ a, ∑ b, J a i * J b j * M a b := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hm : Jᵀ * A * J = Jᵀ * B * J := by
    ext i j
    rw [e,e,h]
  have eq (M : Mat3) : Kᵀ * (Jᵀ * M * J) * K = M := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.transpose_mul,hJK,transpose_one,
      Matrix.one_mul,Matrix.mul_assoc,hJK,Matrix.mul_one]
  exact (eq A).symm.trans ((congrArg (fun M => Kᵀ * M * K) hm).trans (eq B))

variable {Y : R3 → R3} {Q : MetricField} {Z : Pair} {z : Coords} {R : ℝ}

/-- A pointwise converse to the transformation of the physical orbit equations. -/
theorem PhysicalOrbit.change_iff
    (hq : MetricC3 (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) (radialChange Y z))
    (hr : ∀ k, ContDiffAt ℝ 2 (inCoords (Z k)) (radialChange Y z))
    (hb : KelvinBounds R (pulledG Q Y) (pulledU Z Y))
    (hz : coordMap z ∈ punct R)
    (hy : ContDiffAt ℝ 3 Y (ADM.invert (coordMap z))) :
    PhysicalOrbit Q Z (radialChange Y z) ↔
    CoordinateOrbit (pulledG Q Y) (fun y => (pulledG Q Y y)⁻¹) (pulledU Z Y) z := by
  refine ⟨fun h => h.change hq hr hb hz hy,fun h => ?_⟩
  have hp := pulledG_local hb hz hy
  have hg := physical_metricC3 hb hz
  have hd := (physicalY_smooth hr).differentiableAt (by norm_num)
  have hf := radialChange_smooth (coord_ne_zero hz) hy
  have hd' := hf.differentiableAt (by norm_num)
  have hinv : ∀ᶠ w in 𝓝 z, confInv invSq (inCoords (fun y => (pulledG Q Y y)⁻¹)) w *
      pullMetric (radialChange Y) (inCoords Q) w = 1 := by
    filter_upwards [hg.inv,hp] with w hi he
    rw [he]; exact mul_eq_one_comm.mp hi
  have he : ernstY (inCoords (pulledU Z Y 0)) (inCoords (pulledU Z Y 1)) =ᶠ[𝓝 z]
      (fun w => physicalY Z (radialChange Y w)) := by
    filter_upwards [eventually_ne_nhds (coord_ne_zero hz)] with w hw
    exact physicalY_change Z Y hw
  have hs (i j : Fin 3) : stressT minkowski21L
      (ernstY (inCoords (pulledU Z Y 0)) (inCoords (pulledU Z Y 1))) i j z =
      stressT minkowski21L (fun w => physicalY Z (radialChange Y w)) i j z := by
    simp only [stressT,pd_congr he]
  constructor
  · have hi := mul_eq_one_comm.mp (pullK_mul_jacMat_eventually hinv).self_of_nhds
    let A := Matrix.of fun i j => ricci (inCoords Q) (inCoords (fun y => (Q y)⁻¹)) i j
      (radialChange Y z)
    let B := Matrix.of fun i j => stressT minkowski21L (physicalY Z) i j (radialChange Y z)
    have hh : A = B := by
      refine tensor_cancel_jacobian hi ?_
      intro i j
      have hh := h.ric i j
      rw [← ricci_congr hp (EventuallyEq.refl _ _),ricci_pull hq hf hg.metricNear.diffInv hinv,
        hs,stressT_pull _ hd hd'] at hh
      exact hh
    exact fun i j => congrArg (fun T : Mat3 => T i j) hh
  intro k
  have hu : (fun w => Real.sqrt (sqR w) * inCoords (pulledU Z Y k) w) =ᶠ[𝓝 z]
      (fun w => inCoords (Z k) (radialChange Y w)) := by
    filter_upwards [eventually_ne_nhds (coord_ne_zero hz)] with w hw
    exact pulledU_change Z Y hw k
  have ht (I : Coords → Mat3) : curvedTrace I minkowski21L
      (ernstY (inCoords (pulledU Z Y 0)) (inCoords (pulledU Z Y 1))) z =
      curvedTrace I minkowski21L (fun w => physicalY Z (radialChange Y w)) z := by
    simp only [curvedTrace,hs]
  have hh := h.lap k
  rwa [← covLap_congr hp rfl,covLap_congr_fun hu,
    covLap_pull hq.metricNear (hf.of_le (by norm_num)) (hr k) hinv.self_of_nhds,
    ht,curvedTrace_pull _ hq.metricNear hinv.self_of_nhds hd hd',
    pulledU_change Z Y (coord_ne_zero hz)] at hh

theorem physical_radial_iff
    (hb : KelvinBounds R (pulledG Q Y) (pulledU Z Y))
    (hq : ∀ x ∈ punct R, MetricC3 (inCoords Q) (inCoords (fun y => (Q y)⁻¹))
      (radialChange Y (vec x)))
    (hr : ∀ x ∈ punct R, ∀ k, ContDiffAt ℝ 2 (inCoords (Z k)) (radialChange Y (vec x)))
    (hy : ∀ x ∈ punct R, ContDiffAt ℝ 3 Y (ADM.invert x)) :
    (∀ x ∈ punct R, PhysicalOrbit Q Z (radialChange Y (vec x))) ↔
      KelvinBounds.RayEquations R (pulledG Q Y) (pulledU Z Y) := by
  rw [← hb.ray_equivalence]
  exact forall_congr' fun x => forall_congr' fun hx =>
    PhysicalOrbit.change_iff (hq x hx) (hr x hx) hb hx (hy x hx)


end Ernst

end StationaryEnds.Completion.Coupled
