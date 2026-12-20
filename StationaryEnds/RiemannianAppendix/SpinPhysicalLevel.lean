module

public import StationaryEnds.RiemannianAppendix.SpinDefining
public import StationaryEnds.RiemannianAppendix.PhysicalStokes
public import StationaryEnds.RiemannianAppendix.SurfaceRegularity
public import StationaryEnds.RiemannianAppendix.PieceDefining

/-!
# Defining functions for sides and truncated pieces
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


open Blowdown MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [LocallyConnectedSpace X]

namespace Angles

variable {R : ℝ} {T : RegularCut o R a D w} {P : Side T.core}
variable (Y : Angles Φ P) (B : MetricFace C Φ μ P)

include B

theorem side_level (z : Plane) :
    ∀ᶠ x in 𝓝 (Y.u z), Φ x ∈ closure P.U ↔ T.t - T.pull Φ x ≤ 0 := by
  let c := -(width w / 8)
  have hc : c < 0 := neg_lt_zero.mpr (div_pos (width_pos B.regular) (by norm_num))
  obtain ⟨A⟩ := OrientedFace.exists_of_angles B ⟨Y⟩ hc.ne (by
    rw [abs_of_neg hc]
    unfold c
    linarith [width_pos B.regular])
  have hm : Y.u z ∈ A.tube.zone := by
    refine A.zone_exact.mpr ⟨0,by norm_num,_,Y.mem z,?_⟩
    rw [mul_zero,B.F.toFlow.zero]
  filter_upwards [A.tube.open_zone.mem_nhds hm] with x hx
  rw [A.inside hc hx,RegularCut.pull,Function.comp_apply,A.level hx]
  constructor
  · intro h
    linarith [mul_nonneg_of_nonpos_of_nonpos hc.le h]
  · intro h
    exact le_of_not_gt fun ht => by linarith [mul_neg_of_neg_of_pos hc ht]

theorem defining :
    Spin.Defining (Φ ⁻¹' closure P.U) Y.u (fun x => T.t - T.pull Φ x) := by
  have h (z : Plane) := FaceAtlas.defining B (x := Y.u z) (Y.mem z)
  refine ⟨Y.smooth,Y.immersion,Y.fibers,?_,fun z => contDiffAt_const.sub (h z).1,
    ?_,Y.side_level B⟩
  · intro z
    exact sub_eq_zero.mpr (T.boundary B.scale (P.frontier_subset (T.closed B.scale) (Y.mem z))).symm
  intro z
  rw [fderiv_const_sub]
  exact neg_ne_zero.mpr (h z).2.1

end Angles

namespace Truncation

variable [ProperSpace X] [PreconnectedSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)

theorem spinDefining {i : J.Index} (Y : J.Orient i) :
    Spin.Defining (Φ ⁻¹' J.S) Y.A.u (J.defining i ∘ Φ) := by
  let T := A.T (J.level i)
  have h₀ (z : Plane) := FaceAtlas.defining (J.face i) (x := Y.A.u z) (Y.A.mem z)
  have he : J.defining i ∘ Φ = fun x => (J.direction i * 10) * (T.pull Φ x - T.t) := by
    funext x
    exact (mul_assoc _ _ _).symm
  refine ⟨Y.A.smooth,Y.A.immersion,Y.A.fibers,fun z => J.defining_zero (Y.A.mem z),?_,?_,?_⟩
  · intro z
    rw [he]
    exact contDiffAt_const.mul ((h₀ z).1.sub contDiffAt_const)
  · intro z
    have hc : J.direction i ≠ 0 := abs_ne_zero.mp (by rw [J.factor]; norm_num)
    rw [he,fderiv_const_mul (((h₀ z).1.differentiableAt (by simp)).sub_const T.t) _,
      fderiv_sub_const]
    exact smul_ne_zero (mul_ne_zero hc (by norm_num)) (h₀ z).2.1
  intro z
  have hm := Y.tube.slice_zone (t := 0) (by norm_num) z
  rw [Y.center] at hm
  filter_upwards [Y.tube.open_zone.mem_nhds hm] with x hx
  exact J.side_iff (Y.zone_subset hx)

end Truncation

end StationaryEnds.RiemannianAppendix.Cut
