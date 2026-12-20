module

public import StationaryEnds.RiemannianAppendix.PatchSlab
public import StationaryEnds.RiemannianAppendix.SurfaceEnergy
public import StationaryEnds.RiemannianAppendix.MetricTrace

/-!
# Tangential gradient and lift to a regular collar
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [LocallyConnectedSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X} {d : ℝ}

variable (F : GradientFlow C Φ T)

open Surface

theorem Surface.tangent_le {f u : E3 → ℝ} {x v : E3} (hp : 0 < C.gradientSq f x)
    (hv : fderiv ℝ f x v = 0) :
    |fderiv ℝ u x v| ≤ gradNorm C f u x * √(g x v v) := by
  have hd := congrArg (fderiv ℝ u x) (basis_expansion C hp hv)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hd
  have hh := basis_dot C hp hv v
  have hpos : 0 ≤ g x v v := by
    rw [← hh]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (gradNorm_nonneg _ _ _ _) (sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,gradNorm_sq,Real.sq_sqrt hpos,hd,← hh]
  nlinarith only [sq_nonneg (g x v (C.axis f x 1) * fderiv ℝ u x (C.axis f x 0) -
    g x v (C.axis f x 0) * fderiv ℝ u x (C.axis f x 1))]

namespace GradientFlow

variable {z : E3} {L : ℝ} {u : E3 → ℝ} (hw : 0 < w)

include hw

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem project_tangent (hz : |T.pull Φ z - T.t| < width w) (v : E3) :
    fderiv ℝ (T.pull Φ) (F.project z) (fderiv ℝ F.project z v) = 0 := by
  have he : (T.pull Φ ∘ F.project) =ᶠ[𝓝 z] (fun _ => T.t) := by
    have hc := ((T.cont.comp Φ.continuous).sub (continuous_const (y := T.t))).abs
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    change T.f o (Φ (F.project y)) = T.t
    change |T.f o (Φ y) - T.t| < width w at hy
    rw [F.project_apply,foot,F.toFlow.level hw hy.le (by rw [abs_sub_comm]; exact hy.le)]
    ring
  have hfp := (F.project_smooth hw hz.le).differentiableAt (by simp)
  have hstrip : F.project z ∈ T.strip Φ :=
    F.narrow_flow hw hz.le (by rw [abs_sub_comm]; exact hz.le)
  have hdf := ((F.regular _ hstrip).differentiableAt (by simp)).hasFDerivAt.comp z hfp.hasFDerivAt
  have heq := hdf.unique ((hasFDerivAt_const T.t z).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun heq v

omit [BorelSpace X] [LocallyConnectedSpace X] in
theorem lifted_derivative (hR : 0 < R) (hD : 0 < D) (hL : 0 < L) (hb : T.Bounds C Φ L)
    (hu : ∀ y ∈ FaceAtlas.face Φ P, ContDiffAt ℝ 2 u y)
    (hz : |T.f o (Φ z) - T.t| < width w) (ht : F.foot (Φ z) ∈ frontier P.U) :
    let f := fun x => u (Φ.symm (F.foot x))
    DifferentiableAt ℝ (f ∘ Φ) z ∧ ∀ v,
      |fderiv ℝ (f ∘ Φ) z v| ≤
        stretchFactor D w L * gradNorm C (T.pull Φ) u (Φ.symm (F.foot (Φ z))) * √(g z v v) := by
  have hfun : (fun x => u (Φ.symm (F.foot x))) ∘ Φ = u ∘ F.project := by
    ext y
    simp only [Function.comp_apply,← F.project_apply,Φ.symm_apply_apply]
  have ha : F.project z ∈ FaceAtlas.face Φ P := by
    change Φ (F.project z) ∈ frontier P.U
    rwa [F.project_apply]
  have hp := F.positive (F.project z) (F.narrow_flow hw (x := z) hz.le
    (by rw [abs_sub_comm]; exact hz.le))
  have hd := ((hu _ ha).differentiableAt (by norm_num)).hasFDerivAt.comp z
    ((F.project_smooth hw hz.le).differentiableAt (by simp)).hasFDerivAt
  dsimp only
  rw [hfun,← F.project_apply,Φ.symm_apply_apply]
  refine ⟨hd.differentiableAt,fun v => ?_⟩
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,mul_comm (stretchFactor D w L),mul_assoc]
  exact (Surface.tangent_le hp (F.project_tangent hw hz v)).trans
    (mul_le_mul_of_nonneg_left (F.project_bound hR hD hw hL hb hz.le v) (gradNorm_nonneg _ _ _ _))

end GradientFlow

end Cut

end StationaryEnds.RiemannianAppendix
