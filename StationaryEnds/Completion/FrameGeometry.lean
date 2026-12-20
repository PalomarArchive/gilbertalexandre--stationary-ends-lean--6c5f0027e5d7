module

public import StationaryEnds.Completion.MetricTransport

/-! # Geometric data for the exterior coframe

The curvature is the commutator of the two covariant derivatives.
Parallelism is measured relative to a moving base point, allowing
successive transports along chords of a spherical shell.
-/

@[expose] public section

namespace StationaryEnds.Completion.Frame

open Filter Topology Set Metric Elliptic ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

abbrev CurvatureForm := R3 →L[ℝ] R3 →L[ℝ] SpatialEnd

noncomputable def product (A : Acceleration) : CurvatureForm :=
  ((ContinuousLinearMap.compL ℝ R3 SpatialEnd SpatialEnd).flip A) ∘L
    (ContinuousLinearMap.mul ℝ SpatialEnd ∘L A)

theorem product_apply (A : Acceleration) (u v : R3) :
    product A u v = A u * A v := rfl

noncomputable def curvature (Γ : R3 → Acceleration) (x : R3) : CurvatureForm :=
  fderiv ℝ Γ x - (fderiv ℝ Γ x).flip + product (Γ x) - (product (Γ x)).flip

theorem curvature_apply (Γ : R3 → Acceleration) (x u v : R3) :
    curvature Γ x u v = fderiv ℝ Γ x u v - fderiv ℝ Γ x v u +
      Γ x u * Γ x v - Γ x v * Γ x u := rfl

/-- Smooth extension of the connection is convenient for path profiles.
The connection and the metric need only agree on an exterior. -/
structure Geometry (g : R3 → SpatialForm) (Γ : R3 → Acceleration) : Prop where
  smooth : ContDiff ℝ ∞ Γ
  regular : ∀ᶠ x in infinity, DifferentiableAt ℝ g x
  compatible : ∀ᶠ x in infinity, ∀ u, fderiv ℝ g x u = evolve (Γ x u) (g x)
  symmetric : ∀ᶠ x in infinity, ∀ u v, Γ x u v = Γ x v u
  coframe : ∀ᶠ x in infinity, ∃ U, gram U = g x
  bound : ∀ᶠ x in infinity, ‖g x‖ ≤ 2
  connection : ∀ n, Estimate cartesian n (-1) Γ
  small : Tendsto (fun x => ‖x‖ * ‖Γ x‖) infinity (𝓝 0)
  curved : ∀ n, Estimate cartesian n (-(7/2)) (curvature Γ)

/-- The covariant derivative of a coframe based at a moving point. -/
noncomputable def error (Γ : R3 → Acceleration) (P : R3 → R3)
    (F : R3 → SpatialEnd) (x : R3) : Acceleration :=
  fderiv ℝ F x - ContinuousLinearMap.mul ℝ SpatialEnd (F x) ∘L
    Γ (P x) ∘L fderiv ℝ P x

theorem error_apply (Γ : R3 → Acceleration) (P : R3 → R3)
    (F : R3 → SpatialEnd) (x u : R3) :
    error Γ P F x u = fderiv ℝ F x u - F x * Γ (P x) (fderiv ℝ P x u) := rfl

/-- Smoothness and symbol bounds of an endpoint map. -/
structure Endpoint (S : Scale R3) (P : R3 → R3) : Prop where
  smooth : ∀ᶠ x in S.tail, ContDiffAt ℝ ∞ P x
  bound : ∀ n, Estimate S n 1 P

/-- A transported orthonormal coframe with decay of the covariant
derivative controlled by the curvature along the path. -/
structure Transported (S : Scale R3) (g : R3 → SpatialForm) (Γ : R3 → Acceleration)
    (P : R3 → R3) (F : R3 → SpatialEnd) : Prop where
  smooth : ∀ᶠ x in S.tail, ContDiffAt ℝ ∞ F x
  bound : ∀ n, Estimate S n 0 F
  metric : ∀ᶠ x in S.tail, gram (F x) = g (P x)
  derivative : ∀ n, Estimate S n (-(5/2)) (error Γ P F)

variable {S : Scale R3} {g : R3 → SpatialForm} {Γ : R3 → Acceleration}
    {P : R3 → R3} {F : R3 → SpatialEnd}

theorem Endpoint.onOpen {U : Set R3} (h : Endpoint S P) (hU : IsOpen U) :
    Endpoint (S.onOpen hU) P :=
  ⟨h.smooth.filter_mono inf_le_left,fun n => (h.bound n).onOpen hU⟩

theorem Transported.onOpen {U : Set R3} (h : Transported S g Γ P F) (hU : IsOpen U) :
    Transported (S.onOpen hU) g Γ P F :=
  ⟨h.smooth.filter_mono inf_le_left,fun n => (h.bound n).onOpen hU,
    h.metric.filter_mono inf_le_left,fun n => (h.derivative n).onOpen hU⟩

theorem Geometry.curvature_smooth (h : Geometry g Γ) : ContDiff ℝ ∞ (curvature Γ) := by
  let L := (ContinuousLinearMap.flipₗᵢ ℝ R3 R3 SpatialEnd).toContinuousLinearEquiv.toContinuousLinearMap
  have hp : ContDiff ℝ ∞ (fun x => product (Γ x)) :=
    (((ContinuousLinearMap.compL ℝ R3 SpatialEnd SpatialEnd).flip.contDiff.comp h.smooth).clm_comp
      (contDiff_const.clm_comp h.smooth))
  have hd := h.smooth.fderiv_right (m:=∞) (by simp)
  exact ((hd.sub (L.contDiff.comp hd)).add hp).sub (L.contDiff.comp hp)

end StationaryEnds.Completion.Frame
