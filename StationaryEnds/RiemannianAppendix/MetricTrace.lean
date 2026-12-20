module

public import StationaryEnds.RiemannianAppendix.SurfaceFrameCurvature
public import StationaryEnds.Completion.SurfaceMetric

/-!
# Frame invariance of the induced Hessian trace

The adapted axes used in the level operator may be replaced by
any orthonormal frame spanning the tangent plane.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection

namespace Cut.Surface

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {f u : E3 → ℝ} {x : E3} {q : Basis2}

theorem hessian_combination (f u : E3 → ℝ) (x e d : E3) (a b : ℝ) :
    surfaceHessian C f u x (a • e + b • d) (a • e + b • d) =
      a^2 * surfaceHessian C f u x e e + b^2 * surfaceHessian C f u x d d +
      a*b * (surfaceHessian C f u x e d + surfaceHessian C f u x d e) := by
  simp only [surfaceHessian,adjustment,hessian,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

def tangentBasis (C : MetricConnection g) (f : E3 → ℝ) (x : E3) : Basis2 :=
  (C.axis f x 0,C.axis f x 1)

theorem basis_ortho (f : E3 → ℝ) (x : E3) :
    Ortho (g x) (tangentBasis C f x) := by
  constructor <;> simp [tangentBasis,C.axis_pair]

theorem basis_expansion (hp : 0 < C.gradientSq f x) {z : E3}
    (hz : fderiv ℝ f x z = 0) :
    z = g x z (C.axis f x 0) • C.axis f x 0 + g x z (C.axis f x 1) • C.axis f x 1 := by
  rw [C.symm x z,C.symm x z]
  exact (basis_ortho C f x).expand (C.tangent_expand hp hz)


theorem basis_dot (hp : 0 < C.gradientSq f x) {z : E3}
    (hz : fderiv ℝ f x z = 0) (w : E3) :
    g x w (C.axis f x 0) * g x z (C.axis f x 0) +
      g x w (C.axis f x 1) * g x z (C.axis f x 1) = g x w z := by
  have hh := congrArg (g x w) (basis_expansion C hp hz)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  linarith

theorem operator_trace (u : E3 → ℝ) (hp : 0 < C.gradientSq f x)
    (hq : Ortho (g x) q) (ha : fderiv ℝ f x q.1 = 0) (hb : fderiv ℝ f x q.2 = 0)
    (hz : ∀ z, fderiv ℝ f x z = 0 → ∃ a b : ℝ, z = a • q.1 + b • q.2) :
    metricLaplace C f u x = surfaceHessian C f u x q.1 q.1 + surfaceHessian C f u x q.2 q.2 := by
  have h₁ := (basis_dot C hp ha q.1).trans hq.aa
  have h₂ := (basis_dot C hp hb q.2).trans hq.bb
  have h₃ := (basis_dot C hp hb q.1).trans hq.ab
  rw [metricLaplace,hq.expand (hz _ (C.axis_tangent f x (by decide : (0:Fin 3) ≠ 2))),
    hq.expand (hz _ (C.axis_tangent f x (by decide : (1:Fin 3) ≠ 2))),
    hessian_combination,hessian_combination]
  linear_combination surfaceHessian C f u x q.1 q.1 * h₁ +
    surfaceHessian C f u x q.2 q.2 * h₂ +
    (surfaceHessian C f u x q.1 q.2 + surfaceHessian C f u x q.2 q.1) * h₃


variable {A B : E3 → E3}

theorem field_derivative (hf : ContDiffAt ℝ ∞ f x) (hp : 0 < C.gradientSq f x)
    (hA : ContDiffAt ℝ ∞ A x)
    (ha : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (A y) = 0)
    (hb : fderiv ℝ f x (B x) = 0)
    (ho : ∀ᶠ y in 𝓝 x, Ortho (g y) (A y,B y))
    (hz : ∀ z, fderiv ℝ f x z = 0 → ∃ a b : ℝ, z = a • A x + b • B x) :
    fderiv ℝ A x (A x) =
      g x (C.covD A x (A x)) (B x) • B x - adjustment C f x (A x) (A x) := by
  let v := C.covD A x (A x)
  have he := ho.self_of_nhds.expand (hz _ (C.projected_tangent hp v))
  have hh : g x (A x) v = 0 := length_derivative C (hA.differentiableAt (by simp))
    (ho.mono fun _ h => h.aa) _
  have hd : fderiv ℝ f x v = -C.hessian f x (A x) (A x) := by
    rw [← C.gradient_pair]
    exact second_product C hf hA ha _

  dsimp only at he
  rw [C.symm x (A x) (C.project f x v),C.project_pair ha.self_of_nhds,C.symm x v (A x),
    hh,zero_smul,zero_add,C.symm x (B x),C.project_pair hb,
    MetricConnection.project,hd] at he
  change _ = g x v (B x) • B x - _
  rw [adjustment,← he]
  unfold v
  rw [C.covD_apply]
  module

end Cut.Surface

end StationaryEnds.RiemannianAppendix
