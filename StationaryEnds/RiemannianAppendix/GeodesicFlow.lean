module

public import StationaryEnds.RiemannianAppendix.SmoothFlow
public import StationaryEnds.RiemannianAppendix.SmoothExponential

/-!
# Complete smooth geodesic flow

The derivative along a radial line gives the velocity at every time.
Joint regularity of the endpoint map therefore controls the entire
tangent-bundle evolution, including the zero section.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology MeasureTheory Metric Blowdown Evolutions
open scoped ContDiff

variable {g : E3 → Bil3} {C : MetricConnection g}

namespace Endpoint

variable (P : Endpoint C)

theorem point_derivative (x w v : E3) :
    fderiv ℝ (P.exp x (.id ℝ E3)) w v = fderiv ℝ P.point (x,w) (0,v) := by
  have hd := (P.smooth.differentiable (by simp) (x,w)).hasFDerivAt.comp w
    ((hasFDerivAt_const (𝕜 := ℝ) x w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))
  change fderiv ℝ (fun w => P.point (x,w)) w v = _
  simpa [Function.comp_def] using congrArg (fun L : E3 →L[ℝ] E3 => L v) hd.fderiv

def phase (p : (E3 × E3) × ℝ) : E3 × E3 :=
  let z := (p.1.1, p.2 • p.1.2)
  (P.point z, fderiv ℝ P.point z (0,p.1.2))

theorem smooth_phase : ContDiff ℝ ∞ P.phase := by
  have hp := P.smooth
  have hd : ContDiff ℝ ∞ (fderiv ℝ P.point) := hp.fderiv_right (by simp)
  unfold phase
  fun_prop

theorem phase_eq (x v : E3) (t : ℝ) :
    P.phase ((x,v),t) =
      (P.exp x (.id ℝ E3) (t • v), fderiv ℝ (P.exp x (.id ℝ E3)) (t • v) v) := by
  rw [point_derivative]
  rfl

def flow : FullFlow C.spray where
  map := P.phase
  smooth := P.smooth_phase
  zero := by
    rintro ⟨x,v⟩
    simp only [phase_eq,zero_smul,exp_zero,derivative_exp,ContinuousLinearMap.id_apply]
  solve := by
    rintro ⟨x,v⟩ t
    simp only [phase_eq, spray]
    exact (radial_deriv (P.smooth_exp x (.id ℝ E3)) v t).prodMk
      (P.equation x (.id ℝ E3) v t)

end Endpoint

theorem exists_flow {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
    {μ : Measure X} {Φ : E3 ≃ₜ X} (C : MetricConnection g) (h : Physical μ Φ g) :
    Nonempty (FullFlow C.spray) := by
  obtain ⟨P⟩ := C.exists_endpoint h
  exact ⟨P.flow⟩

end StationaryEnds.RiemannianAppendix.MetricConnection
