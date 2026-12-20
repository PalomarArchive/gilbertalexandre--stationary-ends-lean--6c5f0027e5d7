module

public import StationaryEnds.Completeness.ClosedVacuum
public import StationaryEnds.Completeness.Sharpness

/-!
# Sharpness on the entire stationary manifold

Restrict the two Schwarzschild models to the closed exterior of the
radius-two ball. The vacuum equations hold even on a neighborhood of
the boundary. Thus for every excluded exponent the failed implication
occurs on a smooth connected vacuum product with compact boundary.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Full

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.MetricConnection
open scoped ENNReal
variable {I X : Type*} [TopologicalSpace X]

variable {A : Atlas I X} {G : Riemannian A} {i j : I}
  {a b s t : ℝ} {q u : ℝ → E3} {x y z : X}


open Completion Blowdown
variable {F : E3 → X} {v w : E3} {g : E3 → Bil3} {C : MetricConnection g}

open Coupled Coupled.Ernst Spacetime
variable {D : Core A}

variable {S : ProductMetric G} {N : E3 → ℝ} {α : Form} {U : Set X} {φ : X → E3}

namespace ClosedEnd
variable {R : ℝ}


open Sharpness

def schwarzschild (pos : Bool) : Spacetime.Field filled (Sharpness.lapse pos)
    (Punctured.shiftOf 0) :=
  Spacetime.productField Sharpness.connection (lapse_smooth pos) (lapse_pos pos) contDiff_const

lemma schwarzschild_vacuum (pos : Bool) (x : E3) (h : 2 ≤ ‖x‖) :
    RawVacuumAt (chartMetric filled) (Sharpness.lapse pos) 0 x :=
  static_vacuum Sharpness.connection (lapse_pos pos) (stationary pos (by linarith))

def schwarzschildOrbit := geometry 2 Sharpness.connection

def vacuumProduct (pos : Bool) : ProductMetric schwarzschildOrbit :=
  restrict Sharpness.connection (fun x hx => schwarzschild_vacuum pos x hx.le)

theorem smooth_product (pos : Bool) : SmoothBoundary (vacuumProduct pos) :=
  smooth_boundary (schwarzschild pos) (R := 2) (fun x hx => schwarzschild_vacuum pos x hx.le)

theorem incomplete_orbit : ¬ CompleteAtInfinity schwarzschildOrbit := by
  rw [complete_at_infinity_iff]
  exact fun h => Sharpness.exterior_incomplete ((complete_iff_exterior Sharpness.connection
    (H := schwarzschildOrbit) (fun _ _ => rfl)).mp h)

theorem sharpness {p : ℝ} (hp : 2 ≤ |p|) :
    ∃ sign : Bool, SmoothBoundary (vacuumProduct sign) ∧
      ¬ CompleteAtInfinity schwarzschildOrbit ∧
      ¬ CompleteAtInfinity (vacuumProduct sign).restSpace ∧
      ¬ AffineComplete (vacuumProduct sign) ∧
      CompleteAtInfinity ((vacuumProduct sign).conformal p) := by
  obtain ⟨pos,_,_,_,_,hc⟩ := Sharpness.sharpness hp
  obtain ⟨hr,ha,_⟩ := (vacuumProduct pos).completeness (smooth_product pos)
  refine ⟨pos,smooth_product pos,incomplete_orbit,
    fun h => incomplete_orbit (hr.mp h),fun h => incomplete_orbit (ha.mp h),?_⟩
  rw [complete_at_infinity_iff]
  exact (complete_power (schwarzschild pos) (R := 2)
    (fun x hx => schwarzschild_vacuum pos x hx.le) p).mpr hc

end ClosedEnd

end StationaryEnds.Completeness.Full
