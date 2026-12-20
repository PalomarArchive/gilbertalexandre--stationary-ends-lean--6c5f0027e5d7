module

public import StationaryEnds.RiemannianAppendix.SpinMetricDegree

/-!
# Cost in a physical annulus

The bound uses the physical three-volume and the induced area of
each torus. A mean derivative bound on its first coordinate tangent
controls the cost of the reference frame.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

variable {g : E3 → Bil3}

def coordinateTangent (g : E3 → Bil3) (Y : Plane → E3) (z : Plane) :=
  let v := fderiv ℝ Y z (1,0)
  (√(g (Y z) v v))⁻¹ • v

def TangentBound (C : MetricConnection g) (Y : Plane → E3) (R : ℝ) (G : Plane → ℝ) : Prop :=
  ∀ z v, let W := fderiv ℝ Y z v
         let V := fderiv ℝ (coordinateTangent g Y) z v + C.Γ (Y z) W (coordinateTangent g Y z)
         R * √(g (Y z) V V) ≤ G z * √(g (Y z) W W)

def PhysicalEstimate (C : MetricConnection g) (K : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {S : Set E3} {Y : ι → Plane → E3} {sign : ι → ℤ}
    {k : ι → E3 → ℝ} {F : ι → Plane → ℝ} {a b : ι → ℤ} {m : ι}
    {f : E3 → ℝ} {D : Stokes.Form E3} {P : Ramp} {R H : ℝ}
    {W : E3 → ℝ} {B G : ι → Plane → ℝ},
    BoundaryStokes S Y sign → IsCompact S → volume (frontier S) = 0 →
    (∀ i, |sign i| = 1) → SmoothPhase S f D → Active S P f D →
    (∀ i, Trace S f D (Y i) (k i) (F i) (a i) (b i)) →
    (∀ i, Transverse P (Y i) (k i) D (F i)) →
    (∀ i, i ≠ m → Even (a i) ∧ Even (b i)) → ¬ (Even (a m) ∧ Even (b m)) →
    0 < R → 0 ≤ H →
    (∀ x ∈ S, ∀ v, g x v v = 1 → R * |D x v| ≤ H) →
    (∀ x ∈ S, P.active (f x) → ∀ u, Representative D x u → bulkCost C u x ≤ W x) →
    (∀ i, BoundaryBound C (Y i) (k i) D (B i)) →
    (∀ i, TangentBound C (Y i) R (G i)) →
    IntegrableOn W S → (∀ i, IntegrableOn (B i) square) →
    (∀ i, IntegrableOn (fun z => H * G i z * areaElement g (Y i) z / R^2) square) →
    (∀ x ∈ S, 0 ≤ W x) → (∀ i, ∀ z ∈ square, 0 ≤ B i z) →
    (∀ i z, 0 ≤ G i z) →
    π^2 * P.width ≤ K * ((∫ x in S, W x) +
      ∑ i, ((∫ z in square, B i z) +
        ∫ z in square, H * G i z * areaElement g (Y i) z / R^2))

end Spin

end StationaryEnds.RiemannianAppendix.Cut
