module

public import StationaryEnds.RiemannianAppendix.SurfacePoincare

/-!
# Scale invariant total variation of the potential on any cut face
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

variable [PreconnectedSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts μ]


namespace MetricFace

open Surface GradientFlow FaceAtlas Calibration

variable {L b r₀ : ℝ} {N : ℕ} {u : E3 → ℝ} (B : MetricFace C Φ μ P)
  (Q : Truncation.Controls g Φ D L)
  (hb : T.Bounds C Φ L) (hc : ExteriorNormals μ o r₀)
  (hric : ∀ y, r₀ < dist (Φ y) o → ∀ v, 0 ≤ C.ricci y v)
  (hr₀ : 0 ≤ r₀) (hbig : 2*r₀ < R)

variable [μ.IsOpenPosMeasure] (A : ∀ P : Side T.core, FaceAtlas Φ P)
  (ha : ∀ P, (A P).GaussBonnet C)

include B Q hb A ha

theorem gauss_bound {x : E3} (hx : x ∈ face Φ P) :
    |metricGauss C (T.pull Φ) x| ≤ secBound D w L / R^2 := by
  let Y := B.F.collars B.scale B.regular B.physical hb A ha
  have h := Y.curvature B.regular Q.D_pos Q.L_pos B.scale P (⟨x,hx⟩ : face Φ P)
  change |R^2 * metricGauss C (T.pull Φ) x| ≤ secBound D w L at h
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm] at h
  exact (le_div_iff₀ (pow_pos B.scale 2)).mpr h

include hc hric hr₀ hbig

theorem mean_gradient (hn : AnnularNet o R (radius w L/2) N)
    (hu : ∀ x ∈ face Φ P, ContDiffAt ℝ 2 u x)
    (he : ∀ x ∈ face Φ P, metricLaplace C (T.pull Φ) u x = metricGauss C (T.pull Φ) x) :
    (∫ x : face Φ P, gradNorm C (T.pull Φ) u x.val ∂(A P).area g) ≤
      poincare D w L N * secBound D w L / R * ((A P).area g).real univ := by
  let Y := B.F.collars B.scale B.regular B.physical hb A ha
  exact (A P).energy B hu he (poincare_nonneg Q.D_pos B.regular Q.L_pos N)
    (secBound_pos Q.L_pos D w).le (fun _ => B.gauss_bound Q hb A ha)
    (B.surface_poincare Q hb hc hric hr₀ hbig hn (A P) Y rfl hu)

end MetricFace

end Cut

end StationaryEnds.RiemannianAppendix
