module

public import StationaryEnds.RiemannianAppendix.ControlledTurn
public import StationaryEnds.RiemannianAppendix.Truncation

/-!
# Choosing a conformal parametrization with the required orientation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut


namespace Angles

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ} {T : RegularCut o R a D w}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}
variable {P : Side T.core} {μ : Measure X}
variable (A : Angles Φ P) {u : E3 → ℝ} {M : Plane ≃L[ℝ] Plane}

theorem reverse_gram (h : A.FlatGram g u M) :
    A.reverse.FlatGram g u ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans M) := by
  intro z v b
  let U := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  change g ((A.u ∘ U) z) (fderiv ℝ (A.u ∘ U) z v) (fderiv ℝ (A.u ∘ U) z b) = _
  rw [fderiv_comp z (A.regular_u _) (U.differentiable _),U.hasFDerivAt.fderiv]
  exact h (U z) (U v) (U b)

end Angles

namespace Truncation

open FaceAtlas Surface


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)

def Conformal {i : J.Index} (E : Angles Φ (J.side i)) (u : E3 → ℝ) (M : Plane ≃L[ℝ] Plane) :=
  (∀ x ∈ FaceAtlas.face Φ (J.side i), ContDiffAt ℝ 2 u x) ∧
  (∀ x ∈ FaceAtlas.face Φ (J.side i), metricLaplace C ((A.T (J.level i)).pull Φ) u x =
    metricGauss C ((A.T (J.level i)).pull Φ) x) ∧
  E.FlatGram g u M

theorem oriented_conformal (i : J.Index) {E : Angles Φ (J.side i)} {u : E3 → ℝ}
    {M : Plane ≃L[ℝ] Plane} (hh : J.Conformal E u M) :
    ∃ Y : J.Orient i, ∃ L : Plane ≃L[ℝ] Plane, J.Conformal Y.A u L := by
  have he : |J.speed i| = width w / 8 := by
    rw [speed,abs_mul,J.factor,one_mul,abs_of_pos (div_pos (width_pos hw) (by norm_num))]
  have hc : J.speed i ≠ 0 := abs_pos.mp (by rw [he]; linarith [width_pos hw])
  have ht : |J.speed i| * 4 ≤ width w := by linarith [width_pos hw]
  rcases E.sign_constant (J.face i) (J.speed i) hc with hp|hp
  · exact ⟨⟨E,hc,ht,hp⟩,M,hh⟩
  exact ⟨⟨E.reverse,hc,ht,fun x => by rw [E.reverse_det]; exact neg_pos.mpr (hp _)⟩,
    _,hh.1,hh.2.1,E.reverse_gram hh.2.2⟩

end Truncation

end Cut

end StationaryEnds.RiemannianAppendix
