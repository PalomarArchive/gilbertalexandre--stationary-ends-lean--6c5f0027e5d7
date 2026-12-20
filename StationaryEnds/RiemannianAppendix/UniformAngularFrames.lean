module

public import StationaryEnds.RiemannianAppendix.ConformalOrient
public import StationaryEnds.RiemannianAppendix.CompactReduction

/-!
# Uniform angular frames for all sufficiently remote cuts
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff
open Blowdown MetricConnection

namespace Cut


open Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}

/-- The conformal coordinates of a face with zero total curvature. -/
def ConformalTori (C : MetricConnection g) (Φ : E3 ≃ₜ X) (μ : Measure X) (o : X) :=
  ∀ {R a D w : ℝ} {T : RegularCut o R a D w} {P : Side T.core},
    MetricFace C Φ μ P → ∀ A : FaceAtlas Φ P,
      (∫ x : FaceAtlas.face Φ P, FaceAtlas.intrinsic T C Φ x.val ∂A.area g) = 0 →
      ∃ (E : Angles Φ P) (u : E3 → ℝ) (M : Plane ≃L[ℝ] Plane),
        (∀ x ∈ FaceAtlas.face Φ P, ContDiffAt ℝ 2 u x) ∧
        (∀ x ∈ FaceAtlas.face Φ P, Surface.metricLaplace C (T.pull Φ) u x =
          Surface.metricGauss C (T.pull Φ) x) ∧ E.FlatGram g u M

theorem ConformalTori.zero (hf : ConformalTori C Φ μ o) : ZeroTori C Φ μ o := by
  intro R a D w T P B A h
  obtain ⟨E,_⟩ := hf B A h
  exact ⟨E⟩

variable [BorelSpace X] [NoncompactSpace X]
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

theorem ConformalTori.far_frames (hf : ConformalTori C Φ μ o) (h : Physical μ Φ g)
    (hr : 0 ≤ r₀) (G : ExteriorNormals μ o r₀)
    (hric : ∀ y, r₀ < dist (Φ y) o → ∀ v, 0 ≤ C.ricci y v)
    (hw : 0 < w) (Q : Controls g Φ D L) (σ : Averages X) (a : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ A : MetricSequence C Φ o σ n a D w L,
      ∀ H : ExteriorNormals μ o r₀, ∀ J : Truncation A h hw H,
        (A.measured h hw H).AllTori J.k J.P →
        ∃ Y : ∀ i, J.Orient i, ∀ i, (Y i).A.ControlledFrame C M := by
  obtain ⟨N,hN⟩ := G.nets hr (half_pos (MetricFace.radius_pos hw Q.L_pos))
  refine ⟨Angles.frameBound D w L N,Angles.frameBound_pos Q.D_pos hw Q.L_pos N,?_⟩
  filter_upwards [far_decade hN,far_decade (eventually_gt_atTop (2*r₀))] with n hn hr' A H J ht
  have h₁ (i : J.Index) : (A.measured h hw H).torus (J.level i) (J.side i) := by
    cases i with
    | none => exact ht.1
    | some W => exact ht.2 W
  have hz (i : J.Index) : ∃ Y : J.Orient i, Y.A.ControlledFrame C (Angles.frameBound D w L N) := by
    obtain ⟨E,u,M,he⟩ := hf (J.face i) (A.A _ _) (integral_zero (J.side i) (h₁ i))
    obtain ⟨Y,M',hu,heq,hg⟩ := J.oriented_conformal i (E := E) (u := u) (M := M) he
    exact ⟨Y,Y.A.controlled (J.face i) Q (A.bounds _) H hric hr (hr' _) (A.A _) (A.closed _)
      (hn _) hu heq hg⟩
  choose Y hY using hz
  exact ⟨Y,hY⟩

end Cut

end StationaryEnds.RiemannianAppendix
