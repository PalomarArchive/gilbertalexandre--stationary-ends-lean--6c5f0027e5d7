module

public import StationaryEnds.RiemannianAppendix.PointedDisks

/-!
# Gluing the physical chart disks

One realization of the middle annulus in every sufficiently large
physical space carries all of the limit charts at once.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3} {P : PointedGH Φ o S p}

def glueBand : Set ℝ := Icc (1/10) 20

structure Glued (D : Disks P g) where
  U : ℕ → P.Z → E3
  inj : ∀ᶠ n in atTop, InjOn (U n) (P.s ⁻¹' glueBand)
  close : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ z, P.s z ∈ glueBand →
    dist (Φ (U n z)) (P.l n z) / S n < ε
  pointed : ∃ y : ℕ → P.Z, Tendsto y atTop (𝓝 P.z₀) ∧ ∀ᶠ n in atTop, U n (y n) = p n
  chart : ∀ i, Parametrization g S (fun n => U n ∘ D.f i) (D.H i)
  domain : ∀ i, (chart i).K = closedBall 0 4
  bounded : ∀ i, (chart i).bounded
  local_close : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i, ∀ x ∈ closedBall 0 4,
    dist (Φ (U n (D.f i x))) (P.l n (D.f i x)) / S n < ε

theorem Glued.jet {D : Disks P g} (G : Glued D) (hg : ContDiff ℝ ∞ g) (i : Fin D.m) :
    JetLimit (fun n => scaledPullback g (S n) (G.U n ∘ D.f i)) (D.H i) (ball 0 4) := by
  have h := (G.bounded i).jetLimit hg
  rw [G.domain,interior_closedBall _ (by norm_num : (4:ℝ) ≠ 0)] at h
  exact h

end StationaryEnds.RiemannianAppendix.Blowdown
