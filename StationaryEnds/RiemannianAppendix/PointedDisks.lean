module

public import StationaryEnds.RiemannianAppendix.PointedGH
public import StationaryEnds.RiemannianAppendix.BlowdownJetLimit
public import StationaryEnds.RiemannianAppendix.BlowdownLift

/-!
# Simultaneously converging chart disks on a pointed annular limit

The disks are defined on a fixed Euclidean ball. Their images cover
a neighborhood of the middle annulus, and physical chart pullbacks
converge with every derivative on the interior.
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
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}

def diskBand : Set ℝ := Icc (1/15) 25

structure Disks (P : PointedGH Φ o S p) (g : E3 → Bil3) where
  a : ℝ
  pos : 0 < a
  small : a ≤ 1/1000
  m : ℕ
  z : Fin m → P.Z
  adjacent : ∀ i, P.s (z i) ∈ diskBand
  cover : ∀ y, P.s y ∈ diskBand → ∃ i, dist y (z i) < a
  f : Fin m → E3 → P.Z
  center : ∀ i, f i 0 = z i
  lower : ∀ i, ∀ x ∈ closedBall 0 8, ∀ y ∈ closedBall 0 8,
    (a/2)*dist x y ≤ dist (f i x) (f i y)
  upper : ∀ i, ∀ x ∈ closedBall 0 8, ∀ y ∈ closedBall 0 8,
    dist (f i x) (f i y) ≤ (2*a)*dist x y
  onto : ∀ i, ball (z i) (4*a) ⊆ f i '' closedBall 0 8
  F : ℕ → Fin m → E3 → E3
  mark : ∀ᶠ n in atTop, ∀ i, Φ (F n i 0) = P.l n (z i)
  close : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i, ∀ x ∈ closedBall 0 8,
    dist (Φ (F n i x)) (P.l n (f i x)) / S n < ε
  H : Fin m → E3 → Bil3
  chart : ∀ i, Parametrization g S (fun n => F n i) (H i)
  domain : ∀ i, (chart i).K = closedBall 0 8
  bounded : ∀ i, (chart i).bounded
  elliptic : ∀ i, ∀ x ∈ closedBall 0 8, ∀ v,
    (1/2)*a^2*‖v‖^2 ≤ H i x v v ∧ H i x v v ≤ 2*a^2*‖v‖^2

namespace Disks

variable {P : PointedGH Φ o S p} (D : Disks P g)

theorem jet (hg : ContDiff ℝ ∞ g) (i : Fin D.m) :
    JetLimit (fun n => scaledPullback g (S n) (D.F n i)) (D.H i) (ball 0 8) := by
  have h := (D.bounded i).jetLimit hg
  rw [D.domain,interior_closedBall _ (by norm_num : (8:ℝ) ≠ 0)] at h
  exact h

theorem smooth (hg : ContDiff ℝ ∞ g) (i : Fin D.m) :
    ContDiffOn ℝ ∞ (D.H i) (ball 0 8) := (D.jet hg i).smooth

theorem positive (i : Fin D.m) {x : E3} (hx : x ∈ closedBall 0 8)
    (v : E3) (hv : v ≠ 0) : 0 < D.H i x v v := by
  have hp := D.pos
  have hn := norm_pos_iff.mpr hv
  exact lt_of_lt_of_le (by positivity) (D.elliptic i x hx v).1

theorem inj (i : Fin D.m) : InjOn (D.f i) (closedBall 0 8) := by
  intro x hx y hy h
  have he := D.lower i x hx y hy
  rw [h,dist_self] at he
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right he (by linarith [D.pos]))
    dist_nonneg)

theorem continuous (i : Fin D.m) : ContinuousOn (D.f i) (closedBall 0 8) := by
  apply LipschitzOnWith.continuousOn (K:=⟨2*D.a,by linarith [D.pos]⟩)
  exact LipschitzOnWith.of_dist_le_mul (D.upper i)

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
