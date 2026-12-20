module

public import StationaryEnds.RiemannianAppendix.MetricHessian
public import StationaryEnds.RiemannianAppendix.DistanceSmoothing

/-!
# Smooth distance averages and regular bands

The metric slope in the Sard construction is computed from the
gradient in the ambient metric, rescaled to the current annulus.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Cut

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {o : X} {R a D w : ℝ}
variable {g : E3 → Bil3} {C : MetricConnection g} {Φ : E3 ≃ₜ X}

structure SmoothAverage (C : MetricConnection g) (Φ : E3 ≃ₜ X)
    (A : Smoothing o R a D) : Prop where
  smooth : ∀ x, R ≤ dist x o → dist x o < 2*R →
    ContDiffAt ℝ ∞ (A.f o ∘ Φ) (Φ.symm x)
  grad : ∀ x, R ≤ dist x o → dist x o < 2*R →
    A.q x = R * Real.sqrt (C.gradientSq (A.f o ∘ Φ) (Φ.symm x))

namespace RegularCut

variable (T : RegularCut o R a D w)

def pull (Φ : E3 ≃ₜ X) := T.f o ∘ Φ

def strip (Φ : E3 ≃ₜ X) := {x | |T.pull Φ x - T.t| ≤ w/20}

theorem strip_closed (Φ : E3 ≃ₜ X) : IsClosed (T.strip Φ) :=
  isClosed_le (((T.cont.comp Φ.continuous).sub continuous_const).abs) continuous_const

theorem q_pos (hw : 0 < w) (hD : 0 < D) {x : E3} (hx : x ∈ T.strip Φ) : 0 < T.q (Φ x) := by
  by_contra! hn
  linarith [T.band _ hx,mul_nonpos_of_nonpos_of_nonneg hn hD.le]

variable [BorelSpace X]

theorem strip_annulus (hR : 0 < R) (hw' : w ≤ 1) {x : E3} (hx : x ∈ T.strip Φ) :
    R < dist (Φ x) o ∧ dist (Φ x) o < 2 * R := by
  have ha : |T.f o (Φ x) - T.t| ≤ w/20 := hx
  have h := abs_le.mp (T.close hR o (Φ x))
  rw [abs_le] at ha
  have hl : 1 < dist (Φ x) o / R := by linarith [T.level.1]
  have hu : dist (Φ x) o / R < 2 := by linarith [T.level.2]
  exact ⟨by simpa using (lt_div_iff₀ hR).mp hl,(div_lt_iff₀ hR).mp hu⟩

theorem strip_compact [ProperSpace X] (hR : 0 < R) (hw' : w ≤ 1) (Φ : E3 ≃ₜ X) :
    IsCompact (T.strip Φ) := by
  refine ((isCompact_closedBall o (2*R)).image Φ.symm.continuous).of_isClosed_subset
    (T.strip_closed Φ) ?_
  intro x hx
  exact ⟨Φ x,mem_closedBall.mpr (T.strip_annulus hR hw' hx).2.le,Φ.symm_apply_apply _⟩

end RegularCut

namespace SmoothAverage

variable {T : RegularCut o R a D w}
variable (h : SmoothAverage C Φ T.toSmoothing)

include h

theorem pull_smooth {x : E3} (hl : R ≤ dist (Φ x) o) (hu : dist (Φ x) o < 2 * R) :
    ContDiffAt ℝ ∞ (T.pull Φ) x := by
  simpa [RegularCut.pull] using h.smooth (Φ x) hl hu

variable [BorelSpace X] (hR : 0 < R) (hw' : w ≤ 1)

include hR hw'

theorem band_smooth {x : E3} (hx : x ∈ T.strip Φ) : ContDiffAt ℝ ∞ (T.pull Φ) x :=
  h.pull_smooth (T.strip_annulus hR hw' hx).1.le (T.strip_annulus hR hw' hx).2

theorem band_grad {x : E3} (hx : x ∈ T.strip Φ) :
    T.q (Φ x) = R * Real.sqrt (C.gradientSq (T.pull Φ) x) := by
  have ha := T.strip_annulus hR hw' hx
  simpa [RegularCut.pull] using h.grad (Φ x) ha.1.le ha.2

theorem band_pos (hw : 0 < w) (hD : 0 < D) {x : E3} (hx : x ∈ T.strip Φ) :
    0 < C.gradientSq (T.pull Φ) x := by
  have hp := T.q_pos hw hD hx
  rw [h.band_grad hR hw' hx] at hp
  exact Real.sqrt_pos.mp (pos_of_mul_pos_right hp hR.le)

end SmoothAverage

end Cut

end StationaryEnds.RiemannianAppendix
