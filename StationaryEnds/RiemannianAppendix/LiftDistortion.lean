module

public import StationaryEnds.RiemannianAppendix.UniformPairs

/-!
# Metric distortion of normal parametrizations
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown MetricConnection
open scoped ContDiff

namespace Cut.Truncation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Φ : E3 ≃ₜ X} {μ : Measure X} {o : X}
variable {g : E3 → Bil3} {C : MetricConnection g}
variable {a D w L r₀ : ℝ} {n : ℕ} {σ : Averages X}
variable [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
variable {A : MetricSequence C Φ o σ n a D w L} {h : Physical μ Φ g}
variable {hw : 0 < w} {G : ExteriorNormals μ o r₀}
variable (J : Truncation A h hw G)
variable {x y : X} {i : J.Index}
variable (Q : Controls g Φ D L)

open Kernel Straighten

variable {b c ρ M : ℝ}

omit [ProperSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]
  [BorelSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
theorem chart_distortion {p : X} {B R : ℝ} (E : C.Exponential Φ p) (h : Physical μ Φ g)
    (hb : 0 < b) (hR : 0 < R)
    (hd : ∀ z ∈ closedBall (0:E3) 1, ‖scaledPullback g (b*R) (chart E b R) z‖ ≤ B)
    (x y : E3) (hx : x ∈ closedBall (0:E3) 1) (hy : y ∈ closedBall (0:E3) 1) :
    dist (Φ (chart E b R y)) (Φ (chart E b R x)) ≤ Real.sqrt B * (b * R) * dist y x := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : chord x y t ∈ closedBall (0:E3) 1 := by
    rw [show chord x y t = (1-t) • x + t • y from by unfold chord; module]
    exact convex_closedBall (0:E3) 1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hs := chart_smooth E b R
  have hγ (t : ℝ) (_ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 (chart E b R ∘ chord x y) t :=
    ((hs.contDiffAt.of_le (by simp))).comp _ (by unfold chord; fun_prop)
  have h' := h.displacement hγ (C := Real.sqrt B * (b * R) * dist y x) (by
    intro t ht
    have hf := hs.differentiable (by simp) (chord x y t)
    rw [(hf.hasFDerivAt.comp_hasDerivAt t (chord_speed x y t)).deriv,dist_eq_norm]
    exact lift_speed (mul_pos hb hR) (hd _ (hp t ht)) _)
  simpa [chord,add_comm x] using h'

theorem LiftPair.lip (F : J.LiftPair x b c ρ M) (t : Bool) {u v : E3}
    (hu : u ∈ closedBall (0:E3) 3) (hv : v ∈ closedBall (0:E3) 3) :
    dist (F.φ t u) (F.φ t v) ≤ M * dist u v := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall (0:E3) 3).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (F.jets t z hz).smooth.differentiableAt (by simp))
    (fun z hz => ((F.jets t z hz).mono (one_le_two.trans liftOrder_two) le_rfl).deriv.value) hv hu

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
