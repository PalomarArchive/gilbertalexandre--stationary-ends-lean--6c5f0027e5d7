module

public import StationaryEnds.RiemannianAppendix.CutTransverse

/-!
# Each face has a normalized defining function with uniform jets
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

variable {b : ℝ}

def phaseBound (b D w : ℝ) := max 1 (max (2 * D) (10 * D / (b * w)))

lemma liftOrder_two : 2 ≤ liftOrder := by
  have := Sard.order_pos (Module.finrank ℝ E3)
  unfold liftOrder
  omega

include Q

theorem near_chart (E : C.Exponential Φ x) (hb : 0 < b) (hbt : b ≤ thickness w L)
    (hx : x ∈ J.surface i) (z) (hz : z ∈ closedBall (0:E3) 1) :
    Φ (chart E b (decade n J.k) z) ∈ J.narrow i := by
  apply J.from_boundary Q.L_pos Q.length hx
  rw [dist_comm]
  have hR := decade_pos n J.k
  refine (chart_distance E h hb hR z).trans ?_
  rw [mem_closedBall,dist_zero_right] at hz
  nlinarith [mul_le_mul_of_nonneg_right hbt hR.le,
    mul_le_mul_of_nonneg_left hz (mul_pos hb hR).le]

theorem phase_exists (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hbt : b ≤ thickness w L)
    (hw' : w ≤ 1) (hx : x ∈ J.surface i) :
    ∃ (E : C.Exponential Φ x) (P : Phase liftOrder (phaseBound b D w)),
      P.f = J.levelChart i E b := by
  have hU := decade_pos n (J.level i)
  have h₀ := (A.T (J.level i)).strip_annulus hU hw' (J.surface_strip hx)
  rw [Φ.apply_symm_apply] at h₀
  obtain ⟨E,hE⟩ := (A.normal (J.level i)).lift x h₀.1.le h₀.2
  have hj := J.levelChart_jets E hE ha hb hba hx hw' (J.near_chart Q E hb hbt hx)
  obtain ⟨v,hv,hv'⟩ := J.transverse E hb Q.D_pos hx hw'
  refine ⟨E,⟨J.levelChart i E b,v,?_,fun z hz => ?_,hv,
    hv'.trans (le_max_of_le_right (le_max_right _ _))⟩,rfl⟩
  · simp only [levelChart,Function.comp_apply,chart_zero,J.defining_zero hx]
  · exact (hj z hz).mono le_rfl (le_max_of_le_right (le_max_left _ _))

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
