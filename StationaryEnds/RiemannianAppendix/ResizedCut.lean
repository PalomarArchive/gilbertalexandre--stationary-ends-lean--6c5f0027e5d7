module

public import StationaryEnds.RiemannianAppendix.PieceDefining

/-!
# Uniform control of the signed level in the smaller normal chart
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

def raisedCut (i : J.Index) (E : C.Exponential Φ x) (b : ℝ) :=
  raised E b (decade n J.k) ((A.T (J.level i)).pull Φ)

lemma resized (E : C.Exponential Φ x) (hE :
    (A.T (J.level i)).φ x = Φ ∘ chart E a (decade n (J.level i)))
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hx : x ∈ J.surface i) (hw' : w ≤ 1) {z : E3}
    (hz : z ∈ closedBall (0:E3) 1)
    (hu : Φ (chart E b (decade n J.k) z) ∈ J.narrow i) :
    JetAt liftOrder D (J.raisedCut i E b) z := by
  let R := decade n J.k
  let U := decade n (J.level i)
  have hR : 0 < R := decade_pos _ _
  have hU : 0 < U := decade_pos _ _
  have h₀ := (A.T (J.level i)).strip_annulus hU hw' (J.surface_strip hx)
  rw [Φ.apply_symm_apply] at h₀
  have h₁ := (A.T (J.level i)).smooth x h₀.1.le h₀.2
  rw [hE] at h₁
  let t := b * R / (a * U)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (mul_pos ha hU)).mpr
    (mul_le_mul hba (J.scale_bound i).1 hR.le ha.le)
  let W : E3 →L[ℝ] E3 := t • ContinuousLinearMap.id ℝ E3
  have hW : ‖W‖ ≤ 1 := by simpa [W,norm_smul,abs_of_pos ht] using ht'
  have heq (y : E3) : chart E a U (W y) = chart E b R y := by
      change E.F ((a*U) • t • y) = E.F ((b*R) • y)
      rw [smul_smul,show a*U*t = b*R by unfold t; field_simp]
  have he : J.raisedCut i E b = ((A.T (J.level i)).g o ∘ Φ ∘ chart E a U) ∘ W := by
    funext y
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,heq]
    rfl
  have hz' : W z ∈ closedBall (0:E3) 2 := by
    rw [mem_closedBall,dist_zero_right] at hz ⊢
    exact (W.le_of_opNorm_le hW _).trans (by linarith)
  rw [he]
  apply JetAt.precomp W hW
  refine ⟨?_,fun j hj => h₁.norm j hj _ hz'⟩
  have h₂ := (A.normal (J.level i)).band_smooth hU hw' (J.narrow_strip hu)
  have h₃ : ContDiffAt ℝ ∞ ((A.T (J.level i)).pull Φ) (chart E a U (W z)) := by
    rw [heq]
    exact h₂
  exact ((contDiffAt_const (c := (10:ℝ))).mul
    (h₃.comp _ (chart_smooth E a U).contDiffAt)).sub contDiffAt_const

end Cut.Truncation

end StationaryEnds.RiemannianAppendix
