module

public import StationaryEnds.RiemannianAppendix.PartitionBounds

/-!
# The torus restriction bound from the metric speed
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric Real
open scoped ContDiff

variable {P : Type} [MetricSpace P] {n N : ℕ} {δ M : ℝ}

def SpeedBound (φ : Plane → P) (z v : Plane) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ᶠ t : ℝ in 𝓝 0, dist (φ (z + t • v)) (φ z) ≤ a * ‖t‖

/-- A pair of orthogonalized parameter directions whose product of
speeds is bounded by the area element in the rescaled metric. -/
def TorusParameter.SpeedArea (T : TorusParameter P) (C : ℝ) : Prop :=
  ∀ z ∈ square, ∃ a b c : ℝ, SpeedBound T.φ z (1,0) a ∧
    SpeedBound T.φ z (((0,1):Plane) - c • ((1,0):Plane)) b ∧ a*b ≤ C * T.density z

lemma SpeedBound.derivative {φ : Plane → P} {z v : Plane} {a : ℝ}
    (h : SpeedBound φ z v a) {u : P → ℝ} (hm : 0 ≤ M)
    (hl : ∀ p q, dist (u p) (u q) ≤ M * dist p q)
    (hd : DifferentiableAt ℝ (u ∘ φ) z) :
    |fderiv ℝ (u ∘ φ) z v| ≤ M * a := by
  have hc : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hf : HasDerivAt (fun t : ℝ => u (φ (z + t • v))) (fderiv ℝ (u ∘ φ) z v) 0 := by
    have h₁ : HasFDerivAt (u ∘ φ) (fderiv ℝ (u ∘ φ) z) (z+(0:ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact h₁.comp_hasDerivAt 0 hc
  rw [← Real.norm_eq_abs]
  apply hf.le_of_lip' (mul_nonneg hm h.1)
  filter_upwards [h.2] with t ht
  rw [zero_smul,add_zero,sub_zero,← dist_eq_norm,mul_assoc]
  exact (hl _ _).trans (mul_le_mul_of_nonneg_left ht hm)

namespace NetPartition

theorem tangential_of_speed {U : NetPartition P n δ} {T : TorusParameter P} {C : ℝ}
    (h : T.SpeedArea C) (hm : 0 ≤ M)
    (hl : ∀ i p q, dist (U.ψ i p) (U.ψ i q) ≤ M * dist p q)
    (hs : ∀ i, ContDiff ℝ 2 (U.ψ i ∘ T.φ)) : U.Tangential T (2*M^2*C) := by
  refine ⟨hs,?_⟩
  intro i j z hz
  obtain ⟨a,b,c,hv,hw,hA⟩ := h z hz
  let v : Plane := (1,0)
  let w : Plane := (0,1) - c • v
  let F (l : Fin n) := fderiv ℝ (U.ψ l ∘ T.φ) z
  have hv' (l : Fin n) : |F l v| ≤ M * a :=
    hv.derivative hm (hl l) ((hs l).differentiable (by norm_num) z)
  have hw' (l : Fin n) : |F l w| ≤ M * b :=
    hw.derivative hm (hl l) ((hs l).differentiable (by norm_num) z)
  have he : wedge (U.ψ i ∘ T.φ) (U.ψ j ∘ T.φ) z = F i v * F j w - F i w * F j v := by
    simp only [wedge,F,v,w,map_sub,map_smul,smul_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ |F i v * F j w| + |F i w * F j v| := abs_sub _ _
    _ ≤ M*a*(M*b) + M*b*(M*a) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hv' _) (hw' _) (abs_nonneg _) (mul_nonneg hm hv.1))
        (mul_le_mul (hw' _) (hv' _) (abs_nonneg _) (mul_nonneg hm hw.1))
    _ = 2*M^2*(a*b) := by ring
    _ ≤ _ := by rw [mul_assoc (2*M^2)]; exact mul_le_mul_of_nonneg_left hA (by positivity)

end NetPartition

end StationaryEnds.RiemannianAppendix.Cut
