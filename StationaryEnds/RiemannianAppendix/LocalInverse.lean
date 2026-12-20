module

public import StationaryEnds.RiemannianAppendix.LocalContraction

/-!
# A uniformly controlled inverse on a smaller concentric ball
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff NNReal

namespace Straighten

variable {r D B : ℝ} {k : ℕ}

structure LocalInverse (T : E3 → E3) (r : ℝ) (k : ℕ) (D : ℝ) where
  G : E3 → E3
  origin : G 0 = 0
  lip : ∀ x y, dist (G x) (G y) ≤ 2 * dist x y
  left : ∀ x ∈ closedBall (0:E3) r, G (x - T x) = x
  right : ∀ x ∈ closedBall (0:E3) r, G x - T (G x) = x
  jets : ∀ x ∈ closedBall (0:E3) r, JetAt k D G x

theorem uniform_inverse (hk : 2 ≤ k) (hD : 1 ≤ D) :
    ∃ r ∈ Ioc (0:ℝ) (1/2), ∃ B : ℝ, 1 ≤ B ∧
      ∀ T : E3 → E3, Remainder T k D → Nonempty (LocalInverse T r k B) := by
  obtain ⟨r,⟨hr,hr'⟩,ht⟩ := Remainder.uniform_truncation hk hD
  obtain ⟨A,hA,ha⟩ := JetAt.compact (isCompact_closedBall (0:E3) 1)
    (f := id) (fun _ _ => contDiffAt_id) k
  let M := max A D
  have hm : 1 ≤ M := hA.trans (le_max_left _ _)
  refine ⟨r/4,⟨by positivity,by linarith⟩, JetAt.solutionBound M k,
    JetAt.solutionBound_ge_one _ _,fun T H => ?_⟩
  obtain ⟨F,hF,hl,he⟩ := ht T H
  obtain ⟨G,hG,hg⟩ := Evolutions.exists_smooth_resolvent hF ⟨by norm_num,hl⟩
  have hi : Function.Injective (fun x => x - F x) := by
    intro x y e
    have eq : x-y = F x-F y := by
      change x-F x = y-F y at e
      calc
        _ = (x-F x) - y + F x := by abel
        _ = _ := by rw [e]; abel
    apply dist_eq_zero.mp
    have hh := hl.dist_le_mul x y
    rw [dist_eq_norm,← eq,← dist_eq_norm] at hh
    norm_num at hh
    linarith [dist_nonneg (x:=x) (y:=y)]
  have inv (x) : G x - F (G x) = x := sub_eq_iff_eq_add.mpr (hg _).symm
  have h₀ : G 0 = 0 := by
    apply hi
    dsimp only
    rw [inv,he (mem_closedBall_self hr.le),H.zero,sub_zero]
  have h₁ (x y : E3) : dist (G x) (G y) ≤ 2 * dist x y := by
    have hh := hl.dist_le_mul (G x) (G y)
    norm_num at hh
    have hu : dist (G x) (G y) ≤ dist x y + dist (F (G x)) (F (G y)) := by
      have hp := dist_add_add_le x (F (G x)) y (F (G y))
      rw [hg,hg] at hp
      exact hp
    linarith
  have h₂ {x : E3} (hx : x ∈ closedBall (0:E3) (r/4)) : G x ∈ ball (0:E3) r := by
    have hu := h₁ x 0
    rw [h₀] at hu
    rw [mem_closedBall] at hx
    rw [mem_ball]
    linarith
  refine ⟨G,h₀,h₁,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · apply hi
    dsimp only
    rw [inv,he (closedBall_subset_closedBall (by linarith : r/4 ≤ r) hx)]
  · rw [← he (ball_subset_closedBall (h₂ hx)),inv]
  · have hf : JetAt k D F (G x) := by
      have hv := h₂ hx
      apply (H.jets _ (closedBall_subset_closedBall (by linarith : r ≤ 1)
        (ball_subset_closedBall hv))).congr
      filter_upwards [isOpen_ball.mem_nhds hv] with z hz
      exact he (ball_subset_closedBall hz)
    have hsmall : ‖fderiv ℝ F (G x)‖ ≤ 1/2 := by
      simpa using norm_fderiv_le_of_lipschitz (x₀ := G x) ℝ hl
    exact JetAt.of_resolvent hm contDiff_id hF hG (fun x => (hg x).symm) hsmall
      ((ha _ (closedBall_subset_closedBall (by linarith : r/4 ≤ 1) hx)).mono le_rfl
        (le_max_left _ _)) (hf.mono le_rfl (le_max_right _ _))

end Straighten

end StationaryEnds.RiemannianAppendix.Cut
