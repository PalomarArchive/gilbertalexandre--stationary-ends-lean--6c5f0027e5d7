module

public import StationaryEnds.RiemannianAppendix.SmoothTruncation

/-!
# Local inverses with uniform derivative bounds from a small nonlinear remainder
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff NNReal

namespace Straighten

variable {r D B : ℝ} {k : ℕ}

structure Remainder (T : E3 → E3) (k : ℕ) (D : ℝ) : Prop where
  zero : T 0 = 0
  first : fderiv ℝ T 0 = 0
  jets : ∀ x ∈ closedBall (0:E3) 1, JetAt k D T x

namespace Remainder

variable {T : E3 → E3} (A : Remainder T k D)
include A

theorem first_le (hk : 2 ≤ k) {x : E3} (hx : x ∈ closedBall (0:E3) 1) :
    ‖fderiv ℝ T x‖ ≤ D * ‖x‖ := by
  have hj (z) (hz : z ∈ closedBall (0:E3) 1) : JetAt 1 D (fderiv ℝ T) z :=
    ((A.jets z hz).mono hk le_rfl).deriv
  have h := (convex_closedBall (0:E3) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hj z hz).smooth.differentiableAt (by simp))
    (fun z hz => (hj z hz).deriv.value) (mem_closedBall_self zero_le_one) hx
  simpa only [A.first,sub_zero] using h

theorem local_lip (hk : 2 ≤ k) (hD : 1 ≤ D)
    (hr' : 2*r ≤ 1)
    {x y : E3} (hx : x ∈ closedBall (0:E3) (2*r)) (hy : y ∈ closedBall (0:E3) (2*r)) :
    dist (T x) (T y) ≤ D*(2*r) * dist x y := by
  have hn := closedBall_subset_closedBall (x := (0:E3)) hr'
  have hb (z : E3) (hz : z ∈ closedBall (0:E3) (2*r)) : ‖fderiv ℝ T z‖ ≤ D*(2*r) := by
    refine (A.first_le hk (hn hz)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    simpa only [mem_closedBall,dist_zero_right] using hz
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (A.jets z (hn hz)).smooth.differentiableAt (by simp)) hb hy hx

omit A in
theorem uniform_truncation (hk : 2 ≤ k) (hD : 1 ≤ D) :
    ∃ r ∈ Ioc (0:ℝ) (1/2), ∀ T : E3 → E3, Remainder T k D →
      ∃ F : E3 → E3, ContDiff ℝ ∞ F ∧ LipschitzWith (1/2:ℝ≥0) F ∧
        EqOn F T (closedBall 0 r) := by
  obtain ⟨B,hB,⟨S⟩⟩ := unit_truncation
  have hp := zero_lt_one.trans_le hD
  have hb := zero_lt_one.trans_le hB
  let r := min (1/2) (1/(4*D*B))
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2*r ≤ 1 := by linarith [show r ≤ 1/2 from min_le_left _ _]
  let U := S.rescale hr
  refine ⟨r,⟨hr,min_le_left _ _⟩,fun T A => ⟨T ∘ U.F,?_,?_,fun x hx => ?_⟩⟩
  · rw [contDiff_iff_contDiffAt]
    exact fun x => (A.jets _ (closedBall_subset_closedBall hr' (U.range x))).smooth.comp x
      U.smooth.contDiffAt
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (A.local_lip hk hD hr' (U.range x) (U.range y)).trans
      ((mul_le_mul_of_nonneg_left (U.lip x y) (by positivity)).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    norm_num
    have h := (le_div_iff₀ (by positivity : 0 < 4*D*B)).mp
      (show r ≤ 1/(4*D*B) from min_le_right _ _)
    linarith
  · rw [Function.comp_apply,U.fixes hx,id]

end Remainder

end Straighten

end StationaryEnds.RiemannianAppendix.Cut
