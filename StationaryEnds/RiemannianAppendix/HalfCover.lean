module

public import StationaryEnds.RiemannianAppendix.HalfCharts

/-!
# A common covering radius for the two half-space parametrizations
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology Metric MeasureTheory Blowdown MetricConnection
open scoped ContDiff NNReal

namespace Straighten

variable {r D B : ℝ} {k : ℕ}

namespace Phase

variable (P : Phase k D) {s : ℝ}

theorem half_value (b : Bool) (x : E3) (a t : ℝ) :
    P.half b (a • P.proj x + t • P.v) =
      a • P.proj x - (if b then 0 else t^2) • P.v := by
  have h : P.L (a • P.proj x + t • P.v) = t := by
    rw [map_add,map_smul,map_smul,P.L_proj,P.Lv,smul_zero,zero_add,smul_eq_mul,mul_one]
  unfold half
  conv_lhs => arg 1; rw [proj]
  rw [h,add_sub_cancel_right]

lemma sqrt_control (hD : 1 ≤ D) (hs : 0 < s) (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ s / (4*D^2)) :
    Real.sqrt (t / s) * D ≤ 1/2 := by
  have hp : 0 < D := by linarith
  have h₀ : 0 ≤ t/s := by positivity
  have h₁ : t / s * D^2 ≤ 1/4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith [(le_div_iff₀ (by positivity : 0 < 4*D^2)).mp ht']
  have h₂ : (Real.sqrt (t/s) * D)^2 ≤ (1/2:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt h₀]
    linarith
  nlinarith

theorem half_cover (hk : 2 ≤ k) (hD : 1 ≤ D) (hs : 0 < s) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ (P : Phase k D) (b : Bool), ∀ x ∈ closedBall (0:E3) r,
      P.f x ≤ 0 → (b = true → P.f x = 0) →
      ∃ z ∈ closedBall (0:E3) 1, s • P.half b z = x - P.T x := by
  have hp : 0 < D := by linarith
  let r := min 1 (min (s/2 / (1+D^2)) (s / (4*D^2) / D))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  refine ⟨r,⟨hr,hr'⟩,fun P b x hx hf ht => ?_⟩
  let t := Real.sqrt (-P.f x / s)
  have hn := (P.f_bound hk (closedBall_subset_closedBall hr' hx))
  rw [mem_closedBall,dist_zero_right] at hx
  have h₁ : ‖s⁻¹ • P.proj x‖ ≤ 1/2 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hs.le,inv_mul_le_iff₀ hs,mul_one_div]
    exact (P.proj_bound hk hD x).trans ((mul_comm _ _).le.trans
      ((le_div_iff₀ (by positivity : 0 < 1+D^2)).mp
        ((hx.trans (min_le_right _ _)).trans (min_le_left _ _))))
  have h₂ : ‖t • P.v‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ t by unfold t; positivity)]
    refine (mul_le_mul_of_nonneg_left P.bound (Real.sqrt_nonneg _)).trans
      (sqrt_control hD hs _ (neg_nonneg.mpr hf) ?_)
    rw [abs_of_nonpos hf] at hn
    exact hn.trans ((mul_comm _ _).le.trans ((le_div_iff₀ hp).mp
      ((hx.trans (min_le_right _ _)).trans (min_le_right _ _))))
  refine ⟨s⁻¹ • P.proj x + t • P.v,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [half_value,smul_sub,smul_inv_smul₀ hs.ne',P.decompose,sub_eq_add_neg,
      smul_smul,← neg_smul]
    congr 2
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,t,Real.sq_sqrt
        (div_nonneg (neg_nonneg.mpr hf) hs.le)]
      field_simp
    · simp [ht rfl]

end Phase

end Straighten

end StationaryEnds.RiemannianAppendix.Cut
