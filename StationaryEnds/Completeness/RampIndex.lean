module

public import StationaryEnds.Completeness.ScalarBudget
public import StationaryEnds.Completeness.IndexTrace

/-!
# Logarithmic lapse bound on minimizing geodesics

Place the square root on the middle interval and the two linear
ramps on its adjacent intervals. Apply the three-piece second variation,
discard only nonnegative terms, and use weighted Cauchy–Schwarz.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {g : E3 → Bil3} {C : MetricConnection g} {a b s t : ℝ} {q u : ℝ → E3}

variable {L : ℝ → ℝ}

lemma affine_cost_le {f : ℝ → ℝ} {c : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn L (Icc a b))
    (hf : IndexForm.Admissible a b f (fun _ => c)) :
    cost L a b f (fun _ => c) ≤ (b-a) * c ^ 2 := by
  have hd : ContinuousOn f (Icc a b) := fun x hx => (hf.1 x hx).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun x => f x ^ 2 * L x ^ 2) volume a b :=
    ((hd.pow 2).mul (hc.pow 2)).intervalIntegrable_of_Icc hab
  rw [cost, intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul]
  exact sub_le_self _ (intervalIntegral.integral_nonneg hab
    (fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma root_admissible (ha : 0 < a) :
    IndexForm.Admissible a b Real.sqrt (fun x => 1 / (2 * √x)) := by
  refine ⟨fun x hx => Real.hasDerivAt_sqrt (ha.trans_le hx.1).ne',?_⟩
  exact continuousOn_const.div (continuousOn_const.mul continuous_sqrt.continuousOn)
    (fun x hx => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.trans_le hx.1)).ne')

lemma root_cost (ha : 0 < a) (hab : a ≤ b) (hc : ContinuousOn L (Icc a b)) :
    cost L a b Real.sqrt (fun x => 1 / (2 * √x)) = log (b / a) / 4 -
      ∫ x in a..b, x * L x ^ 2 := by
  have hi : IntervalIntegrable (fun x => (1 / (2 * √x)) ^ 2) volume a b :=
    ((root_admissible (b := b) ha).2.pow 2).intervalIntegrable_of_Icc hab
  have hj : IntervalIntegrable (fun x => (√x)^2 * L x ^ 2) volume a b :=
    ((continuous_sqrt.continuousOn.pow 2).mul (hc.pow 2)).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (1 / 4 : ℝ) * Real.log t)
    (by
      rw [uIcc_of_le hab]
      exact fun x hx => middle_energy_antideriv (ha.trans_le hx.1)) hi
  have hk : (∫ x in a..b, (√x)^2 * L x ^ 2) = ∫ x in a..b, x * L x ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    simp only [Real.sq_sqrt (ha.le.trans hx.1)]
  rw [cost,intervalIntegral.integral_sub hi hj,he,hk,log_div (ha.trans_le hab).ne' ha.ne']
  ring

theorem central_energy (h : Physical μ Φ g) (ha : 0 < a) (hab : a ≤ b)
    (hu : C.UnitArc (a/2) (2*b) q u)
    (hmin : dist (Φ (q (2*b))) (Φ (q (a/2))) = 2*b - a/2)
    (hc : ContinuousOn L (Icc (a/2) (2*b)))
    (hr : ∀ x ∈ Icc (a/2) (2*b), 2 * L x ^ 2 ≤ C.ricci (q x) (u x)) :
    (∫ x in a..b, x * L x ^ 2) ≤ log (b / a) / 4 + 3 := by
  have hb := ha.trans_le hab
  have h₀ : a/2 ≤ a := by linarith
  have h₁ : b ≤ 2*b := by linarith
  let f₁ x := (2 / √a) * (x - a/2)
  let f₃ x := (1 / √b) * (2*b - x)
  have hl : IndexForm.Admissible (a/2) a f₁ (fun _ => 2 / √a) := by
    refine ⟨fun x _ => ?_,continuousOn_const⟩
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const (a/2)).const_mul (2 / √a)
  have hr' : IndexForm.Admissible b (2*b) f₃ (fun _ => -1 / √b) := by
    refine ⟨fun x _ => ?_,continuousOn_const⟩
    simpa only [mul_neg_one,neg_div] using ((hasDerivAt_id' x).const_sub (2*b)).const_mul (1 / √b)
  have he₁ : f₁ a = √a := by
    unfold f₁
    have ht := Real.sqrt_pos.mpr ha
    field_simp
    nlinarith [Real.sq_sqrt ha.le]
  have he₃ : √b = f₃ b := by
    unfold f₃
    have ht := Real.sqrt_pos.mpr hb
    field_simp
    nlinarith [Real.sq_sqrt hb.le]
  have hs := traced_index h hmin hu h₀ hab h₁ hc hr hl (root_admissible ha) hr'
    (by simp [f₁]) he₁ he₃ (by simp [f₃])
  have hu₁ := affine_cost_le h₀ (hc.mono (Icc_subset_Icc le_rfl (hab.trans h₁))) hl
  have hu₃ := affine_cost_le h₁ (hc.mono (Icc_subset_Icc (h₀.trans hab) le_rfl)) hr'
  rw [left_ramp_energy ha] at hu₁
  rw [right_ramp_energy hb] at hu₃
  rw [root_cost ha hab (hc.mono (Icc_subset_Icc h₀ h₁))] at hs
  linarith only [hs,hu₁,hu₃]

variable {ℓ : E3 → ℝ}

def alongDerivative (ℓ : E3 → ℝ) (q u : ℝ → E3) (t : ℝ) :=
  fderiv ℝ ℓ (q t) (u t)

lemma along_regular (hu : C.UnitArc a b q u)
    (hl : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ ℓ (q x)) :
    IndexForm.Admissible a b (ℓ ∘ q) (alongDerivative ℓ q u) := by
  constructor
  · exact fun x hx => ((hl x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      (hu.tangent _ hx)
  intro x hx
  have hq := (hu.tangent x hx).continuousAt
  have hv := (hu.motion x hx).continuousAt
  exact ((((hl x hx).continuousAt_fderiv (by simp)).comp hq).clm_apply hv).continuousWithinAt

theorem index_budget (h : Physical μ Φ g) (ha : 0 < a) (hab : a ≤ b)
    (hu : C.UnitArc (a/2) (2*b) q u)
    (hmin : dist (Φ (q (2*b))) (Φ (q (a/2))) = 2*b - a/2)
    (hl : ∀ x ∈ Icc (a/2) (2*b), ContDiffAt ℝ ∞ ℓ (q x))
    (hr : ∀ x ∈ Icc (a/2) (2*b),
      2 * (fderiv ℝ ℓ (q x) (u x)) ^ 2 ≤ C.ricci (q x) (u x)) :
    (ℓ (q b) - ℓ (q a)) ^ 2 ≤ log (b/a) * (log (b/a) / 4 + 3) := by
  have hd := along_regular hu hl
  have he := central_energy h ha hab hu hmin hd.2 hr
  have hi : Icc a b ⊆ Icc (a/2) (2*b) := Icc_subset_Icc (by linarith) (by linarith)
  exact lapse_budget (ℓ := ℓ ∘ q) ha hab (fun x hx => hd.1 x (hi hx)) (hd.2.mono hi) he

theorem log_bound (h : Physical μ Φ g) (ha : 0 < a) (hab : a ≤ b)
    (hu : C.UnitArc (a/2) (2*b) q u)
    (hmin : dist (Φ (q (2*b))) (Φ (q (a/2))) = 2*b - a/2)
    (hl : ∀ x ∈ Icc (a/2) (2*b), ContDiffAt ℝ ∞ ℓ (q x))
    (hr : ∀ x ∈ Icc (a/2) (2*b),
      2 * (fderiv ℝ ℓ (q x) (u x)) ^ 2 ≤ C.ricci (q x) (u x)) :
    |ℓ (q b) - ℓ (q a)| ≤ log (b/a)/2 + 3 :=
  lapse_log_oscillation_bound ha hab (index_budget h ha hab hu hmin hl hr)

end StationaryEnds.Completeness
