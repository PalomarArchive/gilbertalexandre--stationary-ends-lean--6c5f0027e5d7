module

public import StationaryEnds.Completeness.LapseDecay

/-!
# Sharp logarithmic lapse growth

Combine the traced index estimate before the midpoint with the
Bochner derivative bound on the remaining half. The resulting
coefficient one half controls both signs of the logarithm.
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


variable {ℓ : E3 → ℝ} {o : X} {x : E3} {R M p : ℝ}

theorem unit_reaches [ProperSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (C : MetricConnection g) (hb : 0 < b) (hd : dist (Φ x) o = b) :
    ∃ q u : ℝ → E3, C.UnitArc 0 b q u ∧ Φ (q 0) = o ∧ q b = x := by
  obtain ⟨A⟩ := Exponential.nonempty h C o
  obtain ⟨v,hv,hn⟩ := A.reaches h ha (Φ x)
  have h₀ : b = ‖v‖ := hd.symm.trans hn
  obtain ⟨hu,he⟩ := RadialMap.unit_vector (h₀ ▸ hb : 0 < ‖v‖)
  refine ⟨_,_,A.unit_arc hu 0 b,?_,?_⟩
  · simpa only [Exponential.ray,zero_smul] using A.base
  · simp only [Exponential.ray,h₀,he]
    exact Φ.injective hv

theorem ExteriorBound.growth [ProperSpace X] (he : ExteriorBound C Φ o ℓ R)
    (h : Physical μ Φ g) (ha : LengthApprox Φ g) (hr : 1 ≤ R)
    (hm : ∀ z, dist (Φ z) o ≤ 4 * R → |ℓ z| ≤ M) (hb : 2*R ≤ b)
    (hd : dist (Φ x) o = 2*b) : |ℓ x| ≤ M + 18 + log (1 + dist (Φ x) o) / 2 := by
  obtain ⟨q,u,hu,hq,hx⟩ := unit_reaches h ha C (by linarith : 0 < 2*b) hd
  have hd' : dist (Φ (q (2*b))) (Φ (q 0)) = 2*b-0 := by rw [hx,hq,hd,sub_zero]
  have hdq (t : ℝ) (ht : t ∈ Icc (0:ℝ) (2*b)) : dist (Φ (q t)) o = t := by
    simpa only [hq,sub_zero] using minimizing_subarc h hu hd' le_rfl ht.1 ht.2
  have hbr : 0 < b := by linarith
  have hl := he.final_half hbr (by linarith) (unit_subarc hu hbr.le le_rfl)
    (fun t ht => hdq t ⟨hbr.le.trans ht.1,ht.2⟩)
  rw [hx] at hl
  have hi (t : ℝ) (ht : t ∈ Icc (2*R/2) (2*b)) : R ≤ dist (Φ (q t)) o := by
    rw [hdq t ⟨by linarith [ht.1],ht.2⟩]
    linarith [ht.1]
  have hi' : 0 ≤ 2*R/2 := by linarith
  have hc := log_bound (ℓ := ℓ) h (by linarith) hb (unit_subarc hu hi' le_rfl)
    (minimizing_subarc h hu hd' hi' (by linarith) le_rfl)
    (fun t ht => (he _ (hi t ht)).1)
    (fun t ht => (he _ (hi t ht)).2.1 _)
  have hh := hm (q (2*R)) (by rw [hdq _ ⟨by linarith,by linarith⟩]; linarith)
  have hn : log (b / (2*R)) ≤ log (1 + dist (Φ x) o) := by
    rw [hd]
    have : 0 < R := by linarith
    apply Real.log_le_log (by positivity)
    exact (div_le_self hbr.le (by linarith : 1 ≤ 2*R)).trans (by linarith)
  rw [abs_le] at hl hc hh ⊢
  constructor <;> linarith

def Growth (Φ : E3 ≃ₜ X) (o : X) (ℓ : E3 → ℝ) (M : ℝ) : Prop :=
  ∀ x : E3, |ℓ x| ≤ M + log (1 + dist (Φ x) o) / 2

theorem log_growth [ProperSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (o : X) (hc : Continuous ℓ) (hl : LapseBound C ℓ) (he : EnergyBound C ℓ) :
    ∃ M, Growth Φ o ℓ M := by
  obtain ⟨R,hr,hb⟩ := exterior_bound h ha o hl he
  have hk := (isCompact_closedBall o (4*R)).image Φ.symm.continuous
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  have hm (z : E3) (hz : dist (Φ z) o ≤ 4 * R) : |ℓ z| ≤ M := by
    simpa only [Real.norm_eq_abs,Φ.symm_apply_apply] using
      hM _ (mem_image_of_mem Φ.symm (mem_closedBall.mpr hz))
  refine ⟨M+18,fun x => ?_⟩
  by_cases hx : dist (Φ x) o ≤ 4 * R
  · have hn := Real.log_nonneg (le_add_of_nonneg_right (a := (1:ℝ))
      (dist_nonneg (x := Φ x) (y := o)))
    linarith [hm x hx]
  exact hb.growth h ha hr hm (b := dist (Φ x) o/2) (by linarith) (by ring)

omit [MeasurableSpace X] in
lemma Growth.exp_upper (hg : Growth Φ o ℓ M) (hp : |p| ≤ 2) (x : E3) :
    exp (p * ℓ x) ≤ exp (2*M) * (1+dist (Φ x) o) := by
  have hd : 0 < 1 + dist (Φ x) o := by positivity
  have hi := mul_le_mul_of_nonneg_right hp (abs_nonneg (ℓ x))
  have ht : p * ℓ x ≤ 2*M + log (1 + dist (Φ x) o) := by
    rw [← abs_mul] at hi
    linarith [le_trans (le_abs_self _) hi,hg x]
  simpa only [Real.exp_add,Real.exp_log hd] using Real.exp_le_exp.mpr ht

omit [MeasurableSpace X] in
lemma Growth.exp_lower (hg : Growth Φ o ℓ M) (hp : |p| ≤ 2) (x : E3) :
    exp (-(2*M)) / (1 + dist (Φ x) o) ≤ exp (-p * ℓ x) := by
  rw [neg_mul,Real.exp_neg,Real.exp_neg,div_eq_mul_inv,← mul_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) (hg.exp_upper hp x)

end StationaryEnds.Completeness
