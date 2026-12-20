module

public import StationaryEnds.Completeness.BochnerBall
public import StationaryEnds.Completeness.ConformalCompleteness

/-!
# Decay and bounded oscillation on the last half of a minimizing ray

The energy maximum estimate controls a derivative of the logarithm
of the lapse along every unit vector outside a fixed ball.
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


variable {ℓ e : E3 → ℝ} {o : X} {x v : E3}

def EnergyBound (C : MetricConnection g) (ℓ : E3 → ℝ) : Prop :=
  ∃ e : E3 → ℝ, ∀ᶠ x in cocompact E3, ContDiffAt ℝ ∞ e x ∧
    2 / 3 * e x ^ 2 ≤ C.laplace e x ∧ C.gradientSq ℓ x ≤ e x

lemma unit_bound (C : MetricConnection g) (ℓ : E3 → ℝ) (hv : g x v v = 1) :
    (fderiv ℝ ℓ x v)^2 ≤ C.gradientSq ℓ x := by
  have hi := nonneg (C := C) x (C.gradient ℓ x - (fderiv ℝ ℓ x v) • v)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hv,C.gradient_pair,
    C.symm x v (C.gradient ℓ x)] at hi
  unfold gradientSq
  linarith only [hi,C.gradient_pair ℓ x (C.gradient ℓ x)]

omit [MeasurableSpace X] in
lemma far_from (Φ : E3 ≃ₜ X) (o : X) {P : E3 → Prop} (h : ∀ᶠ z in cocompact E3, P z) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z, R ≤ dist (Φ z) o → P z := by
  obtain ⟨K,hk,hi⟩ := mem_cocompact.mp h
  obtain ⟨r,hr⟩ := (hk.image Φ.continuous).isBounded.subset_closedBall o
  refine ⟨max 1 (r+1),le_max_left _ _,fun z hz => hi (show z ∉ K from ?_)⟩
  intro hzk
  have hh := mem_closedBall.mp (hr (mem_image_of_mem Φ hzk))
  linarith [le_max_right (1:ℝ) (r+1)]

def ExteriorBound (C : MetricConnection g) (Φ : E3 ≃ₜ X) (o : X) (ℓ : E3 → ℝ) (R : ℝ) : Prop :=
  ∀ z, R ≤ dist (Φ z) o → ContDiffAt ℝ ∞ ℓ z ∧
    (∀ v : E3, 2 * (fderiv ℝ ℓ z v)^2 ≤ C.ricci z v) ∧
    dist (Φ z) o ^ 2 * C.gradientSq ℓ z ≤ 216

theorem exterior_bound [ProperSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g)
    (o : X) (hl : LapseBound C ℓ) (he : EnergyBound C ℓ) :
    ∃ R, 1 ≤ R ∧ ExteriorBound C Φ o ℓ R := by
  obtain ⟨e,he⟩ := he
  obtain ⟨R,hp,hr⟩ := far_from Φ o (hl.and he)
  refine ⟨2*R,by linarith,fun z hz => ?_⟩
  have hlz := hr z (by linarith)
  refine ⟨hlz.1.1,hlz.1.2,?_⟩
  have hi (y : E3) (hy : dist (Φ y) (Φ z) ≤ dist (Φ z) o / 2) :
      R ≤ dist (Φ y) o := by
    linarith [dist_triangle (Φ z) (Φ y) o,dist_comm (Φ z) (Φ y)]
  have hb := bochner_ball (e := e) h ha C z
    (by linarith : 0 < dist (Φ z) o / 2)
    (fun y hy => (hr y (hi y hy)).2.1)
    (fun y hy => (hr y (hi y hy)).2.2.1)
    (fun y hy v => le_trans (by positivity) ((hr y (hi y hy)).1.2 v))
  exact (mul_le_mul_of_nonneg_left hlz.2.2.2 (sq_nonneg _)).trans (by linarith)

variable {R : ℝ}

omit [MeasurableSpace X] in
lemma ExteriorBound.unit (he : ExteriorBound C Φ o ℓ R) (hz : R ≤ dist (Φ x) o)
    (hv : g x v v = 1) : dist (Φ x) o * |fderiv ℝ ℓ x v| ≤ 15 := by
  have hs := (mul_le_mul_of_nonneg_left (unit_bound C ℓ hv)
    (sq_nonneg _)).trans (he x hz).2.2
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_abs]
  linarith

omit [MeasurableSpace X] in
lemma ExteriorBound.final_half (he : ExteriorBound C Φ o ℓ R) (hb : 0 < b) (hr : R ≤ b)
    (hu : C.UnitArc b (2*b) q u) (hd : ∀ t ∈ Icc b (2*b), dist (Φ (q t)) o = t) :
    |ℓ (q (2*b)) - ℓ (q b)| ≤ 15 := by
  have hi (t : ℝ) (ht : t ∈ Icc b (2*b)) : R ≤ dist (Φ (q t)) o :=
    (hr.trans ht.1).trans_eq (hd t ht).symm
  have ha := along_regular (ℓ := ℓ) hu (fun t ht => (he _ (hi t ht)).1)
  have hf (t : ℝ) (ht : t ∈ Ico b (2*b)) : ‖alongDerivative ℓ q u t‖ ≤ 15 / b := by
    have ht' := Ico_subset_Icc_self ht
    have hh := he.unit (hi t ht') (hu.unit t ht')
    rw [hd t ht'] at hh
    rw [Real.norm_eq_abs,le_div_iff₀ hb,mul_comm]
    exact (mul_le_mul_of_nonneg_right ht.1 (abs_nonneg _)).trans hh
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (ha.1 t ht).hasDerivWithinAt) hf (2*b) (right_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs,show 2*b-b = b by ring,div_mul_cancel₀ _ hb.ne'] at hh
  exact hh

end StationaryEnds.Completeness
