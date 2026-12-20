module

public import StationaryEnds.RiemannianAppendix.BlowdownApproximation
public import StationaryEnds.RiemannianAppendix.DiskCoordinates
public import StationaryEnds.RiemannianAppendix.EndpointJacobi

/-!
# The eikonal upper bound on limiting distance functions

A square root is regularized only to differentiate it at its zero.
The loss tends to zero for every lifted unit-speed segment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace Disks

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {o : X}
    {S : ℕ → ℝ} {p : ℕ → E3} {g : E3 → Bil3}
    {P : PointedGH Φ o S p} (D : Disks P g)

private lemma slope_bound {a b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (ha : a^2 ≤ 4 * b * c^2) :
    a / (2 * √(b + d^2)) ≤ c := by
  have hs : 0 < √(b+d^2) := by positivity
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  apply ha.trans
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (c*d)]

variable {H : E3 → Bil3} {T b : ℝ} {η : ℝ → E3} {f : E3 → ℝ}

private lemma regularized (C : MetricConnection H) {t d : ℝ} {v : E3}
    (hv : HasDerivAt η v t) (he : H (η t) v v ≤ b^2)
    (hb : 0 ≤ b) (hd : 0 < d) (hf : DifferentiableAt ℝ f (η t))
    (hs : C.gradientSq f (η t) = 4 * f (η t)) :
    let φ : ℝ → ℝ := fun s => √(f (η s) + d^2)
    HasDerivAt φ (deriv φ t) t ∧ deriv φ t ≤ b := by
  intro φ
  have hn : 0 ≤ f (η t) := by linarith [C.gradientSq_nonneg f (η t)]
  have h₁ : HasDerivAt φ (fderiv ℝ f (η t) v / (2 * √(f (η t) + d^2))) t :=
    ((hf.hasFDerivAt.comp_hasDerivAt t hv).add_const (d^2)).sqrt
      (show f (η t) + d^2 ≠ 0 by positivity)
  rw [h₁.deriv]
  refine ⟨h₁,slope_bound hn hb hd ?_⟩
  have hc := C.cauchy (η t) (C.gradient f (η t)) v
  rw [C.gradient_pair] at hc
  apply hc.trans
  rw [← MetricConnection.gradientSq,hs]
  exact mul_le_mul_of_nonneg_left he (by positivity)

lemma eikonal_estimate (C : MetricConnection H) (hc : ContinuousOn η (Icc 0 T))
    (hT : 0 < T) (hb : 0 ≤ b) (h₀ : f (η 0) = 0)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f (η t) ∧ C.gradientSq f (η t) = 4 * f (η t))
    (hs : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt η v t ∧ H (η t) v v ≤ b^2) :
    √(f (η T)) ≤ b * T := by
  by_contra! h
  let d := (√(f (η T)) - b*T)/2
  have hd : 0 < d := by unfold d; linarith
  let φ : ℝ → ℝ := fun s => √(f (η s) + d^2)
  have hv (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt φ (deriv φ t) t ∧ deriv φ t ≤ b := by
    obtain ⟨v,hv,he⟩ := hs t ht
    obtain ⟨ha,hb'⟩ := hf t (Ioo_subset_Icc_self ht)
    exact regularized C hv he hb hd ha hb'
  have ha : ContinuousOn (fun t => f (η t)) (Icc 0 T) :=
    fun t ht => (hf t ht).1.continuousAt.comp_continuousWithinAt (hc t ht)
  have hφ : ContinuousOn φ (Icc 0 T) := (ha.add continuousOn_const).sqrt
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hT hφ (fun t ht => (hv t ht).1)
  have hh := (hv t ht).2
  rw [ht',sub_zero,div_le_iff₀ hT] at hh
  have hz : φ 0 = d := by simp only [φ,h₀,zero_add,Real.sqrt_sq hd.le]
  have hu : √(f (η T)) ≤ φ T := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  unfold d at hz
  linarith

lemma short_segment {F : E3 → E3} {S c R δ : ℝ} {u w : E3}
    (A : MetricChart g S F R c) (hg : UnitSegments Φ g)
    (hu : u ∈ ball 0 R) (hw : w ∈ ball 0 R) (hne : u ≠ w)
    (hr : δ ≤ R - ‖u‖) (ht : dist (Φ (F u)) (Φ (F w)) / S < c * δ) :
    let T := dist (Φ (F u)) (Φ (F w))
    ∃ η : ℝ → E3, ContinuousOn η (Icc 0 T) ∧ MapsTo η (Icc 0 T) (ball u δ) ∧
      η 0 = u ∧ η T = w ∧ MetricChart.ScaledSpeed (scaledPullback g S F) S η T := by
  intro T
  obtain ⟨η,hc,hk,h₀,h₁,hs⟩ := A.segment hg hu hw hne
    (ht.trans_le (mul_le_mul_of_nonneg_left hr A.coefficient.le))
  refine ⟨η,hc,?_,h₀,h₁,hs⟩
  have hδ : 0 < δ := pos_of_mul_pos_right
    ((div_nonneg dist_nonneg A.scale.le).trans_lt ht) A.coefficient.le
  intro t h
  rcases h.1.eq_or_lt with he | he
  · rw [← he,h₀]
    exact mem_ball_self hδ
  have hm : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl h.2
  have hh : 0 ≤ (c*S)⁻¹ := inv_nonneg.mpr (mul_pos A.coefficient A.scale).le
  have hv := distance_flat (hc.mono hm) he hh (fun s h' => by
    obtain ⟨v,hv,he⟩ := hs s ⟨h'.1,h'.2.trans_le h.2⟩
    exact ⟨v,hv,A.speed_bound (hk (hm (Ioo_subset_Icc_self h'))) he⟩)
  rw [mem_ball,dist_eq_norm,← h₀]
  apply lt_of_le_of_lt (hv.trans (mul_le_mul_of_nonneg_left h.2 hh))
  rw [inv_mul_lt_iff₀ (mul_pos A.coefficient A.scale)]
  unfold T
  linarith [(div_lt_iff₀ A.scale).mp ht]

lemma metric_compare (hS : Tendsto S atTop atTop) (i : Fin D.m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:E3) 4, ∀ v,
      let M := scaledPullback g (S n) (D.F n i) x v v
      let N := Extension.metric (D.H i) x v v
      M ≤ (1+ε)^2 * N ∧ N ≤ (1+ε)^2 * M := by
  let c := D.a / 2
  have hc : 0 < c := half_pos D.pos
  have hh {E : Type} [NormedAddCommGroup E] {f : ℕ → E3 → E} {h : E3 → E}
      (ht : TendstoUniformlyOn f h atTop (D.chart i).K) :=
    Metric.tendstoUniformlyOn_iff.mp ht _ (mul_pos hε (pow_pos hc 2))
  filter_upwards [D.metric_chart hS i,hh (E := Bil3) (D.chart i).metric] with n hm hn x hx v
  have hx' : x ∈ closedBall (0:E3) 8 :=
    closedBall_subset_closedBall (by norm_num : (4:ℝ) ≤ 8) hx
  have he : Extension.metric (D.H i) x = D.H i x := Extension.inside _
    (by rw [mem_closedBall,dist_zero_right] at hx; linarith)
  rw [he]
  have hu : ‖D.H i x - scaledPullback g (S n) (D.F n i) x‖ ≤ ε * c^2 :=
    by rw [← dist_eq_norm]; exact (hn _ (by rwa [D.domain])).le
  have hl : c^2*‖v‖^2 ≤ D.H i x v v := by
    unfold c
    exact (mul_le_mul_of_nonneg_right (by nlinarith : (D.a/2)^2 ≤ (1/2)*D.a^2)
      (sq_nonneg _)).trans (D.elliptic i x hx' v).1
  have ht (a b : ℝ) (h : a ≤ b + ε * c^2 * ‖v‖^2)
      (hl : c^2 * ‖v‖^2 ≤ b) : a ≤ (1+ε)^2 * b := by
    have h₀ : 0 ≤ b := (by positivity : 0 ≤ c^2*‖v‖^2).trans hl
    linarith [mul_le_mul_of_nonneg_left hl hε.le,
      mul_nonneg (show 0 ≤ ε + ε^2 by positivity) h₀]
  exact ⟨ht _ _ (change_metric ((norm_sub_rev _ _).trans_le hu) v)
    hl,ht _ _ (change_metric hu v) (hm.bound x (hm.collar hx) v)⟩

end Disks

end StationaryEnds.RiemannianAppendix.Blowdown
