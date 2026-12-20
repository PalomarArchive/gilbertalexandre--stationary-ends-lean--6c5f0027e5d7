module

public import StationaryEnds.Completeness.VacuumCompleteness
public import StationaryEnds.VacuumEnd.ExteriorLength

/-!
# Compatibility with the intrinsic distance on a closed exterior

In a filled Cartesian chart, the intrinsic escaping-curve test agrees
with divergence of the exterior distance used for the ADM statements.
Reparametrize a finite escaping minimizer by a cosine so that its
truncations give globally continuously differentiable connectors.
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


open Completion.Coupled.Ernst
open scoped ENNReal Matrix

variable {R : ℝ}

lemma chart_continuous (hg : Continuous g) (R : ℝ) (i j : Fin 3) :
    ContinuousOn (fun z => chartMetric g z i j) {z | R ≤ ‖z‖} :=
  ((hg.clm_apply continuous_const).clm_apply continuous_const).continuousOn

lemma chart_eval (g : E3 → Bil3) (x u w : E3) :
    u.ofLp ⬝ᵥ (chartMetric g x *ᵥ w.ofLp) = g x u w := by
  have he (z : E3) : axes.equivFun.symm z.ofLp = z := by
    apply axes.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    exact funext (fun i => (axes_repr z i).symm)
  rw [chart_gram,← gram_eval,he,he]

lemma chart_speed (g : E3 → Bil3) (q : ℝ → E3) :
    ADM.speed (chartMetric g) q = speed g q (deriv q) := by
  funext t
  rw [ADM.speed,speed,chart_eval]

lemma intrinsic_le_exterior (hg : Continuous g) (x y : E3) :
    intrinsic g x y ≤ ADM.exteriorDistance (chartMetric g) R x y := by
  refine le_iInf₂ fun c hc => ?_
  rw [hc.length_eq (chart_continuous hg R),chart_speed]
  have hd : IndexForm.Admissible 0 1 c (deriv c) :=
    ⟨fun t _ => (hc.1.differentiable one_ne_zero t).hasDerivAt,
      (hc.1.continuous_deriv le_rfl).continuousOn⟩
  have hh := intrinsic_le zero_le_one hd (speed_integrable hg zero_le_one hd)
  rwa [hc.2.1,hc.2.2.1] at hh

theorem exterior_of_proper [ProperSpace X] (h : Physical μ Φ g) (ha : LengthApprox Φ g) :
    ADM.CompleteTowardInfinity (chartMetric g) := by
  refine ⟨1,zero_lt_one,fun x hx =>
    ⟨fun _ hy => ADM.exterior_distance_finite zero_lt_one
      (chart_continuous h.smooth.continuous 1) hx hy,?_⟩⟩
  rw [Completion.infinity_eq_cocompact]
  have ht := (tendsto_dist_right_cocompact_atTop (Φ x)).comp
    Φ.isClosedEmbedding.tendsto_cocompact
  refine tendsto_nhds_top_mono' (ENNReal.tendsto_ofReal_atTop.comp ht) fun y => ?_
  have hi := intrinsic_le_exterior (R := 1) h.smooth.continuous x y
  rwa [intrinsic_eq_dist h ha,dist_comm] at hi

def swing (a b t : ℝ) := (a + b + (b-a)*Real.cos (t*Real.pi))/2

def swingRate (a b t : ℝ) := (b-a) * (-Real.sin (t*Real.pi) * Real.pi) / 2

lemma swing_deriv (a b t : ℝ) : HasDerivAt (swing a b) (swingRate a b t) t := by
  have hd := ((hasDerivAt_id' t).mul_const Real.pi).cos
  unfold swing
  simpa [swingRate] using ((hd.const_mul (b-a)).const_add (a+b)).div_const 2

lemma swing_range (hab : a ≤ b) (t : ℝ) : swing a b t ∈ Icc a b := by
  unfold swing
  have hh := Real.abs_cos_le_one (t*Real.pi)
  rw [abs_le] at hh
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hh.2),
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hh.1)]

lemma swing_smooth (hab : a ≤ b) (hq : IndexForm.Admissible a b q u) :
    ContDiff ℝ 1 (q ∘ swing a b) ∧
      ∀ t, deriv (q ∘ swing a b) t = swingRate a b t • u (swing a b t) := by
  have hd (t : ℝ) := (hq.1 _ (swing_range hab t)).scomp t (swing_deriv a b t)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,?_⟩,
    fun t => (hd t).deriv⟩
  rw [show deriv (q ∘ swing a b) = _ from funext (fun t => (hd t).deriv)]
  have ha : Continuous (swingRate a b) := by unfold swingRate; fun_prop
  exact ha.smul (hq.2.comp_continuous (continuous_iff_continuousAt.mpr
    (fun t => (swing_deriv a b t).continuousAt)) (swing_range hab))

lemma swing_speed (ha : 0 < a) (hab : a ≤ b) (hu : C.UnitArc a b q u) (t : ℝ) :
    ADM.speed (chartMetric g) (q ∘ swing a b) t ≤ b * Real.pi := by
  rw [chart_speed,speed,(swing_smooth hab hu.admissible).2]
  simp only [Function.comp_apply,map_smul,smul_apply,smul_eq_mul,
    hu.unit _ (swing_range hab t),mul_one,← sq,Real.sqrt_sq_eq_abs]
  unfold swingRate
  rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos Real.pi_pos,
    abs_of_nonneg (sub_nonneg.mpr hab),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (t*Real.pi)) Real.pi_pos.le
  have hi := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hab)
  nlinarith only [hi,mul_pos ha Real.pi_pos,mul_pos (ha.trans_le hab) Real.pi_pos]

theorem exterior_segment (ha : 0 < a) (hab : a ≤ b) (hu : C.UnitArc a b q u)
    (hr : ∀ t ∈ Icc a b, R ≤ ‖q t‖) :
    ADM.exteriorDistance (chartMetric g) R (q b) (q a) ≤ ENNReal.ofReal (b * Real.pi) := by
  have hc : ADM.ExteriorPath R (q b) (q a) (q ∘ swing a b) := by
    refine ⟨(swing_smooth hab hu.admissible).1,?_,?_,fun t _ => hr _ (swing_range hab t)⟩
    · simp only [Function.comp_apply,show swing a b 0 = b by simp [swing]; ring]
    simp only [Function.comp_apply,show swing a b 1 = a by simp [swing]]
  refine le_trans (iInf₂_le _ hc) ?_
  have hd := chart_continuous C.smooth.continuous R
  rw [hc.length_eq hd]
  refine ENNReal.ofReal_le_ofReal ?_
  have hi := intervalIntegral.integral_mono_on zero_le_one (hc.integrable hd)
    intervalIntegrable_const (fun t _ => swing_speed ha hab hu t)
  simpa using hi

omit [MeasurableSpace X] in
theorem Terminal.exterior_incomplete (H : Terminal C Φ q u b) :
    ¬ ADM.CompleteTowardInfinity (chartMetric g) := by
  rintro ⟨R,_,hr⟩
  have ht : Tendsto q (𝓝[>] 0) ADM.infinity := by
    rw [Completion.infinity_eq_cocompact]
    exact H.escapes
  obtain ⟨d,hd,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT H.positive)).and
      (ht.eventually (ADM.eventually_gt R)))
  have h₀ := hs (right_mem_Ioc.mpr hd)
  have hh := (hr (q d) h₀.2.le).2.comp ht
  obtain ⟨a,ha,hi⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hd)).and
    (hh.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := d*Real.pi))))).exists
  refine (not_lt.mpr (exterior_segment ha.1 ha.2
    ((H.shorten h₀.1).unit a ha) (R := R) ?_)) hi
  exact fun t ht' => (hs (show t ∈ Ioc 0 d from ⟨ha.1.trans_le ht'.1,ht'.2⟩)).2.le

open Completion.Geometry

theorem complete_iff_exterior (C : MetricConnection g) :
    Complete g ↔ ADM.CompleteTowardInfinity (chartMetric g) := by
  rw [complete_iff_proper (physical C) (approximates C) C]
  refine ⟨fun _ => exterior_of_proper (physical C) (approximates C),fun h => ?_⟩
  by_contra hn
  obtain ⟨_,_,_,ht⟩ := escaping_segment (physical C) (approximates C) C hn
  exact ht.exterior_incomplete h

end StationaryEnds.Completeness
