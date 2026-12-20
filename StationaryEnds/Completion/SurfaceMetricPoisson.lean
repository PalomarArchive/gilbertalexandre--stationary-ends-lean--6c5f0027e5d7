module

public import StationaryEnds.Completion.SurfaceMetricResidual

/-!
# Solving the intrinsic Poisson equation on a compact level

Uniform ellipticity compares the symmetric source to the Euclidean
approximate identity. The residual equation yields a C¹ density, so
the limit is a classical C² solution in the induced physical metric.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {g : E3 → Bil3} {C : MetricConnection g} {σ : Measure S}
  {f ρ : E3 → ℝ} {B L : ℝ} {t : Time}

namespace MetricBalance

variable (W : MetricBalance C f S σ ρ) (G : Bounded S (normal f) L)
  (H : FluxBound S C f B)

include W G in
theorem domination :
    ∃ A > (0:ℝ), ∀ t : Time, 0 < t.val → ∀ x y : S,
      ‖weightedSource g ρ t x y‖ ≤ A * source t x y := by
  obtain ⟨M,hM⟩ := G.compact.exists_bound_of_continuousOn (f := ρ)
    fun x hx => (W.density _ hx).1.continuousAt.continuousWithinAt
  obtain ⟨b,hb,hl⟩ := span_lower C G.compact G.connected.nonempty
  let d := min b 1
  have hd : 0 < d := lt_min hb one_pos
  have hu (x : S) : ‖ρ x‖ ≤ |M|+1 := (hM _ x.property).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨(|M|+1)^2/d^2,by positivity,?_⟩
  intro t ht x y
  have he : d*(chord x y+t) ≤ spanSq g x y+t := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left b 1)
      (chord_nn x y)).trans (hl _ x.property _ y.property))
      (mul_le_of_le_one_left ht.le (min_le_right _ _))
  have hp := add_pos_of_nonneg_of_pos (spanSq_nn C x y) ht
  have hp' := add_pos_of_nonneg_of_pos (chord_nn x y) ht
  rw [weightedSource,metricSource,norm_mul,norm_mul,Real.norm_eq_abs (2*t.val/_),
    abs_of_pos (by positivity)]
  calc
    _ ≤ ((|M|+1)*(|M|+1)) * (2*t.val/(d*(chord x y+t))^2) :=
      mul_le_mul (mul_le_mul (hu x) (hu y) (norm_nonneg _) (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) he 2)) (by positivity) (by positivity)
    _ = _ := by rw [source]; field_simp

include W G H in
theorem source_limit (b : Weight S) (x : S) :
    Tendsto (fun n => ∫ y : S, b.w y * weightedSource g ρ (step n) x y ∂σ) atTop
      (𝓝 (b.w x * (W.residual G H).column σ start x)) := by
  have := W.finite
  obtain ⟨D,hD,hd⟩ := W.domination G
  obtain ⟨A,hA,ha⟩ := W.uniform G
  obtain ⟨K,hk⟩ := compact_lipschitz G.compact b.smooth
  have hh : Tendsto (fun n => (∫ y : S, b.w y * weightedSource g ρ (step n) x y ∂σ) -
      b.w x * (∫ y : S, weightedSource g ρ (step n) x y ∂σ)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => ((K:ℝ)*D)*√(√(step n).val)*(A+σ.real univ*2)) atTop (𝓝 0) :=
      by simpa using (step_zero.sqrt.sqrt.const_mul ((K:ℝ)*D)).mul_const (A+σ.real univ*2)
    refine squeeze_zero_norm (fun n => ?_) hu
    let t := step n
    have hi := compact_integrable (σ := σ) G.compact (W.source_cont (step_pos n) x)
    have hj := compact_integrable (σ := σ) G.compact
      (b.base.continuous.mul (W.source_cont (step_pos n) x))
    change Integrable (fun y : S => b.w y * weightedSource g ρ (step n) x y) σ at hj
    rw [← integral_const_mul,← integral_sub hj (hi.const_mul (b.w x))]
    have hm := compact_integrable (σ := σ) G.compact
      (source_continuous (S := S) (step_pos n) x)
    have he : Integrable (fun y : S => ((K:ℝ)*D)*√(√t.val)*(source t x y+2)) σ :=
      (hm.add (integrable_const 2)).const_mul _
    refine (norm_integral_le_of_norm_le he (ae_of_all _ fun y => ?_)).trans ?_
    · rw [← sub_mul,norm_mul]
      have hl := hk.norm_sub_le y.property x.property
      rw [norm_sub_rev y.val x.val] at hl
      calc
        _ ≤ K*‖x.val-y.val‖ * (D*source t x y) :=
          mul_le_mul hl (hd _ (step_pos n) x y) (norm_nonneg _) (by positivity)
        _ = ((K:ℝ)*D) * (‖x.val-y.val‖ * source t x y) := by ring
        _ ≤ _ := by rw [mul_assoc ((K:ℝ)*D)]; exact
          mul_le_mul_of_nonneg_left (source_radius (step_pos n) x y) (by positivity)
    · rw [integral_const_mul,integral_add hm (integrable_const 2),integral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (ha _ ⟨step_pos n,t.property.2⟩ x) le_rfl)
        (by positivity)
  simpa only [sub_add_cancel,zero_add] using hh.add ((W.mass_limit G H x).const_mul (b.w x))

def weight (b : Weight S) : Weight S :=
  ⟨fun x => ρ x * b.w x,fun x hx => (W.density x hx).1.mul (b.smooth x hx)⟩

include W G H in
theorem equation (T : Tube S (normal f)) (b : Weight S) (x : S) :
    ρ x * metricLaplace C f ((W.weight b).layer_field T σ
      (Weight.metricLayer C G (adjust_smooth (16*B))) start) x =
      b.w x * (W.residual G H).column σ start x - (W.residual G H).action σ b.base start x := by
  have := W.finite
  have hV := adjust_smooth (16*B)
  have hm := (W.residual G H).tame.mild G
  have hh : Continuous (fun t => (W.residual G H).action σ b.base t x) :=
    hm.slice W.toBalanced G b.base x
  have he := (((W.weight b).metric_cont W.toBalanced G T H.level
    (Weight.metricLayer C G hV) x.property).continuousAt.tendsto.comp step_limit).const_mul (ρ x)
  apply tendsto_nhds_unique he
  refine ((W.source_limit G H b x).sub (hh.continuousAt.tendsto.comp step_limit)).congr'
    (Eventually.of_forall fun n => ?_)
  have hi := compact_integrable (σ := σ) G.compact
    (b.base.continuous.mul (W.source_cont (step_pos n) x))
  change Integrable (fun y : S => b.w y * weightedSource g ρ (step n) x y) σ at hi
  have hj := Weight.integrable W.toBalanced G hm b.base (step n) x.property
  simp only [Function.comp_apply,PositiveKernel.action,layer]
  rw [(W.weight b).metric_positive W.toBalanced G T H.level hV (step_pos n) x.property,
    ← integral_sub hi hj,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (fun y => by
    simp only [residual,weightedKernel,weightedSource,metricKernel,weight,
      Weight.base,ContinuousMap.coe_mk]
    ring))

include W in
theorem poisson (M : MetricLevel C f S) {F : E3 → ℝ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 F x) (hz : (∫ x : S, ρ x * F x ∂σ) = 0) :
    ∃ u : E3 → ℝ, ∀ x ∈ S, ContDiffAt ℝ 2 u x ∧ metricLaplace C f u x = F x := by
  obtain ⟨L,G⟩ := M.bounds
  obtain ⟨B,H⟩ := M.flux
  obtain ⟨T⟩ := M.tube
  obtain ⟨b,hb⟩ := (W.residual G H).smooth_equation W.toBalanced G T
    (F := fun x => ρ x * F x) (fun x hx => (W.density x hx).1.mul (hf x hx)) hz
  let A := Weight.metricLayer C G (adjust_smooth (16*B))
  refine ⟨(W.weight b).layer_field T σ A start,fun x hx => ?_⟩
  exact ⟨(W.weight b).layer_field_smooth W.toBalanced G A start (T.mem M.toEmbedded hx),
    mul_left_cancel₀ (W.density x hx).2.ne' ((W.equation G H T b ⟨x,hx⟩).trans (hb ⟨x,hx⟩))⟩

end MetricBalance

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
