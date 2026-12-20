module

public import StationaryEnds.Completeness.SchwarzschildEscape

/-!
# Completeness of the critical and supercritical rescalings

Along every exterior connector, the rescaled speed dominates the
derivative of the logarithmic radius. The resulting lower bound on
exterior distance diverges along every escaping path.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Sharpness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open Completion Completion.Coupled.Ernst
open scoped Matrix ENNReal


variable {p : ℝ} {pos : Bool}

def OnSide (pos : Bool) (p : ℝ) : Prop := if pos then 2 ≤ p else p ≤ -2

def weighted (pos : Bool) (p : ℝ) : MetricField := fun x =>
  (lapse pos x)^(-p) • chartMetric filled x

lemma weight_lower (h : OnSide pos p) (x : E3) :
    radius x ^ 2 ≤ (lapse pos x)^(-p) := by
  have hp := radius_pos x
  have h₁ : 1 ≤ 1 + 2 * radius x := by linarith
  have hh : radius x ^ 2 ≤ (1 + 2 * radius x)^((2:ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ hp.le (by linarith) _
  refine hh.trans ?_
  cases pos
  · exact Real.rpow_le_rpow_of_exponent_le h₁ (by simp [OnSide] at h; norm_num; linarith)
  change _ ≤ ((1 + 2*radius x)⁻¹)^(-p)
  rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
  exact Real.rpow_le_rpow_of_exponent_le h₁ (by simpa [OnSide] using h)

lemma speed_lower (h : OnSide pos p) {c : ℝ → E3} {s : ℝ} (hs : 1 ≤ ‖c s‖) :
    ‖deriv c s‖ / ‖c s‖ ≤ ADM.speed (weighted pos p) c s := by
  have hp : 0 < ‖c s‖ := zero_lt_one.trans_le hs
  apply le_of_sq_le_sq _ (show 0 ≤ ADM.speed (weighted pos p) c s from Real.sqrt_nonneg _)
  have hh := weight_lower h (c s)
  have hg := filled_lower (c s) (deriv c s)
  rw [radius_eq hs] at hg hh
  have h₁ := mul_le_mul hh hg (by positivity) ((sq_nonneg _).trans hh)
  rw [ADM.speed,weighted,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,chart_eval,
    Real.sq_sqrt (le_trans (by positivity) h₁)]
  exact le_trans (by field_simp; exact le_rfl) h₁

lemma weighted_continuous (pos : Bool) (p : ℝ) (i j : Fin 3) :
    ContinuousOn (fun z => weighted pos p z i j) {z | 1 ≤ ‖z‖} := by
  have hc : Continuous (fun z => (lapse pos z)^(-p)) :=
    (lapse_smooth pos).continuous.rpow_const (fun z => Or.inl (lapse_pos pos z).ne')
  exact hc.continuousOn.mul (chart_continuous filled_smooth.continuous 1 i j)

lemma length_lower (h : OnSide pos p) {x y : E3} {c : ℝ → E3}
    (hc : ADM.ExteriorPath 1 x y c) :
    log ‖y‖ - log ‖x‖ ≤ ∫ s in (0:ℝ)..1, ADM.speed (weighted pos p) c s := by
  let f (s : ℝ) := ⟪c s,deriv c s⟫ / ‖c s‖ / ‖c s‖
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < ‖c s‖ :=
    zero_lt_one.trans_le (hc.2.2.2 s hs)
  have hj := hc.1.continuous
  have hi : IntervalIntegrable f volume 0 1 := by
    have hn := hj.norm.continuousOn (s := Icc (0:ℝ) 1)
    have hh := (hj.inner (𝕜 := ℝ) (hc.1.continuous_deriv le_rfl)).continuousOn (s := Icc (0:ℝ) 1)
    exact ((hh.div hn (fun t ht => (hp t ht).ne')).div hn
      (fun t ht => (hp t ht).ne')).intervalIntegrable_of_Icc zero_le_one
  have he : (∫ s in (0:ℝ)..1, f s) = log ‖y‖ - log ‖x‖ := by
    rw [← hc.2.1,← hc.2.2.1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log ‖c t‖) ?_ hi
    rw [uIcc_of_le zero_le_one]
    exact fun s hs => (norm_deriv (hc.1.differentiable one_ne_zero s).hasDerivAt
      (hp s hs)).log (hp s hs).ne'
  rw [← he]
  refine intervalIntegral.integral_mono_on zero_le_one hi
    (hc.integrable (weighted_continuous pos p)) fun s hs => ?_
  refine le_trans (div_le_div_of_nonneg_right ?_ (hp s hs).le)
    (speed_lower h (hc.2.2.2 _ hs))
  rw [div_le_iff₀ (hp s hs),mul_comm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem complete (h : OnSide pos p) :
    ADM.CompleteTowardInfinity (weighted pos p) := by
  have hc := weighted_continuous pos p
  refine ⟨1,zero_lt_one,fun x hx =>
    ⟨fun y hy => ADM.exterior_distance_finite zero_lt_one hc hx hy,?_⟩⟩
  have ht : Tendsto (fun y : E3 => log ‖y‖ - log ‖x‖) ADM.infinity atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [ADM.eventually_gt (exp (b + log ‖x‖))] with y hy
    have hi := Real.log_le_log (Real.exp_pos _) hy.le
    rw [Real.log_exp] at hi
    linarith
  refine tendsto_nhds_top_mono' (ENNReal.tendsto_ofReal_atTop.comp ht) fun y => ?_
  refine le_iInf₂ fun c hpath => ?_
  rw [hpath.length_eq hc]
  exact ENNReal.ofReal_le_ofReal (length_lower h hpath)

end StationaryEnds.Completeness.Sharpness
