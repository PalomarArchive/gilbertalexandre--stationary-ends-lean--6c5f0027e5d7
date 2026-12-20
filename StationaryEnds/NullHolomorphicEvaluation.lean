module

public import StationaryEnds.NullComplexScalars
public import StationaryEnds.NullInitialTensors

/-!
# Evaluation on the complexified trace-free algebra

Weighted real coefficients define a holomorphic function of an algebra
variable. On the closed ball the evaluation map is a contraction and
preserves products and admissible compositions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace SeriesL1

open ComplexSTF
open scoped ENNReal NNReal

variable {r ρ : ℝ}

def term (u : SeriesL1 STFAlg r) (x : ComplexSTF) (n : ℕ) :=
  includeReal (cf u n) * x^n

def realize (u : SeriesL1 STFAlg r) (x : ComplexSTF) := ∑' n, term u x n

lemma norm_term (hr : 0 < r) (u : SeriesL1 STFAlg r)
    {x : ComplexSTF} (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖term u x n‖ ≤ ‖sc u n‖ := by
  rw [sc_eq_smul_cf hr.ne',norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr n)]
  unfold term
  refine (norm_mul_le _ _).trans ?_
  rw [include_norm,mul_comm (r^n)]
  exact mul_le_mul_of_nonneg_left
    ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)) (norm_nonneg _)

lemma term_abs (hr : 0 < r) (u : SeriesL1 STFAlg r)
    {x : ComplexSTF} (hx : ‖x‖ ≤ r) : Summable fun n => ‖term u x n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term hr u hx) (summable_norm u)

lemma norm_realize (hr : 0 < r) (u : SeriesL1 STFAlg r)
    {x : ComplexSTF} (hx : ‖x‖ ≤ r) : ‖realize u x‖ ≤ ‖u‖ := by
  rw [norm_eq_tsum u]
  exact (norm_tsum_le_tsum_norm (term_abs hr u hx)).trans
    ((term_abs hr u hx).tsum_le_tsum (norm_term hr u hx) (summable_norm u))

lemma realize_zero (u : SeriesL1 STFAlg r) : realize u 0 = includeReal (cf u 0) := by
  rw [realize,tsum_eq_single 0]
  · simp [term]
  intro n hn
  simp [term,zero_pow hn]

lemma realize_const (c : STFAlg) (x : ComplexSTF) :
    realize (constS (ρ := r) c) x = includeReal c := by
  rw [realize,tsum_eq_single 0]
  · simp [term,← coeff_coeffPS,coeffPS_constS,coeff_C]
  intro n hn
  simp [term,← coeff_coeffPS,coeffPS_constS,coeff_C,hn]

lemma realize_id (hr : 0 < r) (x : ComplexSTF) : realize (idS (r := r)) x = x := by
  rw [realize,tsum_eq_single 1]
  · simp [term,cf_idS hr.ne']
  intro n hn
  simp [term,cf_idS hr.ne',hn]

lemma realize_mul (hr : 0 < r) {x : ComplexSTF} (hx : ‖x‖ ≤ r)
    (u v : SeriesL1 STFAlg r) : realize (u*v) x = realize u x * realize v x := by
  unfold realize
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (term_abs hr u hx)
    (term_abs hr v hx)]
  apply tsum_congr
  intro n
  rw [term,cf_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [map_mul,← hp,pow_add,term,term]
  ring

def realization (hr : 0 < r) {x : ComplexSTF} (hx : ‖x‖ ≤ r) :
    SeriesL1 STFAlg r →ₐ[ℝ] ComplexSTF where
  toFun u := realize u x
  map_zero' := by simp [realize,term]
  map_add' u v := by
    unfold realize
    rw [← (term_abs hr u hx).of_norm.tsum_add (term_abs hr v hx).of_norm]
    exact tsum_congr fun n => by simp [term,add_mul]
  map_one' := by
    rw [realize,tsum_eq_single 0]
    · simp [term,cf_one]
    intro n hn
    simp [term,cf_one,hn]
  map_mul' := realize_mul hr hx
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      realize,tsum_eq_single 0]
    · simp [term,cf_one]
    intro n hn
    simp [term,cf_one,hn]

def realizationL (hr : 0 < r) {x : ComplexSTF} (hx : ‖x‖ ≤ r) :
    SeriesL1 STFAlg r →L[ℝ] ComplexSTF :=
  (realization hr hx).toLinearMap.mkContinuous 1
    (fun u => by rw [one_mul]; exact norm_realize hr u hx)

lemma realize_comp (hr : 0 < r) (hρ : 0 < ρ) (u : SeriesL1 STFAlg r)
    {v : SeriesL1 STFAlg ρ} (hv : ‖v‖ ≤ r) {x : ComplexSTF} (hx : ‖x‖ ≤ ρ) :
    realize (compS u v) x = realize u (realize v x) := by
  change realizationL hρ hx (∑' n, compTerm u v n) = _
  rw [(realizationL hρ hx).map_tsum (summable_compTerm hr u hv).of_norm]
  apply tsum_congr
  intro n
  change realization hρ hx (constS (cf u n) * v ^ n) = _
  rw [map_mul,map_pow]
  exact congrArg (· * realize v x ^ n) (realize_const _ _)

def expansion (u : SeriesL1 STFAlg r) : FormalMultilinearSeries ℂ ComplexSTF ComplexSTF :=
  fun n => includeReal (cf u n) • ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ComplexSTF

lemma sum_expansion (u : SeriesL1 STFAlg r) : (expansion u).sum = realize u := by
  funext x
  apply tsum_congr
  intro n
  simp [expansion,ContinuousMultilinearMap.mkPiAlgebraFin_apply,term]

lemma radius (hr : 0 < r) (u : SeriesL1 STFAlg r) :
    ENNReal.ofReal r ≤ (expansion u).radius := by
  rw [ENNReal.ofReal]
  apply FormalMultilinearSeries.le_radius_of_summable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_norm u)
  rw [← norm_cf_mul_pow hr,Real.coe_toNNReal _ hr.le]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
  refine (norm_smul_le (includeReal (cf u n))
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ComplexSTF)).trans ?_
  rw [include_norm,ContinuousMultilinearMap.norm_mkPiAlgebraFin,mul_one]

lemma analytic (hr : 0 < r) (u : SeriesL1 STFAlg r) :
    AnalyticOnNhd ℂ (realize u) (Metric.ball 0 r) := by
  have h := radius hr u
  rw [← sum_expansion,← Metric.eball_ofReal]
  exact ((expansion u).hasFPowerSeriesOnBall
    ((ENNReal.ofReal_pos.mpr hr).trans_le h)).analyticOnNhd.mono (Metric.eball_subset_eball h)

end SeriesL1

end StationaryEnds
