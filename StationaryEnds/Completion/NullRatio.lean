module

public import StationaryEnds.Completion.NullCovariant

/-!
# The canonical defining factor at nonzero mass

The regular quotient has unit value at the origin. Its first derivative
vanishes for a centered mass sequence, and its projected Taylor series
is the normalized sum of the two squared moment series.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open SeriesL1

def lengthSq (M J : Point → ℝ) (x : Point) := M x ^ 2 + J x ^ 2
def radicand (M J : Point → ℝ) (x : Point) := 1 + 4 * sqR x * lengthSq M J x
def ratio (m : ℝ) (M J : Point → ℝ) (x : Point) :=
  2 * lengthSq M J x / (m^2 * (1 + √(radicand M J x)))
def logRatio (m : ℝ) (M J : Point → ℝ) (x : Point) := Real.log (ratio m M J x)
def rescaled (q : Point → ℝ) (f : Point → ℝ) (x : Point) := f x / √(q x)

structure Potentials (m : ℝ) (M J : Point → ℝ) : Prop where
  nonzero : m ≠ 0
  mass : M 0 = m
  current : J 0 = 0
  analyticM : AnalyticAt ℝ M 0
  analyticJ : AnalyticAt ℝ J 0

variable {m : ℝ} {M J q f : Point → ℝ}

theorem Potentials.analytic (h : Potentials m M J) : AnalyticAt ℝ (lengthSq M J) 0 :=
  (h.analyticM.pow 2).add (h.analyticJ.pow 2)

theorem Potentials.value (h : Potentials m M J) : ratio m M J 0 = 1 := by
  simp [ratio,radicand,sqR,lengthSq,h.mass,h.current]
  field_simp [h.nonzero]
  norm_num

theorem Potentials.radicand_trace (h : Potentials m M J) :
    Kerr.TraceEq (radicand M J) (fun _ => 1) := by
  refine Kerr.TraceEq.of_remainder analyticAt_const
    ((analyticAt_const (v:=(4:ℝ))).fun_mul h.analytic) ?_
  filter_upwards with x
  unfold radicand
  ring

theorem Potentials.ratio_trace (h : Potentials m M J) :
    Kerr.TraceEq (ratio m M J) (fun x => (m⁻¹ * M x)^2 + (m⁻¹ * J x)^2) := by
  have hn := (Kerr.TraceEq.const 2).mul (Kerr.TraceEq.refl h.analytic)
  have hd := (Kerr.TraceEq.const (m^2)).mul
    ((Kerr.TraceEq.const 1).add (h.radicand_trace.sqrt (by norm_num)))
  have hu : m^2 * (1+√(1:ℝ)) ≠ 0 := by simpa using
    (mul_ne_zero (pow_ne_zero 2 h.nonzero) (by norm_num : (1:ℝ)+1 ≠ 0))
  refine (hn.div hd hu).congr EventuallyEq.rfl ?_
  filter_upwards with x
  rw [Real.sqrt_one,lengthSq]
  field_simp [h.nonzero]
  ring

theorem Potentials.log_an (h : Potentials m M J) : AnalyticAt ℝ (logRatio m M J) 0 :=
  (h.ratio_trace.left.contDiffAt.log (by rw [h.value]; norm_num)).analyticAt

theorem Potentials.near (h : Potentials m M J) : ∀ᶠ x in 𝓝 (0:Point), 0 < ratio m M J x :=
  h.ratio_trace.left.continuousAt.eventually (lt_mem_nhds (by rw [h.value]; norm_num))

theorem scale_jet (c : ℝ) (hf : AnalyticAt ℝ f 0) :
    jet (fun x => c*f x) = c • jet f := by
  rw [jet_product analyticAt_const hf,jet_const,smul_mul_assoc,one_mul]

theorem Potentials.ratio_jet (h : Potentials m M J) :
    jet (ratio m M J) = normSq m (jet M) (jet J) := by
  have hm : AnalyticAt ℝ (fun x => m⁻¹ * M x) 0 := analyticAt_const.mul h.analyticM
  have hj : AnalyticAt ℝ (fun x => m⁻¹ * J x) 0 := analyticAt_const.mul h.analyticJ
  rw [jet_trace h.ratio_trace,jet_add (hm.fun_pow 2) (hj.fun_pow 2)]
  simp only [sq,jet_product hm hm,jet_product hj hj,scale_jet _ h.analyticM,
    scale_jet _ h.analyticJ,normSq]

theorem Potentials.initial (h : Potentials m M J) :
    PowerSeries.coeff 0 (normSq m (jet M) (jet J)) = 1 := by
  rw [← h.ratio_jet,jet_zero,h.value,one_smul]

theorem Potentials.rate (h : Potentials m M J) :
    jet (eulerF (logRatio m M J)) = logRate (normSq m (jet M) (jet J)) := by
  have ht := h.ratio_trace.left
  have he : (fun x => eulerF (logRatio m M J) x * ratio m M J x) =ᶠ[𝓝 0]
      eulerF (ratio m M J) := by
    filter_upwards [h.near,ht.eventually_analyticAt] with y hy ha
    unfold logRatio
    rw [Kerr.radial_log ha hy,div_mul_cancel₀ _ hy.ne']
  have hd := jet_congr he
  rw [jet_product (analyticAt_eulerF h.log_an) ht,jet_euler ht,h.ratio_jet] at hd
  rw [logRate,← hd,mul_assoc,mul_invPS h.initial,mul_one]

theorem sqrt_jet (hq : AnalyticAt ℝ q 0) (hu : q 0 = 1) :
    jet (fun x => √(q x)) = sqrtPS (jet q) := by
  have hp : 0 < q 0 := by rw [hu]; norm_num
  have ha : AnalyticAt ℝ (fun x => √(q x)) 0 := (hq.contDiffAt.sqrt hp.ne').analyticAt
  apply eq_sqrtPS
  · rw [jet_zero,hu,one_smul]
  · rw [← jet_product ha ha]
    apply jet_congr
    filter_upwards [hq.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    rw [← sq,Real.sq_sqrt hx.le]
  · rw [jet_zero,hu,Real.sqrt_one,one_smul]

theorem rescaled_analytic (hq : AnalyticAt ℝ q 0) (hu : q 0 = 1) (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (rescaled q f) 0 :=
  hf.div (hq.contDiffAt.sqrt (by rw [hu]; norm_num)).analyticAt (by rw [hu]; norm_num)

theorem rescaled_jet (hq : AnalyticAt ℝ q 0) (hu : q 0 = 1) (hf : AnalyticAt ℝ f 0) :
    jet (rescaled q f) = jet f * invPS (sqrtPS (jet q)) := by
  have hp : 0 < q 0 := by rw [hu]; norm_num
  have ha : AnalyticAt ℝ (fun x => √(q x)) 0 := (hq.contDiffAt.sqrt hp.ne').analyticAt
  have he : (fun y => rescaled q f y * √(q y)) =ᶠ[𝓝 0] f := by
    filter_upwards [hq.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hx).ne'
  have hd := jet_congr he
  rw [jet_product (rescaled_analytic hq hu hf) ha,sqrt_jet hq hu] at hd
  have ht : PowerSeries.coeff 0 (jet q) = 1 := by rw [jet_zero,hu,one_smul]
  rw [← hd,mul_assoc,mul_invPS (coeff_zero_sqrtPS ht),mul_one]

theorem Potentials.initial_spin (h : Potentials m M J) :
    jet (rescaled (ratio m M J) J) =
      weight (normSq m (jet M) (jet J)) 0 (pairFwdMass m (jet M) (jet J)).1 := by
  rw [rescaled_jet h.ratio_trace.left h.value h.analyticJ,h.ratio_jet,
    weight_spin h.nonzero h.initial]

theorem radicand_pos (M J : Point → ℝ) (x : Point) : 0 < radicand M J x := by
  have hs : 0 ≤ sqR x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold radicand lengthSq
  positivity

/-- The regularized quotient agrees with the canonical defining function,
including at the base point. -/
theorem ratio_formula (hm : m ≠ 0) (M J : Point → ℝ) (x : Point) :
    ratio m M J x * sqR x = (√(radicand M J x)/2 - 1/2)/m^2 := by
  unfold ratio
  have ha : 0 < 1 + √(radicand M J x) := by positivity
  field_simp
  have hh := Real.sq_sqrt (radicand_pos M J x).le
  nth_rw 2 [radicand] at hh
  nlinarith

theorem ratio_constraint (hm : m ≠ 0) (M J : Point → ℝ) (x : Point) :
    lengthSq M J x = (m^2 + m^4 * (ratio m M J x * sqR x)) * ratio m M J x := by
  rw [ratio_formula hm,ratio]
  have ha : 0 < 1 + √(radicand M J x) := by positivity
  field_simp
  ring

theorem Potentials.constraint (h : Potentials m M J) :
    ∀ᶠ x in 𝓝 (0 : Point),
      lengthSq (rescaled (ratio m M J) M) (rescaled (ratio m M J) J) x =
        m^2 + m^4 * (ratio m M J x * sqR x) := by
  filter_upwards [h.near] with x hx
  simp only [lengthSq,rescaled,div_pow,Real.sq_sqrt hx.le,← add_div]
  change lengthSq M J x / ratio m M J x = _
  rw [ratio_constraint h.nonzero, mul_div_cancel_right₀ _ hx.ne']

theorem linear_zero {f : Point → ℝ} (h : PowerSeries.coeff 1 (jet f) = 0) (i : Fin 3) :
    pd i f 0 = 0 := by
  have hm : taylorTensor 1 f ∈ stf 1 := by
    refine ⟨fun σ j => ?_, fun _ k l h => (h (Subsingleton.elim _ _)).elim⟩
    rw [show j ∘ σ = j from funext fun i => congrArg j (Subsingleton.elim _ _)]
  rw [coeff_jet,Nat.factorial_one,Nat.cast_one,inv_one,one_smul] at h
  have he := congrArg (fun t : STFAlg => t.cmp 1) h
  change (rank 1 (taylorTensor 1 f)).cmp 1 = (0:STFAlg).cmp 1 at he
  rw [rank_component,stfProj_of_mem hm] at he
  have hh := congrArg (fun T : Tensor 1 => T (fun _ => i)) he
  simpa [pd,taylorTensor,iteratedFDeriv_one_apply] using hh

theorem Potentials.linear (h : Potentials m M J)
    (h1 : PowerSeries.coeff 1 (jet M) = 0) :
    PowerSeries.coeff 1 (jet (ratio m M J)) = 0 := by
  rw [h.ratio_jet]
  have hm : PowerSeries.coeff 0 (m⁻¹ • jet M) = 1 := by
    rw [PowerSeries.coeff_smul,jet_zero,h.mass,smul_smul,inv_mul_cancel₀ h.nonzero,one_smul]
  have hj : PowerSeries.coeff 0 (m⁻¹ • jet J) = 0 := by
    rw [PowerSeries.coeff_smul,jet_zero,h.current,zero_smul,smul_zero]
  exact (momentF_centered hm hj (by rw [PowerSeries.coeff_smul,h1,smul_zero])).2

theorem Potentials.log_value (h : Potentials m M J) : logRatio m M J 0 = 0 := by
  rw [logRatio,h.value,Real.log_one]

theorem Potentials.log_linear (h : Potentials m M J)
    (h1 : PowerSeries.coeff 1 (jet M) = 0) (i : Fin 3) :
    pd i (logRatio m M J) 0 = 0 := by
  have hd := h.ratio_trace.left.differentiableAt.hasFDerivAt.log
    (show ratio m M J 0 ≠ 0 by rw [h.value]; norm_num)
  unfold logRatio pd
  rw [hd.fderiv,h.value,inv_one,one_smul]
  exact linear_zero (h.linear h1) i

end

end StationaryEnds.CanonicalJets
