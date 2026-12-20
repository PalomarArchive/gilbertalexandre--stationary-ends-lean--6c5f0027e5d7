module

public import StationaryEnds.Completion.FiniteDecay

/-!
# Gauge-invariant finite-order bounds

The norm and twist deviations have exactly the same finite-order
rates as the Hansen pair. The exterior derivative of the shift controls
the differentiated twist and conversely, without a falloff condition
on a choice of primitive for the shift curvature.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Matrix

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {n : ℕ}

def MetricDecay (n : ℕ) (Q : MetricField) : Prop :=
  ∀ i j, Completion.Estimate cartesian n (-(3/2)) (fun x => Q x i j - (1:Mat3) i j)

namespace MetricDecay

theorem lower (h : MetricDecay (n+1) Q) : MetricDecay n Q := fun i j => (h i j).lower

theorem bound (h : MetricDecay n Q) (i j : Fin 3) :
    Completion.Estimate cartesian n 0 (fun x => Q x i j) :=
  (h i j).of_difference (by norm_num)

theorem limit (h : MetricDecay n Q) : Tendsto Q infinity (𝓝 (1:Mat3)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (h i j).limit_of_difference (by norm_num)

theorem determinant (h : MetricDecay n Q) :
    Completion.Estimate cartesian n 0 (fun x => (Q x).det) := by
  simp only [Matrix.det_fin_three]
  repeat' first | apply Completion.Estimate.add | apply Completion.Estimate.neg |
    apply Completion.Estimate.zero_mul | exact h.bound _ _

theorem determinant_limit (h : MetricDecay n Q) :
    Tendsto (fun x => (Q x).det) infinity (𝓝 1) := by
  simpa only [id_eq,det_one,Function.comp_def] using
    ((continuous_id.matrix_det (n:=Fin 3) (R:=ℝ)).tendsto 1).comp h.limit

theorem volume (h : MetricDecay n Q) :
    Completion.Estimate cartesian n 0 (fun x => √((Q x).det)) :=
  h.determinant.comp_limit h.determinant_limit (Real.contDiffAt_sqrt one_ne_zero)

theorem volume_inv (h : MetricDecay n Q) :
    Completion.Estimate cartesian n 0 (fun x => (√((Q x).det))⁻¹) :=
  h.volume.comp_limit h.determinant_limit.sqrt (contDiffAt_inv ℝ (by simp))

theorem inverse (h : MetricDecay n Q) (i j : Fin 3) :
    Completion.Estimate cartesian n 0 (fun x => (Q x)⁻¹ i j) := by
  have ha : Completion.Estimate cartesian n 0 (fun y => (Q y).adjugate i j) := by
    simp only [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> simp <;>
      repeat' first | apply Completion.Estimate.add | apply Completion.Estimate.neg |
        apply Completion.Estimate.zero_mul | exact h.bound _ _
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  exact (h.determinant.comp_limit h.determinant_limit
    (contDiffAt_inv ℝ one_ne_zero)).zero_mul ha

end MetricDecay

theorem hansen_decay_iff (hv : ∀ᶠ x in infinity, 0 < v x) :
    (∀ k, Completion.Estimate cartesian n (-1) (hansenPair v w k)) ↔
      Completion.Estimate cartesian n (-1) (fun x => v x - 1) ∧
      Completion.Estimate cartesian n (-1) w := by
  constructor
  · intro h
    have hp := (h 0).prodMk (h 1)
    have he : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ernstV z.1 z.2) 0 :=
      contDiffAt_ernstV_comp contDiffAt_fst contDiffAt_snd
    constructor
    · apply (hp.comp_vanishing (by norm_num) (he.sub (contDiffAt_const (c:=(1:ℝ))))
        (by simp [ernstV_zero])).congr
      exact hv.mono fun x hx => congrArg (fun z => z - 1) (hansen_inverse hx (w x)).1
    · have ho : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ernstOmega z.1 z.2) 0 := by
        unfold ernstOmega
        fun_prop
      apply (hp.comp_vanishing (by norm_num) ho (by simp [ernstOmega])).congr
      exact hv.mono fun x hx => (hansen_inverse hx (w x)).2
  · rintro ⟨hl,hw⟩ k
    have hp := hl.prodMk hw
    fin_cases k
    · let F (z : ℝ × ℝ) := (1 - (z.1+1)^2 - z.2^2)/(4*(z.1+1))
      have he : ContDiffAt ℝ ∞ F 0 := by unfold F; fun_prop (disch:=norm_num)
      apply (hp.comp_vanishing (by norm_num) he (by norm_num [F])).congr
      exact Eventually.of_forall fun x => by simp [F,hansenPair]
    · let F (z : ℝ × ℝ) := z.2/(2*(z.1+1))
      have he : ContDiffAt ℝ ∞ F 0 := by unfold F; fun_prop (disch:=norm_num)
      apply (hp.comp_vanishing (by norm_num) he (by norm_num [F])).congr
      exact Eventually.of_forall fun x => by simp [F,hansenPair]

/-- Gauge-independent falloff of the exterior derivative of the shift.
Its order is one less than the requested potential order. -/
def ShiftDecay (n : ℕ) (α : Coords → Coords) : Prop :=
  ∀ i j, Completion.Estimate cartesian n (-2) (fun x =>
    pd i (fun y => α y j) (vec x) - pd j (fun y => α y i) (vec x))

theorem ShiftDecay.curl (h : ShiftDecay n α) (k : Fin 3) :
    Completion.Estimate cartesian n (-2)
      (fun x => Twist.curl (Twist.derivatives α (vec x)) k) := by
  fin_cases k <;> exact h _ _

theorem ShiftDecay.dual (h : ShiftDecay n α) (hq : MetricDecay n Q)
    (hv : Completion.Estimate cartesian n (-1) (fun x => v x - 1)) (i : Fin 3) :
    Completion.Estimate cartesian n (-2)
      (fun x => RawVacuumAt.twist Q v α (vec x) i) := by
  have hb := hv.of_difference (by norm_num)
  have hc : Completion.Estimate cartesian n 0 (fun x => v x ^ 2) := by
    simp only [sq]
    exact hb.zero_mul hb
  have he := Completion.Estimate.sum (u:=fun k x =>
    Q x i k * Twist.curl (Twist.derivatives α (vec x)) k)
    (fun k => (hq.bound i k).zero_mul (h.curl k))
  exact (hc.zero_mul hq.volume_inv).zero_mul he

theorem ShiftDecay.gradient (h : ShiftDecay n α) (hq : MetricDecay n Q)
    (hv : Completion.Estimate cartesian n (-1) (fun x => v x - 1)) :
    Completion.Estimate cartesian n (-2)
      (StationaryEnds.Punctured.shiftOf (RawVacuumAt.twist Q v α)) := by
  unfold StationaryEnds.Punctured.shiftOf
  refine Completion.Estimate.sum (u:=fun i x =>
    RawVacuumAt.twist Q v α (vec x) i • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)) ?_
  intro i
  simpa only [add_zero] using
    (h.dual hq hv i).smul (Completion.Estimate.const cartesian n
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ))

theorem VacuumExterior.norm_twist (h : VacuumExterior n Q v w α) :
    Completion.Estimate cartesian n (-1) (fun x => v x - 1) ∧
    Completion.Estimate cartesian n (-1) w :=
  (hansen_decay_iff (h.vacuum.mono fun _ hx => hx.lapse)).mp h.potential

theorem VacuumExterior.shift_decay (h : VacuumExterior (n+1) Q v w α) : ShiftDecay n α := by
  obtain ⟨hv,hw⟩ := h.norm_twist
  have hq : MetricDecay n Q := MetricDecay.lower h.metric
  have hi : Completion.Estimate cartesian n 0 (fun x => (v x ^ 2)⁻¹) := by
    have ht := hv.limit_of_difference (by norm_num)
    have he := hv.lower.of_difference (by norm_num)
    have hs : Completion.Estimate cartesian n 0 (fun x => v x ^ 2) := by
      simp only [sq]
      exact he.zero_mul he
    exact hs.comp_limit (ht.pow 2) (contDiffAt_inv ℝ (by simp))
  have hd (k : Fin 3) : Completion.Estimate cartesian n (-2)
      (fun x => pd k (inCoords w) (vec x)) := by
    simp only [pd_inCoords]
    have he := hw.derivative.map (ContinuousLinearMap.apply ℝ ℝ (ev k))
    rw [show (-1:ℝ)-1 = -2 by norm_num] at he
    exact he
  intro i j
  have he := Completion.Estimate.sum (u:=fun k x =>
    ∑ l, levi i j k * (Q x)⁻¹ k l * pd l (inCoords w) (vec x)) fun k =>
      Completion.Estimate.sum (u:=fun l x =>
        levi i j k * (Q x)⁻¹ k l * pd l (inCoords w) (vec x)) fun l =>
          ((hq.inverse k l).const_mul _).zero_mul (hd l)
  apply ((hq.volume.zero_mul hi).zero_mul he).neg.congr
  exact h.vacuum.mono fun _ hx => (hx.twist i j).symm

end StationaryEnds.Completion.Coupled.Ernst
