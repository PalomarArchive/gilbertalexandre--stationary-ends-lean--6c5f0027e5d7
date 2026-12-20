module

public import StationaryEnds.Completion.Exteriors
public import StationaryEnds.Completion.VacuumNormalization

/-!
# Time normalization on the stationary product

Changing from the normalized time back to the original time multiplies
the time coordinate by the reciprocal square root of the asymptotic
squared norm. The pullback uses the actual stationary metric, its
literal inverse and the correspondingly rescaled shift.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6


open Matrix
open SectionChange (slice spat_slice Event)

noncomputable def timeNorm (v : Scalar) (s : ℝ) (x : R3) : ℝ := s⁻¹ * v x

noncomputable def timeTwist (w : Scalar) (s d : ℝ) (x : R3) : ℝ := s⁻¹ * (w x - d)

noncomputable def timeShift (α : Coords → Coords) (s : ℝ) (z : Coords) : Coords :=
  √s • α z

/-- From the normalized time coordinate back to the original one. -/
noncomputable def timeChange (s : ℝ) : Event → Event :=
  affMap 0 (affA (√s)⁻¹ 0 1)

theorem timeChange_apply (s : ℝ) (p : Event) :
    timeChange s p = Fin.cons ((√s)⁻¹ * p 0) (spat p) := by
  ext i
  fin_cases i <;> simp [timeChange,affMap,affA,dotProduct,Fin.sum_univ_four,spat] <;> rfl

theorem timeChange_space (s : ℝ) (p : Event) : spat (timeChange s p) = spat p := by
  rw [timeChange_apply]
  ext i
  simp [spat]

theorem timeChange_slice (s : ℝ) (z : Coords) : timeChange s (slice z) = slice z := by
  rw [timeChange_apply,spat_slice]
  simp [slice]

theorem timeChange_smooth (s : ℝ) : ContDiff ℝ ∞ (timeChange s) := contDiff_affMap _ _

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {x : R3} {s : ℝ}

theorem timeChange_pull (hs : 0 < s) (Q : MetricField) (v : Scalar)
    (α : Coords → Coords) (p : Event) (hv : inCoords v (spat p) ≠ 0) :
    pullMetric (timeChange s) (stat4 (inCoords v) α (inCoords Q)) p =
      stat4 (inCoords (timeNorm v s)) (timeShift α s) (inCoords (timeNormalizedMetric Q s)) p := by
  rw [pullMetric,timeChange,jacMat_affMap,stat4]
  change _ * stationaryMetric4D (inCoords v (spat (timeChange s p)))
    (α (spat (timeChange s p))) (inCoords Q (spat (timeChange s p))) * _ = _
  rw [timeChange_space,affA_conj (by positivity) hv,inv_pow,Real.sq_sqrt hs.le,
    inv_inv,Matrix.transpose_one,Matrix.one_mulVec,zero_add,Matrix.one_mul,Matrix.mul_one]
  rfl

theorem time_inv (hs : 0 < s) (hq : (Q x).PosDef) :
    (timeNormalizedMetric Q s x)⁻¹ = s • (Q x)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [timeNormalizedMetric,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    inv_mul_cancel₀ hs.ne',one_smul,Matrix.mul_nonsing_inv _ hq.det_pos.ne'.isUnit]

theorem time_volume (hs : 0 < s) (B : Mat3) :
    √((s⁻¹ • B).det) = (√s)⁻¹^3 * √(B.det) := by
  have he : (s⁻¹)^3 = ((√s)⁻¹^3)^2 := by
    rw [← pow_mul,mul_comm,pow_mul,inv_pow (√s) 2,Real.sq_sqrt hs.le]
  rw [Matrix.det_smul,Fintype.card_fin,Real.sqrt_mul (by positivity),
    he,Real.sqrt_sq (by positivity)]

theorem time_twistComp (hs : 0 < s) (hq : (Q x).PosDef) (v w : Scalar) (d : ℝ)
    (i j : Fin 3) :
    twistComp (inCoords (timeNormalizedMetric Q s))
      (inCoords (fun y => (timeNormalizedMetric Q s y)⁻¹))
      (inCoords (timeNorm v s)) (inCoords (timeTwist w s d)) (vec x) i j =
      √s * twistComp (inCoords Q) (inCoords (fun y => (Q y)⁻¹))
        (inCoords v) (inCoords w) (vec x) i j := by
  have he (k : Fin 3) : pd k (inCoords (timeTwist w s d)) (vec x) =
      s⁻¹ * pd k (inCoords w) (vec x) := by
    change pd k (fun y => s⁻¹ * (inCoords w y - d)) (vec x) = _
    rw [pd_smul_const (inv_ne_zero hs.ne'),pd,pd,fderiv_sub_const]
  have hI : inCoords (fun y => (timeNormalizedMetric Q s y)⁻¹) (vec x) = s • (Q x)⁻¹ :=
    time_inv hs hq
  have hQ : inCoords (timeNormalizedMetric Q s) (vec x) = s⁻¹ • Q x := rfl
  have hV : inCoords (timeNorm v s) (vec x) = s⁻¹ * v x := rfl
  rw [twistComp,twistComp]
  simp only [he,hI,hQ,hV,time_volume hs,Matrix.smul_apply,smul_eq_mul]
  have hi (a b c : ℝ) : a * (s * b) * (s⁻¹ * c) = a * b * c := by field_simp
  simp only [hi]
  rw [mul_pow,mul_inv,inv_pow s 2,inv_inv]
  simp only [inCoords,coordMap_vec]
  have hsq : (√s)^2 = s := Real.sq_sqrt hs.le
  have hc : (√s)⁻¹^3 * s^2 = √s := by
    rw [show s^2 = (√s)^4 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,hsq]]
    have hp : 0 < √s := Real.sqrt_pos.mpr hs
    field_simp
  linear_combination √((Q x).det) * (v x ^ 2)⁻¹ *
    (∑ k, ∑ l, levi i j k * (Q x)⁻¹ k l * pd l (inCoords w) (vec x)) * hc

theorem time_derivative (hs : 0 < s) (α : Coords → Coords) (z : Coords) (i j : Fin 3) :
    pd i (fun y => timeShift α s y j) z = √s * pd i (fun y => α y j) z :=
  pd_smul_const (Real.sqrt_pos.mpr hs).ne' i

theorem timeShift_smooth {m : WithTop ℕ∞} {z : Coords} (s : ℝ) (h : ContDiffAt ℝ m α z) :
    ContDiffAt ℝ m (timeShift α s) z :=
  (contDiffAt_const (c:=√s)).smul h

theorem VacuumAt.time (hs : 0 < s) (d : ℝ)
    (h : ∀ᶠ y in 𝓝 x, VacuumAt Q v w α y) :
    VacuumAt (timeNormalizedMetric Q s) (timeNorm v s) (timeTwist w s d) (timeShift α s) x := by
  have hx := h.self_of_nhds
  have hm := VacuumAt.metricC3 h
  have hp := mul_pos (inv_pos.mpr hs) hx.lapse
  have hn : ContDiffAt ℝ 3 (timeNorm v s) x := contDiffAt_const.mul hx.norm
  refine ⟨hx.positive.smul (inv_pos.mpr hs),hp,?_,hn,
    contDiffAt_const.mul (hx.potential.sub contDiffAt_const),timeShift_smooth _ hx.shift,?_,?_⟩
  · exact fun i j => contDiffAt_const.mul (hx.metric i j)
  · intro i j
    rw [time_derivative hs,time_derivative hs,← mul_sub,hx.twist,time_twistComp hs hx.positive,
      mul_neg]
  · let p := slice (vec x)
    have he : spat p = vec x := spat_slice _
    have hf : timeChange s p = p := timeChange_slice _ _
    have hg : MetricC3 (stat4 (inCoords v) α (inCoords Q))
        (fun q => (stat4 (inCoords v) α (inCoords Q) q)⁻¹) (timeChange s p) := by
      rw [hf]
      refine Punctured.metricC3_literal (metricC3_stat4 (γi:=inCoords (fun x => (Q x)⁻¹))
        ?_ ?_ ?_ ?_)
      · rw [he]
        exact hx.norm.comp _ coordMap.contDiff.contDiffAt
      · rw [he]
        exact hx.lapse.ne'
      · rw [he]
        exact contDiffAt_pi.mp hx.shift
      · rw [he]
        exact hm
    have h' := hm.smul_metric (inv_ne_zero hs.ne')
    refine Punctured.vacuum_pullback (F:=timeChange s) (z:=p) ?_ hg
      ((timeChange_smooth s).contDiffAt.of_le (by simp)) ?_ ?_
    · refine Punctured.metricC3_literal (metricC3_stat4 (γi:=fun y =>
        (s⁻¹)⁻¹ • inCoords (fun x => (Q x)⁻¹) y) ?_ ?_ ?_ ?_)
      · rw [he]
        exact hn.comp _ coordMap.contDiff.contDiffAt
      · rw [he]
        exact hp.ne'
      · rw [he]
        exact contDiffAt_pi.mp (timeShift_smooth _ hx.shift)
      · rw [he]
        exact h'
    · have hv : ∀ᶠ z in 𝓝 (spat p), inCoords v z ≠ 0 := by
        rw [he]
        exact coordMap.continuous.continuousAt.eventually (h.mono fun _ hy => hy.lapse.ne')
      exact (eventually_spat hv).mono fun q hq => timeChange_pull hs Q v α q hq
    · rw [hf]
      exact hx.ricci

end StationaryEnds.Completion.Coupled.Ernst
