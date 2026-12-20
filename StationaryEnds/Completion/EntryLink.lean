module

public import StationaryEnds.Completion.EntrySpacetime
public import StationaryEnds.BareIsometry

/-!
# The compact chart as a spacetime isometry from a full product end

Composition with the normalized Kelvin chart gives exact inverse
maps on the product germs. The derivative sends the normalized
Killing field to the prescribed positive multiple of the physical
field and the determinant is negative because of inversion.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Matrix SectionChange StationaryEnds.Punctured

variable {Q : MetricField} {v w : Scalar} {α : Coords → Coords} {X Y : R3 → R3}
  {s d : ℝ}

theorem entryMap_space (s : ℝ) (X : R3 → R3) (p : Event) :
    spat (entryMap s X p) = ADM.inCoords X (spat p) := by
  rw [entryMap,Function.comp_apply,timeChange_space,spat_rise]

theorem entryMap_time (s : ℝ) (X : R3 → R3) (p : Event) :
    entryMap s X p 0 = (√s)⁻¹ * p 0 := by
  rw [entryMap,Function.comp_apply,timeChange_apply,Fin.cons_zero,zero_rise]

theorem exterior_space : Tendsto (coordMap ∘ spat) Marked.atEnd infinity := by
  rw [outer_eq]
  exact coordMap_beyond.comp tendsto_comap

theorem entryMap_tends (s : ℝ) (h : Tendsto X infinity infinity) :
    Tendsto (entryMap s X) Marked.atEnd Marked.atEnd := by
  rw [outer_eq,tendsto_comap_iff]
  simp only [Function.comp_def,entryMap_space]
  exact vec_infinity.comp (h.comp (coordMap_beyond.comp tendsto_comap))

theorem entryMap_smooth (s : ℝ) (h : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ X x) :
    ∀ᶠ p in Marked.atEnd, ContDiffAt ℝ ∞ (entryMap s X) p := by
  filter_upwards [exterior_space.eventually h] with p hp
  exact (timeChange_smooth s).contDiffAt.comp p (rise_smooth (ADM.smooth_inCoords hp))

theorem entryMap_inverse (hs : 0 < s) (h : Y ∘ X =ᶠ[infinity] id) :
    entryMap s⁻¹ Y ∘ entryMap s X =ᶠ[Marked.atEnd] id := by
  filter_upwards [exterior_space.eventually h] with p hp
  change Y (X (coordMap (spat p))) = coordMap (spat p) at hp
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Function.comp_apply,entryMap_time,entryMap_time,Real.sqrt_inv,inv_inv,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hs).ne']
    rfl
  | succ i =>
    change spat (entryMap s⁻¹ Y (entryMap s X p)) i = spat p i
    rw [entryMap_space,entryMap_space]
    exact congrFun (congrArg vec hp) i

theorem entryMap_time_deriv (h : SmoothExterior X) (s : ℝ) :
    Time Marked.atEnd (entryMap s X) (√s)⁻¹ := by
  filter_upwards [exterior_space.eventually h.smooth] with p hp
  have hc : ContDiffAt ℝ ∞ (ADM.inCoords X) (spat p) := ADM.smooth_inCoords hp
  have hd := (timeChange_smooth s).differentiable (by simp) (rise (ADM.inCoords X) p)
  rw [entryMap,fderiv_comp p hd ((rise_smooth hc).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,rise_time hc]
  ext i
  rw [vector,← jacMat_apply_eq hd,timeChange,jacMat_affMap]
  fin_cases i <;> simp [affA]

theorem entryMap_oriented (hs : 0 < s) (h : SmoothExterior X)
    (ho : ∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords X) (vec x)).det) :
    Oriented Marked.atEnd (entryMap s X) := by
  filter_upwards [exterior_space.eventually h.smooth,exterior_space.eventually ho] with p hp hj
  have hc : ContDiffAt ℝ ∞ (ADM.inCoords X) (spat p) := ADM.smooth_inCoords hp
  have hd := (timeChange_smooth s).differentiable (by simp) (rise (ADM.inCoords X) p)
  rw [entryMap,compose_jac hd ((rise_smooth hc).differentiableAt (by simp)),timeChange,
    jacMat_affMap,rise_jac (hc.differentiableAt (by simp)),det_mul,det_affA,det_affA,det_one,
    mul_one,one_mul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)) hj

theorem entryMap_future (hs : 0 < s) (h : SmoothExterior X)
    (hv : ∀ᶠ x in infinity, 0 < v x) (α : Coords → Coords) (Q : MetricField) :
    Future Marked.atEnd (stat4 (inCoords v) α (inCoords Q)) (entryMap s X) := by
  filter_upwards [entryMap_time_deriv h s,exterior_space.eventually (h.forward.eventually hv)]
    with p hp hj
  rw [hp,smul_dotProduct,vector_norm,stat4,stationaryMetric4D_zero_zero,entryMap_space,
    smul_eq_mul]
  exact mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr hj)

theorem entryMap_bare (hs : 0 < s) (h : SmoothExterior X)
    (hv : ∀ᶠ x in infinity, 0 < v x) (α : Coords → Coords) (Q : MetricField) :
    ∃ Y, Bare Marked.atEnd Marked.atEnd
      (stat4 (inCoords (entryNorm v s X)) (entryShift α s X) (inCoords (entryMetric Q s X)))
      (stat4 (inCoords v) α (inCoords Q)) (entryMap s X) (entryMap s⁻¹ Y) := by
  obtain ⟨Y,hy,hy',hl,hr⟩ := h.inverse
  refine ⟨Y,entryMap_tends s h.forward,entryMap_tends s⁻¹ hy,entryMap_inverse hs hl,?_,
    entryMap_smooth s h.smooth,entryMap_smooth s⁻¹ hy',?_⟩
  · simpa only [inv_inv] using entryMap_inverse (inv_pos.mpr hs) hr
  · filter_upwards [exterior_space.eventually h.smooth,exterior_space.eventually
      (h.forward.eventually hv)] with p hp hj using entryMap_pull hs Q v α (hp.of_le (by simp)) hj

/-- Product identification with the given vacuum end. The sign of
the determinant records the inversion at the added point. -/
structure Realizes (Q : MetricField) (v : Scalar) (α : Coords → Coords) (s : ℝ)
    (B : Compact) (Φ Ψ : Marked.Transform) : Prop where
  positive : 0 < s
  bare : Bare innerEnd Marked.atEnd B.metric (stat4 (inCoords v) α (inCoords Q)) Φ Ψ
  time : Time innerEnd Φ (√s)⁻¹
  future : Future innerEnd (stat4 (inCoords v) α (inCoords Q)) Φ
  opposite : ∀ᶠ p in innerEnd, (jacMat Φ p).det < 0

theorem rise_opposite {Y : R3 → R3} {g h : Spacetime} {Ψ : Marked.Transform}
    (hd : KelvinDiffeo ∞ (Y ∘ ADM.invert)) (hs : Opposite Y)
    (hc : Link innerEnd Marked.atEnd g h (rise (radialChange Y)) Ψ) :
    ∀ᶠ p in innerEnd, (jacMat (rise (radialChange Y)) p).det < 0 := by
  filter_upwards [hc.bare.jacobian inner_stable,tendsto_comap.eventually hs,
    tendsto_comap.eventually (ChartChange.smooth hd)] with p hp ho hh
  have he := congrArg Matrix.det hp
  rw [det_mul,det_one] at he
  refine lt_of_le_of_ne ?_ (right_ne_zero_of_mul_eq_one he)
  rw [rise_jac (hh.differentiableAt (by simp)),det_affA,one_mul,ho,neg_one_mul]
  exact neg_nonpos.mpr (abs_nonneg _)

theorem EntryEstimates.realizes
    (h : EntryEstimates (timeNormalizedMetric Q s) (normalized v w s d) X) (hs : 0 < s)
    (ho : ∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords X) (vec x)).det)
    (hv : ∀ᶠ x in infinity, VacuumAt Q v w α x)
    (ha : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ α (vec x)) :
    ∃ (B : Compact) (Y : R3 → R3) (Ψ : Marked.Transform), B.Ω = radS ∧ B.g = inCoords (pulledG (entryMetric Q s X) id) ∧
      Realizes Q v α s B
        (entryMap s X ∘ rise (radialChange id)) (Ψ ∘ entryMap s⁻¹ Y) := by
  obtain ⟨u,_,_,B,_,he,hg,_,_,_,hc⟩ := h.compactifies hs ho hv ha
  have hp := hv.mono fun _ hy => hy.lapse
  obtain ⟨Y,hy⟩ := entryMap_bare hs h.chart hp α Q
  refine ⟨B,Y,rise (ADM.inCoords u.chart.symm),he,hg,hs,hc.bare.compose hy,?_,
    hc.compose_future hy (entryMap_future hs h.chart hp α Q),?_⟩
  · simpa only [one_mul] using hc.bare.compose_time hy hc.preserves_time
      (entryMap_time_deriv h.chart s)
  · filter_upwards [hc.diff,hc.sends.eventually hy.diff,rise_opposite u opposite_id hc,
      hc.sends.eventually (entryMap_oriented hs h.chart ho)] with p hf hh hi hj
    rw [compose_jac hh hf,det_mul]
    exact mul_neg_of_pos_of_neg hj hi

end StationaryEnds.Completion.Coupled.Ernst
