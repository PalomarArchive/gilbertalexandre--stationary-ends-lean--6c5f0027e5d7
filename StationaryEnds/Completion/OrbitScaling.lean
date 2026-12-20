module

public import StationaryEnds.Completion.OrbitNormalization
public import StationaryEnds.Theorem1Classification

/-! # Time normalization and the corresponding spatial homothety

If the old squared lapse has limit s, use the new time t' = √s t
and spatial coordinates y' = y / √s. In these coordinates the factor
s⁻¹ in the compactification metric cancels the two spatial Jacobians.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic Matrix Eikonal Theorem1
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {Q : MetricField} {v w : Scalar} {b s d : ℝ} {x : R3}

theorem dilation_tendsto (hb : 0 < b) :
    Tendsto (fun x : R3 => b • x) ADM.infinity ADM.infinity := by
  rw [ADM.infinity,tendsto_comap_iff]
  simp only [Function.comp_def,norm_smul,Real.norm_of_nonneg hb.le]
  exact cartesian.large.const_mul_atTop hb

theorem dilation_growth {p : ℝ} (hv : Growth cartesian p v) (hb : 0 < b) :
    Growth cartesian p (fun x => v (b • x)) := by
  obtain ⟨C,hC,h⟩ := hv
  refine ⟨C * b ^ p,by positivity,?_⟩
  filter_upwards [(dilation_tendsto hb).eventually h] with x hx
  change ‖v (b • x)‖ ≤ C * ‖b • x‖ ^ p at hx
  rw [norm_smul,Real.norm_of_nonneg hb.le,Real.mul_rpow hb.le (norm_nonneg x),← mul_assoc] at hx
  exact hx

theorem FlatChart.dilate (h : FlatChart Q) (hb : 0 < b) :
    FlatChart (fun x => Q (b • x)) := by
  have ht := dilation_tendsto hb
  refine ⟨ht.eventually h.symmetric,?_,?_⟩
  · filter_upwards [ht.eventually h.smooth] with x hx
    exact fun i j => (hx i j).comp x ((b • ContinuousLinearMap.id ℝ R3).contDiff.contDiffAt)
  · intro i j m
    apply ((h.derivatives i j m).comp ht).congr'
    filter_upwards with x
    let f := fun y => Q y i j - (1:Mat3) i j
    change ‖b • x‖ ^ m * ‖iteratedFDeriv ℝ m f (b • x)‖ =
      ‖x‖ ^ m * ‖iteratedFDeriv ℝ m (fun z => f (b • z)) x‖
    rw [derivative_dilation f m hb.ne',norm_smul,norm_smul,mul_pow,norm_pow]
    ring

theorem orbit_hom {V W : Coords → ℝ} {γ γi : Coords → Mat3} {z : Coords}
    (hb : 0 < b) (h : OrbitEquations γ γi V W (b • z)) :
    OrbitEquations (fun y => γ (b • y)) (fun y => γi (b • y))
      (fun y => V (b • y)) (fun y => W (b • y)) z := by
  have hg (f : Coords → ℝ) : grad (fun y => f (b • y)) z = b • grad f (b • z) :=
    funext fun i => pd_hom hb.ne' z i
  have hl (f : Coords → ℝ) :
      covLap (fun y => γ (b • y)) (fun y => γi (b • y)) (fun y => f (b • y)) z =
      b^2 * covLap γ γi f (b • z) := by
    simpa only [one_mul] using covLap_hom (g:=γ) (gi:=γi) (Y:=f) hb.ne' 1 z
  constructor
  · intro i j
    rw [ricci_hom hb.ne',h.ric]
    simp only [pd_hom hb.ne',smul_eq_mul]
    ring
  · rw [hl,h.norm,hg,hg]
    simp only [invQuad_smul_left,invQuad_smul_right]
    ring
  · rw [hl,h.twist,hg,hg,invQuad_smul_left,invQuad_smul_right]
    ring

theorem StationaryAt.dilate (hb : 0 < b) (h : StationaryAt Q v w (b • x)) :
    StationaryAt (fun y => Q (b • y)) (fun y => v (b • y)) (fun y => w (b • y)) x := by
  refine ⟨h.positive,h.lapse,h.norm.comp x ((b • ContinuousLinearMap.id ℝ R3).contDiff.contDiffAt),
    h.potential.comp x ((b • ContinuousLinearMap.id ℝ R3).contDiff.contDiffAt),?_⟩
  have hd : ∀ {Y : Type} (f : R3 → Y),
      inCoords (fun y => f (b • y)) = fun z => inCoords f (b • z) := by
    intro Y f
    ext z
    simp [inCoords]
  rw [hd Q,hd (fun y => (Q y)⁻¹),hd v,hd w]
  exact orbit_hom hb h.orbit

/-- Coordinate expression of the orbit metric after changing the
Killing generator to one with unit norm at infinity. -/
noncomputable def scaledMetric (Q : MetricField) (s : ℝ) (x : R3) : Mat3 :=
  Q (Real.sqrt s • x)

noncomputable def scaledLapse (v : Scalar) (s : ℝ) (x : R3) : ℝ :=
  s⁻¹ * v (Real.sqrt s • x)

noncomputable def scaledTwist (w : Scalar) (s d : ℝ) (x : R3) : ℝ :=
  s⁻¹ * (w (Real.sqrt s • x) - d)

theorem scaled_metric_pull (Q : MetricField) (hs : 0 < s) :
    physicalForm (scaledMetric Q s) =
      fun x => s⁻¹ • pullForm (physicalForm Q) (fun y => Real.sqrt s • y) x := by
  ext x u v
  have hd : fderiv ℝ (fun y : R3 => Real.sqrt s • y) x =
      Real.sqrt s • ContinuousLinearMap.id ℝ R3 :=
    (Real.sqrt s • ContinuousLinearMap.id ℝ R3).hasFDerivAt.fderiv
  rw [smul_apply,smul_apply,smul_eq_mul,pullForm_apply,hd]
  simp only [smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  change _ = s⁻¹ * (Real.sqrt s * (Real.sqrt s *
    physicalForm (scaledMetric Q s) x u v))
  rw [← mul_assoc (Real.sqrt s),← sq,Real.sq_sqrt hs.le,inv_mul_cancel_left₀ hs.ne']

/-- Normalization at the limiting hyperbolic target point. -/
structure Normalization (Q : MetricField) (v w : Scalar) (s d : ℝ) : Prop where
  positive : 0 < s
  lapse : Tendsto v ADM.infinity (𝓝 s)
  twist : Tendsto w ADM.infinity (𝓝 d)
  flat : FlatChart (scaledMetric Q s)
  stationary : ∀ᶠ x in ADM.infinity,
    StationaryAt (scaledMetric Q s) (scaledLapse v s) (scaledTwist w s d) x
  rate : ∀ k, Growth cartesian (-(3/4))
    (hansenPair (scaledLapse v s) (scaledTwist w s d) k)

theorem FlatChart.normalize (h : FlatChart Q)
    (ho : ∀ᶠ x in ADM.infinity, StationaryAt Q v w x) :
    ∃ s d, Normalization Q v w s d := by
  obtain ⟨s,d,hs,hv,hw,hz⟩ := Orbit.limits h ho
    (show (0:ℝ) < 3/4 by norm_num) (by norm_num)
  have hb := Real.sqrt_pos.mpr hs
  refine ⟨s,d,hs,hv,hw,h.dilate hb,?_,?_⟩
  · exact ((dilation_tendsto hb).eventually ho).mono fun _ hx =>
      StationaryAt.dilate hb (hx.normalize hs d)
  · intro k
    fin_cases k
    · exact dilation_growth (hz 0) hb
    · exact dilation_growth (hz 1) hb

/-- The coordinate transformation from normalized spacetime coordinates
to the original ones, including the spatial homothety. -/
noncomputable def timeMap (s : ℝ) : (Fin 4 → ℝ) → Fin 4 → ℝ :=
  affMap 0 (affA (Real.sqrt s)⁻¹ 0 (Real.sqrt s • (1:Mat3)))

noncomputable def scaledShift (α : Coords → Coords) (s : ℝ) (z : Coords) : Coords :=
  s • α (Real.sqrt s • z)

theorem timeMap_spatial (s : ℝ) (p : Fin 4 → ℝ) :
    spat (timeMap s p) = Real.sqrt s • spat p := by
  rw [timeMap,spat_affMap,affMap]
  rw [show spat 0 = (0:Coords) from rfl,zero_add,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem timeMap_time (s : ℝ) (p : Fin 4 → ℝ) :
    timeMap s p 0 = (Real.sqrt s)⁻¹ * p 0 := by
  simp [timeMap,affMap,affA,dotProduct,Fin.sum_univ_four]

theorem timeMap_nonsingular (hs : 0 < s) (p : Fin 4 → ℝ) :
    0 < (jacMat (timeMap s) p).det := by
  rw [timeMap,jacMat_affMap,det_affA,Matrix.det_smul,Matrix.det_one]
  positivity

/-- The normalized fields give exactly the pullback of the spacetime
metric in the original spacetime chart. -/
theorem scaled_spacetime (hs : 0 < s) (α : Coords → Coords) (Q : MetricField)
    (p : Fin 4 → ℝ) (hv : v (Real.sqrt s • coordMap (spat p)) ≠ 0) :
    pullMetric (timeMap s) (stat4 (inCoords v) α (inCoords Q)) p =
      stat4 (inCoords (scaledLapse v s)) (scaledShift α s) (inCoords (scaledMetric Q s)) p := by
  have hb := Real.sqrt_pos.mpr hs
  rw [pullMetric,stat4,timeMap_spatial,stat4,timeMap,jacMat_affMap]
  simp only [inCoords,map_smul,scaledLapse,scaledMetric,scaledShift]
  rw [affA_conj (inv_ne_zero hb.ne') hv]
  simp only [inv_inv,inv_pow,transpose_smul,transpose_one,
    Matrix.smul_mulVec,Matrix.one_mulVec,zero_add,smul_smul,← sq,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne',
    one_smul]

namespace Normalization

variable (h : Normalization Q v w s d)
include h

theorem normalized_limits : Tendsto (scaledLapse v s) ADM.infinity (𝓝 1) ∧
    Tendsto (scaledTwist w s d) ADM.infinity (𝓝 0) :=
  Orbit.limits_of_decay h.stationary (by norm_num : (0:ℝ) < 3/4) h.rate

theorem unique {s' d' : ℝ} (h' : Normalization Q v w s' d') :
    s = s' ∧ d = d' := by
  let _ : ADM.infinity.NeBot := Orbit.axis_tendsto.neBot
  exact ⟨tendsto_nhds_unique h.lapse h'.lapse,tendsto_nhds_unique h.twist h'.twist⟩

theorem unchanged_orbit : ∀ᶠ x in ADM.infinity, (scaledLapse v s x)⁻¹ •
    physicalForm (scaledMetric Q s) x =
    pullForm (fun y => (v y)⁻¹ • physicalForm Q y) (fun y => Real.sqrt s • y) x := by
  filter_upwards with x
  rw [scaled_metric_pull Q h.positive,scaledLapse,smul_smul,_root_.mul_inv_rev,inv_inv,mul_assoc,
    mul_inv_cancel₀ h.positive.ne',mul_one]
  ext u t
  rw [smul_apply,smul_apply,pullForm_apply,pullForm_apply,smul_apply,smul_apply]

end Normalization

end StationaryEnds.Completion.Coupled.Ernst
