module

public import StationaryEnds.Completion.RawCompletion
public import StationaryEnds.Completion.ExteriorOrientation

/-!
# Orientation of the complete radial chart

The Jacobian of a smooth exterior coordinate change has constant
nonzero sign on a large Euclidean exterior. Negating all three radial
coordinates, when needed, preserves the full set of metric and potential
estimates and makes the physical spatial change orientation preserving.
The only remaining orientation reversal is the Kelvin inversion.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic Matrix Eikonal
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {Q : MetricField} {Z : Pair} {Y : R3 → R3}

theorem jac_chain {F G : Coords → Coords} {z : Coords}
    (hg : DifferentiableAt ℝ G (F z)) (hf : DifferentiableAt ℝ F z) :
    jacMat (G ∘ F) z = jacMat G (F z) * jacMat F z := by
  ext i j
  change pd j (fun y => G (F y) i) z = _
  rw [pd_comp (f:=fun y => G y i) (differentiableAt_pi.mp hg i) hf,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem jac_regular {F G : Coords → Coords} {z : Coords}
    (hg : DifferentiableAt ℝ G (F z)) (hf : DifferentiableAt ℝ F z)
    (he : G ∘ F =ᶠ[𝓝 z] id) : (jacMat F z).det ≠ 0 := by
  have hi : jacMat G (F z) * jacMat F z = 1 := by
    rw [← jac_chain hg hf]
    ext i j
    rw [jacMat_apply_eq (hg.comp z hf),he.fderiv_eq,fderiv_id]
    simp [Matrix.one_apply,Pi.single_apply]
  exact (Matrix.isUnit_det_of_left_inverse hi).ne_zero

theorem SmoothExterior.jacobian_ne (h : SmoothExterior Y) :
    ∀ᶠ x in infinity, (jacMat (ADM.inCoords Y) (vec x)).det ≠ 0 := by
  obtain ⟨X,_,hs,hl,_⟩ := h.inverse
  filter_upwards [h.smooth,h.forward.eventually hs,ADM.eventually_local hl] with x hx hx' he
  apply jac_regular (G:=ADM.inCoords X)
  · exact (ADM.smooth_inCoords hx').differentiableAt (by simp)
  · exact (ADM.smooth_inCoords hx).differentiableAt (by simp)
  · filter_upwards [coordMap.continuous.continuousAt.eventually he] with z hz
    exact (congrArg vec hz).trans (vec_coordMap z)

theorem SmoothExterior.jacobian_sign (h : SmoothExterior Y) :
    (∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords Y) (vec x)).det) ∨
    (∀ᶠ x in infinity, (jacMat (ADM.inCoords Y) (vec x)).det < 0) := by
  obtain ⟨R,hr,he⟩ := ADM.eventually_iff.mp (h.jacobian_ne.and h.smooth)
  let T := {x : R3 | ‖x‖ ∈ Ioi R}
  let f : R3 → ℝ := fun x => (jacMat (ADM.inCoords Y) (vec x)).det
  have hc : ContinuousOn f T := by
    intro x hx
    have hd : ContDiffAt ℝ ∞ (ADM.inCoords Y) (vec x) := ADM.smooth_inCoords (he x hx).2
    have hj : ContinuousAt (jacMat (ADM.inCoords Y)) (vec x) :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        (contDiffAt_jacMat hd (m:=1) (by simp) i j).continuousAt
    exact ((continuous_id.matrix_det.continuousAt.comp hj).comp
      coordMap.symm.continuous.continuousAt).continuousWithinAt
  have hT : IsPreconnected T :=
    RiemannianAppendix.preconnected_norm_shell isPreconnected_Ioi (Ioi_subset_Ioi hr.le)
  by_cases ha : ∀ x ∈ T, 0 < f x
  · exact Or.inl (ADM.eventually_iff.mpr ⟨R,hr,ha⟩)
  push Not at ha
  obtain ⟨a,ha,hf⟩ := ha
  right
  filter_upwards [ADM.eventually_gt R] with x hx
  change f x < 0
  by_contra! hfx
  obtain ⟨b,hb,hb'⟩ := hT.intermediate_value ha (show x ∈ T from hx) hc
    (show (0:ℝ) ∈ Icc (f a) (f x) from ⟨hf,hfx⟩)
  exact (he b hb).1 hb'

theorem SmoothExterior.negation : SmoothExterior (fun x => -x) := by
  have ht : Tendsto (fun x : R3 => -x) infinity infinity := by
    rw [ADM.infinity,tendsto_comap_iff]
    simp only [Function.comp_def,norm_neg]
    exact tendsto_comap
  have hs : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ (fun x : R3 => -x) x :=
    Eventually.of_forall fun _ => contDiffAt_id.neg
  exact ⟨ht,hs,fun x => -x,ht,hs,Eventually.of_forall neg_neg,Eventually.of_forall neg_neg⟩

theorem EntryEstimates.negate (h : EntryEstimates Q Z Y) :
    EntryEstimates Q Z (Y ∘ fun x => -x) := by
  have hl : ∀ᶠ x in cartesian.tail, cartesian.radius x / 2 ≤ cartesian.radius (-x) := by
    filter_upwards with x
    change ‖x‖ / 2 ≤ ‖-x‖
    rw [norm_neg]
    exact half_le_self (norm_nonneg x)
  have hn := SmoothExterior.negation
  have hp : pullForm (physicalForm Q) (Y ∘ fun x => -x) =ᶠ[infinity]
      (fun x => pullForm (physicalForm Q) Y (-x)) := by
    filter_upwards [h.chart.pull hn (physicalForm Q)] with x hx
    rw [hx]
    ext a b
    rw [pullForm_apply,show (fun x : R3 => -x) = -id from rfl,fderiv_neg,fderiv_id]
    simp
  refine ⟨h.chart.comp hn,?_,?_,?_⟩
  · intro n
    exact ((h.metric n).comp (Estimate.cartesian_id n).neg (by norm_num)
      hn.forward hl).congr (hp.symm.mono fun _ he => congrArg (· - flatForm) he)
  · filter_upwards [hn.forward.eventually h.radial,hp] with x hx he
    intro a
    rw [he]
    simpa using hx a
  · intro n k
    exact (h.potential n k).comp (Estimate.cartesian_id n).neg (by norm_num) hn.forward hl

theorem jac_antipodal (z : Coords) : jacMat (fun y => -y) z = -(1:Mat3) := by
  ext i j
  rw [jacMat_apply_eq (Φ:=fun y : Coords => -y) differentiableAt_id.neg,show (fun y : Coords => -y) = -id from rfl,
    fderiv_neg,fderiv_id]
  simp [Pi.single_apply,Matrix.one_apply]

theorem EntryEstimates.orient (h : EntryEstimates Q Z Y) :
    ∃ X, EntryEstimates Q Z X ∧
      ∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords X) (vec x)).det := by
  rcases h.chart.jacobian_sign with hp | hn
  · exact ⟨Y,h,hp⟩
  refine ⟨_,h.negate,?_⟩
  have he : ADM.inCoords (Y ∘ fun x => -x) = ADM.inCoords Y ∘ (fun z => -z) := by
    ext z
    simp only [Function.comp_apply,ADM.inCoords,map_neg]
  filter_upwards [SmoothExterior.negation.forward.eventually (hn.and h.chart.smooth)]
    with x hx
  have hy : ContDiffAt ℝ ∞ (ADM.inCoords Y) (-(vec x)) := by
    apply ADM.smooth_inCoords
    rw [map_neg]
    exact hx.2
  rw [he,jac_chain (hy.differentiableAt (by simp)) differentiableAt_id.neg,
    jac_antipodal,det_mul,det_neg,det_one]
  norm_num
  simpa using! hx.1

/-- The physical orientation fixes the sign of the Kelvin twist. -/
theorem SmoothExterior.opposite (h : SmoothExterior Y)
    (ho : ∀ᶠ x in infinity, 0 < (jacMat (ADM.inCoords Y) (vec x)).det) : Opposite Y := by
  open StationaryEnds.Punctured in
    filter_upwards [puncture_nonzero,kelvin_out.eventually
      (coordMap_beyond.eventually (ho.and h.smooth))] with x hx hy
  have ha := (ADM.smooth_inCoords (x:=StationaryEnds.kelvin x) hy.2).differentiableAt (by simp)
  have hb := (contDiffAt_kelvin (k:=1) (radS_pos hx).ne').differentiableAt one_ne_zero
  have hh : 0 < (jacMat (ADM.inCoords Y) (StationaryEnds.kelvin x)).det := hy.1
  rw [radialChange,jac_chain ha hb,det_mul,abs_mul,abs_of_pos hh]
  linear_combination (jacMat (ADM.inCoords Y) (StationaryEnds.kelvin x)).det * StationaryEnds.Punctured.kelvin_sign x hx

end StationaryEnds.Completion.Coupled.Ernst
