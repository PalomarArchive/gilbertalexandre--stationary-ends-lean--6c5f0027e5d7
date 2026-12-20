module

public import StationaryEnds.Completion.Exteriors

/-!
# Analytic completion in the original physical variables

The spatial chart change acts on the entire physical metric and both
Hansen potentials. No coordinate decay of the original coefficients is
used. The constant rescaling of the norm and twist is accompanied by
the matching rescaling of the metric.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open Filter Topology Set Metric Elliptic Punctured Matrix Eikonal
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {Q : MetricField} {v w : Scalar} {s d : ℝ} {x : R3} {Y : R3 → R3}

theorem StationaryAt.rescale (h : ∀ᶠ z in 𝓝 x, StationaryAt Q v w z) (hs : 0 < s) :
    StationaryAt (timeNormalizedMetric Q s) v w x := by
  have hc := inv_ne_zero hs.ne'
  let g := inCoords Q
  let gi := inCoords (fun y => (Q y)⁻¹)
  have hi : inCoords (fun y => (timeNormalizedMetric Q s y)⁻¹) =ᶠ[𝓝 (vec x)]
      (fun z => (s⁻¹)⁻¹ • gi z) := by
    filter_upwards [coordMap.continuous.continuousAt.eventually h] with z hz
    change (s⁻¹ • Q (coordMap z))⁻¹ = (s⁻¹)⁻¹ • (Q (coordMap z))⁻¹
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_nonsing_inv _ hz.positive.det_pos.ne'.isUnit,
      smul_smul,mul_inv_cancel₀ hc,one_smul]
  have hg : inCoords (timeNormalizedMetric Q s) = fun z => s⁻¹ • g z := rfl
  have ht := h.self_of_nhds
  refine ⟨ht.positive.smul (inv_pos.mpr hs),ht.lapse,ht.norm,ht.potential,?_⟩
  rw [hg]
  constructor
  · intro i j
    rw [ricci_congr (EventuallyEq.refl _ _) hi,ricci_smul hc]
    exact ht.orbit.ric i j
  · rw [covLap_congr (gi':=fun z => (s⁻¹)⁻¹ • gi z) (EventuallyEq.refl _ _) hi.eq_of_nhds,
      covLap_smul hc,hi.eq_of_nhds]
    unfold g gi
    rw [ht.orbit.norm,invQuad_smul_mat,invQuad_smul_mat]
    ring
  · rw [covLap_congr (gi':=fun z => (s⁻¹)⁻¹ • gi z) (EventuallyEq.refl _ _) hi.eq_of_nhds,
      covLap_smul hc,hi.eq_of_nhds]
    unfold g gi
    rw [ht.orbit.twist,invQuad_smul_mat]
    ring

theorem EntryEstimates.analytic_hansen
    (h : EntryEstimates Q (hansenPair v w) Y)
    (ho : ∀ᶠ y in infinity, StationaryAt Q v w y)
    (hq : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun z => Q z i j) y) :
    AnalyticEnd Q (hansenPair v w) Y := by
  have hs : ∀ᶠ y in infinity, ∀ a b, pullForm (physicalForm Q) Y y a b =
      pullForm (physicalForm Q) Y y b a := by
    filter_upwards [h.chart.forward.eventually ho] with y hy
    intro a b
    rw [pullForm_apply,pullForm_apply]
    exact ADM.form_symm (q:=inCoords Q) (x:=Y y) hy.positive.isHermitian _ _
  let Z := hansenPair v w
  obtain ⟨R,hb⟩ := kelvin_bounds (Z:=fun k => Z k ∘ Y) (h.metric 5) hs h.radial
    (h.potential 5)
  have he : ∀ᶠ x in 𝓝[≠] (0:R3), CoordinateOrbit (pulledG Q Y)
      (fun y => (pulledG Q Y y)⁻¹) (pulledU Z Y) (vec x) := by
    have ht := h.chart.forward.comp ADM.invert_tendsto
    filter_upwards [ht.eventually (ADM.eventually_local ho),ht.eventually hq,
      ADM.invert_tendsto.eventually h.chart.smooth,eventually_punct hb.radius] with x hx hq' hy hx'
    have had : radialChange Y (vec x) = vec (Y (ADM.invert x)) := by
      rw [← vec_coordMap (radialChange Y (vec x)),radialChange_apply,coordMap_vec]
    apply PhysicalOrbit.change (z:=vec x) _ _ _ hb hx' (hy.of_le (by simp))
    · rw [had]
      exact hx.self_of_nhds.physical_orbit
    · rw [had]
      exact metricC3_inCoords (fun i j => (hq' i j).of_le (by simp))
        (hx.mono fun _ he => Matrix.mul_nonsing_inv _ he.positive.det_pos.ne'.isUnit)
        (hx.mono fun _ he => he.positive.isHermitian)
    · rw [had]
      intro k
      exact ((hx.self_of_nhds.smooth_hansen k).of_le
        (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp (vec (Y (ADM.invert x))) coordMap.contDiff.contDiffAt
  obtain ⟨r,hr,heq⟩ := punct_of_eventually he
  refine ⟨h.chart.kelvin,ExteriorCompletion.of_bounds (Y:=Y)
      (hb.restrict (lt_min hr hb.radius) (min_le_right _ _)) ?_ ?_⟩
  · exact fun x hx => heq x ⟨ball_subset_ball (min_le_left _ _) hx.1,hx.2⟩
  · exact h.chart.smooth.mono fun _ hy => hy.of_le (by simp)

/-- A completion referring to the normalized metric and potentials in
the original exterior coordinates, through the full coordinate map. -/
theorem EntryEstimates.analytic
    (h : EntryEstimates (timeNormalizedMetric Q s) (normalized v w s d) Y)
    (hs : 0 < s) (ho : ∀ᶠ y in infinity, StationaryAt Q v w y)
    (hq : ∀ᶠ y in infinity, ∀ i j, ContDiffAt ℝ ∞ (fun z => Q z i j) y) :
    AnalyticEnd (timeNormalizedMetric Q s) (normalized v w s d) Y := by
  have ho' : ∀ᶠ y in infinity, StationaryAt (timeNormalizedMetric Q s)
      (fun x => s⁻¹ * v x) (fun x => s⁻¹ * (w x - d)) y :=
    (ADM.eventually_local ho).mono fun _ hy => (StationaryAt.rescale hy hs).normalize hs d
  apply EntryEstimates.analytic_hansen h ho'
  filter_upwards [hq] with x hx
  exact fun i j => contDiffAt_const.mul (hx i j)

end StationaryEnds.Completion.Coupled.Ernst
