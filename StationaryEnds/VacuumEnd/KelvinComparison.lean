module

public import StationaryEnds.VacuumEnd.KelvinTransition

/-!
# Smooth comparison of completed radial charts

The exterior isometry is assumed only C², with differentiable inverse.
The geodesic compactifications of the constructed ends yield the smooth
background metrics needed for the conformal isometry equations.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix Set
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- A smooth positive definite metric on some neighborhood of the added point. -/
def GermMetric (q : Coefficients) : Prop :=
  ∀ᶠ x in 𝓝 (0 : Coord), (q x).PosDef ∧ ∀ i j, ContDiffAt ℝ ∞ (fun z => q z i j) x

variable {q q' : Coefficients} {F G : E3 → E3}

theorem GermMetric.smooth (h : GermMetric q) : SmoothMetric q (fun y => (q y)⁻¹) :=
  smooth_metric_of_posdef h.self_of_nhds.2 (h.mono fun _ hx => hx.1)

theorem GermMetric.physical (h : GermMetric q) :
    ∀ᶠ x in 𝓝 (0 : Coord), x ≠ 0 →
      (∀ᶠ z in 𝓝 x, (confMetric invSq q z).PosDef) ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun z => confMetric invSq q z i j) x := by
  filter_upwards [h.eventually_nhds] with x hx hn
  constructor
  · filter_upwards [hx, isOpen_compl_singleton.mem_nhds
      (show x ∈ ({0} : Set Coord)ᶜ from hn)] with z hz hz0
    exact hz.1.smul (inv_pos.mpr (sq_pos_of_ne_zero (by
      rw [← radS_eq_sqR]
      exact radS_ne_zero_of_ne hz0)))
  · intro i j
    have hi : ContDiffAt ℝ ∞ invSq x := by
      have hs : sqR x ≠ 0 := by rw [← radS_eq_sqR]; exact radS_ne_zero_of_ne hn
      exact ((contDiff_sqR.contDiffAt.pow 2).inv (pow_ne_zero 2 hs)).of_le le_top
    exact hi.mul (hx.self_of_nhds.2 i j)

theorem constructed_germ_metric {U : Pot2} (hU : ‖U‖ ≤ delta0) (ρ : ℝ) :
    GermMetric (undilMat ρ (gEv U)) := by
  obtain ⟨r, hr, hb, hnear⟩ := exists_radius U
  have hD := compactData_U hU hr hb hnear
  have ht : Tendsto (fun x : Coord => ρ⁻¹ • x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : Coord => ρ⁻¹ • x) := by fun_prop
    have h := hc.tendsto 0
    rw [smul_zero] at h
    exact h
  have hin : ∀ᶠ z in 𝓝 (0 : Coord), eucR z < r :=
    continuous_eucR.continuousAt.eventually (gt_mem_nhds (by simpa [eucR, radS] using hr))
  filter_upwards [ht.eventually hin] with x hx
  exact ⟨posDef_of_near_one (gEv_transpose hU _) (hnear _ hx), fun i j =>
    (hD.smoothG _ hx i j).comp x (contDiffAt_id.const_smul _)⟩

/-- The transition in compact coordinates. -/
noncomputable def addedMap (F : E3 → E3) := inCoords (invertedMap F)

/-- Ratio of target to source defining functions in the same coordinates. -/
noncomputable def addedRatio (F : E3 → E3) (x : Coord) : ℝ := invertedFactor F (toLpL x)

@[simp] theorem addedMap_zero (F : E3 → E3) : addedMap F 0 = 0 := by
  simp [addedMap, inCoords, invertedMap]

@[simp] theorem addedRatio_zero (F : E3 → E3) : addedRatio F 0 = 1 := by
  simp [addedRatio, invertedFactor]

theorem addedRatio_defining {x : Coord} (hx : x ≠ 0) :
    radS (addedMap F x) = addedRatio F x * radS x := by
  rw [addedMap, (invertedMap_coord_eq hx).self_of_nhds, Function.comp_apply,
    Function.comp_apply, radS_kelvin, addedRatio, invertedFactor, ite_eq_right (toLpL_ne_zero hx),
    ← coord_inversion, norm_eq_eucR_ofLp, eucR_sq, norm_eq_eucR_ofLp, eucR_sq]
  change (radS (inCoords F (kelvin x)))⁻¹ =
    (radS x * radS (inCoords F (kelvin x)))⁻¹ * radS x
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (radS_ne_zero_of_ne hx), mul_one]

namespace ExteriorIsometry

variable (h : ExteriorIsometry (kelvinMetric q) (kelvinMetric q') F G)

include h

theorem nonzero_at_infinity :
    ∀ᶠ x in 𝓝[≠] (0 : Coord), inCoords F (kelvin x) ≠ 0 := by
  filter_upwards [inversion_to_infinity.eventually (h.sends.eventually (eventually_gt 0))]
    with x hx
  intro he
  have hz : F (toLpL (kelvin x)) = 0 := by
    simpa [inCoords, toLpL_apply, ofLpL_apply] using congrArg toLpL he
  exact (norm_pos_iff.mp hx) hz

theorem punctured_pullback :
    ∀ᶠ x in 𝓝[≠] (0 : Coord), ContDiffAt ℝ 2 (addedMap F) x ∧ addedMap F x ≠ 0 ∧
      pullMetric (addedMap F) (confMetric invSq q') x = confMetric invSq q x ∧
      pullMetric (addedMap F) q' x = confMetric (fun z => addedRatio F z ^ 2) q x := by
  filter_upwards [h.nonzero_at_infinity, inversion_to_infinity.eventually h.smooth,
    inversion_to_infinity.eventually h.pull, eventually_mem_nhdsWithin] with x hn hs hp hx
  have ha := invertedMap_punctured hx hn hs
  have he := invertedMap_physical_pull (show x ≠ 0 from hx) hn
    ((smooth_inCoords hs).differentiableAt (by norm_num))
    (pullMetric_coords (hs.differentiableAt (by norm_num)) hp)
  exact ⟨ha.1, ha.2, he, invertedMap_conformal hx hn he⟩

theorem added_left_inverse : addedMap G ∘ addedMap F =ᶠ[𝓝 (0 : Coord)] id := by
  have hi : addedMap G ∘ addedMap F =ᶠ[𝓝[≠] (0 : Coord)] id := by
    filter_upwards [h.nonzero_at_infinity, inversion_to_infinity.eventually h.left,
      eventually_mem_nhdsWithin] with x hn he hx
    have hx0 : x ≠ 0 := hx
    have hne : addedMap F x ≠ 0 := by
      rw [addedMap, (invertedMap_coord_eq hx0).self_of_nhds]
      exact kelvin_ne_zero hn
    have hg : inCoords G (inCoords F (kelvin x)) = kelvin x := by
      change G (F (toLpL (kelvin x))) = toLpL (kelvin x) at he
      exact congrArg ofLpL he
    change inCoords (invertedMap G) (addedMap F x) = x
    rw [(invertedMap_coord_eq hne).self_of_nhds,
      Function.comp_apply, Function.comp_apply, addedMap, (invertedMap_coord_eq hx0).self_of_nhds,
      Function.comp_apply, Function.comp_apply, double_inversion hn, hg, double_inversion hx0]
  filter_upwards [eventually_nhdsWithin_iff.mp hi] with x hx
  by_cases he : x = 0
  · simp [he]
  exact hx he

theorem smooth_puncture (hq : GermMetric q) (hq' : GermMetric q')
    (hF : ContinuousAt (addedMap F) 0) :
    ∀ᶠ x in 𝓝[≠] (0 : Coord), ContDiffAt ℝ ∞ (addedMap F) x := by
  have ht : Tendsto (addedMap F) (𝓝 0) (𝓝 0) := by simpa using hF.tendsto
  have hphis : pullMetric (addedMap F) (confMetric invSq q') =ᶠ[𝓝[≠] 0] confMetric invSq q :=
    h.punctured_pullback.mono fun _ hx => hx.2.2.1
  filter_upwards [h.punctured_pullback, punctured_local_eq hphis,
    hq.physical.filter_mono nhdsWithin_le_nhds,
    (ht.eventually hq'.physical).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with x hs he ha hb hx
  exact smooth_local_isometry (ha hx).2 (hb hs.2.1).2 (ha hx).1 (hb hs.2.1).1 hs.1 he

theorem smooth_added_map (hq : GermMetric q) (hq' : GermMetric q')
    (hF : ContDiffAt ℝ 1 (addedMap F) 0) (hc : ContDiffAt ℝ 1 (addedRatio F) 0) :
    ∀ᶠ x in 𝓝 (0 : Coord), ContDiffAt ℝ ∞ (addedMap F) x ∧
      ContDiffAt ℝ ∞ (addedRatio F) x ∧ 0 < addedRatio F x := by
  have hcp : ∀ᶠ x in 𝓝 (0 : Coord), 0 < addedRatio F x :=
    hc.continuousAt.eventually (lt_mem_nhds (by simp))
  have hp := h.smooth_puncture hq hq' hF.continuousAt
  have he : ∀ᶠ x in 𝓝[≠] (0 : Coord), ContDiffAt ℝ 4 (addedMap F) x ∧
      pullMetric (addedMap F) q' x = confMetric (fun z => addedRatio F z ^ 2) q x := by
    filter_upwards [hp, h.punctured_pullback] with x hs hx
    exact ⟨hs.of_le (by norm_num), hx.2.2.2⟩
  obtain ⟨hm, hr⟩ := smooth_extension_of_pullback hq.smooth hq'.smooth (addedMap_zero F)
    (by simp) hF (hc.pow 2) he
  have hr0 : ContDiffAt ℝ ∞ (addedRatio F) 0 := by
    refine (hr.sqrt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hcp] with x hx
    exact (Real.sqrt_sq hx.le).symm
  filter_upwards [hcp, eventually_nhdsWithin_iff.mp hp] with x hx hs
  by_cases hx0 : x = 0
  · subst x; exact ⟨hm, hr0, hx⟩
  have hradS : ContDiff ℝ ∞ radS := by rw [radS_eq_sqR_fun]; exact contDiff_sqR.of_le le_top
  have hsm := hs hx0
  refine ⟨hsm, ?_, hx⟩
  refine ((hradS.contDiffAt.comp x hsm).div hradS.contDiffAt
    (radS_ne_zero_of_ne hx0)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds
    (show x ∈ ({0} : Set Coord)ᶜ from hx0)] with y hy
  exact (eq_div_iff (radS_ne_zero_of_ne hy)).mpr (addedRatio_defining hy).symm

end ExteriorIsometry

/-- Entrywise continuity extends a punctured conformality identity to the center. -/
theorem pullback_across_point {f : Coord → Coord} {b : Coord → ℝ}
    (hq : SmoothMetric q (fun y => (q y)⁻¹))
    (hq' : SmoothMetric q' (fun y => (q' y)⁻¹))
    (h0 : f 0 = 0) (hf : ContDiffAt ℝ 1 f 0) (hb : ContinuousAt b 0)
    (he : pullMetric f q' =ᶠ[𝓝[≠] 0] confMetric b q) :
    pullMetric f q' =ᶠ[𝓝 0] confMetric b q := by
  filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
  by_cases hx0 : x = 0
  · subst x
    ext i j
    have hJ (a k : Fin 3) : ContDiffAt ℝ 0 (fun y => jacMat f y a k) 0 :=
      contDiffAt_jacMat hf (m := 0) (by simp) a k
    have hqF (a k : Fin 3) : ContDiffAt ℝ 0 (fun y => q' (f y) a k) 0 := by
      have ht : ContDiffAt ℝ 0 (fun y => q' y a k) (f 0) := by
        rw [h0]
        exact (hq'.smooth a k).of_le (by simp)
      exact ht.comp 0 (hf.of_le (by simp))
    have hp : ContinuousAt (fun y => pullMetric f q' y i j) 0 := by
      simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply]
      exact (ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
        (hJ l i).mul (hqF l k)).mul (hJ k j)).continuousAt
    have hc : ContinuousAt (fun y => confMetric b q y i j) 0 :=
      hb.mul (hq.smooth i j).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq
      (hp.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set Coord)ᶜ)))
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (he.mono fun _ hy => congrArg (fun A => A i j) hy)
  exact hx hx0

/-- Smooth conformal comparison of added points, including the defining
functions and the linear and translation parts of the Euclidean asymptote. -/
structure RadialComparison (q q' : Coefficients) (F : E3 → E3) : Prop where
  smooth : ∀ᶠ x in 𝓝 (0 : Coord), ContDiffAt ℝ ∞ (addedMap F) x ∧
      ContDiffAt ℝ ∞ (addedRatio F) x ∧ 0 < addedRatio F x
  conformal : pullMetric (addedMap F) q' =ᶠ[𝓝 0] confMetric (fun z => addedRatio F z ^ 2) q
  defining : ∀ x, radS (addedMap F x) = addedRatio F x * radS x
  normalized : addedMap F 0 = 0 ∧ addedRatio F 0 = 1
  asymptote : ∃ O : E3 →L[ℝ] E3, O.adjoint ∘L O = 1 ∧ ∃ c : E3,
    Decays 2 (fun y => fderiv ℝ F y - O) ∧ Decays 1 (fun y => F y - (O y + c)) ∧
      fderiv ℝ (invertedMap F) 0 = O ∧
      ∀ v, fderiv ℝ (fun x => Real.log (invertedFactor F x)) 0 v = -2 * ⟪O v, c⟫

theorem radial_comparison (hq : GermMetric q) (hq' : GermMetric q')
    (h : ExteriorIsometry (kelvinMetric q) (kelvinMetric q') F G)
    (ha : MetricFalloff 2 (kelvinMetric q)) (hb : MetricFalloff 2 (kelvinMetric q'))
    (ht : ∀ᶠ x in infinity, (kelvinMetric q (WithLp.ofLp x))ᵀ = kelvinMetric q (WithLp.ofLp x))
    (ht' : ∀ᶠ x in infinity, (kelvinMetric q' (WithLp.ofLp x))ᵀ = kelvinMetric q' (WithLp.ofLp x)) :
    RadialComparison q q' F := by
  obtain ⟨O, ho, c, hd, hv⟩ := h.rigid ha hb ht ht'
  obtain ⟨hs, hr, hD, hlog⟩ := inverted_first_jet
    (h.smooth.mono fun _ hx => hx.of_le (by norm_num)) ho hd hv
  have hF : ContDiffAt ℝ 1 (addedMap F) 0 := smooth_inCoords (by rw [map_zero]; exact hs)
  have hR : ContDiffAt ℝ 1 (addedRatio F) 0 :=
    (show ContDiffAt ℝ 1 (invertedFactor F) (toLpL 0) by rw [map_zero]; exact hr).comp
      0 toLpL.contDiff.contDiffAt
  refine ⟨h.smooth_added_map hq hq' hF hR, ?_, ?_, ⟨addedMap_zero F, addedRatio_zero F⟩,
    O, ho, c, hd, hv, hD, hlog⟩
  · exact pullback_across_point hq.smooth hq'.smooth (addedMap_zero F) hF
      (hR.pow 2).continuousAt (h.punctured_pullback.mono fun _ hx => hx.2.2.2)
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    exact addedRatio_defining hx

/-- Smooth conformal extensions on both sides with inverse identities
on whole neighborhoods of the two added points. -/
theorem constructed_comparison {ρ σ m m' : ℝ} {U W : Pot2} {A B : Tensor 1}
    (hU : ‖U‖ ≤ delta0) (hW : ‖W‖ ≤ delta0)
    (h : RadialAsymptotics ρ U m A) (h' : RadialAsymptotics σ W m' B)
    (he : ExteriorIsometry (undilGamma ρ U) (undilGamma σ W) F G) :
    RadialComparison (undilMat ρ (gEv U)) (undilMat σ (gEv W)) F ∧
    RadialComparison (undilMat σ (gEv W)) (undilMat ρ (gEv U)) G ∧
    addedMap G ∘ addedMap F =ᶠ[𝓝 0] id ∧ addedMap F ∘ addedMap G =ᶠ[𝓝 0] id := by
  have ht := Eventually.of_forall (f := infinity)
    fun y => undilGamma_symmetric hU ρ (WithLp.ofLp y)
  have ht' := Eventually.of_forall (f := infinity)
    fun y => undilGamma_symmetric hW σ (WithLp.ofLp y)
  have hq := constructed_germ_metric hU ρ
  have hq' := constructed_germ_metric hW σ
  exact ⟨radial_comparison hq hq' he h.orbit h'.orbit ht ht',
    radial_comparison hq' hq he.symm h'.orbit h.orbit ht' ht,
    he.added_left_inverse, he.symm.added_left_inverse⟩

end StationaryEnds.ADM
