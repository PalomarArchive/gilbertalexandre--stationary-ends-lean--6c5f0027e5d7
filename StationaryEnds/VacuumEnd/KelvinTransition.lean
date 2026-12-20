module

public import StationaryEnds.VacuumEnd.KelvinFirstJet

/-!
# Conformal transition for Kelvin completions

An exterior isometry between radial charts with quadratic metric decay
extends smoothly and conformally after inversion. Its derivative is the
orthogonal part of its Euclidean asymptote and the derivative of the log
defining-factor ratio records the translation.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix Set
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

noncomputable def invertedMap (F : E3 → E3) (x : E3) : E3 :=
  if x = 0 then 0 else invert (F (invert x))

noncomputable def invertedFactor (F : E3 → E3) (x : E3) : ℝ :=
  if x = 0 then 1 else (‖x‖ ^ 2 * ‖F (invert x)‖ ^ 2)⁻¹

variable {F G : E3 → E3} {O : E3 →L[ℝ] E3} {c : E3}

theorem invertedFactor_eq (c : E3) (ho : O.adjoint ∘L O = 1) :
    invertedFactor F = fun x => (scaleRatio F O c x)⁻¹ := by
  funext x
  by_cases hx : x = 0
  · simp [hx, invertedFactor, scaleRatio, compactNumerator]
  rw [invertedFactor, ite_eq_right hx, ratio_eq ho hx]

theorem invertedMap_eq (c : E3) (O : E3 →L[ℝ] E3) :
    invertedMap F = fun x => invertedFactor F x • compactNumerator F O c x := by
  funext x
  by_cases hx : x = 0
  · simp [hx, invertedMap, compactNumerator]
  rw [invertedMap, ite_eq_right hx, numerator_eq, invertedFactor, ite_eq_right hx,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
    mul_one]
  rfl

theorem inverted_first_jet
    (hs : ∀ᶠ y in infinity, ContDiffAt ℝ 1 F y) (ho : O.adjoint ∘L O = 1)
    (hd : Decays 2 (fun y => fderiv ℝ F y - O)) (hv : Decays 1 (fun y => F y - (O y + c))) :
    ContDiffAt ℝ 1 (invertedMap F) 0 ∧ ContDiffAt ℝ 1 (invertedFactor F) 0 ∧
    fderiv ℝ (invertedMap F) 0 = O ∧
    ∀ v, fderiv ℝ (fun x => Real.log (invertedFactor F x)) 0 v = -2 * ⟪O v, c⟫ := by
  obtain ⟨hN, hN'⟩ := numerator_regular hs hd hv
  obtain ⟨hD, hD'⟩ := ratio_regular hs hd hv
  have h0 : scaleRatio F O c 0 = 1 := by simp [scaleRatio, compactNumerator]
  have hne : scaleRatio F O c 0 ≠ 0 := h0.symm ▸ one_ne_zero
  have hI : ContDiffAt ℝ 1 (invertedFactor F) 0 := by
    rw [invertedFactor_eq c ho]
    exact hD.inv hne
  rw [invertedMap_eq c O]
  refine ⟨hI.smul hN, hI, ?_, ?_⟩
  · have h := ((hI.differentiableAt one_ne_zero).hasFDerivAt.smul hN').fderiv
    have hN₀ : compactNumerator F O c 0 = 0 := by simp [compactNumerator]
    have hI₀ : invertedFactor F 0 = 1 := by simp [invertedFactor]
    rw [hN₀, hI₀, one_smul] at h
    rw [ContinuousLinearMap.smulRight_zero, add_zero] at h
    exact h
  · intro v
    rw [invertedFactor_eq c ho]
    simp only [Real.log_inv]
    have hl := (((Real.hasDerivAt_log hne).comp_hasFDerivAt 0
      (hD.differentiableAt one_ne_zero).hasFDerivAt).neg).fderiv
    change fderiv ℝ (-(Real.log ∘ scaleRatio F O c)) 0 v = _
    rw [hl]
    simp only [h0, inv_one, one_smul, neg_apply, hD']
    ring

/-- The same map in ordinary product coordinates. -/
noncomputable def inCoords (F : E3 → E3) (x : Coord) : Coord :=
  ofLpL (F (toLpL x))

theorem smooth_inCoords {k : WithTop ℕ∞} {x : Coord} (h : ContDiffAt ℝ k F (toLpL x)) :
    ContDiffAt ℝ k (inCoords F) x :=
  ofLpL.contDiff.contDiffAt.comp x (h.comp x toLpL.contDiff.contDiffAt)

theorem pullMetric_comp {A B : Coord → Coord} (q : Coefficients) {x : Coord}
    (hA : DifferentiableAt ℝ A (B x)) (hB : DifferentiableAt ℝ B x) :
    pullMetric (A ∘ B) q x = pullMetric B (pullMetric A q) x := by
  have hJ : jacMat (A ∘ B) x = jacMat A (B x) * jacMat B x := by
    ext i j
    change pd j (fun z => A (B z) i) x = _
    rw [pd_comp (f := fun y => A y i) (differentiableAt_pi.mp hA i) hB, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [pullMetric, hJ, Matrix.transpose_mul, Matrix.mul_assoc, Function.comp_apply]

theorem pullMetric_coords {q q' : Coefficients} {x : Coord}
    (hF : DifferentiableAt ℝ F (toLpL x))
    (he : ∀ v w, form q (toLpL x) v w =
      form q' (F (toLpL x)) (fderiv ℝ F (toLpL x) v) (fderiv ℝ F (toLpL x) w)) :
    pullMetric (inCoords F) q' x = q x := by
  have h := ofLpL.hasFDerivAt.comp x (hF.hasFDerivAt.comp x toLpL.hasFDerivAt)
  have hJ (i j : Fin 3) : jacMat (inCoords F) x i j =
      fderiv ℝ F (toLpL x) (EuclideanSpace.single j 1) i := by
    rw [jacMat_apply_eq (show DifferentiableAt ℝ (inCoords F) x from h.differentiableAt),
      show fderiv ℝ (inCoords F) x = _ from h.fderiv]
    simp [toLpL_apply, ofLpL_apply, PiLp.toLp_single]
  ext i j
  have h' := he (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [form, toLpL_apply, WithLp.ofLp_toLp, matBil_single] at h'
  rw [h']
  simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply, hJ,
    Finset.sum_mul, form, matBil_apply, inCoords, ofLpL_apply, toLpL_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem coord_inversion (x : Coord) : toLpL (kelvin x) = invert (toLpL x) := by
  rw [invert, norm_eq_eucR_ofLp, toLpL_apply, WithLp.ofLp_toLp, eucR_sq, kelvin,
    WithLp.toLp_smul]
  rfl

theorem double_inversion {x : Coord} (hx : x ≠ 0) : kelvin (kelvin x) = x := by
  rw [kelvin, radS_kelvin, inv_inv, kelvin, smul_inv_smul₀ (radS_ne_zero_of_ne hx)]

theorem pullMetric_double (q : Coefficients) {x : Coord} (hx : x ≠ 0) :
    pullMetric kelvin (kelvinMetric q) x = confMetric invSq q x := by
  have hk {y : Coord} (h : y ≠ 0) : DifferentiableAt ℝ kelvin y :=
    (contDiffAt_kelvin (k := 1) (radS_ne_zero_of_ne h)).differentiableAt one_ne_zero
  have he : kelvin ∘ kelvin =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set Coord)ᶜ from hx)]
      with z hz
    exact double_inversion hz
  have hJ : jacMat (kelvin ∘ kelvin) x = 1 := by
    ext i j
    rw [jacMat_apply_eq ((hk (kelvin_ne_zero hx)).comp x (hk hx)), he.fderiv_eq, fderiv_id]
    simp [Pi.single_apply, Matrix.one_apply]
  have h := pullMetric_comp (confMetric invSq q) (hk (kelvin_ne_zero hx)) (hk hx)
  rw [pullMetric, hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, he.self_of_nhds,
    id_eq] at h
  rw [h]
  exact congrArg (fun A => (jacMat kelvin x)ᵀ * A * jacMat kelvin x)
    (pullMetric_kelvin (g := q) (radS_ne_zero_of_ne (kelvin_ne_zero hx))).symm

theorem toLpL_ne_zero {x : Coord} (hx : x ≠ 0) : toLpL x ≠ 0 := by
  intro h
  exact hx (by simpa [toLpL_apply, ofLpL_apply] using congrArg ofLpL h)

theorem inversion_to_infinity : Tendsto (fun x : Coord => toLpL (kelvin x)) (𝓝[≠] 0) infinity := by
  have ht : Tendsto toLpL (𝓝[≠] (0 : Coord)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto toLpL (𝓝 (0 : Coord)) (𝓝 0) := by
        simpa using toLpL.continuous.tendsto (0 : Coord)
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact toLpL_ne_zero hz
  simp only [coord_inversion]
  exact invert_tendsto.comp ht

theorem invertedMap_coord_eq {x : Coord} (hx : x ≠ 0) :
    inCoords (invertedMap F) =ᶠ[𝓝 x] kelvin ∘ inCoords F ∘ kelvin := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set Coord)ᶜ from hx)]
    with z hz
  have hn := toLpL_ne_zero (show z ≠ 0 from hz)
  simp only [inCoords, invertedMap, ite_eq_right hn, Function.comp_apply, coord_inversion]
  rw [ofLpL_apply, invert, WithLp.ofLp_smul, norm_eq_eucR_ofLp, eucR_sq]
  rfl

theorem invertedMap_punctured {x : Coord} (hx : x ≠ 0)
    (hF : inCoords F (kelvin x) ≠ 0)
    (hs : ContDiffAt ℝ 2 F (toLpL (kelvin x))) :
    ContDiffAt ℝ 2 (inCoords (invertedMap F)) x ∧ inCoords (invertedMap F) x ≠ 0 := by
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ (invertedMap_coord_eq hx), ?_⟩
  · exact (contDiffAt_kelvin (radS_ne_zero_of_ne hF)).comp x
      ((smooth_inCoords hs).comp x (contDiffAt_kelvin (radS_ne_zero_of_ne hx)))
  · rw [(invertedMap_coord_eq hx).self_of_nhds]
    exact kelvin_ne_zero hF

theorem invertedMap_physical_pull {q q' : Coefficients} {x : Coord} (hx : x ≠ 0)
    (hF : inCoords F (kelvin x) ≠ 0)
    (hs : DifferentiableAt ℝ (inCoords F) (kelvin x))
    (hp : pullMetric (inCoords F) (kelvinMetric q') (kelvin x) = kelvinMetric q (kelvin x)) :
    pullMetric (inCoords (invertedMap F)) (confMetric invSq q') x = confMetric invSq q x := by
  have hk {y : Coord} (h : y ≠ 0) : DifferentiableAt ℝ kelvin y :=
    (contDiffAt_kelvin (k := 1) (radS_ne_zero_of_ne h)).differentiableAt one_ne_zero
  have he := invertedMap_coord_eq (F := F) hx
  have hJ : jacMat (inCoords (invertedMap F)) x = jacMat (kelvin ∘ inCoords F ∘ kelvin) x := by
    have h := (hk hF).comp x (hs.comp x (hk hx))
    ext i j
    rw [jacMat_apply_eq (h.congr_of_eventuallyEq he), jacMat_apply_eq h, he.fderiv_eq]
  rw [pullMetric, hJ, he.self_of_nhds]
  change pullMetric (kelvin ∘ inCoords F ∘ kelvin) (confMetric invSq q') x = _
  rw [pullMetric_comp (B := inCoords F ∘ kelvin) _ (hk hF) (hs.comp x (hk hx)), pullMetric_comp _ hs (hk hx),
    ← pullMetric_double q hx]
  apply congrArg (fun A => (jacMat kelvin x)ᵀ * A * jacMat kelvin x)
  rw [pullMetric, pullMetric_kelvin (g := q') (radS_ne_zero_of_ne hF)]
  exact hp

theorem invertedMap_conformal {q q' : Coefficients} {x : Coord} (hx : x ≠ 0)
    (hF : inCoords F (kelvin x) ≠ 0)
    (hp : pullMetric (inCoords (invertedMap F)) (confMetric invSq q') x = confMetric invSq q x) :
    pullMetric (inCoords (invertedMap F)) q' x =
      confMetric (fun z => invertedFactor F (toLpL z) ^ 2) q x := by
  have hn := radS_ne_zero_of_ne hF
  have hi : invSq (inCoords (invertedMap F) x) = radS (inCoords F (kelvin x)) ^ 2 := by
    rw [(invertedMap_coord_eq hx).self_of_nhds]
    exact invSq_kelvin hn
  have he : invertedFactor F (toLpL x) =
      (radS x * radS (inCoords F (kelvin x)))⁻¹ := by
    rw [invertedFactor, ite_eq_right (toLpL_ne_zero hx), ← coord_inversion, norm_eq_eucR_ofLp,
      eucR_sq, norm_eq_eucR_ofLp, eucR_sq]
    rfl
  rw [pullMetric, confMetric, hi, Matrix.mul_smul, Matrix.smul_mul] at hp
  rw [pullMetric, confMetric, he, mul_inv, mul_pow]
  rw [← inv_smul_smul₀ (pow_ne_zero 2 hn)
    ((jacMat _ x)ᵀ * q' _ * jacMat _ x), hp, confMetric, smul_smul]
  rw [invSq, ← radS_eq_sqR, inv_pow, inv_pow, mul_comm]

/-- Uniqueness of a left inverse near a point with injective derivative. -/
theorem regular_left_inverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f g : X → X} {x : X} {k : WithTop ℕ∞}
    (hf : ContDiffAt ℝ k f x) (hk : k ≠ 0) (hi : Function.Injective (fderiv ℝ f x))
    (he : ∀ᶠ z in 𝓝 x, g (f z) = z) : ContDiffAt ℝ k g (f x) := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hsur := (LinearMap.injective_iff_surjective (f := (fderiv ℝ f x).toLinearMap)).mp hi
  let L := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap ⟨hi, hsur⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt f (L : X →L[ℝ] X) x := (hf.differentiableAt hk).hasFDerivAt
  exact (hf.to_localInverse hd hk).congr_of_eventuallyEq
    ((hf.hasStrictFDerivAt hd hk).localInverse_unique he)

/-- Two derivatives of the inverse follow from the local inverse theorem. -/
theorem ExteriorIsometry.symm {q q' : Coefficients} (h : ExteriorIsometry q q' F G) :
    ExteriorIsometry q' q G F where
  sends := h.returns
  returns := h.sends
  left := h.right
  right := h.left
  smooth := by
    filter_upwards [h.returns.eventually h.smooth, h.returns.eventually (eventually_local h.left),
      h.inverse_smooth, h.right] with y hF hGF hG hFG
    have he : F (G y) = y := hFG
    have hG' : DifferentiableAt ℝ G (F (G y)) := by rw [he]; exact hG
    have hder : fderiv ℝ G (F (G y)) ∘L fderiv ℝ F (G y) = ContinuousLinearMap.id ℝ E3 := by
      rw [← fderiv_comp (G y) hG' (hF.differentiableAt (by norm_num)),
        (show G ∘ F =ᶠ[𝓝 (G y)] id from hGF).fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ F (G y)) :=
      (show Function.LeftInverse (fderiv ℝ G (F (G y))) (fderiv ℝ F (G y)) from
        fun u => DFunLike.congr_fun hder u).injective
    have hs := regular_left_inverse (g := G) hF (by norm_num) hinj hGF
    rw [he] at hs
    exact hs
  inverse_smooth := h.smooth.mono fun _ hx => hx.differentiableAt (by norm_num)
  pull := h.inverse_identity.mono fun _ hx => hx.self_of_nhds

end StationaryEnds.ADM
