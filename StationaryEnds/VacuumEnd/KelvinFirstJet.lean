module

public import StationaryEnds.VacuumEnd.SmoothIsometry

/-!
# First jet of an inverted asymptotically rigid change of chart

For an exterior transition F with Euclidean motion O y + c at infinity,
set D(z) = F(K z) - O(K z) for inversion K. Then D tends to c and has
bounded derivative. Each occurrence of D in the inverted formulas is
paired with a coefficient vanishing at zero. This gives C¹ control even
though D itself need not be differentiable there.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Set
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The linear coefficient absorbs a bounded derivative at the puncture. -/
theorem regular_pairing {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : X → Y →L[ℝ] ℝ} {v : X → Y} {B : ℝ}
    (hA : ContDiffAt ℝ 1 A 0) (h0 : A 0 = 0) (hv : ContinuousAt v 0)
    (hd : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 1 v x ∧ ‖fderiv ℝ v x‖ ≤ B) :
    ContDiffAt ℝ 1 (fun x => A x (v x)) 0 ∧
      fderiv ℝ (fun x => A x (v x)) 0 = (fderiv ℝ A 0).flip (v 0) := by
  let d := fun x => A x ∘L fderiv ℝ v x + (fderiv ℝ A x).flip (v x)
  have hflip {x} (h : ContDiffAt ℝ 1 A x) (hc : ContinuousAt v x) :
      ContinuousAt (fun x => (fderiv ℝ A x).flip (v x)) x :=
    (((ContinuousLinearMap.flipₗᵢ ℝ X Y ℝ).continuous.continuousAt).comp
      (h.continuousAt_fderiv one_ne_zero)).clm_apply hc
  have hcomp : ContinuousAt (fun x => A x ∘L fderiv ℝ v x) 0 := by
    rw [continuousAt_iff_punctured_nhds, h0, ContinuousLinearMap.zero_comp,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _)
      (g := fun x => ‖A x‖ * B) ?_ ?_
    · filter_upwards [hd] with x hx
      exact ((A x).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _))
    · simpa only [h0, norm_zero, zero_mul] using
        (hA.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).mul_const B
  have hc : ContinuousAt d 0 := hcomp.add (hflip hA hv)
  have hp : ∀ᶠ x in 𝓝[≠] 0, ContinuousAt d x ∧
      HasFDerivAt (fun z => A z (v z)) (d x) x := by
    filter_upwards [hd, (hA.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with x hx ha
    exact ⟨(ha.continuousAt.clm_comp (hx.1.continuousAt_fderiv one_ne_zero)).add
      (hflip ha hx.1.continuousAt), (ha.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hx.1.differentiableAt one_ne_zero).hasFDerivAt⟩
  have he := removable_derivative (hA.continuousAt.clm_apply hv) hc (hp.mono fun _ hx => hx.2)
  have hh : ∀ᶠ x in 𝓝 0, ContinuousAt d x ∧
      HasFDerivAt (fun z => A z (v z)) (d x) x := by
    filter_upwards [eventually_nhdsWithin_iff.mp hp] with x hx
    by_cases hx0 : x = 0
    · subst x; exact ⟨hc, he⟩
    exact hx hx0
  refine ⟨contDiffAt_one_iff.mpr ⟨d, _, hh, fun x hx => hx.1.continuousWithinAt,
    fun x hx => hx.2⟩, ?_⟩
  simpa [d, h0] using he.fderiv

/-- Euclidean inversion. -/
noncomputable def invert (x : E3) : E3 := (‖x‖ ^ 2)⁻¹ • x

theorem norm_invert (x : E3) : ‖invert x‖ = ‖x‖⁻¹ := by
  by_cases h : x = 0
  · simp [h, invert]
  have hn := norm_ne_zero_iff.mpr h
  rw [invert, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem invert_tendsto : Tendsto invert (𝓝[≠] 0) infinity := by
  rw [infinity, tendsto_comap_iff]
  simp only [Function.comp_def, norm_invert]
  exact tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero

theorem invert_smooth {x : E3} (h : x ≠ 0) : ContDiffAt ℝ ∞ invert x :=
  (contDiffAt_id.norm_sq ℝ |>.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

theorem invert_derivative_bound {x : E3} (h : x ≠ 0) :
    ‖fderiv ℝ invert x‖ ≤ 3 / ‖x‖ ^ 2 := by
  have hn := norm_ne_zero_iff.mpr h
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hi := (hasDerivAt_inv (pow_ne_zero 2 hn)).comp_hasFDerivAt x hsq
  have hd := hi.smul (hasFDerivAt_id x)
  rw [show fderiv ℝ invert x = _ from hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    two_smul, innerSL_apply_apply, id_eq, Function.comp_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [abs_mul, abs_neg, abs_inv,
    abs_pow, abs_norm]
  have hb := abs_real_inner_le_norm x v
  rw [← two_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ (‖x‖ ^ 2)⁻¹ * ‖v‖ + ((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * (‖x‖ * ‖v‖)) * ‖x‖ := by
      gcongr
    _ = _ := by field_simp; ring

/-- Translation remainder in inverted coordinates. -/
noncomputable def tailCorrection (F : E3 → E3) (O : E3 →L[ℝ] E3) (c x : E3) : E3 :=
  if x = 0 then c else F (invert x) - O (invert x)

variable {F : E3 → E3} {O : E3 →L[ℝ] E3} {c : E3}

theorem tailCorrection_continuous (hv : Decays 1 (fun y => F y - (O y + c))) :
    ContinuousAt (tailCorrection F O c) 0 := by
  rw [continuousAt_iff_punctured_nhds, show tailCorrection F O c 0 = c by simp [tailCorrection]]
  have ht := ((hv.tendsToZero one_pos).comp invert_tendsto).add_const c
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  simp only [tailCorrection, ite_eq_right (show x ≠ 0 from hx), Function.comp_apply]
  abel

theorem tailCorrection_bound (c : E3)
    (hs : ∀ᶠ y in infinity, ContDiffAt ℝ 1 F y)
    (hd : Decays 2 (fun y => fderiv ℝ F y - O)) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 1 (tailCorrection F O c) x ∧
      ‖fderiv ℝ (tailCorrection F O c) x‖ ≤ B := by
  obtain ⟨C, hC, h⟩ := hd
  refine ⟨3 * C, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, invert_tendsto.eventually hs,
    invert_tendsto.eventually h] with x hx hsx hdx
  have hx0 : x ≠ 0 := hx
  have hne := norm_ne_zero_iff.mpr hx0
  have hk : ContDiffAt ℝ 1 invert x := (invert_smooth hx0).of_le (by norm_num)
  have he : tailCorrection F O c =ᶠ[𝓝 x] (fun y => F y - O y) ∘ invert := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    simp only [tailCorrection, ite_eq_right (show z ≠ 0 from hz), Function.comp_apply]
  constructor
  · exact ((hsx.sub O.contDiff.contDiffAt).comp x hk).congr_of_eventuallyEq he
  have hder := (((hsx.differentiableAt one_ne_zero).hasFDerivAt.sub
    O.hasFDerivAt).comp x (hk.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq he
  rw [hder.fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply (mul_le_mul hdx (invert_derivative_bound hx0) (norm_nonneg _)
    (by positivity)).trans
  rw [norm_invert]
  field_simp
  exact le_of_eq (by ring)

/-- Multiplication by the squared radius removes the bounded first derivative
of the translation correction and gives zero first jet. -/
theorem regular_weighted_correction {v : E3 → E3} {B : ℝ} (hv : ContinuousAt v 0)
    (hd : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 1 v x ∧ ‖fderiv ℝ v x‖ ≤ B) :
    ContDiffAt ℝ 1 (fun x => ‖x‖ ^ 2 • v x) 0 ∧
      HasFDerivAt (fun x => ‖x‖ ^ 2 • v x) (0 : E3 →L[ℝ] E3) 0 := by
  let L (i : Fin 3) := (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ) ∘L ofLpL
  have h (i : Fin 3) := regular_pairing (A := fun x => ‖x‖ ^ 2 • L i)
    ((contDiffAt_id.norm_sq ℝ).smul contDiffAt_const) (by simp) hv hd
  let W := fun x => ‖x‖ ^ 2 • v x
  have hs : ContDiffAt ℝ 1 (fun x => ofLpL (W x)) 0 :=
    contDiffAt_pi.mpr fun i => (h i).1
  have hW : ContDiffAt ℝ 1 W 0 := toLpL.contDiff.contDiffAt.comp 0 hs
  refine ⟨hW, ?_⟩
  have hw := (hW.differentiableAt one_ne_zero).hasFDerivAt
  have he : fderiv ℝ W 0 = 0 := by
    ext u i
    change (L i) (fderiv ℝ W 0 u) = 0
    have hd' : fderiv ℝ (fun x : E3 => ‖x‖ ^ 2 • L i) 0 = 0 := by
      have e := ((hasStrictFDerivAt_norm_sq (0 : E3)).hasFDerivAt.smul_const (L i)).fderiv
      simpa using e
    have hz : (L i) ∘L fderiv ℝ W 0 = 0 := by
      rw [← ((L i).hasFDerivAt.comp 0 hw).fderiv]
      change fderiv ℝ (fun x => (‖x‖ ^ 2 • L i) (v x)) 0 = 0
      rw [(h i).2, hd']
      rfl
    exact DFunLike.congr_fun hz u
  rw [he] at hw
  exact hw

/-- The numerator in the first inverted chart. -/
noncomputable def compactNumerator (F : E3 → E3) (O : E3 →L[ℝ] E3) (c x : E3) : E3 :=
  O x + ‖x‖ ^ 2 • tailCorrection F O c x

/-- The ratio of squared radii in physical coordinates. -/
noncomputable def scaleRatio (F : E3 → E3) (O : E3 →L[ℝ] E3) (c x : E3) : ℝ :=
  1 + ⟪O x + compactNumerator F O c x, tailCorrection F O c x⟫

theorem numerator_regular
    (hs : ∀ᶠ y in infinity, ContDiffAt ℝ 1 F y) (hd : Decays 2 (fun y => fderiv ℝ F y - O))
    (hv : Decays 1 (fun y => F y - (O y + c))) :
    ContDiffAt ℝ 1 (compactNumerator F O c) 0 ∧ HasFDerivAt (compactNumerator F O c) O 0 := by
  obtain ⟨_, h⟩ := tailCorrection_bound c hs hd
  have hw := regular_weighted_correction (tailCorrection_continuous hv) h
  exact ⟨O.contDiff.contDiffAt.add hw.1, by
    have hh := O.hasFDerivAt.add hw.2
    rw [add_zero] at hh
    exact hh⟩

theorem ratio_regular
    (hs : ∀ᶠ y in infinity, ContDiffAt ℝ 1 F y) (hd : Decays 2 (fun y => fderiv ℝ F y - O))
    (hv : Decays 1 (fun y => F y - (O y + c))) :
    ContDiffAt ℝ 1 (scaleRatio F O c) 0 ∧
      ∀ v, fderiv ℝ (scaleRatio F O c) 0 v = 2 * ⟪O v, c⟫ := by
  obtain ⟨_, h⟩ := tailCorrection_bound c hs hd
  obtain ⟨hN, hN'⟩ := numerator_regular hs hd hv
  let A (x : E3) := innerSL ℝ (O x + compactNumerator F O c x)
  have hA : ContDiffAt ℝ 1 A 0 :=
    (innerSL ℝ).contDiff.contDiffAt.comp 0 (O.contDiff.contDiffAt.add hN)
  have hA' : fderiv ℝ A 0 = (innerSL ℝ) ∘L (O + O) :=
    ((innerSL ℝ).hasFDerivAt.comp 0 (O.hasFDerivAt.add hN')).fderiv
  have hB := regular_pairing hA (by simp [A, compactNumerator]) (tailCorrection_continuous hv) h
  refine ⟨contDiffAt_const.add hB.1, fun v => ?_⟩
  have hD := (hB.1.differentiableAt one_ne_zero).hasFDerivAt.const_add (1 : ℝ)
  rw [show fderiv ℝ (scaleRatio F O c) 0 = _ from hD.fderiv, hB.2, hA']
  simp [tailCorrection, two_mul]
  rfl

theorem numerator_eq (F : E3 → E3) (O : E3 →L[ℝ] E3) (c x : E3) :
    compactNumerator F O c x = ‖x‖ ^ 2 • F (invert x) := by
  by_cases hx : x = 0
  · simp [hx, compactNumerator]
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [compactNumerator, tailCorrection, ite_eq_right hx, smul_sub, ← map_smul,
    show ‖x‖ ^ 2 • invert x = x from smul_inv_smul₀ hn x]
  abel

theorem ratio_eq (ho : O.adjoint ∘L O = 1) {x : E3} (hx : x ≠ 0) :
    scaleRatio F O c x = ‖x‖ ^ 2 * ‖F (invert x)‖ ^ 2 := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have he : ‖compactNumerator F O c x‖ ^ 2 = ‖x‖ ^ 2 * scaleRatio F O c x := by
    rw [scaleRatio, compactNumerator, norm_add_sq_real, norm_of_orthogonal ho, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), real_inner_smul_right,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [numerator_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at he
  apply mul_left_cancel₀ hn
  rw [← he]
  ring

end StationaryEnds.ADM
