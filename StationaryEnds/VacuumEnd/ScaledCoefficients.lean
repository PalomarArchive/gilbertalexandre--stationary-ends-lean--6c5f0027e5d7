module

public import StationaryEnds.VacuumEnd.HansenFalloff

/-!
# Leading coefficients for radial primitives

Smooth compactified profiles admit an extra inverse-radius factor after
the homogeneous leading term is removed. For a two-form of order three
the radial primitive has leading coefficient minus its contraction with
the position vector.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000

open Set MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {r : ℝ} {H : ℝ × Coord → X}

theorem profile_mem {q : ℝ × Coord} (hq : q ∈ scDom r)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (s * q.1,q.2) ∈ scDom r := by
  change |s * q.1| < r * eucR q.2
  rw [abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hq

noncomputable def coefficientDerivative (H : ℝ × Coord → X) (q : ℝ × Coord) (s : ℝ) : X :=
  fderiv ℝ H (s * q.1,q.2) (1,0)

omit [CompleteSpace X] in
theorem coefficientDerivative_smooth (hH : ContDiffOn ℝ ∞ H (scDom r)) :
    ContDiffOn ℝ ∞ (Function.uncurry (coefficientDerivative H)) (scDom r ×ˢ Icc 0 1) := by
  intro p hp
  have hq := profile_mem hp.1 hp.2
  have hc := (hH.contDiffAt ((isOpen_scDom r).mem_nhds hq)).fderiv_right top_add_one_le
  have he : ContDiffAt ℝ ∞ (fun p : (ℝ × Coord) × ℝ => (p.2 * p.1.1,p.1.2)) p := by
    fun_prop
  exact ((hc.comp p he).clm_apply contDiffAt_const).contDiffWithinAt

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem profile_slice {G : ℝ × Coord → ℝ → X}
    (hc : ContinuousOn (Function.uncurry G) (scDom r ×ˢ Icc 0 1)) {q : ℝ × Coord}
    (hq : q ∈ scDom r) : ContinuousOn (G q) (Icc 0 1) := by
  have hh : Continuous (fun s : ℝ => (q,s)) := continuous_const.prodMk continuous_id
  exact hc.comp hh.continuousOn (fun _ hs => ⟨hq,hs⟩)

theorem profile_first_order (hH : ContDiffOn ℝ ∞ H (scDom r)) {q : ℝ × Coord}
    (hq : q ∈ scDom r) :
    H q - H (0,q.2) = q.1 • ∫ s in Ioc (0:ℝ) 1, coefficientDerivative H q s := by
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s => H (s * q.1,q.2))
      (q.1 • coefficientDerivative H q s) s := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hc := (hH.contDiffAt ((isOpen_scDom r).mem_nhds
      (profile_mem hq hs))).differentiableAt (by simp)
    have ht : HasDerivAt (fun s : ℝ => (s * q.1,q.2)) (q.1,0) s := by
      simpa using ((hasDerivAt_id s).mul_const q.1).prodMk (hasDerivAt_const s q.2)
    have he := hc.hasFDerivAt.comp_hasDerivAt s ht
    simpa only [Function.comp_def,coefficientDerivative,← map_smul,Prod.smul_mk,
      smul_zero,smul_eq_mul,mul_one] using he
  have ha := profile_slice (coefficientDerivative_smooth hH).continuousOn hq
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((ha.const_smul q.1).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_smul] at he
  simpa only [zero_mul,one_mul,Prod.mk.eta] using he.symm

theorem remainder_of_profile {f b : E3 → X} {p : ℕ}
    (hr : 0 < r) (hH : ContDiffOn ℝ ∞ H (scDom r))
    (hf : ∀ μ : ℝ, 0 < μ → ∀ z, (μ,z) ∈ scDom r →
      f (μ⁻¹ • toLpL z) = μ ^ p • H (μ,z))
    (hb : ∀ μ : ℝ, 0 < μ → ∀ z, (μ,z) ∈ scDom r →
      b (μ⁻¹ • toLpL z) = μ ^ p • H (0,z)) :
    Scaled (p + 1) (fun y => f y - b y) := by
  have hI := ContDiffOn.parametric_integral (μ:=volume) (n:=⊤) (𝕜:=ℝ)
    (s₀:=Ioc (0:ℝ) 1) (isOpen_scDom r) isCompact_Icc Ioc_subset_Icc_self
    (coefficientDerivative_smooth hH) (by simp)
  refine ⟨r,_,hr,hI,fun μ hμ z hz => ?_⟩
  change f _ - b _ = _
  rw [hf μ hμ z hz,hb μ hμ z hz,← smul_sub,profile_first_order hH hz,
    smul_smul,pow_succ]

abbrev ShiftProfile := ℝ × Coord → E3 →L[ℝ] E3 →L[ℝ] ℝ

noncomputable def contracted (G : ShiftProfile) (q : ℝ × Coord) (s : ℝ) : E3 →L[ℝ] ℝ :=
  -(G (s*q.1,q.2) (toLpL q.2))

variable {G : ShiftProfile}

theorem contracted_smooth (hG : ContDiffOn ℝ ∞ G (scDom r)) :
    ContDiffOn ℝ ∞ (Function.uncurry (contracted G)) (scDom r ×ˢ Icc 0 1) := by
  intro p hp
  have hq := profile_mem hp.1 hp.2
  have hc := hG.contDiffAt ((isOpen_scDom r).mem_nhds hq)
  have he : ContDiffAt ℝ ∞ (fun p : (ℝ × Coord) × ℝ => (p.2 * p.1.1,p.1.2)) p := by
    fun_prop
  exact ((hc.comp p he).clm_apply (toLpL.contDiff.contDiffAt.comp p
    (contDiffAt_snd.comp p contDiffAt_fst))).neg.contDiffWithinAt

theorem contracted_zero (G : ShiftProfile) (z : Coord) :
    (∫ s in Ioc (0:ℝ) 1, contracted G (0,z) s) = -(G (0,z) (toLpL z)) := by
  simp [contracted]

variable {α b : E3 → E3 →L[ℝ] ℝ} {F : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R K : ℝ}

/-- The leading term of a decaying radial primitive is fixed just by
the two-form. All higher-order bounds follow from the same profile. -/
theorem radial_coefficient (hr : 0 < r) (hG : ContDiffOn ℝ ∞ G (scDom r))
    (hfg : ∀ μ : ℝ, 0 < μ → ∀ z, (μ,z) ∈ scDom r →
      F (μ⁻¹ • toLpL z) = μ ^ 3 • G (μ,z))
    (hb : ∀ μ : ℝ, 0 < μ → ∀ z, (μ,z) ∈ scDom r →
      b (μ⁻¹ • toLpL z) = μ ^ 2 • -(G (0,z) (toLpL z)))
    (hR : 0 < R) (hα : ContDiffOn ℝ 1 α (exterior R))
    (ha : ∀ y ∈ exterior R,
      (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = F y u v) ∧
      α y y = 0 ∧ ‖α y‖ ≤ K / ‖y‖ ^ 2) :
    Scaled 3 (fun y => α y - b y) := by
  let a := min r R⁻¹
  have hp : 0 < a := lt_min hr (inv_pos.mpr hR)
  have hsub : scDom a ⊆ scDom r := fun q hq =>
    lt_of_lt_of_le hq (mul_le_mul_of_nonneg_right (min_le_left _ _) (eucR_nonneg _))
  have hct := contracted_smooth hG
  have hI := ContDiffOn.parametric_integral (μ:=volume) (n:=⊤) (𝕜:=ℝ)
    (s₀:=Ioc (0:ℝ) 1) (isOpen_scDom r) isCompact_Icc Ioc_subset_Icc_self hct (by simp)
  refine remainder_of_profile (p := 2) hp (hI.mono hsub) ?_ ?_
  · intro μ hμ z hz
    have hy : μ⁻¹ • toLpL z ∈ exterior R := by
      change R < ‖μ⁻¹ • toLpL z‖
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hμ,toLpL_apply,norm_toLp_eq_eucR,
        lt_inv_mul_iff₀ hμ]
      have h : |μ| < a * eucR z := hz
      rw [abs_of_pos hμ] at h
      have h' := h.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (eucR_nonneg z))
      rwa [lt_inv_mul_iff₀ hR,mul_comm] at h'
    have hc := profile_slice hct.continuousOn (hsub hz)
    rw [← MeasureTheory.integral_smul]
    refine radial_primitive (F := F) (G:=fun s => μ ^ 2 • contracted G (μ,z) s)
      hR hα (fun y h => (ha y h).2.1) (fun y h => (ha y h).1)
      (fun y h => (ha y h).2.2) hy (hc.const_smul (μ ^ 2)) ?_
    intro s hs
    have hs0 : 0 < s := hs.1
    have hq := profile_mem (hsub hz) (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.le⟩)
    have he : s⁻¹ • μ⁻¹ • toLpL z = (s*μ)⁻¹ • toLpL z := by
      rw [smul_smul,mul_inv]
    rw [he,hfg _ (mul_pos hs0 hμ) z hq]
    ext v
    simp only [contracted,_root_.smul_apply,_root_.neg_apply,map_smul,smul_eq_mul]
    field_simp
  · intro μ hμ z hz
    rw [contracted_zero]
    exact hb μ hμ z (hsub hz)

end StationaryEnds.ADM
