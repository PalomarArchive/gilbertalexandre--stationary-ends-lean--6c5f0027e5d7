module

public import StationaryEnds.VacuumEnd.ScaledCoefficients
public import StationaryEnds.VacuumEnd.DipoleCurl
public import StationaryEnds.VacuumEnd.IntrinsicCharges

/-!
# The leading Cartesian shift on a stationary vacuum end

The order-two coefficient of the radial time section is the current
dipole, with the paper orientation. The bound on the remainder holds
after arbitrary Cartesian differentiation.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000

open Set MeasureTheory

namespace ADM

variable {ρ r R K : ℝ} {U : Pot2} {α : E3 → E3 →L[ℝ] ℝ}

noncomputable def spinProfile (ρ : ℝ) (U : Pot2) : ShiftProfile := fun q =>
  -(ρ ^ 2)⁻¹ • matBil (twMatSc U (w2Sc (evalX U.1) (evalX U.2)) (q.1 / ρ,q.2))

theorem spinProfile_mem (hρ : 0 < ρ) {q : ℝ × Coord} (hq : q ∈ scDom (ρ * r)) :
    (q.1 / ρ,q.2) ∈ scDom r := by
  change |q.1 / ρ| < r * eucR q.2
  rw [abs_div,abs_of_pos hρ,div_lt_iff₀ hρ,mul_comm _ ρ,← mul_assoc]
  exact hq

theorem spinProfile_smooth (hρ : 0 < ρ)
    (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r) :
    ContDiffOn ℝ ∞ (spinProfile ρ U) (scDom (ρ * r)) := by
  intro q hq
  have hz := spinProfile_mem hρ hq
  have hd := contDiffAt_twMatSc hD hz (contDiffAt_w2Sc hD hz)
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × Coord => (q.1 / ρ,q.2)) q := by fun_prop
  exact ((hd.comp q hc).const_smul (-(ρ ^ 2)⁻¹)).contDiffWithinAt

theorem spinProfile_scale (hρ : 0 < ρ)
    (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r)
    (hJ : evalX U.2 0 = 0) (μ : ℝ) (hμ : 0 < μ) (z : Coord) (hz : (μ,z) ∈ scDom (ρ * r)) :
    undilTwistPaper ρ U (μ⁻¹ • toLpL z) = μ ^ 3 • spinProfile ρ U (μ,z) := by
  have hm := twistMat_scale_w2 hD hJ (spinProfile_mem hρ hz) (div_pos hμ hρ)
  have he : ρ • μ⁻¹ • toLpL z = (μ/ρ)⁻¹ • toLpL z := by
    rw [smul_smul,inv_div,div_eq_mul_inv]
  simp only at hm
  rw [undilTwistPaper_eq U hρ,twistFormPaper_eq_neg,he,twistFormE3,WithLp.ofLp_smul,
    toLpL_apply,WithLp.ofLp_toLp,hm,matBil_smul]
  ext u v
  simp only [spinProfile,_root_.smul_apply,_root_.neg_apply,smul_eq_mul]
  field_simp

theorem spinProfile_zero (hρ : 0 < ρ) (hr : 0 < r)
    (μ : ℝ) (hμ : 0 < μ) (z : Coord) (hz : (μ,z) ∈ scDom (ρ * r)) :
    dipoleShift (stfProj 1 (taylorTensor 1 (undilPot ρ (evalX U.2)))) (μ⁻¹ • toLpL z) =
      μ ^ 2 • -(spinProfile ρ U (0,z) (toLpL z)) := by
  have hn := scDom_ne_zero (mul_pos hρ hr) hz
  rw [dipoleShift_scale _ _ hμ,taylorTensor_undilPot hρ.ne' (contDiffAt_evalX_zero U.2),
    map_smul,dipoleShift_smul]
  ext v
  simp only [spinProfile,zero_div,_root_.smul_apply,twist_contraction_leading U hn,
    _root_.neg_apply,neg_smul,neg_neg]

theorem leading_shift (hρ : 0 < ρ)
    (hD : CompactData (evalX U.1) (evalX U.2) (gEv U) (fun x => (gEv U x)⁻¹) r)
    (hJ : evalX U.2 0 = 0)
    (hR : 0 < R) (hα : ContDiffOn ℝ 1 α (exterior R))
    (ha : ∀ y ∈ exterior R,
      (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v) ∧
      α y y = 0 ∧ ‖α y‖ ≤ K / ‖y‖ ^ 2) :
    Scaled 3 (fun y => α y -
      dipoleShift (stfProj 1 (taylorTensor 1 (undilPot ρ (evalX U.2)))) y) :=
  radial_coefficient (mul_pos hρ hD.pos) (spinProfile_smooth hρ hD)
    (spinProfile_scale hρ hD hJ) (spinProfile_zero hρ hD.pos) hR hα ha

end ADM

namespace Marked

theorem Representative.radial_falloff (A : Representative)
    (hg : ∀ᶠ y in ADM.infinity, A.α y y = 0) (ha : ADM.Decays 2 A.α) :
    ADM.Scaled 2 A.α ∧
    ADM.Falloff 3 (fun y => A.α y - ADM.dipoleShift (A.moments.2 1) y) ∧
    ADM.IntegrableCharges (A.moments.1 0 Fin.elim0) A.metric := by
  obtain ⟨D,hm,hj⟩ := A.orbit.construction
  obtain ⟨s,_,ht⟩ := Orbit.physical_of_moments hm hj
  obtain ⟨r,hr,hr',hnear⟩ := exists_radius D.U
  have hd := compactData_U D.small hr hr' hnear
  have h0 := D.current_zero.mp (by rw [hj]; exact A.current_zero)
  obtain ⟨K,_,hb⟩ := ha
  obtain ⟨R,hR,hp⟩ := ADM.eventually_iff.mp
    ((ADM.eventually_gt A.R).and ((ADM.eventually_gt s).and (hg.and hb)))
  have hα : ContDiffOn ℝ 1 A.α (exterior R) :=
    (A.smooth.mono fun _ hy => (hp _ hy).1).of_le (by simp)
  have he (y : E3) (hy : y ∈ exterior R) :
      (∀ u v, fderiv ℝ A.α y u v - fderiv ℝ A.α y v u = undilTwistPaper D.ρ D.U y u v) ∧
      A.α y y = 0 ∧ ‖A.α y‖ ≤ K / ‖y‖ ^ 2 := by
    obtain ⟨ha',hs,hg',hb'⟩ := hp _ hy
    refine ⟨fun u v => ?_,hg',hb'⟩
    rw [norm_eq_eucR_ofLp] at hs
    rw [A.primitive y ha']
    change A.orbit.twist y u v = D.orbit.twist y u v
    exact congrArg (fun β : E3 →L[ℝ] E3 →L[ℝ] ℝ => β u v) (ht _ hs).2.2.2.symm
  have hs := ADM.scaled_radial_shift hd h0 D.pos hR hα he
  refine ⟨hs,?_,A.charges hs⟩
  change ADM.Falloff 3 (fun y => A.α y - ADM.dipoleShift (A.orbit.current 1) y)
  rw [← hj,(D.orbit.jets 1).2]
  exact (ADM.leading_shift D.pos hd h0 hR hα he).falloff

end Marked

end StationaryEnds
