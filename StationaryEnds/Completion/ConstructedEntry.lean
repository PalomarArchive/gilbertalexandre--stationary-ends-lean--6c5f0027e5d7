module

public import StationaryEnds.Completion.ExteriorCompletion
public import StationaryEnds.VacuumEnd.HansenFalloff

/-!
# Exterior estimates and vacuum conditions for the prescribed ends

Use the same undilated metric and shift as in the exact moment
construction. Identify the Hansen pair and the shift equation in the
physical coordinates of the completion theorem.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix XSpace
open scoped ContDiff

theorem scaled_estimate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℕ} {f : R3 → F} (h : ADM.Scaled p f) (n : ℕ) :
    Completion.Estimate cartesian n (-(p:ℝ)) f := by
  apply Completion.Estimate.of_iterated (h.smooth.mono fun _ hx => hx.of_le (by simp))
  intro j _
  obtain ⟨C,hC,he⟩ := h.all_orders j
  refine ⟨C,hC,he.mono fun x hx => ?_⟩
  change _ ≤ C * ‖x‖ ^ (-(p:ℝ) - j)
  rw [show -(p:ℝ) - j = -((p+j:ℕ):ℝ) by push_cast; ring, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast, ← div_eq_mul_inv]
  exact hx

namespace Realization

noncomputable def metric (ρ : ℝ) (U : Pot2) : MetricField := fun y => undilGamma ρ U (vec y)

noncomputable def lapse (ρ : ℝ) (U : Pot2) : Scalar := fun y => undilV ρ U (vec y)

noncomputable def twist (ρ : ℝ) (U : Pot2) : Scalar := fun y => undilOmega ρ U (vec y)

noncomputable def pair (ρ : ℝ) (U : Pot2) : Pair :=
  hansenPair (lapse ρ U) (twist ρ U)

variable {ρ : ℝ} {U : Pot2}

theorem mass (ρ : ℝ) (U : Pot2) :
    pair ρ U 0 = fun y => kelvinPot (undilPot ρ (evalX U.1)) (vec y) :=
  funext fun y => (ADM.recover_hansen ρ U (vec y)).1

theorem current (ρ : ℝ) (U : Pot2) :
    pair ρ U 1 = fun y => kelvinPot (undilPot ρ (evalX U.2)) (vec y) :=
  funext fun y => (ADM.recover_hansen ρ U (vec y)).2

theorem metric_decay (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0) (n : ℕ) (i j : Fin 3) :
    Completion.Estimate cartesian n (-(3/2))
      (fun y => metric ρ U y i j - (1:Mat3) i j) := by
  obtain ⟨r,hr,hl,he⟩ := exists_radius U
  have hd := compactData_U hU hr hl he
  exact (scaled_estimate (ADM.scaled_orbit_remainder hd hl hρ i j) n).weaken (by norm_num)

theorem pair_decay (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0) (n : ℕ) (k : Fin 2) :
    Completion.Estimate cartesian n (-1) (pair ρ U k) := by
  obtain ⟨r,hr,hl,he⟩ := exists_radius U
  have hd := compactData_U hU hr hl he
  fin_cases k
  · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,mass]
    simpa only [Nat.cast_one] using! scaled_estimate
      (ADM.scaled_hansen (mul_pos hρ hr) (ADM.smooth_undilated hρ hd.smoothM)) n
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,current]
    simpa only [Nat.cast_one] using! scaled_estimate
      (ADM.scaled_hansen (mul_pos hρ hr) (ADM.smooth_undilated hρ hd.smoothJ)) n

theorem radial (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0) :
    ∀ᶠ y in ADM.infinity, metric ρ U y *ᵥ vec y = vec y := by
  filter_upwards [ADM.eventually_gt (ρ * (1/4))⁻¹] with y hy
  exact ADM.orbit_radial hU hρ (by rwa [← norm_eq_eucR_ofLp])

theorem metric_smooth (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0) :
    ∀ᶠ y in ADM.infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => metric ρ U x i j) y := by
  obtain ⟨r,hr,hl,he⟩ := exists_radius U
  have hd := compactData_U hU hr hl he
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [(ADM.scaled_orbit_remainder hd hl hρ i j).smooth] with y hy
  simpa only [sub_add_cancel] using! hy.add (contDiffAt_const (c := (1:Mat3) i j))

theorem lapse_twist_smooth (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0) :
    ∀ᶠ y in ADM.infinity, ContDiffAt ℝ 3 (lapse ρ U) y ∧ ContDiffAt ℝ 2 (twist ρ U) y := by
  obtain ⟨r,hr,hl,he⟩ := exists_radius U
  have hd := compactData_U hU hr hl he
  have hm := ADM.scaled_norm_diff hd hl hρ
    (show evalX U.1 0 = ρ * (evalX U.1 0 / ρ) by field_simp)
  have hj := ADM.scaled_hansen (mul_pos hρ hr) (ADM.smooth_undilated hρ hd.smoothJ)
  filter_upwards [hm.smooth,hj.smooth] with y hv hw
  have hv' : ContDiffAt ℝ ∞ (lapse ρ U) y := by
    simpa only [sub_add_cancel] using! hv.add (contDiffAt_const (c := (1:ℝ)))
  refine ⟨hv'.of_le (by simp),?_⟩
  change ContDiffAt ℝ 2 (fun x => undilOmega ρ U (vec x)) y
  simp only [ADM.undilOmega_hansen]
  exact ((contDiffAt_const.mul hv').mul hw).of_le (by simp)

theorem inverse (ρ : ℝ) (U : Pot2) {z : Coords} (hz : 0 < eucR z) :
    (undilGamma ρ U z)⁻¹ = undilGammaInv ρ U z := by
  have hr := Matrix.inv_eq_right_inv (reflMat_mul_self (radS_ne_zero_of_eucR_pos hz))
  simp only [undilGamma, undilGammaInv, kelvinMetric, kelvinInv, undilMat,
    Matrix.mul_inv_rev, hr, Matrix.mul_assoc]

variable {α : R3 → R3 →L[ℝ] ℝ} {y : R3}

theorem shift_twist (hα : DifferentiableAt ℝ α y) (hy : 0 < ‖y‖)
    (ht : ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v)
    (i j : Fin 3) :
    pd i (fun z => shiftComp α z j) (vec y) - pd j (fun z => shiftComp α z i) (vec y) =
      -twistComp (inCoords (metric ρ U)) (inCoords (fun t => (metric ρ U t)⁻¹))
        (inCoords (lapse ρ U)) (inCoords (twist ρ U)) (vec y) i j := by
  have he : 0 < eucR (vec y) := by rwa [← norm_eq_eucR_ofLp]
  have ha : DifferentiableAt ℝ α (WithLp.toLp 2 (vec y)) := hα
  rw [pd_shiftComp ha, pd_shiftComp ha]
  have hd := ht (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [undilTwistPaper, paperTwist, matBil_single] at hd
  change _ = -twistComp (undilGamma ρ U) (fun z => (undilGamma ρ U z)⁻¹)
    (undilV ρ U) (undilOmega ρ U) (vec y) i j
  simp only [twistComp,inverse ρ U he]
  exact hd

/-- Verify the hypotheses for the actual stationary metric and its
physical twist primitive. -/
theorem vacuum_exterior {R : ℝ} (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0)
    (hα : ∀ᶠ y in ADM.infinity, ContDiffAt ℝ ∞ α y)
    (ht : ∀ y ∈ exterior R, ∀ u v,
      fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v)
    (hv : ∀ p : Fin 4 → ℝ, R < eucR (spat p) →
      (∀ μ ν, ricci (undilMetric4 ρ U α) (fun q => (undilMetric4 ρ U α q)⁻¹) μ ν p = 0) ∧
      (undilGamma ρ U (spat p)).PosDef) (n : ℕ) :
    VacuumExterior n (metric ρ U) (lapse ρ U) (twist ρ U) (shiftComp α) := by
  refine ⟨?_,metric_decay hρ hU n,pair_decay hρ hU n⟩
  filter_upwards [hα,metric_smooth hρ hU,lapse_twist_smooth hρ hU,
    ADM.eventually_gt R,ADM.eventually_gt 0] with y ha hg hw hy hp
  let p : Fin 4 → ℝ := Fin.cons 0 (vec y)
  have hs : spat p = vec y := by funext i; simp only [spat,p,Fin.cons_succ]
  obtain ⟨hric,hpos⟩ := hv p (by rw [hs,← norm_eq_eucR_ofLp]; exact hy)
  rw [hs] at hpos
  refine ⟨hpos,ernstV_pos _ _,fun i j => (hg i j).of_le (by simp),hw.1,hw.2,
    ?_,shift_twist (ha.differentiableAt (by simp)) hp (ht y hy),hric⟩
  have ha' : ContDiffAt ℝ 3 α y := ha.of_le (by simp)
  exact contDiffAt_pi.mpr fun i =>
    (ha'.comp (vec y) coordMap.contDiff.contDiffAt).clm_apply
      (contDiffAt_const (c := ev i))

end Realization

end Ernst

end StationaryEnds.Completion.Coupled
