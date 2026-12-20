module

public import StationaryEnds.VacuumEnd.IntegrableCharges
public import StationaryEnds.MarkedFlat
public import StationaryEnds.PowerEstimates

/-!
# Reading the ADM energy from the normalized Killing field

The leading inverse-radius coefficient of the lapse squared is independent
of the time section. The energy on every constant-time slice of a decaying
section is one half this coefficient, even if the mass vanishes.
-/

@[expose] public section

namespace StationaryEnds

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 800000

namespace ADM

theorem Decays.times_radius {f : E3 → ℝ} (h : Decays 2 f) :
    Decays 1 (fun y => ‖y‖ * f y) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt 0,h] with y hy hf
  rw [norm_mul,Real.norm_of_nonneg hy.le,pow_one]
  refine (mul_le_mul_of_nonneg_left hf hy.le).trans ?_
  exact le_of_eq (by field_simp)

theorem mass_limit {g : SpaceTime} {t m : ℝ}
    (h : Scaled 2 (fun y => g (event t y) 0 0 + (1 - 2 * m / ‖y‖))) :
    Tendsto (fun y => ‖y‖ * (1 + g (event t y) 0 0) / 2) infinity (𝓝 m) := by
  have hd := h.decays.times_radius.tendsToZero one_pos
  have he := (hd.div_const 2).add_const m
  rw [zero_div, zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt 0] with y hy
  field_simp
  ring

end ADM

namespace Marked

theorem Construction.mass_scale (D : Construction) :
    evalX D.U.1 0 = D.ρ * D.orbit.mass 0 Fin.elim0 := by
  rw [(D.orbit.jets 0).1,stfProj_rank_zero]
  simp [taylorTensor,iteratedFDeriv_zero_apply,orbit,undilPot,
    mul_inv_cancel_left₀ D.pos.ne']

theorem Orbit.lapse_remainder (P : Orbit) :
    ADM.Scaled 2 (fun y => P.V (WithLp.ofLp y) -
      (1 - 2 * P.mass 0 Fin.elim0 / ‖y‖)) := by
  obtain ⟨D,hm,hj⟩ := P.construction
  obtain ⟨s,-,he⟩ := Orbit.physical_of_moments hm hj
  obtain ⟨r,hr,hr',hnear⟩ := exists_radius D.U
  have hd := compactData_U D.small hr hr' hnear
  apply (ADM.scaled_norm_remainder hd hr' D.pos D.mass_scale).congr
  filter_upwards [ADM.eventually_gt s] with y hy
  rw [norm_eq_eucR_ofLp] at hy
  change D.orbit.V (WithLp.ofLp y) - _ = _
  rw [hm,(he _ hy).2.1]

theorem Representative.killing_mass (A : Representative) (t : ℝ) :
    Tendsto (fun y => ‖y‖ * (1 + A.metric (ADM.event t y) 0 0) / 2) ADM.infinity
      (𝓝 (A.moments.1 0 Fin.elim0)) := by
  apply ADM.mass_limit
  simp only [metric,Orbit.metric,stat4,ADM.spat_event,stationaryMetric4D_zero_zero]
  simpa only [moments,neg_sub,sub_eq_add_neg,neg_add_rev,neg_neg,add_comm] using
    A.orbit.lapse_remainder.neg

theorem Representative.charge_falloff (A : Representative) (hα : ADM.Scaled 2 A.α) :
    ∀ t, ADM.StationaryFalloff (A.moments.1 0 Fin.elim0) A.metric t := by
  obtain ⟨m,h⟩ := A.stationaryFalloff hα
  let _ : ADM.infinity.NeBot := (Killing.ray_tends Killing.north_norm).neBot
  rw [tendsto_nhds_unique (A.killing_mass 0) (ADM.mass_limit (h 0).time)]
  exact h

theorem Representative.charges (A : Representative) (hα : ADM.Scaled 2 A.α) :
    ADM.IntegrableCharges (A.moments.1 0 Fin.elim0) A.metric :=
  ADM.integrable_charges (A.charge_falloff hα)

theorem Representative.charged_section (A : Representative) :
    ∃ B : Representative, B.Equivalent A ∧ ADM.Scaled 2 B.α ∧
      ADM.IntegrableCharges (A.moments.1 0 Fin.elim0) B.metric := by
  obtain ⟨B,h,hα⟩ := A.decaying
  exact ⟨B,h,hα,by rw [← equivalent_iff.mp h]; exact B.charges hα⟩

end Marked

end StationaryEnds
