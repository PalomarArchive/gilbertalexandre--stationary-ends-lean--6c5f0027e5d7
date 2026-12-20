module

public import StationaryEnds.CompactStationary

/-!
# Inversion of radial stationary products

Kelvin inversion is smooth on both deleted charts, interchanges their
end filters and reverses spatial orientation. It transports both the
physical metric and the exterior derivative of a global shift.
-/

@[expose] public section

namespace StationaryEnds.Punctured

open Filter Topology Matrix Eikonal
open scoped ContDiff

noncomputable section

open SectionChange Marked

open XSpace

theorem beyond_nonzero : ∀ᶠ x in beyond, x ≠ 0 :=
  (Marked.eventually_radius 0).mono fun _ h => eucR_pos_iff.mp h

theorem puncture_nonzero : ∀ᶠ x in puncture, x ≠ 0 := self_mem_nhdsWithin

theorem kelvin_into : Tendsto kelvin beyond puncture :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_kelvin, beyond_nonzero.mono fun _ h => kelvin_ne_zero h⟩

theorem kelvin_out : Tendsto kelvin puncture beyond := by
  rw [beyond, tendsto_comap_iff, tendsto_atTop]
  intro r
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hsmall : ∀ᶠ x in 𝓝 (0 : Point), eucR x < R⁻¹ :=
    continuous_eucR.continuousAt.eventually (gt_mem_nhds (by simp [eucR, radS, hR]))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, puncture_nonzero] with x hx hn
  rw [Function.comp_apply, eucR_kelvin]
  exact (le_max_right _ _).trans ((lt_inv_comm₀ hR (eucR_pos_iff.mpr hn)).mpr hx).le

theorem kelvin_twice {x : Point} (hx : x ≠ 0) : kelvin (kelvin x) = x := by
  rw [kelvin, radS_kelvin, inv_inv, kelvin, smul_smul, mul_inv_cancel₀ (radS_pos hx).ne', one_smul]

theorem radial_chart (P : Orbit) : Chart radS P.g := by
  refine ⟨P.sol.analyticAt_g P.hr, ?_, P.sol.g_zero, analyticAt_radS,
    puncture_nonzero.mono fun _ hx => radS_pos hx, by simp [radS], ?_, ?_⟩
  · exact eventually_of_mem (Metric.ball_mem_nhds (0 : Point) P.hr) fun _ hx => P.sol.symm _ hx
  · intro i
    rw [radS_eq_sqR_fun, pd_sqR]
    simp
  · intro i j
    rw [radS_eq_sqR_fun, show pd j sqR = fun x => 2 * x j from
      funext fun x => pd_sqR x j, pd_const_mul (differentiableAt_coord _ _), pd_coord]
    simp [Matrix.one_apply, eq_comm]

def radial (P : Orbit) := orbitFields radS P.M P.J P.g

theorem radial_lapse (P : Orbit) (x : Point) : (radial P).V (kelvin x) = P.V x := by
  rw [radial, orbitFields, potentials_radS]
  rfl

theorem radial_twist (P : Orbit) (x : Point) : (radial P).W (kelvin x) = P.W x := by
  rw [radial, orbitFields, potentials_radS]
  rfl

theorem radial_metric (P : Orbit) {x : Point} (hx : x ≠ 0) :
    pullMetric kelvin (radial P).γ x = P.γ x := by
  rw [radial, orbitFields, factor_radS]
  exact pullMetric_kelvin (radS_pos hx).ne'

theorem radial_diff (P : Orbit) : ∀ᶠ x in puncture, DifferentiableAt ℝ (radial P).W x := by
  have hB : ∀ᶠ y in 𝓝 (0 : Point), y ∈ Metric.ball (0 : Point) P.r :=
    Metric.ball_mem_nhds _ P.hr
  filter_upwards [puncture_nonzero, hB.filter_mono nhdsWithin_le_nhds] with x hx hm
  rw [radial, orbitFields, potentials_radS]
  have hy : ContDiffAt ℝ 1 (ernstY P.M P.J) x :=
    contDiffAt_ernstY_of hx (P.sol.analytic_uM _ hm).contDiffAt (P.sol.analytic_uJ _ hm).contDiffAt
  exact (contDiffAt_ernstVf hy).2.differentiableAt one_ne_zero

theorem kelvin_transport (P : Orbit) :
    ∀ᶠ x in beyond, Transport (physical P) (radial P) kelvin (-1) x := by
  filter_upwards [beyond_nonzero, P.regular, kelvin_into.eventually (radial_chart P).physical_c3,
    kelvin_into.eventually (radial_diff P)] with x hx hr hg hw
  exact ⟨contDiffAt_kelvin (radS_pos hx).ne', radial_metric P hx, hr.1, hg.metricNear,
    (radial_lapse P x).symm, Eventually.of_forall fun y => (radial_twist P y).symm, hw,
    kelvin_sign x hx⟩

theorem kelvin_link {P : Orbit} {α β : Form} (he : α = pullForm kelvin β) :
    Link atEnd innerEnd ((physical P).metric α) ((radial P).metric β)
      (rise kelvin) (rise kelvin) := by
  rw [outer_eq, innerEnd]
  refine spatial_link kelvin_into kelvin_out (beyond_nonzero.mono fun _ hx => kelvin_twice hx)
    (puncture_nonzero.mono fun _ hx => kelvin_twice hx)
    (beyond_nonzero.mono fun _ hx => contDiffAt_kelvin (radS_pos hx).ne')
    (puncture_nonzero.mono fun _ hx => contDiffAt_kelvin (radS_pos hx).ne') ?_
  refine (tendsto_comap.eventually (kelvin_transport P)).mono fun p h => ?_
  exact rise_metric (h.smooth.differentiableAt (by simp)) h.metric h.lapse
    (by rw [← h.lapse]; exact (P.V_pos _).ne') (congrFun he _)

theorem exterior_of_compact (P : Orbit) {α : Form}
    (ha : ∀ᶠ x in puncture, (radial P).Primitive 1 α x) :
    ∃ A : Representative, A.orbit = P ∧
      Link atEnd innerEnd A.metric ((radial P).metric α) (rise kelvin) (rise kelvin) := by
  have hh : ∀ᶠ y in beyond, (physical P).Primitive (-1) (pullForm kelvin α) y := by
    filter_upwards [kelvin_transport P, kelvin_into.eventually ha] with y ht hy
    simpa only [one_mul] using ht.primitive hy
  obtain ⟨A, hp, he⟩ := representative P hh
  subst P
  exact ⟨A, rfl, kelvin_link he⟩

end

end StationaryEnds.Punctured
