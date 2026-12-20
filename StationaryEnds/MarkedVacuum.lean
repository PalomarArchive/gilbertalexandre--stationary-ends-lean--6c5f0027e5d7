module

public import StationaryEnds.MarkedClassification

/-!
# The vacuum metric of every marked radial representative

A comparison with the analytic contraction identifies the compact orbit
fields on a neighbourhood. Transport the given smooth shift to the dilated
orbit and apply the four-dimensional Ricci calculation to that same shift.
No special decay, Coulomb gauge or time-section condition is imposed here.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Set Matrix CoordinateHansen SectionChange XSpace
open scoped ContDiff

noncomputable section

/-- A genuine stationary vacuum metric on a product tail, using the literal
matrix inverse. The coordinate time vector is timelike. -/
def VacuumAt (G : Spacetime) (p : Event) : Prop :=
  (∀ i j, ricci G (fun q => (G q)⁻¹) i j p = 0) ∧ IsLorentzian (G p) ∧
    (G p).det < 0 ∧ G p 0 0 < 0 ∧ ∀ q, spat q = spat p → G q = G p

namespace Construction

theorem scaled_ricci (D : Construction) {s : ℝ} {β : Shift} (hs : 4 ≤ s)
    (hc : ContDiffOn ℝ 3 β (exterior s))
    (hp : ∀ x ∈ exterior s, ∀ u v, fderiv ℝ β x u v - fderiv ℝ β x v u =
      twistFormE3 D.U x u v)
    {p : Event} (hy : s < eucR (spat p))
    (hpos : (kelvinMetric (gEv D.U) (spat p)).PosDef) (i j : Fin 4) :
    ricci (vacuumMetric4 D.U β) (fun q => (vacuumMetric4 D.U β q)⁻¹) i j p = 0 := by
  let γ := kelvinMetric (gEv D.U)
  let H := kelvinInv fun x => (gEv D.U x)⁻¹
  let Y := kelvinErnstY (evalX D.U.1) (evalX D.U.2)
  have ht : ∀ᶠ y in 𝓝 (spat p), ∀ a b, pd a (fun w => shiftComp β w b) y -
      pd b (fun w => shiftComp β w a) y = twistComp γ H (ernstVf Y) (ernstOmegaf Y) y a b := by
    filter_upwards [continuous_eucR.continuousAt.eventually (lt_mem_nhds hy)] with y h
    have hv := toLp_mem_exterior h
    have hd := (hc.contDiffAt ((isOpen_exterior s).mem_nhds hv)).differentiableAt (by simp)
    exact fun a b => shiftComp_twist hd (hp _ hv) a b
  have h4 := hs.trans_lt hy
  have hI : stat4Inv (ernstVf Y) (shiftComp β) H =ᶠ[𝓝 p]
      fun q => (vacuumMetric4 D.U β q)⁻¹ := by
    filter_upwards [eventually_spat (metricC3_kelvin_gEv D.small h4).inv] with q hq
    exact (Matrix.inv_eq_right_inv (stationaryMetric4D_mul_inv (V := ernstVf Y (spat q))
      (α := shiftComp β (spat q)) (ernstV_pos _ _).ne' hq)).symm
  rw [← ricci_congr EventuallyEq.rfl hI]
  exact exterior_ricci4D_eq_zero D.small D.lap h4 hpos (contDiffAt_shiftComp hc hy) ht i j


theorem vacuum (D : Construction) {R : ℝ} {α : Shift}
    (hc : ContDiffOn ℝ 3 α (exterior R))
    (hp : ∀ y ∈ exterior R, ∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u =
      D.orbit.twist y u v) :
    ∃ S > 0, ∀ p ∈ tail S, VacuumAt (D.orbit.metric α) p ∧
      (D.orbit.γ (spat p)).PosDef := by
  obtain ⟨r, hr, -, hnear⟩ := exists_radius D.U
  let s := max 4 (max (D.ρ * R) r⁻¹)
  have hs : 4 ≤ s := le_max_left _ _
  have hsR : D.ρ * R ≤ s := le_max_of_le_right (le_max_left _ _)
  have hsr : r⁻¹ ≤ s := le_max_of_le_right (le_max_right _ _)
  let β := -undilShift D.ρ⁻¹ α
  obtain ⟨hβ, hb⟩ := D.pull_shift hsR (by norm_num) hc hp
  have hγ (y) (hy : s < eucR y) :=
    kelvinMetric_posDef_of D.small hr hnear (hsr.trans_lt hy)
  have hv (p) (hp : s < eucR (spat p)) (i j) :
      ricci (vacuumMetric4 D.U (-β)) (fun q => (vacuumMetric4 D.U (-β) q)⁻¹) i j p = 0 := by
    have hh : s < eucR (spat (timeRev *ᵥ p)) := by rwa [spat_timeRev]
    exact ricci_vacuumMetric4_neg (metricC3_vacuumMetric4 D.small hs hβ hh)
      (D.scaled_ricci hs hβ hb hh (hγ _ hh)) i j
  have hm : D.orbit.metric α = fun q => vacuumMetric4 D.U (-β) (D.ρ • q) := by
    have hh := undilMetric4_eq D.U D.pos (-β)
    have hsh : undilShift D.ρ (-β) = α := by
      funext x
      simp [β, undilShift, smul_smul, inv_mul_cancel₀ D.pos.ne']
    rw [hsh] at hh
    exact hh
  refine ⟨s / D.ρ, div_pos (by linarith) D.pos, ?_⟩
  intro p hp
  have hh : s < eucR (spat (D.ρ • p)) := by
    rw [eucR_spat_smul D.pos]
    change s / D.ρ < eucR (spat p) at hp
    rwa [div_lt_iff₀ D.pos, mul_comm] at hp
  have hγp : (D.orbit.γ (spat p)).PosDef := by
    change (undilGamma D.ρ D.U (spat p)).PosDef
    rw [undilGamma_eq D.U D.pos, ← spat_smul]
    exact hγ _ hh
  obtain ⟨hL, hdet, -⟩ := stationaryMetric4D_lorentzian (α := shiftComp α (spat p))
    (D.orbit.V_pos (spat p)) hγp
  refine ⟨⟨fun i j => ?_, hL, hdet, neg_lt_zero.mpr (D.orbit.V_pos (spat p)),
    fun q hq => by simp only [Orbit.metric, stat4, hq]⟩, hγp⟩
  rw [hm]
  have hC := metricC3_vacuumMetric4 (α := -β) D.small hs hβ.neg hh
  refine (ricci_dilate D.pos.ne' hC i j).trans ?_
  rw [hv _ hh i j, mul_zero]

end Construction


theorem Orbit.construction (P : Orbit) :
    ∃ D : Construction, D.orbit.mass = P.mass ∧ D.orbit.current = P.current := by
  obtain ⟨hm, hj, hfm, hfj⟩ := P.bounds
  exact Construction.prescribe hm hj hfm hfj

/-- Arbitrary smooth representatives are vacuum, even after a change of time section
with no decay hypothesis at infinity. -/
theorem Representative.vacuum (A : Representative) :
    ∃ S > 0, ∀ p ∈ tail S, VacuumAt A.metric p ∧ (A.orbit.γ (spat p)).PosDef := by
  obtain ⟨D, hM, hJ⟩ := A.orbit.construction
  obtain ⟨s, -, he⟩ := Orbit.physical_of_moments hM hJ
  let R := max s A.R
  have hr : A.R ≤ R := le_max_right _ _
  have ht (x : E3) (hx : x ∈ exterior R) (u v) :
      fderiv ℝ A.α x u v - fderiv ℝ A.α x v u = D.orbit.twist x u v := by
    have h : s < eucR (WithLp.ofLp x) := by
      rw [← norm_toLp_eq_eucR, WithLp.toLp_ofLp]
      exact (le_max_left _ _).trans_lt hx
    rw [A.primitive x (hr.trans_lt hx), ← WithLp.toLp_ofLp 2 x, (he _ h).2.2.2]
  obtain ⟨S, hS, hv⟩ := D.vacuum ((A.smooth_mono hr).of_le (by simp)) ht
  refine ⟨max S s, hS.trans_le (le_max_left _ _), ?_⟩
  intro p hp
  change max S s < eucR (spat p) at hp
  have hps : s < eucR (spat p) := (le_max_right _ _).trans_lt hp
  obtain ⟨⟨hv, hl, hd, hk, -⟩, hγ⟩ := hv p ((le_max_left _ _).trans_lt hp)
  have hmetric : D.orbit.metric A.α =ᶠ[𝓝 p] A.metric := by
    filter_upwards [(tail_open s).mem_nhds (show p ∈ tail s from hps)] with q hq
    rw [Orbit.metric, Representative.metric, Orbit.metric, stat4, stat4,
      (he (spat q) hq).1, (he (spat q) hq).2.1]
  rw [hmetric.eq_of_nhds] at hl hd hk
  rw [(he (spat p) hps).1] at hγ
  refine ⟨⟨fun i j => ?_, hl, hd, hk, fun q hq => by simp only [metric, Orbit.metric, stat4, hq]⟩,
    hγ⟩
  rw [← ricci_congr hmetric (hmetric.mono fun q hq => congrArg Inv.inv hq)]
  exact hv i j

/-- The marked classification in radial charts. In particular there is a vacuum
spacetime in every class, and all smooth choices of time section are vacuum. -/
theorem vacuum_classification :
    (∀ A : Representative, ∃ S > 0, ∀ p ∈ tail S, VacuumAt A.metric p ∧
      (A.orbit.γ (spat p)).PosDef) ∧
    Function.Bijective (fun A : Germ => (⟨moments A, admissible A⟩ : {m // Admissible m})) :=
  ⟨Representative.vacuum, classification⟩

end

end StationaryEnds.Marked
