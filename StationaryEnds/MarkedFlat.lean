module

public import StationaryEnds.FlatConnection
public import StationaryEnds.MarkedIsometry
public import StationaryEnds.Completion.CompactAdapter

/-!
# The flat class of stationary representatives

A decaying choice of time section gives the power-law bounds used for
parallelism. The resulting local calculation recovers the unit norm and
zero twist. For an arbitrary choice of section, flatness transports to a
decaying representative on a common tail.
-/

@[expose] public section

namespace StationaryEnds.Marked

open Filter Topology Matrix SectionChange XSpace
open scoped ContDiff

theorem tendsto_zeroSection : Tendsto zeroSection infinity atEnd := by
  refine tendsto_comap_iff.mpr (tendsto_comap_iff.mpr ?_)
  simpa only [Function.comp_def, space_norm, spat_zeroSection] using
    (show Tendsto eucR infinity atTop from tendsto_comap)

theorem infinity_eventually_nhds {P : Space → Prop} (h : ∀ᶠ x in infinity, P x) :
    ∀ᶠ x in infinity, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨R,hR,he⟩ := eventually_iff.mp h
  exact (eventually_radius R).mono fun _ hx =>
    (continuous_eucR.continuousAt.eventually (lt_mem_nhds hx)).mono he

/-- Transfer the full stationary profiles from the constructed radial solution.
The time section may be any smooth primitive with a decaying profile. -/
theorem Representative.stationaryFalloff (A : Representative) (hα : ADM.Scaled 2 A.α) :
    ∃ m : ℝ, ∀ t, ADM.StationaryFalloff m A.metric t := by
  obtain ⟨D, hm, hj⟩ := A.orbit.construction
  obtain ⟨s, -, he⟩ := Orbit.physical_of_moments hm hj
  obtain ⟨r, hr, hr', hnear⟩ := exists_radius D.U
  have hd := compactData_U D.small hr hr' hnear
  let m := evalX D.U.1 0 / D.ρ
  have hm' : evalX D.U.1 0 = D.ρ * m := (mul_div_cancel₀ _ D.pos.ne').symm
  refine ⟨m, fun t => ?_⟩
  have hs : ADM.StationaryFalloff m (D.orbit.metric A.α) t :=
    ADM.lift_falloff hd hr' D.pos hm' hα
      (Eventually.of_forall fun y => ADM.undilGamma_symmetric D.small _ _) t
  have hg : ∀ᶠ y in ADM.infinity,
      D.orbit.metric A.α (ADM.event t y) = A.metric (ADM.event t y) := by
    filter_upwards [ADM.eventually_gt s] with y hy
    rw [norm_eq_eucR_ofLp] at hy
    simp only [Representative.metric, Orbit.metric, stat4, ADM.spat_event, (he _ hy).1,
      (he _ hy).2.1]
  refine ⟨fun p => ?_, ?_, hs.time.congr ?_, fun j => (hs.mixed j).congr ?_,
    fun i j => (hs.space i j).congr ?_⟩
  · simp only [Representative.metric, Orbit.metric, stat4, ADM.spat_event, toLpL_apply]
  · filter_upwards [hg, hs.symmetric] with y hy h
    rw [← hy]; exact h
  · filter_upwards [hg] with y hy
    rw [hy]
  · filter_upwards [hg] with y hy
    rw [hy]
  · filter_upwards [hg] with y hy
    simp only [ADM.slice_apply, hy]

theorem Representative.coordinateFalloff (A : Representative) (hα : ADM.Scaled 2 A.α) :
    CoordinateFalloff A.metric := by
  obtain ⟨_, ht⟩ := A.stationaryFalloff hα
  exact Marked.coordinateFalloff (ht 0)

theorem Orbit.metricC3 (P : Orbit) : ∀ᶠ x in infinity, MetricC3 P.γ P.γi x :=
  Punctured.kelvin_chart_metricC3 (Punctured.radial_chart P)

theorem Representative.metricC3 (A : Representative) :
    ∀ᶠ p in atEnd, MetricC3 A.metric (fun z => (A.metric z)⁻¹) p := by
  rw [Punctured.outer_eq]
  exact (tendsto_comap.eventually
    (Punctured.physical_metricC3 A (Punctured.radial_chart A.orbit))).mono fun p hp => hp p rfl

private theorem hodge_zero {P : Orbit} {x : Space}
    (hinv : P.γi x * P.γ x = 1) (hpos : 0 < (P.γ x).det)
    (ht : ∀ i j : Fin 3, P.twist (WithLp.toLp 2 x) (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = 0) : ∀ i, pd i P.W x = 0 := by
  have hc : √(P.γ x).det * (P.V x ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hpos).ne' (inv_ne_zero (pow_ne_zero _ (P.V_pos x).ne'))
  have he (i j : Fin 3) : ∑ k, ∑ l, levi i j k * P.γi x k l * pd l P.W x = 0 := by
    have e := ht i j
    simp only [Orbit.twist, paperTwist, matBil_single, paperTwistMat, Matrix.of_apply,
      neg_eq_zero, mul_eq_zero, hc, false_or] at e
    exact e
  have h : P.γi x *ᵥ (fun i => pd i P.W x) = 0 := by
    funext i
    fin_cases i
    · have e := he 1 2
      norm_num [levi, Fin.sum_univ_three] at e
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using e
    · have e := he 2 0
      norm_num [levi, Fin.sum_univ_three] at e
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using e
    · have e := he 0 1
      norm_num [levi, Fin.sum_univ_three] at e
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using e
  have hm := congrArg (fun v => P.γ x *ᵥ v) h
  simp only [mulVec_mulVec, mul_eq_one_comm.mp hinv, one_mulVec, Matrix.mulVec_zero] at hm
  exact congrFun hm

/-- Vanishing spacetime curvature and power decay force the normalized Killing
norm to be one. The mixed coefficients then recover a closed shift, and the
invertible spatial Hodge operator forces the normalized twist to vanish. -/
theorem Representative.flat_fields_of_power (A : Representative) {β : ℝ}
    (hf : ∀ᶠ p in atEnd, FlatAt A.metric p) (hp : PowerFalloff β A.metric) :
    A.orbit.V =ᶠ[infinity] (fun _ => 1) ∧ A.orbit.W =ᶠ[infinity] (fun _ => 0) := by
  have hs := tendsto_zeroSection.eventually
    (hp.smooth.and (hp.stationary.and (hp.closed_time hf)))
  have hv : A.orbit.V =ᶠ[infinity] (fun _ => 1) := by
    have hl := A.orbit.V_limit.sub_const 1
    rw [sub_self] at hl
    suffices (fun x => A.orbit.V x - 1) =ᶠ[infinity] (fun _ => 0) from
      this.mono fun _ hx => sub_eq_zero.mp hx
    apply equal_of_gradient hl tendsto_const_nhds
    filter_upwards [hs, Punctured.kelvin_chart_lapse A.orbit] with x hx hc
    have hd := hc.differentiableAt (by norm_num)
    refine ⟨hd.sub_const _, differentiableAt_const _, ?_⟩
    rw [fderiv_sub_const, fderiv_fun_const]
    apply Unrestricted.fderiv_eq_zero_of_pd
    intro i
    have he := hx.2.2 i.succ 0
    rw [hx.2.1, ← pd_zeroSection (hx.1.metricNear.diff 0 0)] at he
    simpa only [metric, Orbit.metric, stat4, spat_zeroSection, stationaryMetric4D_zero_zero,
      pd_neg hd, neg_eq_zero] using he
  refine ⟨hv, equal_of_gradient A.orbit.W_limit tendsto_const_nhds ?_⟩
  filter_upwards [hs, A.orbit.regular, A.orbit.W_diff, infinity_eventually_nhds hv,
    eventually_radius A.R] with x hx hr hd hn hy
  refine ⟨hd, differentiableAt_const _, ?_⟩
  rw [fderiv_fun_const]
  apply Unrestricted.fderiv_eq_zero_of_pd
  apply hodge_zero hr.1 hr.2
  intro i j
  have ha := (A.smooth.differentiableOn (by simp)).differentiableAt
    ((isOpen_exterior _).mem_nhds (toLp_mem_exterior hy))
  rw [← A.primitive _ (toLp_mem_exterior hy), ← pd_shiftComp ha, ← pd_shiftComp ha]
  apply sub_eq_zero.mpr
  have hz (k l : Fin 3) :
      pd k.succ (fun p => A.metric p l.succ 0) (zeroSection x) =
      -pd k (fun y => shiftComp A.α y l) x := by
    have he : (fun y => A.metric (zeroSection y) l.succ 0) =ᶠ[𝓝 x]
        fun y => -shiftComp A.α y l := by
      filter_upwards [hn] with y h
      simp only [metric, Orbit.metric, stat4, spat_zeroSection, stationaryMetric4D_succ_zero,
        h, neg_mul, one_mul]
    rw [← pd_zeroSection (hx.1.metricNear.diff l.succ 0), pd_congr he, pd_neg
      ((contDiffAt_shiftComp (A.smooth.of_le (by simp)) hy l).differentiableAt (by norm_num))]
  have he := hx.2.2 i.succ j.succ
  rw [hz, hz, neg_inj] at he
  exact he

/-- The two normalized fields determine both moment lists even for an
arbitrary time section. -/
theorem Orbit.moments_zero_of_fields (P : Orbit)
    (hv : P.V =ᶠ[infinity] (fun _ => 1)) (hw : P.W =ᶠ[infinity] (fun _ => 0)) :
    P.mass = 0 ∧ P.current = 0 := by
  have hk : ∀ᶠ x in infinity, kelvinPot P.M x = kelvinPot 0 x ∧
      kelvinPot P.J x = kelvinPot 0 x := by
    filter_upwards [hv, hw] with x h₁ h₂
    rw [V_eq] at h₁
    rw [W_eq] at h₂
    constructor
    · rw [← ernst_ZM_recover (kelvinPot P.M x) (kelvinPot P.J x), h₁, h₂]
      norm_num [kelvinPot]
    · rw [← ernst_ZJ_recover (kelvinPot P.M x) (kelvinPot P.J x), h₁, h₂]
      norm_num [kelvinPot]
  have hm := kelvin_injective P.analytic_mass.continuousAt continuousAt_const
    (hk.mono fun _ hx => hx.1)
  have hj := kelvin_injective P.analytic_current.continuousAt continuousAt_const
    (hk.mono fun _ hx => hx.2)
  constructor <;> funext n
  · rw [(P.jets n).1, taylorTensor_congr hm]
    exact (congrArg (stfProj n) (taylorTensor_zero_fun n)).trans (map_zero _)
  · rw [(P.jets n).2, taylorTensor_congr hj]
    exact (congrArg (stfProj n) (taylorTensor_zero_fun n)).trans (map_zero _)

/-- Flatness pulls back under a spatially proper smooth metric pullback.
Time or marking preservation is unnecessary. -/
theorem flat_tail_pull {g h : Spacetime} {Φ : Transform}
    (hg : ∀ᶠ p in atEnd, MetricC3 g (fun z => (g z)⁻¹) p)
    (hh : ∀ᶠ p in atEnd, MetricC3 h (fun z => (h z)⁻¹) p)
    (ht : Tendsto Φ atEnd atEnd) (hs : ∀ᶠ p in atEnd, ContDiffAt ℝ 3 Φ p)
    (he : ∀ᶠ p in atEnd, pullMetric Φ h p = g p)
    (hf : ∀ᶠ p in atEnd, FlatAt h p) : ∀ᶠ p in atEnd, FlatAt g p := by
  filter_upwards [hg, ht.eventually hh, hs, local_tail he, ht.eventually hf]
    with p hp hq hΦ hm hF
  exact hF.pull hq hp hΦ hm

theorem ProductIsometry.flat {A B : Representative} {Φ Ψ : Transform}
    (h : ProductIsometry A B Φ Ψ) (hf : ∀ᶠ p in atEnd, FlatAt B.metric p) :
    ∀ᶠ p in atEnd, FlatAt A.metric p :=
  flat_tail_pull A.metricC3 B.metricC3 h.sends
    (h.smooth.mono fun _ hs => hs.of_le (by simp)) h.metric hf

/-- Each class admits a time section with a shift of order two. -/
theorem Representative.decaying (A : Representative) :
    ∃ B : Representative, B.Equivalent A ∧ ADM.Scaled 2 B.α := by
  obtain ⟨hm, hj, hfm, hfj⟩ := A.orbit.bounds
  obtain ⟨B, he, hs⟩ := realize_admissible
    (m := A.moments) ⟨hm, hj, hfm, hfj, A.current_zero⟩
  exact ⟨B, of_moments he, hs⟩

/-- The arbitrary-section form of the flat-class rigidity statement. -/
theorem Representative.flat_fields (A : Representative)
    (hf : ∀ᶠ p in atEnd, FlatAt A.metric p) :
    A.orbit.V =ᶠ[infinity] (fun _ => 1) ∧ A.orbit.W =ᶠ[infinity] (fun _ => 0) := by
  obtain ⟨B, he, hs⟩ := A.decaying
  obtain ⟨_, _, hi, _⟩ := isometric_of_equivalent he
  obtain ⟨hv, hw⟩ := B.flat_fields_of_power (hi.flat hf) (B.coordinateFalloff hs).power
  have hv' : A.orbit.V =ᶠ[infinity] B.orbit.V :=
    (recover_quotient he).mono fun _ hx => hx.1.symm
  exact ⟨hv'.trans hv, (recover_twist he).symm.trans hw⟩

theorem Representative.moments_zero_of_flat (A : Representative)
    (hf : ∀ᶠ p in atEnd, FlatAt A.metric p) : A.moments = 0 := by
  obtain ⟨hv, hw⟩ := A.flat_fields hf
  obtain ⟨hm, hj⟩ := A.orbit.moments_zero_of_fields hv hw
  exact Prod.ext hm hj

/-- The constant solution provides a representative for the zero lists. -/
noncomputable def Orbit.minkowski : Orbit :=
  ⟨1, one_pos, fun _ => 1, 0, 0, flat_isRadialEESolution 1⟩

theorem Orbit.minkowski_w : minkowski.W = fun _ => 0 := by
  funext x
  rw [W_eq]
  simp [minkowski, kelvinPot, ernstOmega]

noncomputable def Representative.minkowski : Representative where
  orbit := Orbit.minkowski
  α := fun _ => 0
  R := 1
  pos := one_pos
  smooth := contDiffOn_const
  primitive := by
    intro y _ u v
    simp [Orbit.twist, paperTwist, matBil_apply, paperTwistMat,
      Orbit.minkowski_w, pd_const_fun]

theorem Representative.minkowski_metric :
    minkowski.metric =ᶠ[atEnd] (fun _ => eta4) := by
  refine eventually_tail.mpr ⟨1, one_pos, ?_⟩
  intro p hp
  have hx : 0 < eucR (spat p) := lt_trans one_pos hp
  have he : Orbit.minkowski.γ (spat p) = 1 := by
    simp only [Orbit.γ, kelvinMetric, Orbit.minkowski, Matrix.mul_one,
      reflMat_mul_self (radS_ne_zero_of_eucR_pos hx)]
  have hv : Orbit.minkowski.V (spat p) = 1 := by
    rw [Orbit.V_eq]
    simp [Orbit.minkowski, kelvinPot, ernstV_zero]
  change stationaryMetric4D (Orbit.minkowski.V (spat p)) (shiftComp (fun _ => 0) (spat p))
    (Orbit.minkowski.γ (spat p)) = eta4
  rw [hv, he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shiftComp, stationaryMetric4D, eta4, blk4]

theorem flatAt_eta4 (x : Event) : FlatAt (fun _ => eta4) x := by
  have h (i j k : Fin 4) :
      christoffel (fun _ => eta4) (fun _ => eta4⁻¹) i j k = fun _ => 0 := by
    funext y
    simp [christoffel, chrAt, dMat, pd]
  intro i j k l
  simp [riemann, h, pd]

theorem Representative.flat_iff (A : Representative) :
    (∀ᶠ p in atEnd, FlatAt A.metric p) ↔ A.moments = 0 := by
  refine ⟨A.moments_zero_of_flat, fun h => ?_⟩
  have hf : ∀ᶠ p in atEnd, FlatAt minkowski.metric p :=
    (local_tail minkowski_metric).mono fun p he =>
      (flatAt_eta4 p).congr (EventuallyEq.symm he)
  obtain ⟨_, _, hi, _⟩ := isometric_of_equivalent
    (of_moments (h.trans (minkowski.moments_zero_of_flat hf).symm))
  exact hi.flat hf

end StationaryEnds.Marked
