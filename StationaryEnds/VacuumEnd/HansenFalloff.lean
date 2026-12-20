module

public import StationaryEnds.VacuumEnd.InvariantDecay

/-!
# Full Cartesian falloff of the Hansen and twist potentials

A compact Taylor expansion at the added point determines the physical
coefficients with uniform estimates at every derivative order. In particular
a vanishing current monopole makes the exact current dipole the leading
coefficient of the twist potential.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix XSpace Set MeasureTheory
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-- Evaluating a rank-one moment in a physical direction. -/
noncomputable def dipoleValue (A : Tensor 1) (y : Coord) : ℝ :=
  ∑ i, y i * A (fun _ => i)

theorem dipole_of_exact {u : Coord → ℝ} {A : Tensor 1}
    (h : stfProj 1 (taylorTensor 1 u) = A) (y : Coord) :
    dipoleValue A y = fderiv ℝ u 0 y := by
  rw [← h, stfProj_of_mem (mem_stf_one _), fderiv_apply_eq_sum_pd]
  simp [dipoleValue, taylorTensor, iteratedFDeriv_one_apply, pd]

section Taylor

variable {r : ℝ} {u : Coord → ℝ}

/-- A smooth compact function pulled back by inversion is a profile of order zero. -/
theorem scaled_compact (hr : 0 < r) (hu : ∀ x, eucR x < r → ContDiffAt ℝ ∞ u x) :
    Scaled 0 (fun y => u (kelvin (WithLp.ofLp y))) := by
  refine ⟨r, fun q => u (kq q), hr, fun q hq => ?_, fun μ _ z _ => ?_⟩
  · exact ((hu _ (scDom_eucR_kq hr hq)).comp q (contDiffAt_kq
      (scDom_ne_zero hr hq))).contDiffWithinAt
  · simp [toLpL_apply, kelvin_smul, kq]

theorem scaled_inversion (i : Fin 3) :
    Scaled 1 (fun y => kelvin (WithLp.ofLp y) i) := by
  refine ⟨1, fun q => kelvin q.2 i, one_pos, fun q hq => ?_, fun μ _ z _ => ?_⟩
  · have hk : ContDiffAt ℝ ∞ (fun q : ℝ × Coord => kelvin q.2) q :=
      (contDiffAt_kelvin (radS_ne_zero_of_ne (scDom_ne_zero one_pos hq))).comp q contDiffAt_snd
    exact ((contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) i _).comp q hk).contDiffWithinAt
  · simp [toLpL_apply, kelvin_smul]

theorem scaled_compact_diff (hr : 0 < r) (hu : ∀ x, eucR x < r → ContDiffAt ℝ ∞ u x) :
    Scaled 1 (fun y => u (kelvin (WithLp.ofLp y)) - u 0) := by
  refine ⟨r, fun q => divQuot u (kq q) (kelvin q.2), hr, fun q hq => ?_, fun μ _ z hz => ?_⟩
  · have hz := scDom_ne_zero hr hq
    have hx := scDom_eucR_kq hr hq
    exact (((contDiffAt_divQuot hu hx).comp q (contDiffAt_kq hz)).clm_apply
      ((contDiffAt_kelvin (radS_ne_zero_of_ne hz)).comp q contDiffAt_snd)).contDiffWithinAt
  · have h := divQuot_spec hu (scDom_eucR_kq hr hz)
    simp only [kq, map_smul, smul_eq_mul] at h
    simp only [toLpL_apply, WithLp.ofLp_smul, smul_eq_mul, kelvin_smul, inv_inv,
      pow_one, kq, h, add_sub_cancel_left]

private theorem clm_apply (L : Coord →L[ℝ] ℝ) (x : Coord) :
    L x = ∑ i, x i * L (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Coord) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem divQuot_zero (u : Coord → ℝ) : divQuot u 0 = fderiv ℝ u 0 := by
  simp [divQuot]

theorem scaled_compact_second (hr : 0 < r) (hu : ∀ x, eucR x < r → ContDiffAt ℝ ∞ u x) :
    Scaled 2 (fun y => u (kelvin (WithLp.ofLp y)) - u 0 -
      fderiv ℝ u 0 (kelvin (WithLp.ofLp y))) := by
  let v := fun (i : Fin 3) x => divQuot u x (Pi.single i 1)
  have hv (i : Fin 3) (x : Coord) (hx : eucR x < r) : ContDiffAt ℝ ∞ (v i) x :=
    (contDiffAt_divQuot hu hx).clm_apply contDiffAt_const
  have hsum := Scaled.sum (f := fun i y =>
    kelvin (WithLp.ofLp y) i * (v i (kelvin (WithLp.ofLp y)) - v i 0))
    (fun i => (scaled_inversion i).mul (scaled_compact_diff hr (hv i)))
  apply hsum.congr
  filter_upwards [eventually_gt r⁻¹] with y hy
  have hx : eucR (kelvin (WithLp.ofLp y)) < r := by
    rw [eucR_kelvin, ← norm_eq_eucR_ofLp]
    exact (inv_lt_comm₀ hr ((inv_pos.mpr hr).trans hy)).mp hy
  rw [divQuot_spec hu hx, add_sub_cancel_left, clm_apply (divQuot _ _), clm_apply (fderiv _ _ _)]
  simp only [v, divQuot_zero, mul_sub, Finset.sum_sub_distrib]

/-- Uniform second-order Taylor expansion of a physical Hansen potential. -/
theorem scaled_hansen_second (hr : 0 < r) (hu : ∀ x, eucR x < r → ContDiffAt ℝ ∞ u x) :
    Scaled 3 (fun y => kelvinPot u (WithLp.ofLp y) - u 0 / ‖y‖ -
      fderiv ℝ u 0 (WithLp.ofLp y) / ‖y‖ ^ 3) := by
  apply ((scaled_coulomb 1).mul (scaled_compact_second hr hu)).congr
  refine Eventually.of_forall fun y => ?_
  simp only [kelvinPot, kelvin, map_smul, smul_eq_mul, ← eucR_sq, ← norm_eq_eucR_ofLp]
  simp only [div_eq_mul_inv]
  ring

theorem scaled_hansen (hr : 0 < r) (hu : ∀ x, eucR x < r → ContDiffAt ℝ ∞ u x) :
    Scaled 1 (fun y => kelvinPot u (WithLp.ofLp y)) := by
  simpa only [kelvinPot, norm_eq_eucR_ofLp, one_div] using
    (scaled_coulomb 1).mul (scaled_compact hr hu)

theorem scaled_hansen_current (hr : 0 < r) (hu : ∀ x, eucR x < r → ContDiffAt ℝ ∞ u x)
    (h0 : u 0 = 0) : Scaled 2 (fun y => kelvinPot u (WithLp.ofLp y)) := by
  simpa only [kelvinPot, norm_eq_eucR_ofLp, one_div, h0, sub_zero] using
    (scaled_coulomb 1).mul (scaled_compact_diff hr hu)

end Taylor

section Physical

variable {ρ r m : ℝ} {U : Pot2} {A : Tensor 1}

theorem smooth_undilated {u : Coord → ℝ} (hρ : 0 < ρ)
    (hu : ∀ x, eucR x < r → ContDiffAt ℝ ∞ u x) :
    ∀ x, eucR x < ρ * r → ContDiffAt ℝ ∞ (undilPot ρ u) x := by
  intro x hx
  have hx' : eucR (ρ⁻¹ • x) < r := by
    rwa [eucR_smul, abs_of_pos (inv_pos.mpr hρ), inv_mul_lt_iff₀ hρ]
  exact contDiffAt_const.mul ((hu _ hx').comp x (contDiffAt_id.const_smul ρ⁻¹))

theorem undilOmega_hansen (ρ : ℝ) (U : Pot2) (x : Coord) :
    undilOmega ρ U x = 2 * undilV ρ U x * kelvinPot (undilPot ρ (evalX U.2)) x := by
  rw [undilOmega, ernstOmegaf, ernstOmega]
  simp only [undilV, ernstVf, kelvinErnstY, ernstY, Matrix.cons_val_zero,
    Matrix.cons_val_one, sqrt_sqR_kelvin, kelvinPot]

theorem scaled_norm_diff (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r) (hr : r ≤ 1 / 4) (hρ : 0 < ρ)
    (hm : evalX U.1 0 = ρ * m) :
    Scaled 1 (fun y => undilV ρ U (WithLp.ofLp y) - 1) := by
  have hd := (scaled_norm_remainder hD hr hρ hm).weaken (show 1 ≤ 2 by decide)
  apply (hd.sub (scaled_coulomb (2 * m))).congr
  exact Eventually.of_forall fun y => by dsimp; ring

/-- The twist potential equals `2 J₁(y)/R³ + O(R⁻³)`, with all derivative rates. -/
theorem scaled_twist_remainder (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r) (hr : r ≤ 1 / 4) (hρ : 0 < ρ)
    (hm : evalX U.1 0 = ρ * m) (hJ : undilPot ρ (evalX U.2) 0 = 0)
    (hd : stfProj 1 (taylorTensor 1 (undilPot ρ (evalX U.2))) = A) :
    Scaled 3 (fun y => undilOmega ρ U (WithLp.ofLp y) -
      2 * dipoleValue A (WithLp.ofLp y) / ‖y‖ ^ 3) := by
  have hV := scaled_norm_diff hD hr hρ hm
  have hu := smooth_undilated hρ hD.smoothJ
  have hZ := scaled_hansen_current (mul_pos hρ hD.pos) hu hJ
  have hz := scaled_hansen_second (mul_pos hρ hD.pos) hu
  apply ((Scaled.const (2 : ℝ)).mul ((hV.mul hZ).add hz)).congr
  refine Eventually.of_forall fun y => ?_
  simp only [undilOmega_hansen, dipole_of_exact hd, hJ]
  ring

theorem scaled_twist (hD : CompactData (evalX U.1) (evalX U.2) (gEv U)
    (fun x => (gEv U x)⁻¹) r) (hr : r ≤ 1 / 4) (hρ : 0 < ρ)
    (hm : evalX U.1 0 = ρ * m) (hJ : undilPot ρ (evalX U.2) 0 = 0) :
    Scaled 2 (fun y => undilOmega ρ U (WithLp.ofLp y)) := by
  have hV := scaled_V (scaled_norm_remainder hD hr hρ hm)
  have hu := smooth_undilated hρ hD.smoothJ
  have hZ := scaled_hansen_current (mul_pos hρ hD.pos) hu hJ
  simpa only [undilOmega_hansen] using ((Scaled.const (2 : ℝ)).mul hV).mul hZ

end Physical

section Chart

variable {ρ r m : ℝ} {U : Pot2} {A : Tensor 1}

/-- A physical radial ray is also a unit-speed orbit-metric radial ray. -/
theorem orbit_radial (hU : ‖U‖ ≤ delta0) (hρ : 0 < ρ) {x : Coord}
    (hx : (ρ * (1 / 4))⁻¹ < eucR x) :
    undilGamma ρ U x *ᵥ x = x := by
  have hpos : 0 < eucR x := lt_trans (by positivity) hx
  have hs := radS_ne_zero_of_eucR_pos hpos
  have hsmall : eucR (ρ⁻¹ • kelvin x) < 1 / 4 := by
    rw [eucR_smul, abs_of_pos (inv_pos.mpr hρ), eucR_kelvin, inv_mul_lt_iff₀ hρ]
    exact (inv_lt_comm₀ (by positivity) hpos).mp hx
  have h := gEv_mulVec_self hU (inBox_of_mem_openCube (mem_openCube_of_eucR hsmall))
  have he : gEv U (ρ⁻¹ • kelvin x) *ᵥ x = x := by
    have hh : ρ⁻¹ • kelvin x = (ρ⁻¹ * (radS x)⁻¹) • x := by rw [kelvin, smul_smul]
    rw [hh, Matrix.mulVec_smul] at h
    rw [hh]
    exact smul_right_injective _ (mul_ne_zero (inv_ne_zero hρ.ne') (inv_ne_zero hs)) h
  rw [undilGamma, kelvinMetric, undilMat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    reflMat_mulVec_self hs, Matrix.mulVec_neg, he, Matrix.mulVec_neg, reflMat_mulVec_self hs,
    neg_neg]

theorem orbit_unit_radial (hU : ‖U‖ ≤ delta0) (hρ : 0 < ρ) {x : Coord}
    (hx : (ρ * (1 / 4))⁻¹ < eucR x) :
    undilGamma ρ U x *ᵥ ((eucR x)⁻¹ • x) = (eucR x)⁻¹ • x := by
  rw [Matrix.mulVec_smul, orbit_radial hU hρ hx]

/-- The reconstructed fields give the Hansen potentials in the physical chart. -/
theorem recover_hansen (ρ : ℝ) (U : Pot2) (x : Coord) :
    (1 - undilV ρ U x ^ 2 - undilOmega ρ U x ^ 2) / (4 * undilV ρ U x) =
      kelvinPot (undilPot ρ (evalX U.1)) x ∧
    undilOmega ρ U x / (2 * undilV ρ U x) = kelvinPot (undilPot ρ (evalX U.2)) x := by
  simp only [undilOmega, undilV, ernstVf, ernstOmegaf, ernst_ZM_recover, ernst_ZJ_recover,
    kelvinErnstY, ernstY, Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_sqR_kelvin, kelvinPot,
    and_self]

/-- Simultaneous exterior chart estimates, in the form used for analytic completion
and with the current dipole fixed by the rank-one jet. -/
structure RadialAsymptotics (ρ : ℝ) (U : Pot2) (m : ℝ) (A : Tensor 1) : Prop where
  radial : ∀ᶠ y in comap eucR atTop,
    undilGamma ρ U y *ᵥ ((eucR y)⁻¹ • y) = (eucR y)⁻¹ • y
  orbit : MetricFalloff 2 (undilGamma ρ U)
  norm : Falloff 2 (fun y => undilV ρ U (WithLp.ofLp y) - (1 - 2 * m / ‖y‖))
  twist : Falloff 3 (fun y => undilOmega ρ U (WithLp.ofLp y) -
    2 * dipoleValue A (WithLp.ofLp y) / ‖y‖ ^ 3)
  normalized : Tendsto (undilV ρ U) (comap eucR atTop) (𝓝 1) ∧
    Tendsto (undilOmega ρ U) (comap eucR atTop) (𝓝 0)
  mass_hansen : Falloff 1 (fun y => kelvinPot (undilPot ρ (evalX U.1)) (WithLp.ofLp y))
  current_hansen : Falloff 2 (fun y => kelvinPot (undilPot ρ (evalX U.2)) (WithLp.ofLp y))

theorem radial_asymptotics (hU : ‖U‖ ≤ delta0) (hρ : 0 < ρ)
    (hm : evalX U.1 0 = ρ * m) (hJ : undilPot ρ (evalX U.2) 0 = 0)
    (hd : stfProj 1 (taylorTensor 1 (undilPot ρ (evalX U.2))) = A) :
    RadialAsymptotics ρ U m A := by
  obtain ⟨r₀, hr₀, hr, hnear⟩ := exists_radius U
  have hD := compactData_U hU hr₀ hr hnear
  refine ⟨(eventually_eucR_gt _).mono fun _ hx => orbit_unit_radial hU hρ hx,
    orbit_falloff hD hr hρ, (scaled_norm_remainder hD hr hρ hm).falloff,
    (scaled_twist_remainder hD hr hρ hm hJ hd).falloff,
    ⟨tendsto_coordinate ?_, tendsto_coordinate
      ((scaled_twist hD hr hρ hm hJ).decays.tendsToZero (by decide))⟩,
    (scaled_hansen (mul_pos hρ hr₀) (smooth_undilated hρ hD.smoothM)).falloff,
    (scaled_hansen_current (mul_pos hρ hr₀) (smooth_undilated hρ hD.smoothJ) hJ).falloff⟩
  simpa using ((scaled_norm_diff hD hr hρ hm).decays.tendsToZero one_pos).add_const 1

/-- The weaker three-halves decay of the entry chart follows at each derivative order. -/
theorem RadialAsymptotics.entry (h : RadialAsymptotics ρ U m A)
    (i j : Fin 3) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in infinity,
    ‖iteratedFDeriv ℝ n (fun z : E3 => undilGamma ρ U (WithLp.ofLp z) i j -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) y‖ ≤ C / ‖y‖ ^ ((n : ℝ) + 3 / 2) := by
  obtain ⟨C, hC, hd⟩ := (h.orbit.deviation i j).all_orders n
  refine ⟨C, hC, ?_⟩
  filter_upwards [hd, eventually_gt 1] with y hy hy'
  refine hy.trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hy'.le (by push_cast; linarith)

end Chart

end StationaryEnds.ADM
