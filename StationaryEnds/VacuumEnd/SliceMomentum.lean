module

public import StationaryEnds.VacuumEnd.SliceGeometry

/-!
# The ADM momentum of stationary slices

Stationarity removes time derivatives from Γ⁰ᵢⱼ. Its terms involve either
a derivative of the shift or a mixed inverse component times a spatial
derivative. Radial gauge and the twist equation give the extra power of decay
needed for vanishing momentum. The surface integrals are integrable on every
sufficiently large sphere.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Matrix Filter Topology Set MeasureTheory
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-- The contravariant future unit normal. -/
noncomputable def normal (g : SpaceTime) (t : ℝ) (y : E3) : Fin 4 → ℝ :=
  (g (event t y))⁻¹ *ᵥ ((-(√(-(g (event t y))⁻¹ 0 0))⁻¹) • Pi.single 0 1)

/-- With the covector obtained by lowering, the coordinate formula for `second`
is the contraction `g(∇ᵢ ∂ⱼ,n)`. The strict sign of its temporal component
fixes the orientation relative to the stationary time direction. -/
theorem normal_geometry {g : SpaceTime} {t : ℝ} {y : E3}
    (hg : IsUnit (g (event t y)).det) (ht : (g (event t y))⁻¹ 0 0 < 0) :
    normal g t y ⬝ᵥ (g (event t y) *ᵥ normal g t y) = -1 ∧
    (g (event t y) *ᵥ normal g t y) 0 < 0 ∧
    (∀ v : Fin 4 → ℝ, v 0 = 0 → v ⬝ᵥ (g (event t y) *ᵥ normal g t y) = 0) ∧
    ∀ i j : Fin 3, second g t i j y =
      (fun μ => christoffel g (fun p => (g p)⁻¹) μ i.succ j.succ (event t y)) ⬝ᵥ
        (g (event t y) *ᵥ normal g t y) := by
  have hpos := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hflat : g (event t y) *ᵥ normal g t y =
      (-(√(-(g (event t y))⁻¹ 0 0))⁻¹) • Pi.single 0 1 := by
    rw [normal, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg, Matrix.one_mulVec]
  rw [hflat]
  refine ⟨?_, ?_, fun v hv => ?_, fun i j => ?_⟩
  · rw [dotProduct_smul, dotProduct_single, mul_one, normal, Matrix.mulVec_smul,
      Matrix.mulVec_single_one, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    nlinarith [Real.sq_sqrt (neg_pos.mpr ht).le]
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact neg_neg_of_pos (inv_pos.mpr hpos)
  · rw [dotProduct_smul, dotProduct_single, hv, zero_mul, smul_zero]
  · rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, second, div_eq_mul_inv]
    ring

namespace StationaryFalloff

variable {m t : ℝ} {g : SpaceTime} (h : StationaryFalloff m g t)

include h

private theorem pd_event {μ ν : Fin 4} {y : E3}
    (hd : DifferentiableAt ℝ (fun z => g (event t z) μ ν) y) :
    pd 0 (fun q => g q μ ν) (event t y) = 0 ∧
    ∀ i : Fin 3, pd i.succ (fun q => g q μ ν) (event t y) =
      epd i (fun z => g (event t z) μ ν) y := by
  let L := toLpL.comp spatL
  have he : L (event t y) = y := by simp [L, spatL_apply, spat_event, toLpL_apply]
  have hd' : HasFDerivAt (fun q => g q μ ν)
      ((fderiv ℝ (fun z => g (event t z) μ ν) y).comp L) (event t y) := by
    have hfun : (fun q => g q μ ν) = (fun z => g (event t z) μ ν) ∘ L :=
      funext fun p => congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A μ ν) (h.stationary p)
    rw [hfun]
    have ha : HasFDerivAt (fun z => g (event t z) μ ν)
        (fderiv ℝ (fun z => g (event t z) μ ν) y) (L (event t y)) := he.symm ▸ hd.hasFDerivAt
    exact ha.comp _ L.hasFDerivAt
  constructor
  · rw [pd_of_hasFDerivAt hd']
    simp only [L, ContinuousLinearMap.comp_apply, spatL_single_zero, map_zero]
  · intro i
    rw [pd_of_hasFDerivAt hd']
    simp only [L, ContinuousLinearMap.comp_apply, spatL_single_succ, toLpL_apply,
      PiLp.toLp_single, epd]

private theorem pd_space_scaled {μ ν : Fin 4} {p : ℕ}
    (hs : Scaled p (fun z => g (event t z) μ ν)) (i : Fin 3) :
    Scaled (p + 1) (fun y => pd i.succ (fun q => g q μ ν) (event t y)) := by
  apply (hs.partial i).congr
  filter_upwards [hs.smooth] with y hy
  exact ((h.pd_event (hy.differentiableAt (by simp))).2 i).symm

private theorem pd_time_scaled (μ ν : Fin 4) (p : ℕ) :
    Scaled p (fun y => pd 0 (fun q => g q μ ν) (event t y)) := by
  have hz : Scaled p (fun _ => (0 : ℝ)) :=
    ⟨1, fun _ => 0, one_pos, contDiffOn_const, fun _ _ _ _ => by simp⟩
  apply hz.congr
  filter_upwards [(h.metric_scaled μ ν).smooth] with y hy
  exact (h.pd_event (hy.differentiableAt (by simp))).1.symm

/-- The leading normal Christoffel component of each slice is third order. -/
theorem christoffel_scaled (i j : Fin 3) :
    Scaled 3 (fun y => christoffel g (fun p => (g p)⁻¹) 0 i.succ j.succ (event t y)) := by
  rw [christoffel_eq]
  apply Scaled.mul (m := 3) (Scaled.const _)
  apply Scaled.sum
  intro μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · exact (h.inverse_scaled 0 0).mul (((h.pd_space_scaled (h.mixed j) i).add
      (h.pd_space_scaled (h.mixed i) j)).sub (h.pd_time_scaled i.succ j.succ 3))
  · exact (h.inverse_mixed l).mul (((h.pd_space_scaled (h.metric_scaled l.succ j.succ) i).add
      (h.pd_space_scaled (h.metric_scaled l.succ i.succ) j)).sub
        (h.pd_space_scaled (h.metric_scaled i.succ j.succ) l))

theorem second_scaled (i j : Fin 3) : Scaled 3 (second g t i j) := by
  unfold second
  simpa only [div_eq_mul_inv] using (h.christoffel_scaled i j).neg.mul h.lapse_scaled

theorem trace_scaled (i j : Fin 3) : Scaled 3 (traceReversed g t i j) := by
  apply (h.second_scaled i j).sub
  apply Scaled.mul (p := 3) _ (h.slice_scaled i j)
  apply Scaled.sum
  intro a
  apply Scaled.sum
  intro b
  exact (h.inverse_slice_scaled a b).mul (h.second_scaled a b)

end StationaryFalloff

/-- The Cartesian components of the outward Euclidean unit normal. -/
theorem scaled_normal (j : Fin 3) : Scaled 0 (fun y => y j / ‖y‖) := by
  refine ⟨1, fun q => q.2 j * √(sqR (kelvin q.2)), one_pos, fun _ hq => ?_,
    fun μ hμ z _ => ?_⟩
  · exact ((show ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => q.2 j) _ by fun_prop).mul
      (contDiffAt_rkel (scDom_ne_zero one_pos hq))).contDiffWithinAt
  · simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hμ, toLpL_apply,
      norm_toLp_eq_eucR, sqrt_sqR_kelvin, pow_zero, PiLp.smul_apply, smul_eq_mul]
    rw [div_eq_mul_inv, mul_inv, inv_inv]
    field_simp

/-- The Cartesian ADM momentum density contracted with the Euclidean normal. -/
noncomputable def momentumDensity (g : SpaceTime) (t : ℝ) (i : Fin 3) (y : E3) : ℝ :=
  ∑ j, traceReversed g t i j y * (y j / ‖y‖)

/-- ADM momentum at finite radius, with the usual factor `1/(8π)`. -/
noncomputable def momentum (g : SpaceTime) (t : ℝ) (i : Fin 3) (R : ℝ) : ℝ :=
  1 / (8 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    momentumDensity g t i (sph R θ φ) * (R ^ 2 * Real.sin θ)

/-- Both angular integrals exist as ordinary integrals on sufficiently large spheres. -/
def SphereIntegrable (u : E3 → ℝ) (R : ℝ) : Prop :=
  (∀ θ, IntervalIntegrable
    (fun φ => u (sph R θ φ) * (R ^ 2 * Real.sin θ)) volume 0 (2 * Real.pi)) ∧
  IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
    u (sph R θ φ) * (R ^ 2 * Real.sin θ)) volume 0 Real.pi

theorem Scaled.integrable {u : E3 → ℝ} {p : ℕ} (h : Scaled p u) :
    ∀ᶠ R in atTop, SphereIntegrable u R := by
  obtain ⟨R₀, hR₀, hu⟩ := eventually_iff.mp h.smooth
  filter_upwards [eventually_gt_atTop R₀] with R hR
  have hs : Continuous (fun p : ℝ × ℝ => u (sph R p.1 p.2)) := by
    rw [continuous_iff_continuousAt]
    exact fun p => (hu (sph R p.1 p.2) (by rw [norm_sph (hR₀.trans hR)]; exact hR)).continuousAt.comp
      (f := fun p : ℝ × ℝ => sph R p.1 p.2) continuous_sph.continuousAt
  let G := fun θ φ => u (sph R θ φ) * (R ^ 2 * Real.sin θ)
  have hc : Continuous (Function.uncurry G) :=
    hs.mul (continuous_const.mul (Real.continuous_sin.comp continuous_fst))
  exact ⟨fun θ => (hc.uncurry_left θ).intervalIntegrable _ _,
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _).intervalIntegrable _ _⟩

namespace StationaryFalloff

variable {m t : ℝ} {g : SpaceTime} (h : StationaryFalloff m g t)

include h

theorem momentum_density_scaled (i : Fin 3) : Scaled 3 (momentumDensity g t i) :=
  Scaled.sum (f := fun j y => traceReversed g t i j y * (y j / ‖y‖))
    (fun j => (h.trace_scaled i j).mul (scaled_normal j))

theorem momentum_integrable (i : Fin 3) : ∀ᶠ R in atTop, SphereIntegrable (momentumDensity g t i) R :=
  (h.momentum_density_scaled i).integrable

theorem energy_integrable : ∀ᶠ R in atTop,
    SphereIntegrable (admIntegrand fun i j y => slice g t y i j) R := by
  have hs : Scaled 1 (admIntegrand fun i j y => slice g t y i j) := by
    apply Scaled.sum
    intro i
    apply Scaled.sum
    intro j
    exact (((h.slice_scaled i j).partial j).sub ((h.slice_scaled j j).partial i)).mul
      (scaled_normal i)
  exact hs.integrable

open Real

/-- All three ADM momentum components vanish, for either sign of the mass. -/
theorem zero_momentum (i : Fin 3) : Tendsto (momentum g t i) atTop (𝓝 0) := by
  obtain ⟨C, hC, hdec⟩ := (h.momentum_density_scaled i).decays
  obtain ⟨R₀, hR₀, hd⟩ := eventually_iff.mp hdec
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := π * C / 4)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop R₀] with R hRR
  have hR := hR₀.trans hRR
  let G := fun θ φ => momentumDensity g t i (sph R θ φ) * (R ^ 2 * sin θ)
  have hb (θ φ : ℝ) : ‖G θ φ‖ ≤ C / R := by
    have h₁ := hd (sph R θ φ) (by rw [norm_sph hR]; exact hRR)
    rw [norm_sph hR] at h₁
    dsimp only [G]
    rw [norm_mul, norm_mul, Real.norm_eq_abs (R ^ 2), abs_of_pos (by positivity)]
    calc
      _ ≤ C / R ^ 3 * (R ^ 2 * 1) := by
        gcongr
        exact abs_sin_le_one θ
      _ = C / R := by field_simp
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
    (C := C / R * |2 * π - 0|) (f := fun θ => ∫ φ in (0 : ℝ)..(2 * π), G θ φ)
    fun θ _ => intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => hb θ φ
  rw [sub_zero, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos pi_pos] at hI
  rw [sub_zero, momentum, norm_mul, Real.norm_eq_abs (1 / (8 * π)), abs_of_pos (by positivity)]
  calc
    _ ≤ 1 / (8 * π) * (C / R * (2 * π) * π) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = π * C / 4 / R := by field_simp; ring

end StationaryFalloff

end StationaryEnds.ADM
