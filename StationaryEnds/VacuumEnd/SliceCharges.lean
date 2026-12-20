module

public import StationaryEnds.VacuumEnd.ExteriorLength
public import StationaryEnds.VacuumEnd.SliceMomentum

/-!
# Completeness and ADM four-momentum of the constructed stationary end

The exact jet and radial-gauge data returned by the vacuum construction
suffice. There are no derivative bounds on the shift among the inputs.
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix XSpace
open scoped ContDiff

set_option maxSynthPendingDepth 6

/-- Uniform decay with one extra inverse radius for each Cartesian derivative. -/
def Falloff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℕ) (f : E3 → F) : Prop :=
  (∀ᶠ y in infinity, ContDiffAt ℝ ∞ f y) ∧
  ∀ n, Decays (p + n) (iteratedFDeriv ℝ n f)

theorem Scaled.falloff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℕ} {f : E3 → F} (h : Scaled p f) : Falloff p f :=
  ⟨h.smooth, h.all_orders⟩

/-- Established simultaneously on every constant-time hypersurface. -/
def SliceCharges (m : ℝ) (g : SpaceTime) : Prop :=
  ∀ t, (∀ᶠ y in infinity, (slice g t y).PosDef ∧ (g (event t y))⁻¹ 0 0 < 0) ∧
    CompleteTowardInfinity (slice g t) ∧
    (∀ i j, Falloff 2 (fun y => slice g t y i j -
      (1 + 2 * m / ‖y‖) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ∧ Falloff 3 (second g t i j)) ∧
    Tendsto (admFlux fun i j y => slice g t y i j) atTop (𝓝 m) ∧
    ∀ i, Tendsto (momentum g t i) atTop (𝓝 0)

theorem charges_of_falloff {m : ℝ} {g : SpaceTime} (h : ∀ t, StationaryFalloff m g t) :
    SliceCharges m g := fun t =>
  ⟨(h t).spacelike.and (h t).timelike, (h t).complete_slice,
    fun i j => ⟨((h t).space i j).falloff, ((h t).second_scaled i j).falloff⟩,
    (h t).energy, (h t).zero_momentum⟩

section Exact

variable {ρ m R K : ℝ} {U : Pot2} {α : E3 → E3 →L[ℝ] ℝ}

theorem undilGamma_symmetric (hU : ‖U‖ ≤ delta0) (ρ : ℝ) (x : Fin 3 → ℝ) :
    (undilGamma ρ U x)ᵀ = undilGamma ρ U x := by
  simp only [undilGamma, kelvinMetric, undilMat, Matrix.transpose_mul, gEv_transpose hU,
    reflMat_transpose, Matrix.mul_assoc]

/-- The signed energy, vanishing linear momentum and two completeness
statements are derived for the same undilated potential pair and shift. -/
theorem constructed_slice (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0)
    (hm : evalX U.1 0 = ρ * m)
    (hJ : stfProj 0 (taylorTensor 0 (undilPot ρ (evalX U.2))) = 0)
    (hR : 0 < R) (hα : ContDiffOn ℝ 3 α (exterior R))
    (hp : ∀ y ∈ exterior R,
      (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v) ∧
      α y y = 0 ∧ ‖α y‖ ≤ K / ‖y‖ ^ 2) :
    Falloff 2 α ∧
    CompleteTowardInfinity (fun y => Matrix.of fun i j => restMetric ρ U i j y) ∧
    SliceCharges m (undilMetric4 ρ U α) := by
  obtain ⟨r₀, hr0, hr1, hnear⟩ := exists_radius U
  have hD := compactData_U hU hr0 hr1 hnear
  have h0 : undilPot ρ (evalX U.2) 0 = 0 :=
    undilPot_zero_of_exact (by rw [hJ, zero_smul])
  have hj : evalX U.2 0 = 0 := by
    rw [undilPot, smul_zero, mul_eq_zero] at h0
    exact h0.resolve_left (inv_ne_zero hρ.ne')
  have hshift := scaled_radial_shift hD hj hρ hR (hα.of_le (by norm_num)) hp
  have hs : ∀ t, StationaryFalloff m (undilMetric4 ρ U α) t :=
    lift_falloff hD hr1 hρ hm hshift
      (Eventually.of_forall fun y => undilGamma_symmetric hU ρ (WithLp.ofLp y))
  exact ⟨hshift.falloff, complete_rest hD hr1 hρ hm, charges_of_falloff hs⟩

end Exact

/-- For every allowable moment pair, the Ricci-flat realization itself has
ADM four-momentum `(M₀,0,0,0)`, with no sign or nonvanishing condition on `M₀`. -/
theorem prescribed_moments_adm {M J : (n : ℕ) → Tensor n} (hM : ∀ n, M n ∈ stf n)
    (hJ : ∀ n, J n ∈ stf n) (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Pot2, ‖U‖ ≤ delta0 ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.1))) = M n) ∧
      (∀ n, stfProj n (taylorTensor n (undilPot ρ (evalX U.2))) = J n) ∧
      ∃ (R : ℝ) (α : E3 → E3 →L[ℝ] ℝ), 0 < R ∧
        (∀ p : Fin 4 → ℝ, R < eucR (spat p) →
          (∀ μ ν, ricci (undilMetric4 ρ U α) (fun q => (undilMetric4 ρ U α q)⁻¹) μ ν p = 0) ∧
          IsLorentzian (undilMetric4 ρ U α p) ∧ (undilMetric4 ρ U α p).det < 0 ∧
          undilMetric4 ρ U α p 0 0 < 0 ∧ (undilGamma ρ U (spat p)).PosDef) ∧
        (∀ y ∈ exterior R, (∀ u v,
          fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v) ∧ α y y = 0) ∧
        Falloff 2 α ∧
        CompleteTowardInfinity (fun y => Matrix.of fun i j => restMetric ρ U i j y) ∧
        SliceCharges (M 0 Fin.elim0) (undilMetric4 ρ U α) := by
  obtain ⟨ρ, hρ, U, hU, hjM, hjJ, R, K, hR, -, α, hα, hpt, hp, -, -, -⟩ :=
    prescribed_moments_4d_vacuum_exact hM hJ hFM hFJ hJ0
  have hm : evalX U.1 0 = ρ * M 0 Fin.elim0 := by
    have h₀ : undilPot ρ (evalX U.1) 0 = M 0 Fin.elim0 := by
      have hj := hjM 0
      rw [stfProj_rank_zero, taylorTensor_rank_zero] at hj
      simpa [unitTensor0] using congrArg (fun T : Tensor 0 => T Fin.elim0) hj
    rw [undilPot, smul_zero] at h₀
    field_simp at h₀
    linarith
  refine ⟨ρ, hρ, U, hU, hjM, hjJ, R, α, hR, fun p h => ?_, fun y hy =>
    ⟨(hp y hy).1, (hp y hy).2.1⟩,
    constructed_slice hρ hU hm ((hjJ 0).trans hJ0) hR hα hp⟩
  obtain ⟨hric, -, hl, hd, ht, hγ, -⟩ := hpt p h
  exact ⟨hric, hl, hd, ht, hγ⟩

end StationaryEnds.ADM
