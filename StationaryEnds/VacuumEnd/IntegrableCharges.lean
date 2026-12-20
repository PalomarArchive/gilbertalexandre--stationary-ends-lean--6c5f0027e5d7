module

public import StationaryEnds.VacuumEnd.SliceCharges

/-!
# Integrability at every sufficiently large radius, including zero mass
-/

@[expose] public section

namespace StationaryEnds.ADM

open Filter Topology Matrix XSpace

def IntegrableCharges (m : ℝ) (g : SpaceTime) : Prop :=
  SliceCharges m g ∧ ∀ t, (∀ᶠ R in atTop,
    SphereIntegrable (admIntegrand fun i j y => slice g t y i j) R) ∧
    ∀ i, ∀ᶠ R in atTop, SphereIntegrable (momentumDensity g t i) R

theorem integrable_charges {m : ℝ} {g : SpaceTime} (h : ∀ t, StationaryFalloff m g t) :
    IntegrableCharges m g :=
  ⟨charges_of_falloff h,fun t => ⟨(h t).energy_integrable,(h t).momentum_integrable⟩⟩

variable {ρ m R K : ℝ} {U : Pot2} {α : E3 → E3 →L[ℝ] ℝ}

theorem integrable_realization (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0)
    (hm : evalX U.1 0 = ρ * m)
    (hJ : stfProj 0 (taylorTensor 0 (undilPot ρ (evalX U.2))) = 0)
    (hR : 0 < R) (hα : ContDiffOn ℝ 3 α (exterior R))
    (hp : ∀ y ∈ exterior R,
      (∀ u v, fderiv ℝ α y u v - fderiv ℝ α y v u = undilTwistPaper ρ U y u v) ∧
      α y y = 0 ∧ ‖α y‖ ≤ K / ‖y‖ ^ 2) :
    Falloff 2 α ∧
    CompleteTowardInfinity (fun y => Matrix.of fun i j => restMetric ρ U i j y) ∧
    (∀ᶠ R in atTop, SphereIntegrable (admIntegrand (restMetric ρ U)) R) ∧
    IntegrableCharges m (undilMetric4 ρ U α) := by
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
  refine ⟨hshift.falloff, complete_rest hD hr1 hρ hm, ?_, integrable_charges hs⟩
  have hd := scaled_rest_remainder hD hr1 hρ hm
  have hk (i j : Fin 3) : Scaled 0 (restMetric ρ U i j) := by
    have hc := ((Scaled.const (1 : ℝ)).add ((scaled_coulomb (2 * m)).weaken (Nat.zero_le _))).mul
      (Scaled.const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
    simpa using ((hd i j).weaken (Nat.zero_le _)).add hc
  have hi : Scaled 1 (admIntegrand (restMetric ρ U)) := by
    apply Scaled.sum
    intro i
    apply Scaled.sum
    intro j
    exact (((hk i j).partial j).sub ((hk j j).partial i)).mul (scaled_normal i)
  exact hi.integrable

end StationaryEnds.ADM
