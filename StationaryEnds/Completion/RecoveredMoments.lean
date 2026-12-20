module

public import StationaryEnds.Completion.AnalyticEnd
public import StationaryEnds.Completion.ConstructedEntry
public import StationaryEnds.RadialReduction
public import StationaryEnds.Theorem1Classification

/-!
# Moments of the completed physical solutions

Apply the exterior completion theorem to the undilated Ricci-flat
realizations. Continuous extension identifies the recovered potentials
with the analytic germs that prescribe the Geroch–Hansen moments.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution

namespace Ernst

open Matrix Eikonal CoordinateHansen XSpace
open scoped ContDiff

variable {Q : MetricField} {Z U : Pair} {Y : R3 → R3} {r : ℝ}

theorem ExteriorCompletion.moments (h : ExteriorCompletion Q Z Y r U)
    (n : ℕ) :
    let g := inCoords (pulledG Q Y)
    ghMoment g (fun x => (g x)⁻¹) (inCoords (U 0)) n =
      stfProj n (taylorTensor n (inCoords (U 0))) ∧
    ghMoment g (fun x => (g x)⁻¹) (inCoords (U 1)) n =
      stfProj n (taylorTensor n (inCoords (U 1))) := by
  obtain ⟨s,hs,he⟩ := h.full.radial_solution h.gauge
  exact ⟨Theorem1.ghMoment_eq_stf_taylor_of_isRadialEESolution he hs he.analytic_uM n,
    Theorem1.ghMoment_eq_stf_taylor_of_isRadialEESolution he hs he.analytic_uJ n⟩

theorem radialChange_id : radialChange id = kelvin := rfl

theorem ExteriorCompletion.potential_germ (h : ExteriorCompletion Q Z id r U)
    (k : Fin 2) {f : Coords → ℝ} (hf : ContinuousAt f 0)
    (hk : Z k = fun y => kelvinPot f (vec y)) :
    inCoords (U k) =ᶠ[𝓝 0] f := by
  have he : inCoords (U k) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [h.potentials,self_mem_nhdsWithin] with z hz hn
    have hn' : z ≠ 0 := hn
    have hp : 0 < eucR z := Real.sqrt_pos.mpr (radS_pos hn')
    rw [hz, hk, radialChange_id, inCoords, vec_coordMap, kelvinPot, eucR_kelvin,
      inv_inv,ADM.double_inversion hn']
    change eucR z * f z / eucR z = f z
    field_simp
  have hc : ContinuousAt (inCoords (U k)) 0 :=
    (analytic_inCoords (h.completion.fields.potentials k _ (mem_ball_self h.completion.radius))).continuousAt
  have h0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
  by_cases hn : z = 0
  · exact hn.symm ▸ h0
  exact hz hn

namespace Realization

variable {ρ : ℝ} {P : Pot2}

theorem mass_germ (h : ExteriorCompletion (metric ρ P) (pair ρ P) id r U) :
    inCoords (U 0) =ᶠ[𝓝 0] undilPot ρ (evalX P.1) :=
  h.potential_germ 0 (continuousAt_undilPot (continuousAt_evalX_zero _)) (mass ρ P)

theorem current_germ (h : ExteriorCompletion (metric ρ P) (pair ρ P) id r U) :
    inCoords (U 1) =ᶠ[𝓝 0] undilPot ρ (evalX P.2) :=
  h.potential_germ 1 (continuousAt_undilPot (continuousAt_evalX_zero _)) (current ρ P)

/-- The exterior construction and the elliptic completion compose for
arbitrary allowed moments. The charges and the recovered moments refer
to the very same metric and time section. -/
theorem prescribed_moments_completion
    {M J : (n : ℕ) → StationaryEnds.Tensor n}
    (hM : ∀ n, M n ∈ stf n) (hJ : ∀ n, J n ∈ stf n)
    (hFM : FactorialClass M) (hFJ : FactorialClass J) (hJ0 : J 0 = 0) :
    ∃ (ρ : ℝ) (P : Pot2) (α : R3 → R3 →L[ℝ] ℝ) (r : ℝ) (U : Pair),
      0 < ρ ∧ ‖P‖ ≤ delta0 ∧
      (∀ n, VacuumExterior n (metric ρ P) (lapse ρ P) (twist ρ P) (shiftComp α)) ∧
      (∀ᶠ y in ADM.infinity, metric ρ P y *ᵥ vec y = vec y) ∧
      ADM.Falloff 2 α ∧
      ADM.CompleteTowardInfinity (fun y => Matrix.of fun i j => restMetric ρ P i j y) ∧
      ADM.SliceCharges (M 0 Fin.elim0) (undilMetric4 ρ P α) ∧
      ExteriorCompletion (metric ρ P) (pair ρ P) id r U ∧
      ∀ n, let g := inCoords (pulledG (metric ρ P) id)
           ghMoment g (fun x => (g x)⁻¹) (inCoords (U 0)) n = M n ∧
           ghMoment g (fun x => (g x)⁻¹) (inCoords (U 1)) n = J n := by
  obtain ⟨ρ,hρ,P,hP,hM',hJ',R,α,_,hv,ht,hα,hq,hc⟩ :=
    ADM.prescribed_moments_adm hM hJ hFM hFJ hJ0
  have he := vacuum_exterior (R := R) hρ hP hα.1 (fun y hy => (ht y hy).1)
    (fun p hp => ⟨(hv p hp).1,(hv p hp).2.2.2.2⟩)
  have hg := radial hρ hP
  obtain ⟨r,U,hu⟩ := (theorem2_radial (he 5) hg).fields
  refine ⟨ρ,P,α,r,U,hρ,hP,he,hg,hα,hq,hc,hu,?_⟩
  intro n
  obtain ⟨hm,hj⟩ := hu.moments n
  rw [taylorTensor_congr (mass_germ hu),hM'] at hm
  rw [taylorTensor_congr (current_germ hu),hJ'] at hj
  exact ⟨hm,hj⟩

end Realization

end Ernst

end StationaryEnds.Completion.Coupled
