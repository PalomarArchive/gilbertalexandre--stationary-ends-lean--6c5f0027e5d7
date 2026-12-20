module

public import StationaryEnds.Completeness.VacuumAffine
public import StationaryEnds.HarmonicRicciExact
public import StationaryEnds.Completion.StationaryChange

/-!
# Schwarzschild orbits of opposite mass

Reflecting the spatial Ernst component changes the sign of the
mass while preserving the harmonic-map equation and its stress.
On the unfilled Schwarzschild exterior this supplies both signs of
the stationary orbit equations from the literal curvature theorem.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness.Sharpness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection
open Completion Completion.Coupled.Ernst
open scoped Matrix ENNReal

open HarmonicRicci

def sign (pos : Bool) : ℝ := if pos then -1 else 1

def reflect (pos : Bool) : Coords →L[ℝ] Coords :=
  ContinuousLinearMap.pi fun i => (if i = 0 then sign pos else (1:ℝ)) •
    (ContinuousLinearMap.proj i : Coords →L[ℝ] ℝ)

lemma reflect_apply (pos : Bool) (x : Coords) (i : Fin 3) :
    reflect pos x i = (if i = 0 then sign pos else 1) * x i := rfl

lemma reflect_pair (pos : Bool) (u w : Coords) :
    minkowski21L (reflect pos u) (reflect pos w) = minkowski21L u w := by
  cases pos <;> simp [minkowski21L_apply,minkowski21,reflect_apply,sign]

lemma pd_reflect {Y : Coords → Coords} {x : Coords} (pos : Bool)
    (h : DifferentiableAt ℝ Y x) (i : Fin 3) :
    pd i (fun z => reflect pos (Y z)) x = reflect pos (pd i Y x) := by
  have hd := (reflect pos).hasFDerivAt.comp x h.hasFDerivAt
  change fderiv ℝ (reflect pos ∘ Y) x _ = _
  rw [hd.fderiv]
  rfl

abbrev exterior := HarmonicRicci.schwU 1
abbrev orbit := HarmonicRicci.schwG 1
abbrev inverseOrbit := HarmonicRicci.schwGi 1

def target (pos : Bool) (x : Coords) := reflect pos (schwY 1 x)

theorem literal (pos : Bool) : LiteralEinsteinErnst exterior orbit inverseOrbit (target pos) := by
  have H := schwarzschild_literal (m := 1) zero_lt_one
  refine ⟨H.isOpen,H.smooth_g,H.smooth_gi,
    (reflect pos).contDiff.comp_contDiffOn H.smooth_Y,H.inv,H.symm,H.harmonic,?_,?_,?_⟩
  · intro x hx i j
    have hd := (H.smooth_Y.contDiffAt (H.isOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [H.ricci_eq x hx]
    unfold target
    simp only [stressT,pd_reflect pos hd,reflect_pair]
  · intro x hx
    have hh := H.smooth_Y.contDiffAt (H.isOpen.mem_nhds hx)
    have hd := hh.differentiableAt (by simp)
    unfold target
    rw [covLap_clm_comp _ _ _ (hh.of_le (by simp)),H.ernst _ hx,map_smul]
    simp only [curvedTrace,stressT,pd_reflect pos hd,reflect_pair,inverseOrbit]
  · intro x hx
    rw [target,reflect_pair,H.hyperboloid x hx]

variable {x : Coords}

lemma metric_regular (hx : x ∈ exterior) : MetricC3 orbit inverseOrbit x := by
  have H := schwarzschild_literal (m := 1) zero_lt_one
  have ht := H.isOpen.mem_nhds hx
  exact ⟨fun i j => ((H.smooth_g i j).contDiffAt ht).of_le (by simp),
    fun i j => ((H.smooth_gi i j).contDiffAt ht).of_le (by simp),
    (eventually_mem_set.mpr ht).mono H.inv,(eventually_mem_set.mpr ht).mono H.symm⟩

lemma inverse_symm (x : Coords) : (inverseOrbit x)ᵀ = inverseOrbit x := by
  ext i j
  simp [inverseOrbit,schwGi,dl,eq_comm,mul_comm]

lemma target_chi (pos : Bool) (hx : x ∈ exterior) :
    target pos x 2 = ernstChi (target pos x 0) (target pos x 1) := by
  have hh := (literal pos).hyperboloid x hx
  rw [minkowski21L_apply,minkowski21] at hh
  have hr : 1 < HarmonicRicci.rad x := hx
  have he : 0 < target pos x 2 := by
    simp [target,reflect_apply,schwY,sX]
    exact div_pos (by positivity) (by nlinarith)
  rw [ernstChi,eq_comm,Real.sqrt_eq_iff_eq_sq (by positivity) he.le]
  linarith

theorem target_equations (pos : Bool) (hx : x ∈ exterior) :
    Eikonal.OrbitEquations orbit inverseOrbit (ernstVf (target pos)) (ernstOmegaf (target pos)) x := by
  have H := literal pos
  have ht := H.isOpen.mem_nhds hx
  have hc : ∀ᶠ y in 𝓝 x, target pos y 2 =
      ernstChi (target pos y 0) (target pos y 1) :=
    (eventually_mem_set.mpr ht).mono fun _ hy => target_chi pos hy
  have hd : ContDiffAt ℝ 2 (target pos) x := (H.smooth_Y.contDiffAt ht).of_le (by simp)
  obtain ⟨hv,hw⟩ := covLap_ernst_Vω hd hc (inverse_symm x) (H.ernst x hx)
  refine ⟨fun i j => ?_,hv,hw⟩
  rw [H.ricci_eq x hx,stressT_ernst_Vω (hd.differentiableAt (by norm_num)) hc]

theorem target_twist (pos : Bool) (x : Coords) : ernstOmegaf (target pos) x = 0 := by
  simp [ernstOmegaf,ernstOmega,target,reflect_apply,schwY]

theorem target_lapse (pos : Bool) (hx : x ∈ exterior) :
    ernstVf (target pos) x =
      if pos then (HarmonicRicci.rad x - 1) / (HarmonicRicci.rad x + 1)
      else (HarmonicRicci.rad x + 1) / (HarmonicRicci.rad x - 1) := by
  rw [ernstVf,ernstV,← target_chi pos hx]
  have hr : 1 < HarmonicRicci.rad x := hx
  have hh : (HarmonicRicci.rad x)^2 - (1:ℝ) ≠ 0 := by nlinarith
  have h₁ : HarmonicRicci.rad x - 1 ≠ 0 := by linarith
  have h₂ : HarmonicRicci.rad x + 1 ≠ 0 := by linarith
  rw [inv_eq_iff_eq_inv]
  cases pos <;> simp [target,reflect_apply,sign,schwY,sP,sX] <;> field_simp <;> ring

theorem target_smooth (pos : Bool) (hx : x ∈ exterior) :
    ContDiffAt ℝ 2 (ernstVf (target pos)) x := by
  have H := literal pos
  exact (contDiffAt_ernstVf (k := 2)
    ((H.smooth_Y.contDiffAt (H.isOpen.mem_nhds hx)).of_le (by simp))).1

end StationaryEnds.Completeness.Sharpness
