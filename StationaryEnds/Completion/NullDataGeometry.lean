module

public import StationaryEnds.Completion.NullRatio
public import StationaryEnds.PhysicalClassification
public import StationaryEnds.Completion.KerrMoments

/-!
# Null data of radial stationary solutions

The canonical defining factor preserves the centered moments. The two
series formed from the actual metric covariant derivatives coincide
with the forward null-data map, satisfy factorial bounds, and return
the given moments under the inverse map.
-/

@[expose] public section

namespace StationaryEnds.CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted PowerSeries
open scoped ContDiff

noncomputable section

open SeriesL1 Marked Punctured

variable (P : Orbit)

theorem mass_series : momentSeries P.mass = jet P.M := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_momentSeries,coeff_jet,(P.jets n).1]
  exact congrArg ((n.factorial : ℝ)⁻¹ • ·) (rank_stf _)

theorem current_series : momentSeries P.current = jet P.J := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_momentSeries,coeff_jet,(P.jets n).2]
  exact congrArg ((n.factorial : ℝ)⁻¹ • ·) (rank_stf _)

structure Centered (m : ℝ) : Prop where
  nonzero : m ≠ 0
  mass : P.M 0 = m
  current : P.J 0 = 0
  center : P.mass 1 = 0

variable {P} {m : ℝ}

theorem Centered.potentials (h : Centered P m) : Potentials m P.M P.J :=
  ⟨h.nonzero,h.mass,h.current,P.analytic_mass,P.analytic_current⟩

theorem Centered.jet1 (h : Centered P m) : PowerSeries.coeff 1 (jet P.M) = 0 := by
  rw [← mass_series]
  exact momentSeries_coeff_eq_zero h.center

theorem Centered.jetM (h : Centered P m) :
    PowerSeries.coeff 0 (jet P.M) = algebraMap ℝ STFAlg m := by
  rw [jet_zero,h.mass,Algebra.algebraMap_eq_smul_one]

theorem Centered.jetJ (h : Centered P m) : PowerSeries.coeff 0 (jet P.J) = 0 := by
  rw [jet_zero,h.current,zero_smul]

def logScale (P : Orbit) (m : ℝ) := logRatio m P.M P.J
def scaleFactor (P : Orbit) (m : ℝ) := ratio m P.M P.J
def metric (P : Orbit) (m : ℝ) := Hansen.G P.g (logScale P m) 1
def dual (P : Orbit) (m : ℝ) := Hansen.I P.g (logScale P m) 1
def Omega (P : Orbit) (m : ℝ) := defining radS (logScale P m)
def massField (P : Orbit) (m : ℝ) := rescaled (scaleFactor P m) P.M
def spinField (P : Orbit) (m : ℝ) := rescaled (scaleFactor P m) P.J

theorem Centered.chart (h : Centered P m) : Chart (Omega P m) (metric P m) := by
  have hc := (radial_chart P).rescale h.potentials.log_an h.potentials.log_value
  simpa [metric,Hansen.G,Hansen.c,Omega,logScale] using hc

theorem Centered.good (h : Centered P m) :
    Hansen.Good P.g (logScale P m) (fun _ => 1) (phasePoint 0).1 :=
  Hansen.good (radial_chart P) h.potentials.log_an analyticAt_const 1

theorem Centered.mass_an (h : Centered P m) : AnalyticAt ℝ (massField P m) 0 :=
  rescaled_analytic h.potentials.ratio_trace.left h.potentials.value P.analytic_mass

theorem Centered.spin_an (h : Centered P m) : AnalyticAt ℝ (spinField P m) 0 :=
  rescaled_analytic h.potentials.ratio_trace.left h.potentials.value P.analytic_current

theorem Centered.rate (h : Centered P m) :
    jet (eulerF (logScale P m)) = logRate (normSq m (jet P.M) (jet P.J)) :=
  h.potentials.rate

theorem Centered.omega_formula (h : Centered P m) : ∀ᶠ x in 𝓝 (0 : Point),
    Omega P m x = (√(radicand P.M P.J x)/2 - 1/2)/m^2 := by
  filter_upwards [h.potentials.near] with x hx
  rw [Omega,defining,logScale,logRatio,Real.exp_log hx,radS_eq_sqR,ratio_formula h.nonzero]

theorem dual_eq (P : Orbit) (m : ℝ) : dual P m = inverse (metric P m) := by
  ext x : 1
  let c := Hansen.c (logScale P m) 1 x
  change c⁻¹ • (P.g x)⁻¹ = (c • P.g x)⁻¹
  let _ : Invertible c := invertibleOfNonzero (Hansen.c_ne _ _ _)
  by_cases hu : IsUnit (P.g x).det
  · rw [Matrix.inv_smul _ _ hu,invOf_eq_inv]
  · have hh : ¬ IsUnit (c • P.g x).det := by
      rw [det_smul]
      exact fun h => hu (isUnit_of_mul_isUnit_right h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hh,
      Matrix.nonsing_inv_apply_not_isUnit _ hu,smul_zero]

theorem Centered.rescaled_germ (h : Centered P m) (f : Point → ℝ) :
    rescaled (scaleFactor P m) f =ᶠ[𝓝 0] Hansen.potential f (logScale P m) 1 := by
  filter_upwards [h.potentials.near] with x hx
  have he : √(ratio m P.M P.J x) = Real.exp (Real.log (ratio m P.M P.J x)/2) := by
    rw [Real.exp_half,Real.exp_log hx]
  rw [rescaled,scaleFactor,Hansen.potential,logScale,logRatio,one_mul,neg_div,
    Real.exp_neg,he,div_eq_mul_inv,mul_comm]

theorem Centered.moment (h : Centered P m) {f : Point → ℝ} (hf : AnalyticAt ℝ f 0)
    (n : ℕ) : ghMoment (metric P m) (inverse (metric P m)) (rescaled (scaleFactor P m) f) n =
    ghMoment P.g (inverse P.g) f n := by
  rw [← dual_eq,Kerr.moment_congr EventuallyEq.rfl EventuallyEq.rfl (h.rescaled_germ f) n]
  exact Hansen.fixed_origin (radial_chart P) h.potentials.log_an h.potentials.log_value
    (h.potentials.log_linear h.jet1) hf n 1

def nullPair (g : Point → Eikonal.Mat) (f : Point → ℝ) : Series × Series :=
  (covSeries g (inverse g) (scalarTensor f),covSeries g (inverse g) (tfRicciField g (inverse g)))

def nullData (P : Orbit) (m : ℝ) := nullPair (metric P m) (spinField P m)

theorem Centered.null_data (h : Centered P m) :
    nullData P m = pairFwdMass m (momentSeries P.mass) (momentSeries P.current) := by
  obtain ⟨_,C⟩ := Theorem1.radialRicciData_of_isRadialEESolution P.sol P.hr
  rw [nullData,nullPair,← dual_eq,mass_series,current_series]
  exact Prod.ext
    (scalar_series C h.good h.rate h.potentials.initial h.spin_an h.potentials.initial_spin)
    (ricci_series C h.good h.rate h.potentials.initial)

theorem covSeries_rank {n : ℕ} (g gi : Point → Eikonal.Mat) (T : TField n) :
    HasShift n (covSeries g gi T) := by
  intro j i hi
  have hn : i ≠ n+j := by omega
  rw [covSeries,PowerSeries.coeff_mk,STFAlg.cmp_smul]
  exact (congrArg ((j.factorial : ℝ)⁻¹ • ·) (STFAlg.isRank_single _ _ i hn)).trans
    (smul_zero _)

structure NullClass (S : Series × Series) : Prop where
  spin : HasShift 0 S.1
  curvature : HasShift 2 S.2
  zero : PowerSeries.coeff 0 S.1 = 0
  spinBound : FactClass (psJet S.1)
  curvatureBound : FactClass (psJet S.2)

theorem Centered.bijection (h : Centered P m) :
    NullClass (nullData P m) ∧ pairBwdMass m (nullData P m).1 (nullData P m).2 =
      (momentSeries P.mass,momentSeries P.current) := by
  obtain ⟨hm,hj,hfm,hfj⟩ := P.bounds
  have hu := (factClass_momentSeries_iff hm).mpr hfm
  have hv := (factClass_momentSeries_iff hj).mpr hfj
  obtain ⟨hφ,hR,h0,heb⟩ := (prop_null_pair_bijection_mass h.nonzero).1
    (momentSeries P.mass) (momentSeries P.current)
    (by rw [mass_series]; exact h.jetM) (by rw [current_series]; exact h.jetJ)
    (by rw [mass_series]; exact h.jet1) hu hv
  rw [← h.null_data] at hφ hR h0 heb
  exact ⟨⟨covSeries_rank _ _ _,covSeries_rank _ _ _,h0,hφ,hR⟩,heb⟩

end

end StationaryEnds.CanonicalJets
