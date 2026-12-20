module

public import StationaryEnds.Completion.PuncturedRegularity
public import StationaryEnds.Completion.KelvinCompletion
public import StationaryEnds.HighestHarmonics

/-!
# The completed fields solve the analytic radial equations

The Euclidean and coordinate charts use different norms. Restrict to
a common neighborhood before changing coordinates. Both equations
then hold through the added point in their nonsingular form.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.Completion.Coupled.Ernst
open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal ContDiff

open Matrix Punctured XSpace

variable {G I : MetricField} {U V : Pair} {R r : ℝ} {z : Coords}

lemma euler_at_zero (g : Coords → Mat3) : eulerMat g 0 = 0 := by
  simp [eulerMat]

lemma metric_rhs (u v : Coords → ℝ) (A B : Mat3) (x : Coords) :
    StationaryEnds.metricRHS u v A B x =
      rhsW (sqR x) (ernstPiF u v x) x A A⁻¹ (ernstHF u v x) B := rfl

lemma completed_metric_equation
    (he : RadialODE R (matterP U) (matterH U) G I (metricEuler G))
    (hz : coordMap z ∈ ball (0:R3) R)
    (hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z) :
    eulerMat (eulerMat (inCoords G)) z - eulerMat (inCoords G) z =
      StationaryEnds.metricRHS (inCoords (U 0)) (inCoords (U 1)) (inCoords G z)
        (eulerMat (inCoords G) z) z := by
  by_cases h₀ : z = 0
  · subst z
    rw [euler_at_zero,euler_at_zero,StationaryEnds.metricRHS]
    simp [sqR]
  rw [metric_rhs,sqR_coordMap,ernstPiF_inCoords hu,ernstHF_inCoords hu,
    eulerMat_inCoords,eulerMat_inCoords, inCoords, inCoords, inCoords]
  rw [Matrix.inv_eq_right_inv (he.inverse _ hz)]
  exact Matrix.ext (he.radial _ ⟨hz,coordMap_ne_zero h₀⟩)

lemma completed_potential_equation
    (he : RadialODE R (matterP U) (matterH U) G I (metricEuler G))
    (hp : PotentialEquation R U G I (metricEuler G))
    (hz : coordMap z ∈ ball (0:R3) R)
    (hu : ∀ k, ContDiffAt ℝ 2 (inCoords (U k)) z) (k : Fin 2) :
    sqR z * covLap (inCoords G) (fun y => (inCoords G y)⁻¹) (inCoords (U k)) z =
      (4 * sqR z * (ernstPiF (inCoords (U 0)) (inCoords (U 1)) z + sqR z *
        ((inCoords G z)⁻¹ * ernstHF (inCoords (U 0)) (inCoords (U 1)) z).trace) -
        1 / 2 * ((inCoords G z)⁻¹ * eulerMat (inCoords G) z).trace) * inCoords (U k) z := by
  by_cases h₀ : z = 0
  · subst z
    simp [sqR,euler_at_zero]
  have hi : (inCoords G z)⁻¹ = I (coordMap z) := Matrix.inv_eq_right_inv (he.inverse _ hz)
  have heI : (fun y => (inCoords G y)⁻¹) = inCoords (fun y => (G y)⁻¹) := rfl
  rw [sqR_coordMap,ernstPiF_inCoords hu,ernstHF_inCoords hu,heI,
    covLap_inCoords,eulerMat_inCoords,hi]
  have hh : metricLapl G (fun y => (G y)⁻¹) (U k) (coordMap z) =
      metricLapl G I (U k) (coordMap z) := by
    simp only [metricLapl,connection,Matrix.inv_eq_right_inv (he.inverse _ hz)]
  rw [hh,hp k _ ⟨hz,coordMap_ne_zero h₀⟩,stressTrace]
  have hn : ‖coordMap z‖ ≠ 0 := norm_ne_zero_iff.mpr (coordMap_ne_zero h₀)
  simp only [inCoords]
  field_simp
  ring

/-- An actual positive-radius radial solution, including the equations at zero. -/
theorem LocalCompletion.radial_solution
    (ha : LocalCompletion R U G I (metricEuler G)) (hR : 0 < R)
    (he : RadialODE R (matterP U) (matterH U) G I (metricEuler G))
    (hp : PotentialEquation R U G I (metricEuler G))
    (hD : ∀ i j, fderiv ℝ (fun x => G x i j) 0 = 0) :
    ∃ r > (0:ℝ), IsRadialEESolution r (inCoords G) (inCoords (U 0)) (inCoords (U 1)) := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp (coordMap_ball hR)
  have hu (k : Fin 2) : AnalyticOnNhd ℝ (inCoords (U k)) (ball 0 r) :=
    fun x hx => (ha.potentials k _ (hs x hx)).comp (coordMap.analyticAt x)
  have hq (x : Coords) (hx : x ∈ ball 0 r) (k : Fin 2) :
      ContDiffAt ℝ 2 (inCoords (U k)) x := (hu k _ hx).contDiffAt
  refine ⟨r,hr,hu 0,hu 1,fun i j x hx =>
    (ha.metric i j _ (hs x hx)).comp (coordMap.analyticAt x),?_,?_,
    fun x hx => ha.symmetric _ (hs x hx),
    fun x hx => IsUnit.of_mul_eq_one _ (he.inverse _ (hs x hx)),
    fun x hx => ha.radial _ (hs x hx),
    fun x hx => completed_metric_equation he (hs x hx) (hq x hx),?_⟩
  · rw [inCoords,map_zero,ha.origin]
  · intro a i j
    change pd a (inCoords (fun x => G x i j)) 0 = 0
    rw [pd_inCoords,inCoords,map_zero,dd,hD]
    rfl
  · intro x hx u hu'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu'
    rcases hu' with rfl|rfl
    · exact completed_potential_equation he hp (hs x hx) (hq x hx) 0
    exact completed_potential_equation he hp (hs x hx) (hq x hx) 1

theorem PuncturedSystem.radial_solution (h : PuncturedSystem R U G I) :
    ∃ r s : ℝ, 0 < s ∧ 0 < r ∧ r < R ∧ ∃ V : Pair,
      (∀ k, EqOn (V k) (U k) (punct r)) ∧
      LocalCompletion r V (completeMetric G) (completeMetric I) (metricEuler (completeMetric G)) ∧
      IsRadialEESolution s (inCoords (completeMetric G)) (inCoords (V 0)) (inCoords (V 1)) := by
  obtain ⟨r,hr,hrR,V,he,ha,hD,ho,hp⟩ := h.analytic_extension
  obtain ⟨s,hs,hS⟩ := ha.radial_solution hr ho hp hD
  exact ⟨r,s,hs,hr,hrR,V,he,ha,hS⟩

/-- The quotient Σ/s is analytic as a punctured germ. The representative
at zero is obtained by factoring the radial equation analytically. -/
theorem PuncturedSystem.sigma_analytic (h : PuncturedSystem R U G I) :
    ∃ F : Scalar, AnalyticAt ℝ F 0 ∧
      (fun x => (I x * metricEuler G x).trace / ‖x‖^2) =ᶠ[𝓝[≠] 0] F := by
  obtain ⟨_,s,hs,hr,_,V,_,_,hS⟩ := h.radial_solution
  have hd : Highest.MetricData (inCoords (completeMetric G)) (inCoords (V 0)) (inCoords (V 1)) :=
    ⟨hS.analyticAt_g hs,hS.analyticAt_uM hs,hS.analyticAt_uJ hs,hS.isO_g_sub_one hs,
      (eventually_mem_set.mpr (ball_mem_nhds 0 hs)).mono (fun x hx => hS.metric x hx)⟩
  obtain ⟨F,hF,he⟩ := (Highest.highest hd).1
  have ht : Tendsto coordMap.symm (𝓝[≠] 0) (𝓝 0) := by
    simpa only [map_zero] using (coordMap.symm.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0}:Set R3)ᶜ))
  refine ⟨F ∘ coordMap.symm,hF.comp_of_eq (coordMap.symm.analyticAt 0) (map_zero _),?_⟩
  filter_upwards [ht.eventually he,h.inv,eventually_punct hr] with x hx hi hx'
  rw [Highest.Sigma,eulerMat_inCoords,sqR_coordMap,inCoords,inCoords,
    coordMap.apply_symm_apply,completeMetric_eq G hx',completeMetric_euler G hx',
    Matrix.inv_eq_right_inv hi] at hx
  rw [hx,Function.comp_apply,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2
    (norm_ne_zero_iff.mpr hx'.2))]


end StationaryEnds.Completion.Coupled.Ernst
