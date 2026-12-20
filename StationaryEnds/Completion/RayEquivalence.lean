module

public import StationaryEnds.Completion.RayClosure

/-!
# Radial equivalence on an arbitrary punctured ball

The reconstruction along every ray is an equality of integrable
kernels. Neither direction of the equivalence requires an analytic
representative or a smallness bound.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Matrix Punctured Ernst

namespace KelvinBounds


variable {R : ℝ} {G I : MetricField} {U : Pair} {x : R3}

/-- A C¹ representative for the single ray integral.
Only the Euler equation and the initial weighted estimates enter here. -/
theorem regular_metric (hs : PuncturedSystem R U G I)
    (i j : Fin 3) (hx : x ∈ ball 0 R) :
    DifferentiableAt ℝ (fun y => completeMetric G y i j) x ∧
    ContinuousAt (fderiv ℝ (fun y => completeMetric G y i j)) x := by
  by_cases h0 : x = 0
  · subst x
    have h := hs.vanishing_first i j
    refine ⟨h.differentiableAt,?_⟩
    rw [continuousAt_iff_punctured_nhds,h.fderiv,tendsto_zero_iff_norm_tendsto_zero]
    have hg := decay_gradient hs.radius ((hs.metric.regular i j).differentiableOn (by norm_num))
      (fun a => hs.metric.first a i j)
    exact (hg.tendsto_zero (by norm_num)).congr'
      ((eventually_punct hs.radius).mono (fun y hy => by
        simp only [completeMetric_deriv G hy]))
  have hn := (isOpen_punct _).mem_nhds (show x ∈ punct R from ⟨hx,h0⟩)
  have hc := ((hs.metric.regular i j).contDiffAt hn).congr_of_eventuallyEq
    (show (fun y => completeMetric G y i j) =ᶠ[𝓝 x] (fun y => G y i j) by
      filter_upwards [hn] with y hy
      rw [completeMetric_eq G hy])
  exact ⟨hc.differentiableAt (by norm_num),
    (hc.fderiv_right (m:=1) (by norm_num)).continuousAt⟩

theorem reconstruct (hs : PuncturedSystem R U G I)
    (hx : x ∈ punct R) (i j : Fin 3) :
    IntervalIntegrable (fun t : ℝ => metricEuler G (t • x) i j / t) volume 0 1 ∧
      G x i j = (1:Mat3) i j + ∫ t in (0:ℝ)..1, metricEuler G (t • x) i j / t := by
  let F := fun y => completeMetric G y i j
  let d := fun t : ℝ => fderiv ℝ F (t • x) x
  have he : EqOn d (fun t : ℝ => metricEuler G (t • x) i j / t) (Ioo 0 1) := by
    intro t ht
    have hx' := smul_mem_punct hx ht.1 ht.2.le
    dsimp only [d,F,metricEuler,Matrix.of_apply]
    rw [completeMetric_deriv G hx',map_smul,smul_eq_mul,mul_div_cancel_left₀ _ ht.1.ne']
  have hi : IntervalIntegrable d volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    have hh : ContinuousAt (fun t : ℝ => t • x) t := by fun_prop
    have hc := (regular_metric hs i j (smul_mem_ball_zero hx.1 ht.1 ht.2)).2
    exact ((hc.comp (f := fun t : ℝ => t • x) hh).clm_apply continuousAt_const).continuousWithinAt
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => F (t • x)) (d t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hf := (regular_metric hs i j (smul_mem_ball_zero hx.1 ht.1 ht.2)).1
    have htx : HasDerivAt (fun r : ℝ => r • x) x t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const x
    exact hf.hasFDerivAt.comp_hasDerivAt t htx
  refine ⟨hi.congr_uIoo (by rw [uIoo_of_le zero_le_one]; exact he),?_⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le zero_le_one he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,one_smul,zero_smul]
  simp only [F,completeMetric_eq G hx,completeMetric_zero,add_sub_cancel]


/-- The two radial metric equations and the scalar potential equation
on exactly the domain where the orbit equations are considered. -/
def RayEquations (R : ℝ) (G : MetricField) (U : Pair) : Prop :=
  (∀ x ∈ punct R, ∀ i j,
    euler (fun y => metricEuler G y i j) x - metricEuler G x i j =
      drive (matterP U) (matterH U) G (fun y => (G y)⁻¹) (metricEuler G) x i j) ∧
  (∀ x ∈ punct R, ∀ i j,
    IntervalIntegrable (fun t : ℝ => metricEuler G (t • x) i j / t) volume 0 1 ∧
    G x i j = (1:Mat3) i j + ∫ t in (0:ℝ)..1, metricEuler G (t • x) i j / t) ∧
  ∀ k, ∀ x ∈ punct R, metricLapl G (fun y => (G y)⁻¹) (U k) x =
    (2 * Ernst.stressTrace U (fun y => (G y)⁻¹) x -
      ((G x)⁻¹ * metricEuler G x).trace / (2*‖x‖^2)) * U k x

/-- Radial equivalence with only the first-order metric and third-order
potential weights required for the converse. -/
theorem ray_equivalence (h : KelvinBounds R G U) :
    (∀ x ∈ punct R, CoordinateOrbit G (fun y => (G y)⁻¹) U (vec x)) ↔
      RayEquations R G U := by
  constructor
  · intro ho
    have hs := h.punctured ho
    exact ⟨hs.radial,fun _ hx => reconstruct hs hx,hs.potential⟩
  rintro ⟨he,_,hp⟩
  exact h.coordinate_orbit ⟨h.radius,h.metric,h.potentials,he,hp⟩


end KelvinBounds

end StationaryEnds.Completion.Coupled
