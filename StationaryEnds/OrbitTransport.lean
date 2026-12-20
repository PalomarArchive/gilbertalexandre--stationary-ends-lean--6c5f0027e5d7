module

public import StationaryEnds.AnalyticRadialChart

/-!
# The physical Einstein–Ernst system under analytic radial normalization

The same coordinate map transports the physical orbit metric, both Hansen
potentials, their stress tensor and the trace in the scalar equations.
The Ricci and Laplacian pullback identities apply on punctured charts.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Matrix Unrestricted
open scoped ContDiff

noncomputable section

/-- Physical Hansen potential in an arbitrary compact chart. -/
def physicalPot (Ω u : Point → ℝ) (x : Point) := √(Ω x) * u x

/-- The two scalar equations complete the orbit Ricci equation.
No radial coordinates or assumptions on the jets of the potentials are needed. -/
structure FullCompletion (Ω M J : Point → ℝ) (g : Point → Mat) : Prop
    extends Completion Ω M J g where
  scalar : ∀ᶠ x in 𝓝[≠] (0 : Point), ∀ u ∈ [M, J],
    covLap (confMetric (factor Ω) g) (confInv (factor Ω) (inverse g)) (physicalPot Ω u) x =
      2 * curvedTrace (confInv (factor Ω) (inverse g)) minkowski21L (potentials Ω M J) x *
        physicalPot Ω u x

variable {g : Point → Mat} {Ω M J κ : Point → ℝ} {G F : Point → Point} {v x : Point}

theorem potentials_radS (M J : Point → ℝ) : potentials radS M J = ernstY M J := by
  funext x
  simp only [potentials, ernstY, radS_eq_sqR_fun, chiSq, ernstPF]
  have he : (1 / 4 + sqR x * (M x ^ 2 + J x ^ 2)) =
      (1 + 4 * sqR x * (M x ^ 2 + J x ^ 2)) / 2 ^ 2 := by ring
  rw [he, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem factor_radS : factor radS = invSq := by
  rw [radS_eq_sqR_fun]
  rfl

theorem Chart.physical_c3 (a : Chart Ω g) :
    ∀ᶠ x in 𝓝[≠] 0, MetricC3 (confMetric (factor Ω) g) (confInv (factor Ω) (inverse g)) x := by
  filter_upwards [a.pos, a.c3.eventually.filter_mono nhdsWithin_le_nhds,
    a.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hx hg hΩ
  exact hg.conf (((hΩ.pow 2).inv (pow_ne_zero _ hx.ne')).contDiffAt)
    (inv_ne_zero (pow_ne_zero _ hx.ne'))

theorem Normalization.physical_metric (N : Normalization g Ω v κ G F) :
    pullMetric G (confMetric (factor Ω) g) =ᶠ[𝓝[≠] 0]
      confMetric (factor radS) (normalMetric g κ G) := by
  filter_upwards [N.defining_eq.filter_mono nhdsWithin_le_nhds] with x hx
  have he : factor radS x * scale κ (G x) = factor Ω (G x) := by
    rw [factor, ← hx, defining, scale, two_mul, Real.exp_add, mul_pow, mul_inv, sq]
    have hp := (Real.exp_pos (κ (G x))).ne'
    unfold factor
    field_simp
  rw [normalMetric, pullMetric, confMetric, confMetric, pullMetric, confMetric,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, he]

theorem Normalization.physical_potential (N : Normalization g Ω v κ G F) (u : Point → ℝ) :
    (fun x => physicalPot Ω u (G x)) =ᶠ[𝓝 0] physicalPot radS (normalPotential u κ G) := by
  filter_upwards [N.defining_eq] with x hx
  have hs : √(Real.exp (κ (G x))) = Real.exp (κ (G x) / 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (κ (G x) / 2)).le, sq, ← Real.exp_add,
      add_halves]
  rw [physicalPot, physicalPot, ← hx, defining, Real.sqrt_mul (Real.exp_pos _).le, hs,
    normalPotential, neg_div, Real.exp_neg]
  field_simp

theorem Normalization.potentials_eq (N : Normalization g Ω v κ G F) (a : Chart Ω g)
    (M J : Point → ℝ) :
    (fun x => potentials Ω M J (G x)) =ᶠ[𝓝[≠] 0]
      potentials radS (normalPotential M κ G) (normalPotential J κ G) := by
  filter_upwards [(N.physical_potential M).filter_mono nhdsWithin_le_nhds,
    (N.physical_potential J).filter_mono nhdsWithin_le_nhds,
    N.change.punctured.eventually a.pos] with x hm hj hp
  have he : √(chiSq Ω M J (G x)) = ernstChi (physicalPot Ω M (G x)) (physicalPot Ω J (G x)) := by
    unfold ernstChi physicalPot chiSq
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
    congr 1
    ring
  rw [potentials_radS]
  ext i
  fin_cases i
  · exact hm.trans (by rw [physicalPot, radS_eq_sqR]; rfl)
  · exact hj.trans (by rw [physicalPot, radS_eq_sqR]; rfl)
  · change _ = ernstY (normalPotential M κ G) (normalPotential J κ G) x 2
    rw [ernstY_two_eq_chi]
    refine he.trans ?_
    rw [hm, hj, physicalPot, physicalPot, radS_eq_sqR]
    rfl


theorem Normalization.analytic (N : Normalization g Ω v κ G F) {u : Point → ℝ}
    (hu : AnalyticAt ℝ u 0) : AnalyticAt ℝ (normalPotential u κ G) 0 := by
  have hk : AnalyticAt ℝ κ (G 0) := by rw [N.change.vertex]; exact N.radius.1
  have hu' : AnalyticAt ℝ u (G 0) := by rw [N.change.vertex]; exact hu
  have he : AnalyticAt ℝ (fun x => -(κ (G x)) / 2) 0 := (hk.comp N.change.analytic).neg.div_const
  exact he.rexp.mul (hu'.comp N.change.analytic)

theorem stress_congr {Y Z : Point → Point} (he : Y =ᶠ[𝓝 x] Z) (i j : Fin 3) :
    stressT minkowski21L Y i j x = stressT minkowski21L Z i j x := by
  simp only [stressT, pd_congr he]

theorem curved_trace_congr {Y Z : Point → Point} (he : Y =ᶠ[𝓝 x] Z) (H : Point → Mat) :
    curvedTrace H minkowski21L Y x = curvedTrace H minkowski21L Z x := by
  simp only [curvedTrace, stress_congr he]

theorem Completion.physical_diff (D : Completion Ω M J g) :
    ∀ᶠ x in 𝓝[≠] 0, DifferentiableAt ℝ (potentials Ω M J) x := by
  filter_upwards [D.pos, D.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    D.mass.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    D.current.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hp hΩ hm hj
  exact potentials_diff hΩ hm hj hp

theorem Normalization.completion (N : Normalization g Ω v κ G F)
    (D : Completion Ω M J g) :
    Completion radS (normalPotential M κ G) (normalPotential J κ G) (normalMetric g κ G) := by
  refine ⟨N.chart, N.analytic D.mass, N.analytic D.current, ?_⟩
  filter_upwards [N.change.punctured.eventually D.physical_c3,
    N.change.punctured.eventually D.orbit, N.change.punctured.eventually D.physical_diff,
    N.change.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    N.chart.physical_c3, ADM.punctured_local_eq N.physical_metric,
    ADM.punctured_local_eq (N.potentials_eq D.toChart M J)] with x hg hr hd hf hg' hp hy
  have hinv : ∀ᶠ y in 𝓝 x, confInv (factor radS) (inverse (normalMetric g κ G)) y *
      pullMetric G (confMetric (factor Ω) g) y = 1 := by
    filter_upwards [hg'.inv, hp] with y hi he
    exact he.symm ▸ mul_eq_one_comm.mp hi
  intro i j
  rw [← ricci_congr hp (EventuallyEq.refl _ _), ricci_pull hg hf.contDiffAt
      hg'.metricNear.diffInv hinv, ← stress_congr hy, stressT_pull _ hd hf.differentiableAt]
  simp only [hr]


theorem Normalization.scalar_equation (N : Normalization g Ω v κ G F)
    (D : FullCompletion Ω M J g) {u : Point → ℝ} (hu : u ∈ [M, J]) (ha : AnalyticAt ℝ u 0) :
    ∀ᶠ x in 𝓝[≠] 0,
      covLap (confMetric (factor radS) (normalMetric g κ G))
        (confInv (factor radS) (inverse (normalMetric g κ G))) (physicalPot radS
          (normalPotential u κ G)) x =
      2 * curvedTrace (confInv (factor radS) (inverse (normalMetric g κ G))) minkowski21L
        (potentials radS (normalPotential M κ G) (normalPotential J κ G)) x *
        physicalPot radS (normalPotential u κ G) x := by
  have hc : ∀ᶠ x in 𝓝[≠] 0, ContDiffAt ℝ 2 (physicalPot Ω u) x := by
    filter_upwards [D.an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, D.pos] with x hΩ hu hp
    exact (hΩ.contDiffAt.sqrt hp.ne').mul hu.contDiffAt
  filter_upwards [N.change.punctured.eventually D.physical_c3,
    N.change.punctured.eventually D.scalar, N.change.punctured.eventually D.physical_diff,
    N.change.punctured.eventually hc, N.change.analytic.eventually_analyticAt.filter_mono
      nhdsWithin_le_nhds, N.chart.physical_c3, ADM.punctured_local_eq N.physical_metric,
    ADM.punctured_local_eq (N.potentials_eq D.toChart M J),
    (N.physical_potential u).eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds]
      with x hg hs hd hu' hf hg' hp hy hz
  have hinv : confInv (factor radS) (inverse (normalMetric g κ G)) x *
      pullMetric G (confMetric (factor Ω) g) x = 1 := by
    rw [hp.eq_of_nhds]
    exact hg'.metricNear.inv_mul
  rw [← covLap_congr hp rfl, ← covLap_congr_fun hz, covLap_pull hg.metricNear hf.contDiffAt
      hu' hinv, ← curved_trace_congr hy, curvedTrace_pull _ hg.metricNear hinv hd hf.differentiableAt,
      ← hz.eq_of_nhds]
  exact hs _ hu

theorem Normalization.full (N : Normalization g Ω v κ G F)
    (D : FullCompletion Ω M J g) :
    FullCompletion radS (normalPotential M κ G) (normalPotential J κ G) (normalMetric g κ G) := by
  refine ⟨N.completion D.toCompletion, ?_⟩
  filter_upwards [N.scalar_equation D (by simp) D.mass, N.scalar_equation D (by simp) D.current]
    with x hm hj
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact hm
  · exact hj

end

end StationaryEnds.Eikonal
