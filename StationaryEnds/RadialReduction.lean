module

public import StationaryEnds.OrbitTransport

/-!
# Extraction of the radial Einstein–Ernst equations

Contract the physical Ricci equation with the three-dimensional Jacobi
operator. The radial Gauss identity gives the metric equation. The
physical covariant Laplacian of each Hansen potential supplies the scalar
equation. Both extend at the vertex without division there.
-/

@[expose] public section

namespace StationaryEnds.Eikonal

open XSpace Filter Topology Set Matrix Unrestricted
open scoped ContDiff

noncomputable section

variable {g : Point → Mat} {M J : Point → ℝ} {x : Point}

theorem inv_gauge (h : MetricC3 g (inverse g) x) (hg : g x *ᵥ x = x) :
    (g x)⁻¹ *ᵥ x = x ∧ x ᵥ* (g x)⁻¹ = x := by
  have hi := h.inv_mulVec_self hg
  refine ⟨hi, ?_⟩
  change x ᵥ* inverse g x = x
  rw [← h.metricNear.inv_symm, Matrix.vecMul_transpose, hi]

theorem radial_metric (h : MetricC3 g (inverse g) x) (hx : x ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y) (hm : ContDiffAt ℝ 2 M x) (hj : ContDiffAt ℝ 2 J x)
    (hr : ∀ i j, ricci (confMetric (factor radS) g) (confInv (factor radS) (inverse g)) i j x =
      stressT minkowski21L (potentials radS M J) i j x) :
    eulerMat (eulerMat g) x - eulerMat g x = metricRHS M J (g x) (eulerMat g x) x := by
  obtain ⟨hi, hi'⟩ := inv_gauge h hg.self_of_nhds
  rw [factor_radS, potentials_radS] at hr
  have hT : (Matrix.of fun i j => ricci (confMetric invSq g)
      (confInv invSq (inverse g)) i j x) = ernstStress M J x := by
    ext i j
    exact (hr i j).trans (stressT_ernstY hx hm hj i j)
  have he := h.KopR_ricci_phys hg hx
  rw [hT, inverse, KopR_ernstStress hx hi hi'] at he
  rw [metricRHS, radialKF_eq_KopR]
  ext i j
  have hij := congrArg (fun A : Mat => A i j) he
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at hij ⊢
  linarith

theorem radial_trace (h : MetricC3 g (inverse g) x) (hx : x ≠ 0)
    (hg : g x *ᵥ x = x) (hm : ContDiffAt ℝ 2 M x) (hj : ContDiffAt ℝ 2 J x) :
    curvedTrace (confInv invSq (inverse g)) minkowski21L (ernstY M J) x =
      sqR x ^ 2 * (2 * (ernstPiF M J x + sqR x * ((g x)⁻¹ * ernstHF M J x).trace)) := by
  obtain ⟨hi, hi'⟩ := inv_gauge h hg
  have hT : (ernstStress M J x)ᵀ = ernstStress M J x := by
    ext a b
    exact ernstStress_symm _ _ x b a
  have he : curvedTrace (confInv invSq (inverse g)) minkowski21L (ernstY M J) x =
      sqR x ^ 2 * ∑ a, ∑ b, (g x)⁻¹ a b * ernstStress M J x a b := by
    simp only [curvedTrace, stressT_ernstY hx hm hj, confInv, inverse, Matrix.smul_apply,
      smul_eq_mul, invSq, inv_inv, Finset.mul_sum, mul_assoc]
  rw [he, sum_sum_mul_eq_trace, hT, ernstStress,
    trace_radialT (sqR_pos hx).ne' (sqR_eq_dot x).symm hi hi']
  congr 3
  rw [ernstPiF]
  congr 2
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem radial_scalar (h : MetricC3 g (inverse g) x) (hx : x ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, g y *ᵥ y = y) (hm : ContDiffAt ℝ 2 M x) (hj : ContDiffAt ℝ 2 J x)
    {u : Point → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (he : covLap (confMetric (factor radS) g) (confInv (factor radS) (inverse g))
        (physicalPot radS u) x =
      2 * curvedTrace (confInv (factor radS) (inverse g)) minkowski21L (potentials radS M J) x *
        physicalPot radS u x) :
    sqR x * covLap g (inverse g) u x =
      (4 * sqR x * (ernstPiF M J x + sqR x * ((g x)⁻¹ * ernstHF M J x).trace) -
        1 / 2 * ((g x)⁻¹ * eulerMat g x).trace) * u x := by
  rw [factor_radS, potentials_radS, radial_trace h hx hg.self_of_nhds hm hj] at he
  unfold physicalPot at he
  rw [radS_eq_sqR_fun] at he
  rw [h.covLap_phys_rad_mul hg hx hu] at he
  have hp := sqR_pos hx
  have hn := Real.sqrt_pos.mpr hp
  field_simp at he
  unfold inverse at *
  linarith


structure RadialPoint (g : Point → Mat) (M J : Point → ℝ) (x : Point) : Prop where
  mass : AnalyticAt ℝ M x
  current : AnalyticAt ℝ J x
  analytic : ∀ i j, AnalyticAt ℝ (fun y => g y i j) x
  symm : (g x)ᵀ = g x
  unit : IsUnit (g x)
  gauge : g x *ᵥ x = x
  metric : eulerMat (eulerMat g) x - eulerMat g x = metricRHS M J (g x) (eulerMat g x) x
  ernst : ∀ u ∈ [M, J], sqR x * covLap g (inverse g) u x =
    (4 * sqR x * (ernstPiF M J x + sqR x * ((g x)⁻¹ * ernstHF M J x).trace) -
      1 / 2 * ((g x)⁻¹ * eulerMat g x).trace) * u x

theorem FullCompletion.radial_near (D : FullCompletion radS M J g)
    (hg : ∀ᶠ x in 𝓝 0, g x *ᵥ x = x) :
    ∀ᶠ x in 𝓝 0, RadialPoint g M J x := by
  have ha := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (D.metric i j).eventually_analyticAt
  filter_upwards [D.c3.eventually, D.mass.eventually_analyticAt, D.current.eventually_analyticAt,
    ha, hg.eventually_nhds, eventually_nhdsWithin_iff.mp D.orbit,
    eventually_nhdsWithin_iff.mp D.scalar] with x hc hm hj hA hg' hr he
  refine ⟨hm, hj, hA, hc.metricNear.symm_at,
    ⟨⟨_, _, hc.inv.self_of_nhds, hc.metricNear.inv_mul⟩, rfl⟩, hg'.self_of_nhds, ?_, ?_⟩
  · by_cases hx : x = 0
    · subst x
      simp [eulerMat, metricRHS, sqR]
    exact radial_metric hc hx hg' hm.contDiffAt hj.contDiffAt (hr hx)
  · intro u hu
    by_cases hx : x = 0
    · subst x
      simp [eulerMat, sqR]
    refine radial_scalar hc hx hg' hm.contDiffAt hj.contDiffAt ?_ (he hx u hu)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hm.contDiffAt
    · exact hj.contDiffAt

theorem FullCompletion.radial_solution (D : FullCompletion radS M J g)
    (hg : ∀ᶠ x in 𝓝 0, g x *ᵥ x = x) :
    ∃ r > 0, IsRadialEESolution r g M J := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (D.radial_near hg)
  refine ⟨r, hr, ?_⟩
  exact
    { analytic_uM := fun _ hx => (h hx).mass
      analytic_uJ := fun _ hx => (h hx).current
      analytic_g := fun i j _ hx => (h hx).analytic i j
      g_zero := D.base
      dg_zero := D.first_zero_of_gauge hg
      symm := fun _ hx => (h hx).symm
      isUnit := fun _ hx => (h hx).unit
      gauge := fun _ hx => (h hx).gauge
      metric := fun _ hx => (h hx).metric
      ernst := fun _ hx => (h hx).ernst }

/-- Every analytic orbit completion has an actual radial representative for
each covector, with the given compact metric and potentials transported by
the same analytic coordinate change. -/
theorem FullCompletion.normal_solution {Ω : Point → ℝ} (D : FullCompletion Ω M J g)
    (v : Point) :
    ∃ κ G F, Normalization g Ω v κ G F ∧ ∃ r > 0,
      IsRadialEESolution r (normalMetric g κ G) (normalPotential M κ G) (normalPotential J κ G) := by
  obtain ⟨κ, G, F, h⟩ := D.normalization v
  exact ⟨κ, G, F, h, (h.full D).radial_solution h.gauge⟩

end

end StationaryEnds.Eikonal
