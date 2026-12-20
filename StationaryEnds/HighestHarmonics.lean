module

public import StationaryEnds.AnalyticSeries
public import StationaryEnds.RadialMetricUnique

/-!
# Highest harmonics from the metric equation alone

Prescribe both analytic potentials, including their traces. The inner
solution of the factored system gives a metric with a divisible radial
trace. Metric uniqueness identifies it with the original analytic
metric. This proves the trace, curvature and Hansen identities without
using the Ernst equation for either potential.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Highest

open Set Filter Topology XSpace
open scoped ContDiff


open Theorem1 CoordinateHansen Unrestricted MomentRadius Matrix

variable {r ρ : ℝ} {g G : V → H} {u v a b : V → ℝ} {U : Pot2}


def Sigma (g : V → H) (x : V) := ((g x)⁻¹ * eulerMat g x).trace

lemma factored (hU : ‖U‖ ≤ delta0) {x : V} (hx : x ∈ openCube) :
    Sigma (gEv U) x = sqR x * evalX (sigS (aFix U)) x := by
  have hb := inBox_of_mem_openCube hx
  rw [Sigma,eulerMat_gEv hx,trace_inv_mul_wEv hU hb,sigS,evalX_add _ _ hb,
    evalX_trace hb,evM_mul,evM_gi hU hb]
  ring

lemma undil_trace (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0) :
    ∃ F : V → ℝ, AnalyticAt ℝ F 0 ∧
      Sigma (homMat ρ⁻¹ (gEv U)) =ᶠ[𝓝 0] fun x => sqR x * F x := by
  let F := fun x => ρ⁻¹ ^ 2 * evalX (sigS (aFix U)) (ρ⁻¹ • x)
  refine ⟨F,analyticAt_const.mul (analyticAt_comp_smul
    (analyticAt_evalX _ (by rw [smul_zero]; exact zero_mem_openCube))),?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:V) (by positivity : 0 < ρ/4)] with x hx
  have he : Sigma (homMat ρ⁻¹ (gEv U)) x = Sigma (gEv U) (ρ⁻¹ • x) := by
    have eg : homMat ρ⁻¹ (gEv U) = fun x => gEv U (ρ⁻¹ • x) := rfl
    rw [Sigma,Sigma,eg,eulerMat_hom (inv_ne_zero hρ.ne')]
  rw [he,factored hU (inv_smul_mem_openCube hρ hx),sqR_hom]
  unfold F
  ring

lemma order_two {σ : V → ℝ} (h : RadialRicciData r g (fun x => (g x)⁻¹) σ)
    (i j : Fin 3) : IsO (fun x => g x i j - (1:H) i j) 2 := by
  have h₀ : AnalyticAt ℝ (fun x => g x i j - (1:H) i j) 0 :=
    (h.analytic_g i j 0 h.zero_mem).sub analyticAt_const
  rw [isO_iff_jets h₀]
  intro n hn
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
  · ext m
    rw [iteratedFDeriv_zero_apply,h.g_zero_of_gauge,sub_self]
    rfl
  ext m
  rw [iteratedFDeriv_one_apply,fderiv_sub_const,
    fderiv_eq_zero_of_pd (h.dg_zero_of_gauge · i j)]
  rfl

lemma metric_data (hρ : 0 < ρ) (hU : ‖U‖ ≤ delta0) :
    MetricData (homMat ρ⁻¹ (gEv U)) (homPot ρ⁻¹ (evalX U.1)) (homPot ρ⁻¹ (evalX U.2)) := by
  have h := radialRicciData_undil hU hρ
  refine ⟨fun i j => h.analytic_g i j 0 h.zero_mem,
    analyticOnNhd_homPot_undil hρ (analyticOnNhd_evalX _) 0 h.zero_mem,
    analyticOnNhd_homPot_undil hρ (analyticOnNhd_evalX _) 0 h.zero_mem,order_two h,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:V) (by positivity : 0 < ρ/4)] with x hx
  have hc := inv_ne_zero hρ.ne'
  have eg : homMat ρ⁻¹ (gEv U) = fun x => gEv U (ρ⁻¹ • x) := rfl
  rw [eg,eulerMat_eulerMat_hom hc,eulerMat_hom hc,metricRHS_hom hc]
  exact radial_metric_equation_eval hU (inv_smul_mem_openCube hρ hx)

lemma sigma_congr (he : g =ᶠ[𝓝 0] G) : Sigma g =ᶠ[𝓝 0] Sigma G := by
  filter_upwards [he,he.eventually_nhds] with y hy hy'
  change g =ᶠ[𝓝 y] G at hy'
  have he' : eulerMat g y = eulerMat G y := by
    ext i j
    rw [eulerMat_apply,eulerMat_apply]
    exact Finset.sum_congr rfl fun l _ =>
      congrArg (y l * ·) (pd_congr (hy'.fun_comp (fun A : H => A i j)) l)
  rw [Sigma,Sigma,hy,he']

lemma transfer {R : ℝ} {σ : V → ℝ} (h : RadialRicciData R G (fun x => (G x)⁻¹) σ)
    (he : EqOn g G (Metric.ball 0 r)) (hr : 0 < r) (hr' : r ≤ R) :
    RadialRicciData r g (fun x => (g x)⁻¹) σ := by
  have hm : Metric.ball (0:V) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball hr'
  have h₁ (x : V) (hx : x ∈ Metric.ball 0 r) : g =ᶠ[𝓝 x] G :=
    Eventually.mono (eventually_mem_set.mpr (Metric.isOpen_ball.mem_nhds hx)) (fun _ hy => he hy)
  have h₂ (x : V) (hx : x ∈ Metric.ball 0 r) : (fun x => (g x)⁻¹) =ᶠ[𝓝 x] fun x => (G x)⁻¹ :=
    (h₁ x hx).fun_comp (fun A => A⁻¹)
  refine ⟨hr,?_,?_,?_,?_,?_,h.analytic_σ,?_⟩
  · intro i j x hx
    exact (h.analytic_g i j x (hm hx)).congr ((h₁ x hx).symm.fun_comp (fun A : H => A i j))
  · intro i j x hx
    exact (h.analytic_gi i j x (hm hx)).congr ((h₂ x hx).symm.fun_comp (fun A : H => A i j))
  · intro x hx
    rw [he hx]
    exact h.inv x (hm hx)
  · intro x hx
    rw [he hx]
    exact h.symm x (hm hx)
  · intro x hx
    rw [he hx]
    exact h.gauge x (hm hx)
  intro x hx
  simp only [ricci_eq_of_eventuallyEq (h₁ x hx) (h₂ x hx)]
  exact h.ricci_radial x (hm hx)

theorem MetricData.factored (h : MetricData g u v) :
    ∃ (r : ℝ) (σ F : V → ℝ), RadialRicciData r g (fun x => (g x)⁻¹) σ ∧
      AnalyticOnNhd ℝ u (Metric.ball 0 r) ∧ AnalyticOnNhd ℝ v (Metric.ball 0 r) ∧
      AnalyticAt ℝ F 0 ∧ Sigma g =ᶠ[𝓝 0] fun x => sqR x * F x := by
  obtain ⟨ρ,hρ,U,hU,hu,hv⟩ := pair h.analytic_u h.analytic_v
  have hg := h.unique (metric_data hρ hU) hu.symm hv.symm
  obtain ⟨F,hF,he⟩ := undil_trace hρ hU
  have hm := (eventually_mem_set.mpr (Metric.ball_mem_nhds (0:V)
    (by positivity : 0 < ρ/4))).and (hg.and (hu.and hv))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hm
  let R := min r (ρ/4)
  have hR : 0 < R := lt_min hr (by positivity)
  have hs : Metric.ball (0:V) R ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hn (x : V) (hx : x ∈ Metric.ball 0 R) :=
    hr' (hs hx)
  refine ⟨R,_,F,transfer (radialRicciData_undil hU hρ) (fun x hx =>
    (hn x hx).2.1) hR (min_le_right _ _),?_,?_,hF,(sigma_congr hg).trans he⟩
  · intro x hx
    apply (analyticOnNhd_homPot_undil hρ (analyticOnNhd_evalX U.1) x (hn x hx).1).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hn y hy).2.2.1
  intro x hx
  apply (analyticOnNhd_homPot_undil hρ (analyticOnNhd_evalX U.2) x (hn x hx).1).congr
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact (hn y hy).2.2.2

/-- Highest harmonics for arbitrary analytic data solving only the
metric equation at the indicated vanishing order. -/
theorem highest (h : MetricData g u v) :
   (∃ F : V → ℝ, AnalyticAt ℝ F 0 ∧ Sigma g =ᶠ[𝓝 0] fun x => sqR x * F x) ∧
   (∀ j, stfProj (2+j) (atZero (covDerivIter g (fun x => (g x)⁻¹)
     (tfRicciField g (fun x => (g x)⁻¹)) j)) = 0) ∧
   ∀ n, ghMoment g (fun x => (g x)⁻¹) u n = stfProj n (taylorTensor n u) ∧
        ghMoment g (fun x => (g x)⁻¹) v n = stfProj n (taylorTensor n v) := by
  obtain ⟨r,σ,F,hD,hu,hv,hF,he⟩ := h.factored
  exact ⟨⟨F,hF,he⟩,hD.stf_ricci_jet_zero,fun n =>
    ⟨hD.ghMoment_eq_stf_taylor hu n,hD.ghMoment_eq_stf_taylor hv n⟩⟩

end StationaryEnds.Highest
