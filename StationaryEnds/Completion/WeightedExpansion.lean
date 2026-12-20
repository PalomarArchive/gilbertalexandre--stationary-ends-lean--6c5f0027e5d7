module

public import StationaryEnds.Completion.CompletedRadial

/-!
# The leading coefficients at a removed puncture

The first improvements from the radial equations identify the terms
of degree zero and degree two. Analytic continuation upgrades the
remainders to weighted bounds at all Cartesian derivative orders.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds.Completion.Coupled.Ernst
open StationaryEnds.Elliptic Filter Topology Metric Set
open scoped ENNReal ContDiff

open Punctured Matrix

variable {G I : MetricField} {U V : Pair} {R r : ℝ} {c : Fin 2 → ℝ}

lemma linear_remainder {f g : Scalar} {p b : ℝ} (hd : Decay p (fun x => f x - b))
    (hp : 0 < p) (ha : AnalyticAt ℝ g 0) (he : f =ᶠ[𝓝[≠] 0] g) :
    g 0 = b ∧ AllDecay 1 (fun x => f x - b) := by
  have ht := (hd.tendsto_zero hp).add_const b
  simp only [sub_add_cancel,zero_add] at ht
  have h0 : g 0 = b := tendsto_nhds_unique (ha.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (ht.congr' he)
  have h₁ : Decay 1 (fun x => g x - b) := by
    obtain ⟨L,W,hW,hL⟩ := (ha.contDiffAt (n := 1)).exists_lipschitzOnWith
    refine ⟨L,by positivity,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hW] with x hx
    have hs := hL.dist_le_mul x hx 0 (mem_of_mem_nhds hW)
    simpa only [h0,Real.dist_eq,dist_zero_right,Real.rpow_one] using hs
  refine ⟨h0,?_⟩
  rw [← Nat.cast_one (R := ℝ)] at h₁ ⊢
  exact (h₁.all_of_analytic (ha.fun_sub analyticAt_const)).congr
    (he.fun_sub EventuallyEq.rfl)

lemma analytic_component (i : Fin 3) : AnalyticAt ℝ (fun x : R3 => x i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt _

lemma analytic_squared_norm : AnalyticAt ℝ (fun x : R3 => ‖x‖^2) 0 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analytic_component i).fun_pow 2

lemma analytic_leading (b : ℝ) (i j : Fin 3) :
    AnalyticAt ℝ (fun x => leading b x i j) 0 := by
  simp only [leading,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  exact analyticAt_const.fun_mul (analyticAt_const.fun_mul
    ((analytic_squared_norm.fun_mul analyticAt_const).fun_sub
      ((analytic_component i).fun_mul (analytic_component j))))

lemma analytic_lapl {f : Scalar} (ha : AnalyticAt ℝ f 0) : AnalyticAt ℝ (lapl f) 0 := by
  unfold lapl
  exact Finset.analyticAt_fun_sum _ fun i _ => analytic_dd (analytic_dd ha i) i

lemma analytic_stressTrace (hu : ∀ k, AnalyticAt ℝ (U k) 0)
    (hi : ∀ i j, AnalyticAt ℝ (fun x => I x i j) 0) :
    AnalyticAt ℝ (stressTrace U I) 0 := by
  have hp : AnalyticAt ℝ (energy U) 0 := by
    unfold energy
    exact Finset.analyticAt_fun_sum _ fun i _ => (hu i).fun_mul (hu i)
  have hc (i : Fin 3) : AnalyticAt ℝ (fun x => current U x i) 0 := by
    unfold current
    exact Finset.analyticAt_fun_sum _ fun k _ => (hu k).fun_mul (analytic_dd (hu k) i)
  have hd : AnalyticAt ℝ (density U) 0 :=
    analyticAt_const.fun_add ((analyticAt_const.fun_mul analytic_squared_norm).fun_mul hp)
  have hn : density U 0 ≠ 0 := (zero_lt_one.trans_le (density_ge U 0)).ne'
  have hP : AnalyticAt ℝ (matterP U) 0 :=
    (hp.fun_add (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun i _ =>
      (analytic_component i).fun_mul (hc i)))).fun_div hd hn
  have hH (i j : Fin 3) : AnalyticAt ℝ (fun x => matterH U x i j) 0 := by
    simp only [matterH,Matrix.of_apply]
    exact (Finset.analyticAt_fun_sum _ fun k _ =>
      (analytic_dd (hu k) i).fun_mul (analytic_dd (hu k) j)).fun_sub
      (((analyticAt_const.fun_mul analytic_squared_norm).fun_div hd hn).fun_mul
        ((hc i).fun_mul (hc j)))
  have ht : AnalyticAt ℝ (fun x => (I x * matterH U x).trace) 0 := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hi i j).fun_mul (hH j i)
  exact analyticAt_const.fun_mul (hP.fun_add (analytic_squared_norm.fun_mul ht))

namespace PuncturedSystem

lemma metric_expansion (h : PuncturedSystem R U G I) (hc : ∀ k, Improved (U k) (c k))
    (i j : Fin 3) :
    Decay 3 (fun x => G x i j - (1:Mat3) i j - (1/2) * leading (limitEnergy c) x i j) := by
  obtain ⟨C,_,hZ⟩ := h.Zquad i j
  obtain ⟨D,hD,hE⟩ := h.Z_expansion hc i j
  obtain ⟨s,hs,hb⟩ := punct_of_eventually ((hZ.and hE).and (eventually_punct h.radius))
  have hm : (punct s : Set R3) ⊆ punct R := fun _ hx => (hb _ hx).2
  have hd := ((h.metric.regular i j).differentiableOn (by norm_num)).mono hm
  have ha (x : R3) (hx : x ∈ punct s) : ‖metricEuler G x i j‖ ≤ C * ‖x‖^2 := by
    simpa only [Real.norm_eq_abs,Real.rpow_two] using (hb x hx).1.1
  have ht (x : R3) (hx : x ∈ punct s) :
      ‖metricEuler G x i j - leading (limitEnergy c) x i j‖ ≤ D * ‖x‖^3 := by
    rw [Real.norm_eq_abs,← show ‖x‖^(3:ℝ) = ‖x‖^3 by norm_cast]
    exact (hb x hx).1.2
  refine ⟨D/3,by positivity,?_⟩
  filter_upwards [eventually_punct hs] with x hx
  rw [show ‖x‖^(3:ℝ) = ‖x‖^3 by norm_cast,← Real.norm_eq_abs]
  exact euler_leading_gain (g' := fderiv ℝ (fun y => G y i j))
    (L := fun y => leading (limitEnergy c) y i j)
    (fun y hy => (hd.differentiableAt ((isOpen_punct _).mem_nhds hy)).hasFDerivAt)
    (fun _ _ => rfl) ((h.Zreg i j).continuousOn.mono hm) ha (h.tendsto_G i j)
    (fun t y => congrArg (fun A : Mat3 => A i j) (leading_homogeneous _ t y)) ht hx

theorem weighted_metric_expansion (h : PuncturedSystem R U G I)
    (hc : ∀ k, Improved (U k) (c k)) (i j : Fin 3) :
    AllDecay 3 (fun x => metricEuler G x i j - leading (limitEnergy c) x i j) ∧
    AllDecay 3 (fun x => G x i j - (1:Mat3) i j - (1/2) * leading (limitEnergy c) x i j) := by
  obtain ⟨r,hr,_,_,_,ha,_⟩ := h.analytic_extension
  have hL := analytic_leading (limitEnergy c) i j
  have hG := (ha.metric i j _ (mem_ball_self hr)).fun_sub (analyticAt_const (v := (1:Mat3) i j))
  have hW := ha.euler i j _ (mem_ball_self hr)
  refine ⟨Decay.all_of_extension (n := 3) (h.Z_expansion hc i j) (hW.fun_sub hL) ?_,
    Decay.all_of_extension (n := 3) (h.metric_expansion hc i j)
      (hG.fun_sub ((analyticAt_const (v := 1/2)).fun_mul hL)) ?_⟩
  · filter_upwards [eventually_punct hr] with x hx
    rw [completeMetric_euler G hx]
  · filter_upwards [eventually_punct hr] with x hx
    rw [completeMetric_eq G hx]

theorem weighted_trace_expansion (h : PuncturedSystem R U G I)
    (hc : ∀ k, Improved (U k) (c k)) :
    AllDecay 1 (fun x => stressTrace U I x - 2 * limitEnergy c) := by
  obtain ⟨r,hr,_,V,he,ha,_⟩ := h.analytic_extension
  have ht := analytic_stressTrace (fun k => ha.potentials k _ (mem_ball_self hr))
    (fun i j => ha.inverse i j _ (mem_ball_self hr))
  refine (linear_remainder (h.trace_expansion hc) zero_lt_one ht ?_).2
  filter_upwards [eventually_punct hr] with x hx
  obtain ⟨hp,hH⟩ := matter_agree he hx
  rw [stressTrace,stressTrace,hp,hH,completeMetric_eq I hx]

theorem weighted_sigma_expansion (h : PuncturedSystem R U G I)
    (hc : ∀ k, Improved (U k) (c k)) :
    ∃ F : Scalar, AnalyticAt ℝ F 0 ∧ F 0 = -4 * limitEnergy c ∧
      (fun x => (I x * metricEuler G x).trace / ‖x‖^2) =ᶠ[𝓝[≠] 0] F ∧
      AllDecay 1 (fun x => (I x * metricEuler G x).trace / ‖x‖^2 + 4 * limitEnergy c) := by
  obtain ⟨F,hF,he⟩ := h.sigma_analytic
  have hd : Decay 1 (fun x => (I x * metricEuler G x).trace / ‖x‖^2 - -4 * limitEnergy c) := by
    refine ((h.sigma_expansion hc).const_mul 2).congr ?_
    filter_upwards [eventually_norm_pos] with x hx
    field_simp
    ring
  obtain ⟨h₀,h₁⟩ := linear_remainder (f := fun x =>
    (I x * metricEuler G x).trace / ‖x‖^2) hd zero_lt_one hF he
  exact ⟨F,hF,h₀,he,by simpa only [neg_mul,sub_neg_eq_add] using h₁⟩

/-- The coefficient p₀ is computed from the actual limiting potential
pair. Both the Laplacian and the normalized metric trace are evaluated
at the origin by their analytic extensions. -/
theorem weighted_expansion (h : PuncturedSystem R U G I) :
    ∃ r ∈ Ioo (0:ℝ) R, ∃ V : Pair, ∃ F : Scalar,
      let c := fun k => V k 0
      let p₀ := limitEnergy c
      (∀ k, EqOn (V k) (U k) (punct r)) ∧
      LocalCompletion r V (completeMetric G) (completeMetric I) (metricEuler (completeMetric G)) ∧
      (∀ k, AllDecay 1 (fun x => U k x - c k)) ∧
      (∀ i j, AllDecay 3 (fun x => metricEuler G x i j - leading p₀ x i j) ∧
        AllDecay 3 (fun x => G x i j - (1:Mat3) i j - (1/2) * leading p₀ x i j)) ∧
      AllDecay 1 (fun x => stressTrace U I x - 2 * p₀) ∧
      (AnalyticAt ℝ F 0 ∧ F 0 = -4 * p₀ ∧
        (fun x => (I x * metricEuler G x).trace / ‖x‖^2) =ᶠ[𝓝[≠] 0] F ∧
        AllDecay 1 (fun x => (I x * metricEuler G x).trace / ‖x‖^2 + 4 * p₀)) ∧
      ∀ k, lapl (V k) 0 = 6*p₀*c k ∧ AllDecay 1 (fun x => lapl (U k) x - 6*p₀*c k) := by
  obtain ⟨r,hr,hrR,V,he,ha,_⟩ := h.analytic_extension
  obtain ⟨c,hc⟩ := h.improved
  have hu k := linear_remainder (hc k).value (by norm_num)
    (ha.potentials k _ (mem_ball_self hr))
    ((eventually_punct hr).mono (fun _ hx => (he k hx).symm))
  have h₀ : (fun k => V k 0) = c := funext fun k => (hu k).1
  obtain ⟨F,hF⟩ := h.weighted_sigma_expansion hc
  refine ⟨r,⟨hr,hrR⟩,V,F,?_⟩
  dsimp only
  subst c
  refine ⟨he,ha,fun k => (hu k).2,h.weighted_metric_expansion hc,
    h.weighted_trace_expansion hc,hF,?_⟩
  intro k
  refine linear_remainder (h.source_expansion hc k) (by norm_num)
    (analytic_lapl (ha.potentials k _ (mem_ball_self hr))) ?_
  filter_upwards [eventually_punct hr] with x hx
  unfold lapl
  exact Finset.sum_congr rfl (fun i _ =>
    (ddl_eqOn (isOpen_punct r) (he k) [i,i] hx).symm)

end PuncturedSystem

end StationaryEnds.Completion.Coupled.Ernst
