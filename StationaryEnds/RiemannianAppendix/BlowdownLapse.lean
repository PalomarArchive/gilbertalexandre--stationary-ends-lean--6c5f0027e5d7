module

public import StationaryEnds.RiemannianAppendix.BlowdownEnergy
public import StationaryEnds.RiemannianAppendix.BlowdownInterpolation
public import StationaryEnds.RiemannianAppendix.BlowdownLocalVolume

/-!
# Detecting positive energy on a normal disk

A local upper bound on the rescaled energy and metric controls the
oscillation of the logarithmic lapse in a disk. A strict positive limit
at its center would then give a region of uniformly positive normalized
volume contributing to the physical energy test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection Completion.Coupled.Ernst

variable {g : E3 → Bil3} (C : MetricConnection g)
    {v w : E3 → ℝ} {s B : ℝ} {z : E3} {F : E3 → E3}

lemma grad_bound (hs : 0 < s) (hB : 0 ≤ B) (hF : DifferentiableAt ℝ F z)
    (h : StationaryAt (chartMetric g) v w (F z))
    (he : s^2 * C.ernstEnergy v w (F z) ≤ B)
    (hm : ‖scaledPullback g s F z‖ ≤ B) :
    ‖fderiv ℝ (logLapse v ∘ F) z‖ ≤ B := by
  have hv := (logLapse_smooth h.norm h.lapse).differentiableAt (by simp)
  rw [fderiv_comp z hv hF]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro u
  rw [ContinuousLinearMap.comp_apply,Real.norm_eq_abs]
  have hd := C.cauchy (F z) (C.gradient (logLapse v) (F z)) (fderiv ℝ F z u)
  rw [C.gradient_pair] at hd
  have h₁ := (mul_le_mul_of_nonneg_left (C.logLapse_bound w h.norm h.lapse)
    (sq_nonneg s)).trans he
  have h₂ : scaledPullback g s F z u u ≤ B * ‖u‖ * ‖u‖ := by
    exact (le_abs_self _).trans ((((scaledPullback g s F z u).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (((scaledPullback g s F z).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hm (norm_nonneg u))) (norm_nonneg u))))
  have h₃ : 0 ≤ scaledPullback g s F z u u := by
    rw [scaledPullback_apply]
    exact mul_nonneg (by positivity) (C.nonneg _ _)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB (norm_nonneg u))).mp
  rw [sq_abs]
  refine hd.trans ?_
  have h₄ := mul_le_mul h₁ h₂ h₃ hB
  rwa [scaledPullback_apply,mul_mul_mul_comm,mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'),
    one_mul,show B * (B * ‖u‖ * ‖u‖) = (B*‖u‖)^2 by ring] at h₄

lemma lapse_ratio {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hd : |Real.log t/2 - Real.log u/2| ≤ Real.log 2/2) :
    u/2 ≤ t ∧ t ≤ 2*u := by
  rw [abs_le] at hd
  constructor
  · rw [← Real.log_le_log_iff (by positivity) ht,Real.log_div hu.ne' two_ne_zero]
    linarith
  rw [← Real.log_le_log_iff ht (by positivity),Real.log_mul two_ne_zero hu.ne']
  linarith

lemma compare_lapse (hs : 0 < s) (hB : 0 ≤ B)
    {d : ℝ} (hd : 0 < d) (hsmall : B*d ≤ Real.log 2/2)
    (hF : ∀ u ∈ closedBall 0 d, DifferentiableAt ℝ F u)
    (h : ∀ u ∈ closedBall 0 d, StationaryAt (chartMetric g) v w (F u))
    (he : ∀ u ∈ closedBall 0 d, s^2 * C.ernstEnergy v w (F u) ≤ B)
    (hm : ∀ u ∈ closedBall 0 d, ‖scaledPullback g s F u‖ ≤ B)
    (hz : z ∈ closedBall 0 d) :
    v (F 0)/2 ≤ v (F z) ∧ v (F z) ≤ 2 * v (F 0) := by
  have h₀ := mem_closedBall_self (x := (0:E3)) hd.le
  apply lapse_ratio (h _ h₀).lapse (h _ hz).lapse
  have h₁ (u) (hu : u ∈ closedBall (0:E3) d) :
      DifferentiableAt ℝ (logLapse v ∘ F) u :=
    ((logLapse_smooth (h _ hu).norm (h _ hu).lapse).differentiableAt (by simp)).comp u (hF _ hu)
  have h₂ := (convex_closedBall 0 d).norm_image_sub_le_of_norm_fderiv_le h₁
    (fun u hu => grad_bound C hs hB (hF u hu) (h u hu) (he u hu) (hm u hu)) h₀ hz
  rw [Real.norm_eq_abs,sub_zero] at h₂
  rw [mem_closedBall,dist_zero_right] at hz
  exact h₂.trans ((mul_le_mul_of_nonneg_left hz hB).trans hsmall)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}

lemma local_noncollapse (h : Physical μ Φ g) (hs : 0 < s)
    {A : Set E3} (hc : IsCompact A) (hF : ∀ u ∈ A, ContDiffAt ℝ ∞ F u)
    (hi : InjOn F A) {c : ℝ} (hd : ∀ u ∈ A, c ≤ density (scaledPullback g s F u)) :
    volume.real A * c ≤ μ.real (Φ '' (F '' A)) / s^3 := by
  have hf : ContinuousOn (fun x => density (scaledPullback g s F x)) A :=
    density_continuous.comp_continuousOn
      (fun x hx => (smooth_pullback h.smooth (hF x hx)).continuousAt.continuousWithinAt)
  rw [← image_comp,h.local_volume hs hc hF hi]
  have hm := setIntegral_mono_on (μ := volume) (f := fun _ => c)
    (continuousOn_const.integrableOn_compact hc) (hf.integrableOn_compact hc) hc.measurableSet hd
  simpa only [setIntegral_const,smul_eq_mul] using hm

variable {T : ℕ → E3 → E3} {S : ℕ → ℝ} {H : E3 → Bil3}

lemma Parametrization.metric_limit (A : Parametrization g S T H) (hg : ContDiff ℝ ∞ g) :
    Tendsto (fun p => scaledPullback g (S p.1) (T p.1) p.2) (around 0) (𝓝 (H 0)) := by
  have h : TendstoUniformlyOn
      (fun p : ℕ × E3 => scaledPullback g (S p.1) (T p.1)) H (around 0) A.K :=
    fun U hU => tendsto_fst.eventually (A.metric U hU)
  have hs : Tendsto Prod.snd (around 0) (𝓝[A.K] (0:E3)) := by
    rw [nhdsWithin_eq_nhds.mpr A.center]
    exact tendsto_snd
  exact h.tendsto_comp (A.cont hg).continuousWithinAt hs

end StationaryEnds.RiemannianAppendix.Blowdown
