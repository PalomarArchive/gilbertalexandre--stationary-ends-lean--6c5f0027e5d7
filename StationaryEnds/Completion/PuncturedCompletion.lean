module

public import StationaryEnds.Completion.PuncturedExpansion

/-!
# Analytic completion of a punctured Einstein–Ernst solution

The chart is normalized at the previously omitted point. The finite
Hölder fields from the second pass satisfy the same physical equations by
locality. Scale covariance, the metric comparison, and the coupled traced
Dirichlet theorem give a simultaneous analytic extension on one ball.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open Laplacian InnerProductSpace
open scoped ENNReal Convolution


namespace Ernst

open Matrix Punctured

/-- Extend a metric or its inverse by the Euclidean matrix at zero. -/
noncomputable def completeMetric (G : MetricField) (y : R3) : Mat3 :=
  Matrix.of fun i j => fill (fun x => G x i j) ((1:Mat3) i j) y

variable {U V : Pair} {G I : MetricField} {R r : ℝ} {y : R3}

theorem completeMetric_zero (G : MetricField) : completeMetric G 0 = 1 := by
  ext i j
  simp only [completeMetric,Matrix.of_apply,fill_zero]

theorem completeMetric_eq (G : MetricField) : EqOn (completeMetric G) G (punct R) := by
  intro y hy
  ext i j
  exact fill_eq (fun x => G x i j) ((1:Mat3) i j) hy

theorem completeMetric_deriv (G : MetricField) (hy : y ∈ punct R) (i j : Fin 3) :
    fderiv ℝ (fun x => completeMetric G x i j) y = fderiv ℝ (fun x => G x i j) y := by
  exact Filter.EventuallyEq.fderiv_eq <| ((isOpen_punct _).eventually_mem hy).mono
    (fun _ hx => congrArg (fun M : Mat3 => M i j) (completeMetric_eq G hx))

theorem completeMetric_euler (G : MetricField) :
    EqOn (metricEuler (completeMetric G)) (metricEuler G) (punct R) := by
  intro y hy
  ext i j
  exact congrArg (fun L : R3 →L[ℝ] ℝ => L y) (completeMetric_deriv G hy i j)

theorem completeMetric_euler_deriv (G : MetricField) (hy : y ∈ punct R) (i j : Fin 3) :
    fderiv ℝ (fun x => metricEuler (completeMetric G) x i j) y =
      fderiv ℝ (fun x => metricEuler G x i j) y := by
  exact Filter.EventuallyEq.fderiv_eq <| ((isOpen_punct _).eventually_mem hy).mono
    (fun _ hx => congrArg (fun M : Mat3 => M i j) (completeMetric_euler G hx))

theorem completeMetric_connection (G I : MetricField) (hy : y ∈ punct R) (a i j : Fin 3) :
    connection (completeMetric G) (completeMetric I) a i j y = connection G I a i j y := by
  simp only [connection,metricD,dd,completeMetric_deriv G hy,completeMetric_eq I hy]

theorem completeMetric_lapl {f g : Scalar} (he : EqOn f g (punct R))
    (G I : MetricField) (hy : y ∈ punct R) :
    metricLapl (completeMetric G) (completeMetric I) f y = metricLapl G I g y := by
  have h1 (i : Fin 3) := dd_eqOn (isOpen_punct _) he i
  have h2 (i j : Fin 3) := dd_eqOn (isOpen_punct _) (h1 j) i hy
  simp only [metricLapl,completeMetric_eq I hy,completeMetric_connection G I hy,h2,
    fun i => h1 i hy]

theorem matter_agree (he : ∀ k, EqOn (V k) (U k) (punct R)) (hy : y ∈ punct R) :
    matterP V y = matterP U y ∧ matterH V y = matterH U y := by
  have h1 (k : Fin 2) (i : Fin 3) := dd_eqOn (isOpen_punct _) (he k) i hy
  constructor
  · simp only [matterP,current,density,energy,h1,fun k => he k hy]
  · ext i j
    simp only [matterH,Matrix.of_apply,current,density,energy,h1,fun k => he k hy]

namespace PuncturedSystem

theorem finite_extension (h : PuncturedSystem R U G I) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ V : Pair, (∀ k, EqOn (V k) (U k) (punct r)) ∧
      (∀ k, ContDiffOn ℝ 2 (V k) (ball 0 r)) ∧
      ∀ k, cjNorm (1/7) 2 (ball 0 r) (V k) ≠ ⊤ := by
  obtain ⟨c,hc⟩ := h.improved
  choose s hs hlt V he hreg hn using fun k =>
    completion_of_decay h.radius (h.potentials k) (h.source_expansion hc k)
  let r := min (s 0) (s 1)
  have hr (k : Fin 2) : r ≤ s k := by
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨r,lt_min (hs 0) (hs 1),(hr 0).trans_lt (hlt 0),V,?_,?_,?_⟩
  · intro k x hx
    exact (he k ⟨ball_subset_ball (hr k) hx.1,hx.2⟩).symm
  · exact fun k => (hreg k).mono (ball_subset_ball (hr k))
  · exact fun k => ((cjNorm_mono 2 (ball_subset_ball (hr k))).trans_lt (hn k).lt_top).ne

theorem completed_ode (h : PuncturedSystem R U G I) (hr : r ≤ R)
    (he : ∀ k, EqOn (V k) (U k) (punct r)) :
    RadialODE r (matterP V) (matterH V) (completeMetric G) (completeMetric I)
      (metricEuler (completeMetric G)) := by
  have hs : (punct r : Set R3) ⊆ punct R := fun _ hx => ⟨ball_subset_ball hr hx.1,hx.2⟩
  refine ⟨completeMetric_zero G,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [continuousAt_iff_punctured_nhds]
    simp only [completeMetric_zero]
    refine (h.tendsto_G i j).congr' ?_
    exact (eventually_punct h.radius).mono (fun _ hx =>
      congrArg (fun M : Mat3 => M i j) (completeMetric_eq G hx).symm)
  · intro y hy
    by_cases h0 : y = 0
    · rw [h0,completeMetric_zero,completeMetric_zero,one_mul]
    have hx : y ∈ punct R := hs ⟨hy,h0⟩
    rw [completeMetric_eq G hx,completeMetric_eq I hx,h.metric.inverse y hx]
  · intro i j
    exact (((h.metric.regular i j).differentiableOn (by norm_num)).mono hs).congr
      (fun _ hx => congrArg (fun M : Mat3 => M i j) (completeMetric_eq G hx))
  · intro i j
    exact ((h.Zreg i j).mono hs).congr
      (fun _ hx => congrArg (fun M : Mat3 => M i j) (completeMetric_euler G hx))
  · intro y _ i j
    rfl
  · intro y hy i j
    obtain ⟨hP,hH⟩ := matter_agree he hy
    rw [completeMetric_euler_deriv G hy,completeMetric_euler G hy,drive,hP,hH,
      completeMetric_eq G hy,completeMetric_eq I hy,completeMetric_euler G hy]
    exact h.radial y (hs hy) i j

theorem completed_potential (h : PuncturedSystem R U G I) (hr : r ≤ R)
    (he : ∀ k, EqOn (V k) (U k) (punct r)) :
    PotentialEquation r V (completeMetric G) (completeMetric I) (metricEuler (completeMetric G)) := by
  intro k y hy
  obtain ⟨hP,hH⟩ := matter_agree he hy
  rw [completeMetric_lapl (he k) G I hy, stressTrace,hP,hH,completeMetric_eq I hy,
    completeMetric_euler G hy,he k hy]
  exact h.potential k y ⟨ball_subset_ball hr hy.1,hy.2⟩

theorem completed_bound (h : PuncturedSystem R U G I) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:R3),
      Entries (metricEuler (completeMetric G) x) (C*‖x‖^2) := by
  obtain ⟨C,hC,hb⟩ := h.Zquad.entries
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (hb.and (eventually_punct h.radius))] with x hx
  by_cases h0 : x = 0
  · subst x
    exact ⟨by positivity,fun i j => by simp [metricEuler]⟩
  obtain ⟨ha,hx'⟩ := hx h0
  rw [completeMetric_euler G hx']
  rw [Real.rpow_two] at ha
  exact ha.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

theorem vanishing_first (h : PuncturedSystem R U G I) (i j : Fin 3) :
    HasFDerivAt (fun x => completeMetric G x i j) (0 : R3 →L[ℝ] ℝ) 0 := by
  have hd : Decay (3/2) (fun x => completeMetric G x i j - (1:Mat3) i j) := by
    exact (h.metric.value i j).on_punct h.radius
      (fun _ hx => by simp only [completeMetric_eq G hx])
  have hc : ContinuousAt (fun x => ‖x‖⁻¹ * ‖completeMetric G x i j - (1:Mat3) i j‖) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simp only [norm_zero, _root_.inv_zero, zero_mul]
    exact euler_sublinear hd
  rw [hasFDerivAt_iff_tendsto]
  simpa only [sub_zero, _root_.zero_apply, completeMetric_zero,
    norm_zero, _root_.inv_zero, zero_mul] using hc.tendsto

/-- Removable singularity and local analytic completion of the physical
punctured-ball system. The singular term in the second-order potential
equation is required only on the punctured ball. -/
theorem analytic_extension (h : PuncturedSystem R U G I) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ V : Pair, (∀ k, EqOn (V k) (U k) (punct r)) ∧
      LocalCompletion r V (completeMetric G) (completeMetric I) (metricEuler (completeMetric G)) ∧
      (∀ i j, fderiv ℝ (fun x => completeMetric G x i j) 0 = 0) ∧
      RadialODE r (matterP V) (matterH V) (completeMetric G) (completeMetric I)
        (metricEuler (completeMetric G)) ∧
      PotentialEquation r V (completeMetric G) (completeMetric I) (metricEuler (completeMetric G)) := by
  obtain ⟨s,hs,hsR,V,he,hv,hn⟩ := h.finite_extension
  obtain ⟨r,hr,hrs,ha⟩ := local_completion (by norm_num : (0:ℝ)<1/7)
    (by norm_num) hs (h.completed_ode hsR.le he) (h.completed_potential hsR.le he)
    hv hn h.completed_bound
  have hrR := hrs.trans hsR
  have he' (k : Fin 2) : EqOn (V k) (U k) (punct r) :=
    fun _ hx => he k ⟨ball_subset_ball hrs.le hx.1,hx.2⟩
  exact ⟨r,hr,hrR,V,he',ha,fun i j => (h.vanishing_first i j).fderiv,
    h.completed_ode hrR.le he', h.completed_potential hrR.le he'⟩

end PuncturedSystem

end Ernst

end StationaryEnds.Completion.Coupled
