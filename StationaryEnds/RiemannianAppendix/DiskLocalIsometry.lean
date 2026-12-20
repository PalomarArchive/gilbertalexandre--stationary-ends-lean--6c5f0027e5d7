module

public import StationaryEnds.RiemannianAppendix.DiskTransitions

/-!
# Radial Euclidean local isometries are rotations

The Euclidean Koszul identity forces the derivative to be constant.
Differentiating the radial norm removes the translation ambiguity.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Blowdown

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000


namespace FlatNormal

variable {T : E3 → E3} {x : E3}

lemma metric_near (x : E3) : MetricNear (fun _ => flatMetric) 0 x := by
  refine ⟨⟨le_rfl,by norm_num,?_,?_⟩,differentiableAt_const _,by simp⟩
  · intro v w
    rw [flatMetric_apply,flatMetric_apply,real_inner_comm]
  · intro v
    simp [flatMetric_apply]

lemma orthonormal_norm {L : E3 →L[ℝ] E3} (h : OrthonormalAt flatMetric L) (a : E3) :
    ‖L a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [flatMetric_apply,real_inner_self_eq_norm_sq] using MetricConnection.frame_pairing h a a

lemma radial_linear (h : DifferentiableAt ℝ T x)
    (ho : OrthonormalAt flatMetric (fderiv ℝ T x))
    (hn : ∀ᶠ y in 𝓝 x, ‖T y‖ = ‖y‖) : T x = fderiv ℝ T x x := by
  have h₁ := (along_at h x).norm_sq
  have h₂ := (along_at (differentiableAt_id (𝕜 := ℝ) (x := x)) x).norm_sq
  have ht : Tendsto (fun t : ℝ => x + t • x) (𝓝 0) (𝓝 x) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => x + t • x)).tendsto 0
  have he := h₁.unique (h₂.congr_of_eventuallyEq
    ((ht.eventually hn).mono fun _ hy => congrArg (· ^ 2) hy))
  simp only [zero_smul,add_zero,id_eq,fderiv_id,ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq] at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hz := norm_sub_sq_real (T x) (fderiv ℝ T x x)
  rw [hn.self_of_nhds,orthonormal_norm ho] at hz
  exact sq_eq_zero_iff.mp (by linarith)

theorem rotation (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ T y ∧
    OrthonormalAt flatMetric (fderiv ℝ T y) ∧ ‖T y‖ = ‖y‖)
    (hd : 0 < (fderiv ℝ T x).det) :
    ∃ Q : Ortho3, 0 < (asCLM Q).det ∧ ∀ᶠ y in 𝓝 x, T y = Q y := by
  let Q := (⟨(fderiv ℝ T x).toLinearMap,orthonormal_norm h.self_of_nhds.2.1⟩ :
    E3 →ₗᵢ[ℝ] E3).toLinearIsometryEquiv rfl
  refine ⟨Q,hd,?_⟩
  have he : ∀ᶠ y in 𝓝 x, MetricIdentity (fun _ => flatMetric) (fun _ => flatMetric) T y := by
    filter_upwards [h.eventually_nhds] with y hy
    filter_upwards [hy] with z hz v w
    rw [MetricConnection.frame_pairing hz.2.1,flatMetric_apply]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (he.and h)
  have hc (y : E3) (hy : y ∈ ball x r) : fderiv ℝ T y = fderiv ℝ T x := by
    apply (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜:=ℝ) _ _ hy (mem_ball_self hr)
    · intro z hz
      exact (((hb hz).2.1.fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).differentiableWithinAt
    · intro z hz
      rw [fderivWithin_of_isOpen isOpen_ball hz]
      have ht := (hb hz).1.second (metric_near z) (metric_near z)
        ((hb hz).2.1.of_le (by simp))
      exact norm_le_zero_iff.mp (by simpa using ht)
  filter_upwards [ball_mem_nhds x hr,h.eventually_nhds] with y hy hy'
  have ha := hy'.self_of_nhds
  change T y = fderiv ℝ T x y
  rw [← hc y hy]
  exact radial_linear (ha.1.differentiableAt (by simp)) ha.2.1
    (hy'.mono fun _ hu => hu.2.2)

end FlatNormal

end StationaryEnds.RiemannianAppendix.Blowdown
