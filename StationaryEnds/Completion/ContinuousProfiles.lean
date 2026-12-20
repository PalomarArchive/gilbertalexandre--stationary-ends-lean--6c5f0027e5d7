module

public import Mathlib

/-!
# Pointwise calculus of continuous profiles on a compact interval

A continuously varying candidate differential into a space of continuous
maps is the Fréchet derivative if the formula holds after every point
evaluation. The mean-value bound is uniform in the evaluation point.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set
open scoped ContDiff

set_option maxSynthPendingDepth 6

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Type} [TopologicalSpace K] [CompactSpace K]

/-- The compactified half ray, with parameter `τ = 1/s` for `s ≥ 1`. -/
abbrev RayTime := Icc (0 : ℝ) 1

/-- Pointwise application of continuous linear maps. -/
noncomputable def pointwise (K X Y : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    C(K, X →L[ℝ] Y) →L[ℝ] C(K, X) →L[ℝ] C(K, Y) := by
  let L : C(K, X →L[ℝ] Y) →ₗ[ℝ] C(K, X) →ₗ[ℝ] C(K, Y) := {
    toFun := fun A => {
      toFun := fun u => ⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩
      map_add' := fun u v => by ext t; simp
      map_smul' := fun a u => by ext t; simp }
    map_add' := fun A B => by ext u t; rfl
    map_smul' := fun a A => by ext u t; rfl }
  refine L.mkContinuous₂ 1 (fun A u => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact ((A t).le_opNorm (u t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

@[simp] theorem pointwise_apply (A : C(K, X →L[ℝ] Y)) (u : C(K, X)) (t : K) :
    pointwise K X Y A u t = A t (u t) := rfl

/-- Lift a pointwise operation depending continuously on the profile parameter. -/
noncomputable def superpose (H : C(K × X, Y)) : C(C(K, X), C(K, Y)) :=
  (⟨fun z : C(K, X) × K => H (z.2, z.1 z.2), H.continuous.comp
    (continuous_snd.prodMk continuous_eval)⟩ : C(C(K, X) × K, Y)).curry

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
@[simp] theorem superpose_apply (H : C(K × X, Y)) (u : C(K, X)) (t : K) :
    superpose H u t = H (t, u t) := rfl

/-- Supremum-norm differentiability from pointwise identities and continuity
of the operator-valued derivative. -/
theorem hasFDerivAt_of_evaluations {f : X → C(K, Y)}
    {D : X → X →L[ℝ] C(K, Y)} {x : X}
    (hd : ContinuousAt D x)
    (he : ∀ᶠ z in 𝓝 x, ∀ t : K, HasFDerivAt (fun u => f u t)
      ((ContinuousMap.evalCLM ℝ t) ∘L D z) z) : HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
    (he.and (hd.eventually (Metric.ball_mem_nhds _ hε)))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let L : C(K, Y) →L[ℝ] Y := ContinuousMap.evalCLM ℝ t
  have hdiff (z : X) (hz : z ∈ ball x δ) : HasFDerivWithinAt
      (fun u => f u t) (L ∘L D z) (ball x δ) z := ((hδ' hz).1 t).hasFDerivWithinAt
  have hnorm (z : X) (hz : z ∈ ball x δ) : ‖L ∘L D z - L ∘L D x‖ ≤ ε := by
    have hb : ‖D z - D x‖ ≤ ε := by
      rw [← dist_eq_norm]; exact (show dist (D z) (D x) < ε from (hδ' hz).2).le
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro v
    exact ((D z v - D x v).norm_coe_le_norm t).trans
      (((D z - D x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' hdiff hnorm
    (mem_ball_self hδ) hy

/-- The derivative of a superposition operator is pointwise application
of the lifted pointwise derivative. -/
theorem superpose_derivative {H : C(K × X, Y)} {D : C(K × X, X →L[ℝ] Y)} {u : C(K, X)}
    (h : ∀ᶠ v in 𝓝 u, ∀ t : K, HasFDerivAt (fun z => H (t, z)) (D (t, v t)) (v t)) :
    HasFDerivAt (superpose H) (pointwise K X Y (superpose D u)) u := by
  refine hasFDerivAt_of_evaluations
    (D := fun v => pointwise K X Y (superpose D v))
    (((pointwise K X Y).continuous.comp (superpose D).continuous).continuousAt) ?_
  filter_upwards [h] with v hv
  intro t
  exact (hv t).comp v (ContinuousMap.evalCLM ℝ t).hasFDerivAt

theorem contDiffAt_superpose_succ {H : C(K × X, Y)} {D : C(K × X, X →L[ℝ] Y)}
    {u : C(K, X)} {n : ℕ}
    (h : ∀ᶠ v in 𝓝 u, ∀ t : K, HasFDerivAt (fun z => H (t, z)) (D (t, v t)) (v t))
    (hd : ContDiffAt ℝ n (superpose D) u) :
    ContDiffAt ℝ (↑n + 1) (superpose H) u := by
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun v => pointwise K X Y (superpose D v), ?_, (pointwise K X Y).contDiff.contDiffAt.comp u hd⟩
  exact ⟨_, h.eventually_nhds, fun _ hv => superpose_derivative hv⟩

end StationaryEnds.Completion
