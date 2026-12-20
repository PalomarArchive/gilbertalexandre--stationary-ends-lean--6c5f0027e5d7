module

public import StationaryEnds.NullDeferredProjection

/-!
# Symmetry and trace of the Ricci field

A coordinate contraction checks the trace against the inverse metric. Rotating to the Cholesky frame turns this into the ordinary Euclidean trace.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace StationaryEnds
open PowerSeries

namespace CanonicalJets

open Filter Topology Matrix XSpace Eikonal CoordinateHansen Unrestricted Full4D
open scoped ContDiff

variable {ε : ℝ} {g gi : Point → Eikonal.Mat}

lemma frame_c3 (h : FrameData ε g gi) {x : Point} (hx : x ∈ Metric.ball 0 ε) :
    MetricC3 g gi x := by
  have H := Metric.isOpen_ball.mem_nhds hx
  exact ⟨fun a b => ((h.smooth_g a b).contDiffAt H).of_le (by simp),
    fun a b => ((h.smooth_gi a b).contDiffAt H).of_le (by simp),
    eventually_of_mem H (fun y hy => h.inv y hy),
    eventually_of_mem H (fun y hy => h.symm y hy)⟩

lemma tfRicci_symm (h : FrameData ε g gi) {x : Point} (hx : x ∈ Metric.ball 0 ε)
    (a b : Fin 3) : tfRicci g gi a b x = tfRicci g gi b a x := by
  rw [tfRicci,tfRicci,(frame_c3 h hx).ricci_symm a b,symm_apply_of_transpose (h.symm x hx) a b]

lemma tfRicci_trace (h : FrameData ε g gi) {x : Point} (hx : x ∈ Metric.ball 0 ε) :
    ∑ a, ∑ b, gi x a b * tfRicci g gi a b x = 0 := by
  have he : ∀ a, ∑ b, gi x a b * g x a b = 1 := by
    intro a
    simp_rw [symm_apply_of_transpose (h.symm x hx) a,← Matrix.mul_apply,
      mul_eq_one_comm.mp (h.inv x hx),Matrix.one_apply_eq]
  have ht : ∑ a, ∑ b, gi x a b * g x a b = 3 := by simp [he]
  simp_rw [tfRicci,mul_sub,Finset.sum_sub_distrib]
  have hr : ∑ a, ∑ b, gi x a b * (1 / 3 * scalarCurv g gi x * g x a b) =
      1 / 3 * scalarCurv g gi x * 3 := by
    rw [← ht]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hr]
  change scalarCurv g gi x - _ = 0
  ring

lemma cholInv_metric {G Gi : Eikonal.Mat} (h : CholPos G) (hs : Gᵀ = G)
    (hi : G * Gi = 1) : (cholInv G)ᵀ * cholInv G = Gi := by
  refine left_inv_eq_right_inv ?_ hi
  calc (cholInv G)ᵀ * cholInv G * G =
      (cholInv G)ᵀ * cholInv G * (cholL G * (cholL G)ᵀ) := by rw [cholL_mul_transpose h hs]
    _ = 1 := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (cholInv G),cholInv_mul_cholL h,
        Matrix.mul_one,← Matrix.transpose_mul,cholL_mul_cholInv h,transpose_one]

lemma rot_tfRicci (R : Eikonal.Mat) (x : Point) (i : Fin 2 → Fin 3) :
    rot R (atPt (tfRicciField g gi) x) i =
      ∑ a, ∑ b, R (i 0) a * R (i 1) b * tfRicci g gi a b x := by
  rw [rot_apply,← (finTwoArrowEquiv (Fin 3)).symm.sum_comp,Fintype.sum_prod_type]
  simp_rw [Fin.prod_univ_two]
  rfl

lemma tfRicci_isSymm (h : FrameData ε g gi) {x : Point} (hx : x ∈ Metric.ball 0 ε) :
    IsSymm (atPt (tfRicciField g gi) x) := by
  intro σ i
  change tfRicci g gi (i (σ 0)) (i (σ 1)) x = tfRicci g gi (i 0) (i 1) x
  have hn : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases show (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) by omega with
    ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [h₀,h₁]
  rw [h₀,h₁,tfRicci_symm h hx]

lemma tfRicci_isTraceFree (h : FrameData ε g gi) {x : Point} (hx : x ∈ Metric.ball 0 ε) :
    IsTraceFree (rot (cholInv (g x)) (atPt (tfRicciField g gi) x)) := by
  let R := cholInv (g x)
  have ht : ∑ c, ∑ a, ∑ b, R c a * R c b * tfRicci g gi a b x = 0 := by
    rw [Finset.sum_comm,← tfRicci_trace h hx]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    change (Rᵀ * R) a b * _ = _
    rw [show Rᵀ * R = gi x from cholInv_metric (h.chol x hx) (h.symm x hx) (h.inv x hx)]
  intro i p q hpq
  simp_rw [rot_tfRicci]
  fin_cases p <;> fin_cases q <;> first | contradiction | simpa [Function.update] using ht

/-- The actual trace-free Ricci field is in the image of the pointwise
metric projection on the entire coordinate ball. -/
theorem tfRicci_projected (h : FrameData ε g gi) {x : Point} (hx : x ∈ Metric.ball 0 ε) :
    stfGT (g x) (atPt (tfRicciField g gi) x) = atPt (tfRicciField g gi) x := by
  have hm : rot (cholInv (g x)) (atPt (tfRicciField g gi) x) ∈ stf 2 :=
    ⟨rot_isSymm _ (tfRicci_isSymm h hx),tfRicci_isTraceFree h hx⟩
  rw [stfGT,stfProj_of_mem hm,rot_mul,cholL_mul_cholInv (h.chol x hx),rot_one]

theorem deferred_scalar (h : FrameData ε g gi) {u : Point → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 ε)) {x : Point} (hx : x ∈ Metric.ball 0 ε) (j : ℕ) :
    stfGT (g x) (atPt (covDerivIter g gi (scalarTensor u) j) x) =
      atPt (projectedIter g gi (scalarTensor u) j) x :=
  deferred_projection_of_stf h (fun _ => hu) hx (stfGT_of_le_one (h.chol x hx) (by decide) _) j

theorem deferred_ricci (h : FrameData ε g gi) {x : Point}
    (hx : x ∈ Metric.ball 0 ε) (j : ℕ) :
    stfGT (g x) (atPt (covDerivIter g gi (tfRicciField g gi) j) x) =
      atPt (projectedIter g gi (tfRicciField g gi) j) x :=
  deferred_projection_of_stf h (fun i => h.smooth_S (i 0) (i 1)) hx (tfRicci_projected h hx) j

end CanonicalJets

end StationaryEnds
