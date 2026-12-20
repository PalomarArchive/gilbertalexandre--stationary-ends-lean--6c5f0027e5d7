module

public import StationaryEnds.RiemannianAppendix.FiniteJets
public import StationaryEnds.RiemannianAppendix.KernelTransition

/-!
# Uniform derivatives of the transition density

The formula depends on the lifted metric, the logarithm and its first
derivative in the image variable. It is smooth wherever the metric
determinant is positive. The bounds below are independent of the sheet
multiplicity in physical space.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Blowdown MetricConnection
open scoped ContDiff

namespace Kernel

theorem gram_smooth : ContDiff ℝ ∞ (fun G : Bil3 => (gram G).det) := by
  simp only [gram,Matrix.det_fin_three,Matrix.of_apply]
  fun_prop

theorem frame_smooth : ContDiff ℝ ∞ (fun L : Frame => L.det) := by
  have he : (fun L : Frame => L.det) =
      (fun L : Frame => (LinearMap.toMatrix axes axes L.toLinearMap).det) := by
    funext L
    rw [LinearMap.det_toMatrix]
  have hs (i j) : ContDiff ℝ ∞ (fun L : Frame =>
      LinearMap.toMatrix axes axes L.toLinearMap i j) := by
    let f : Frame →ₗ[ℝ] ℝ :=
      { toFun := fun L => LinearMap.toMatrix axes axes L.toLinearMap i j
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    exact f.toContinuousLinearMap.contDiff
  rw [he]
  simp only [Matrix.det_fin_three]
  fun_prop

variable {δ R : ℝ} (K : Kernel δ)

theorem smooth_eval {p : Sample} (hp : 0 < (gram p.1).det) :
    ContDiffAt ℝ ∞ K.evaluate p := by
  have hu : ContDiff ℝ ∞ (fun p : Sample => p.1 p.2.1 p.2.1) := by fun_prop
  have hd : ContDiffAt ℝ ∞ (fun p : Sample => density p.1) p :=
    ((gram_smooth.comp contDiff_fst).contDiffAt).sqrt hp.ne'
  have hv : ContDiff ℝ ∞ (fun p : Sample => p.2.2.det) :=
    frame_smooth.comp contDiff_snd.snd
  exact (((K.smooth.comp hu).contDiffAt).mul hd).mul hv.contDiffAt

def sampleSet (c D : ℝ) := {p : Sample | ‖p‖ ≤ D ∧ c ≤ (gram p.1).det}

theorem compact_sample (c D : ℝ) : IsCompact (sampleSet c D) := by
  have : ProperSpace Bil3 := FiniteDimensional.proper_real Bil3
  have hK : IsCompact (closedBall (0:Sample) D) := isCompact_closedBall _ _
  have he : sampleSet c D = closedBall (0:Sample) D ∩
      {p : Sample | c ≤ (gram p.1).det} := by
    ext p
    have he : dist p 0 = ‖p‖ := dist_zero_right p
    simp only [sampleSet,Set.mem_ofPred_eq,Set.mem_inter_iff,mem_closedBall,he]
  have hc : Continuous (fun p : Sample => (gram p.1).det) :=
    gram_smooth.continuous.comp continuous_fst
  rw [he]
  exact hK.inter_right (isClosed_le continuous_const hc)

theorem uniform_eval {c D : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : E3 × E3 → Sample) (p : E3 × E3),
      JetAt k D F p → c ≤ (gram (F p).1).det → JetAt k B (K.evaluate ∘ F) p := by
  obtain ⟨B,hB,h⟩ := JetAt.compose_compact (E := E3 × E3) (compact_sample c D)
    (fun p (hp : p ∈ sampleSet c D) => K.smooth_eval (hc.trans_le hp.2)) k hD
  exact ⟨B,hB,fun F p hf hp => h F p hf ⟨hf.value,hp⟩⟩

variable {g : E3 → Bil3} {C : MetricConnection g} {P : Endpoint C} {ψ : E3 → E3}

def secondProjection : ((E3 × E3) →L[ℝ] E3) →L[ℝ] Frame :=
  (ContinuousLinearMap.compL ℝ E3 (E3 × E3) E3).flip (ContinuousLinearMap.inr ℝ E3 E3)

theorem projection_bound : ‖secondProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  rw [one_mul]
  exact (L.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E3 E3))

theorem second_eq {τ : E3 × E3 → E3} {p : E3 × E3} (h : DifferentiableAt ℝ τ p) :
    fderiv ℝ (fun y => τ (p.1,y)) p.2 = secondProjection (fderiv ℝ τ p) := by
  have he := h.hasFDerivAt.comp p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) p.2))
  exact he.fderiv

theorem partial_jet {k : ℕ} {D : ℝ} {τ : E3 × E3 → E3} {p : E3 × E3}
    (h : JetAt (k+1) D τ p) : JetAt k D (fun q => fderiv ℝ (fun z => τ (q.1,z)) q.2) p := by
  have hs : ContDiffAt ℝ 1 τ p := h.smooth.of_le (by simp)
  have he : (fun q : E3 × E3 => fderiv ℝ (fun z => τ (q.1,z)) q.2) =ᶠ[𝓝 p]
      secondProjection ∘ fderiv ℝ τ := (hs.eventually (by simp)).mono fun _ h' =>
    second_eq (h'.differentiableAt (by simp))
  have hj := h.deriv.postcomp secondProjection projection_bound
  refine ⟨hj.smooth.congr_of_eventuallyEq he,fun j hj' => ?_⟩
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
  exact hj.bound _ hj'

theorem first_bound : ‖ContinuousLinearMap.fst ℝ E3 E3‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul,Prod.norm_def]
  exact le_max_left _ _

structure Transition.Control (L : Transition P R δ ψ) (k : ℕ) (c D : ℝ) : Prop where
  metric : ∀ x ∈ centers, JetAt k D (scaledPullback g R ψ) x
  determinant : ∀ x ∈ centers, c ≤ (gram (scaledPullback g R ψ x)).det
  inverse : ∀ p ∈ centers ×ˢ domain, JetAt (k+1) D L.τ p

theorem Transition.Control.parameters_jet {L : Transition P R δ ψ}
    {k : ℕ} {c D : ℝ} (h : L.Control k c D) {p : E3 × E3} (hp : p ∈ centers ×ˢ domain) :
    JetAt k D L.parameters p := by
  have h₁ := JetAt.precomp (ContinuousLinearMap.fst ℝ E3 E3) first_bound (z := p)
    (h.metric p.1 hp.1)
  have h₂ := h.inverse p hp
  exact h₁.pair ((h₂.mono (Nat.le_succ _) le_rfl).pair (partial_jet h₂))

theorem uniform_transition {c D : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : E3 → Bil3} {C : MetricConnection g}
      {P : Endpoint C} {R : ℝ} {ψ : E3 → E3} {L : Transition P R δ ψ},
      L.Control k c D → ∀ p ∈ centers ×ˢ domain,
        JetAt k B (K.evaluate ∘ L.parameters) p := by
  obtain ⟨B,hB,h⟩ := K.uniform_eval hc hD k
  exact ⟨B,hB,fun {_ _ _ _ _ _} hL p hp =>
    h _ _ (hL.parameters_jet hp) (hL.determinant p.1 hp.1)⟩

end Kernel

end StationaryEnds.RiemannianAppendix.Cut
