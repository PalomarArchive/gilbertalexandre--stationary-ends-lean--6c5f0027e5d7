module

public import StationaryEnds.RiemannianAppendix.MetricTransition

/-!
# Metric control of adjacent annuli

The rescaled pullbacks of one tensor determine the metric identity.
The connected shell where this is used is obtained from the single-point
overlap of consecutive charts. Every order of smoothness is required of
the local coordinate maps, but the estimates here use only the first
derivative of the rescaled metric.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff


/-- The metric `S⁻² F* g`. -/
def scaledPullback (g : E3 → Bil3) (S : ℝ) (F : E3 → E3) (x : E3) : Bil3 :=
  (S ^ 2)⁻¹ • (g (F x)).bilinearComp (fderiv ℝ F x) (fderiv ℝ F x)

theorem scaledPullback_apply (g : E3 → Bil3) (S : ℝ) (F : E3 → E3) (x v w : E3) :
    scaledPullback g S F x v w =
      (S ^ 2)⁻¹ * g (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  simp [scaledPullback]

theorem metricIdentity_of_composition (g : E3 → Bil3) (S : ℝ)
    {F G t : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G ∘ t)
    (hG : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (t y))
    (ht : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ t y) :
    MetricIdentity (scaledPullback g S F) (scaledPullback g (2*S) G ∘ t)
      ((2:ℝ) • t) x := by
  filter_upwards [h.eventuallyEq_nhds, hG, ht] with y he hGy hty
  intro v w
  have he' := he.eq_of_nhds
  rw [Function.comp_apply, scaledPullback_apply, scaledPullback_apply,
    he', he.fderiv_eq, fderiv_comp y hGy hty, fderiv_const_smul hty]
  simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_smul, smul_eq_mul]
  rw [mul_pow, mul_inv_rev]
  ring

/-- Local smoothness and first-order metric estimates on the model shell.
There are no assumptions about transition maps. -/
structure SmoothAnnulus (g : E3 → Bil3) (S ε : ℝ) (e : ShellChart) : Prop where
  forward : ∀ u ∈ e.F.source, ContDiffAt ℝ ∞ e.F u
  inverse : ∀ x ∈ e.F.target, ContDiffAt ℝ ∞ e.F.symm x
  near : ∀ u, 1 / 8 < ‖u‖ → ‖u‖ < 16 → MetricNear (scaledPullback g S e.F) ε u

namespace ShellChain

variable (A : ShellChain)

/-- The transition in coordinates of the larger scale. -/
def nextCoord (j : ℕ) : E3 → E3 := (A.e (j+1)).F.symm ∘ (A.e j).F

/-- The transition measured in the initial units. -/
def T (j : ℕ) : E3 → E3 := (2 : ℝ) • A.nextCoord j

/-- Both charts are defined throughout the shell on which derivatives are
compared. This statement includes the connecting chords used below. -/
theorem transfer_model (j : ℕ) {u : E3} (hl : 7 / 10 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    u ∈ (A.e j).F.source ∧ (A.e j).F u ∈ (A.e (j+1)).F.target ∧
      ‖A.nextCoord j u‖ ∈ Ioo (1/4 : ℝ) 4 := by
  have hs := (A.e j).source u (by linarith) (by linarith)
  have hrad := (A.radial_at j _ ((A.e j).F.map_source hs)).trans (A.small j)
  rw [(A.e j).F.left_inv hs] at hrad
  have hlow : 3 / 10 * A.S (j + 1) ≤ A.r ((A.e j).F u) := by
    rw [A.S_succ, ← mul_assoc, ← le_div_iff₀ (A.S_pos _)]
    linarith [(abs_le.mp hrad).2]
  have hx : (A.e j).F u ∈ (A.e j).closedCore := ⟨u, ⟨by linarith,by linarith⟩,rfl⟩
  exact ⟨hs, ((A.e (j+1)).mem_core).mp (A.next_core hx hlow)⟩

theorem norm_T (j : ℕ) {u : E3} (hl : 7 / 10 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    |‖A.T j u‖ - ‖u‖| ≤ A.ε j + 2 * A.ε (j+1) := by
  obtain ⟨hu',hx,_⟩ := A.transfer_model j hl hu
  have h1 := A.radial_at j _ ((A.e j).F.map_source hu')
  rw [(A.e j).F.left_inv hu'] at h1
  have h2 := A.radial_at (j+1) _ hx
  rw [A.S_succ, div_mul_eq_div_div_swap] at h2
  change |‖(2:ℝ) • ((A.e (j+1)).F.symm ((A.e j).F u))‖ - ‖u‖| ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- Smooth annuli with a first derivative error tending to zero. -/
structure Smooth (g : E3 → Bil3) (σ : ℕ → ℝ) : Prop where
  charts : ∀ j, SmoothAnnulus g (A.S j) (σ j) (A.e j)
  limit : Tendsto σ atTop (𝓝 0)

namespace Smooth

variable {A} {g : E3 → Bil3} {σ : ℕ → ℝ} (h : A.Smooth g σ)
include h

theorem nonneg (j : ℕ) : 0 ≤ σ j := by
  let u : E3 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  exact ((h.charts j).near u (by linarith) (by linarith)).nonneg

theorem around (j : ℕ) {u : E3} (hl : 7 / 10 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ (A.nextCoord j) y ∧
      ContDiffAt ℝ ∞ (A.e (j+1)).F (A.nextCoord j y) ∧
      (A.e j).F y = (A.e (j+1)).F (A.nextCoord j y) := by
  obtain ⟨hs,hx,_⟩ := A.transfer_model j hl hu
  have h₁ := (A.e j).F.open_source.mem_nhds hs
  have h₂ := ((h.charts j).forward u hs).continuousAt
    ((A.e (j+1)).F.open_target.mem_nhds hx)
  filter_upwards [h₁,h₂] with y hy hy'
  exact ⟨((h.charts (j+1)).inverse _ hy').comp y ((h.charts j).forward y hy),
    (h.charts (j+1)).forward _ ((A.e (j+1)).F.map_target hy'),
    ((A.e (j+1)).F.right_inv hy').symm⟩

theorem smooth_T (j : ℕ) {u : E3} (hl : 7 / 10 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    ContDiffAt ℝ ∞ (A.T j) u :=
  ((h.around j hl hu).self_of_nhds.1).const_smul (2:ℝ)

theorem identity (j : ℕ) {u : E3} (hl : 7 / 10 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    MetricIdentity (scaledPullback g (A.S j) (A.e j).F)
      (scaledPullback g (A.S (j+1)) (A.e (j+1)).F ∘ A.nextCoord j) (A.T j) u := by
  have hr := h.around j hl hu
  rw [A.S_succ]
  exact metricIdentity_of_composition _ _ (t := A.nextCoord j)
    (hr.mono fun _ h' => h'.2.2) (hr.mono fun _ h' => h'.2.1.differentiableAt (by simp))
    (hr.mono fun _ h' => h'.1.differentiableAt (by simp))

theorem near_metrics (j : ℕ) {u : E3} (hl : 7 / 10 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    MetricNear (scaledPullback g (A.S j) (A.e j).F) (σ j) u ∧
    MetricNear (scaledPullback g (A.S (j+1)) (A.e (j+1)).F ∘ A.nextCoord j) (σ (j+1)) u := by
  have h₁ := (h.charts j).near u (by linarith) (by linarith)
  obtain ⟨hl',hu'⟩ := (A.transfer_model j hl hu).2.2
  have h₂ := (h.charts (j+1)).near (A.nextCoord j u) (by linarith) (by linarith)
  have ht := (h.around j hl hu).self_of_nhds.1.differentiableAt (by simp)
  have hd := (h.identity j hl hu).opNorm_of_quad h₁.toQuadNear h₂.toQuadNear
  rw [T, fderiv_const_smul ht, norm_smul, Real.norm_of_nonneg (by norm_num)] at hd
  exact ⟨h₁, h₂.comp ht (by linarith)⟩

theorem first (j : ℕ) {u : E3} (hl : 7 / 10 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) (v : E3) :
    |‖fderiv ℝ (A.T j) u v‖ ^ 2 - ‖v‖ ^ 2| ≤ (σ j + 4 * σ (j+1)) * ‖v‖ ^ 2 := by
  obtain ⟨h₁,h₂⟩ := h.near_metrics j hl hu
  exact (h.identity j hl hu).linear h₁ h₂ v

theorem second (j : ℕ) {u : E3} (hl : 7 / 10 ≤ ‖u‖) (hu : ‖u‖ ≤ 3) :
    ‖fderiv ℝ (fderiv ℝ (A.T j)) u‖ ≤ 6 * (σ j + 4 * σ (j+1)) := by
  obtain ⟨h₁,h₂⟩ := h.near_metrics j hl hu
  exact (h.identity j hl hu).second h₁ h₂ ((h.smooth_T j hl hu).of_le (by simp))

theorem error_tendsto : Tendsto (fun j => σ j + 4 * σ (j+1)) atTop (𝓝 0) := by
  have hshift := h.limit.comp (tendsto_add_atTop_nat 1)
  convert h.limit.add (hshift.const_mul 4) using 1
  · rfl
  · simp


end Smooth

end ShellChain

end StationaryEnds.RiemannianAppendix
