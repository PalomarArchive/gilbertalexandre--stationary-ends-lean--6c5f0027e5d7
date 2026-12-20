module

public import StationaryEnds.RiemannianAppendix.BlowdownJets
public import StationaryEnds.RiemannianAppendix.BlowdownDirections

/-!
# Constructing the smooth shell from a convergent map

The inverse function theorem applies to the forward maps because
the pulled-back metrics are uniformly positive. A single injectivity
argument then gives smooth inverse charts on the full annulus.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

/-- Work on a slight enlargement of the closed model annulus. -/
def radii : Set ℝ := Ioo (1/9 : ℝ) 17

def shell : Set E3 := {u | ‖u‖ ∈ radii}

lemma radii_subset : radii ⊆ band := Ioo_subset_Ioo (by norm_num) (by norm_num)

lemma shell_subset : shell ⊆ model := fun _ hx => radii_subset hx

lemma shell_closed_core {u : E3} (h : ‖u‖ ∈ Icc (1/8 : ℝ) 16) : u ∈ shell :=
  ⟨lt_of_lt_of_le (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num)⟩

lemma shell_open : IsOpen shell := isOpen_Ioo.preimage continuous_norm

variable {F : E3 → E3} {S : ℝ} {g : E3 → Bil3}

lemma regular_of_close {u : E3} (hs : ContDiffAt ℝ ∞ F u)
    (hb : ‖scaledPullback g S F u - flatMetric‖ ≤ 1 / 1000) : RegularAt F u := by
  refine ⟨hs,?_⟩
  intro v w he
  have hw : fderiv ℝ F u (v-w) = 0 := by rw [map_sub,he,sub_self]
  have h := (abs_le.mp (quad_estimate hb (v-w))).1
  rw [scaledPullback_apply,hw,map_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v-w‖,norm_nonneg (v-w)]))

theorem shell_chart (hinj : InjOn F shell) (hreg : ∀ u ∈ shell, RegularAt F u) :
    ∃ e : ShellChart, ⇑e.F = F ∧ e.F.source = shell ∧ e.F.target = F '' shell ∧
      (∀ u ∈ e.F.source, ContDiffAt ℝ ∞ e.F u) ∧
      (∀ y ∈ e.F.target, ContDiffAt ℝ ∞ e.F.symm y) := by
  let Y := F '' shell
  have hb : BijOn F shell Y := hinj.bijOn_image
  have ho : IsOpen Y := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    exact (hreg x hx).image_mem (shell_open.mem_nhds hx)
  have hc : ContinuousOn F shell := fun x hx => (hreg x hx).1.continuousAt.continuousWithinAt
  have hi : ContinuousOn (Function.invFunOn F shell) Y := by
    rintro _ ⟨x,hx,rfl⟩
    apply ContinuousAt.continuousWithinAt
    intro U hU
    rw [hb.invOn_invFunOn.1 hx] at hU
    change Function.invFunOn F shell ⁻¹' U ∈ 𝓝 (F x)
    filter_upwards [(hreg x hx).image_mem (inter_mem (shell_open.mem_nhds hx) hU)] with z hz
    obtain ⟨w,⟨hw,hw'⟩,rfl⟩ := hz
    rw [mem_preimage,hb.invOn_invFunOn.1 hw]
    exact hw'
  let e : OpenPartialHomeomorph E3 E3 :=
    { toPartialEquiv := hb.toPartialEquiv F shell Y
      open_source := shell_open
      open_target := ho
      continuousOn_toFun := hc
      continuousOn_invFun := hi }
  refine ⟨⟨e,fun _ hl hu => shell_closed_core ⟨hl.le,hu.le⟩⟩,rfl,rfl,rfl,
    fun u hu => (hreg u hu).1,?_⟩
  intro y hy
  have hr := hreg (e.symm y) (e.map_target hy)
  obtain ⟨L,hL⟩ := hr.isomorphism
  exact e.contDiffAt_symm hy hL hr.1

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {Φ : E3 ≃ₜ X}

theorem Physical.near (h : Physical μ Φ g) {k : ℕ} {u : E3} (hs : ContDiffAt ℝ ∞ F u)
    (hb : ∀ j ≤ max 1 k, ‖iteratedFDeriv ℝ j (scaledPullback g S F - fun _ => flatMetric) u‖
      ≤ chartError k) : MetricNear (scaledPullback g S F) (chartError k) u := by
  have hd := (smooth_pullback (S := S) h.smooth hs).differentiableAt (by simp)
  have h₀ := hb 0 (Nat.zero_le _)
  have h₁ := hb 1 (le_max_left _ _)
  rw [norm_iteratedFDeriv_zero,Pi.sub_apply] at h₀
  rw [norm_iteratedFDeriv_one,fderiv_sub hd (differentiableAt_const _),
    fderiv_const_apply,sub_zero] at h₁
  refine ⟨⟨by unfold chartError; positivity,(chartError_le k).trans (by norm_num),
    ?_,quad_estimate h₀⟩,hd,h₁⟩
  intro v w
  rw [scaledPullback_apply,scaledPullback_apply,h.symm]

theorem Physical.chart (h : Physical μ Φ g) {k : ℕ} {o : X} {p : E3}
    (hS : 0 < S) (hinj : InjOn F shell) (hp : p ∈ F '' shell)
    (hs : ∀ u ∈ shell, ContDiffAt ℝ ∞ F u)
    (hr : ∀ u ∈ shell, |‖u‖ - dist (Φ (F u)) o / S| ≤ chartError k)
    (hd : ∀ u ∈ shell, 9/10 ≤ density (scaledPullback g S F u))
    (hb : ∀ j ≤ max 1 k, ∀ u ∈ shell,
      ‖iteratedFDeriv ℝ j (scaledPullback g S F - fun _ => flatMetric) u‖ ≤ chartError k) :
    ∃ e : ShellChart, p ∈ e.F.target ∧ RescaledShell μ Φ o S (chartError k) e ∧
      Jets g k S e ∧ e.F.source = shell := by
  have hclose (u : E3) (hu : u ∈ shell) :
      ‖scaledPullback g S F u - flatMetric‖ ≤ 1/1000 := by
    have ha := hb 0 (Nat.zero_le _) u hu
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply] at ha
    exact ha.trans (chartError_le _)
  obtain ⟨e,rfl,hsrc,htrg,hf,hi⟩ := shell_chart hinj
    (fun u hu => regular_of_close (hs u hu) (hclose u hu))
  refine ⟨e,by rwa [htrg],?_,⟨⟨hf,hi,?_⟩,?_⟩,hsrc⟩
  · refine h.rescaled o hS e hf ?_
      (fun u hu => (smooth_pullback h.smooth (hf u hu)).continuousAt.continuousWithinAt)
      (by rwa [hsrc]) (by rwa [hsrc])
    intro y hy
    have hx := e.F.map_target hy
    rw [hsrc] at hx
    simpa only [Function.comp_apply,e.F.right_inv hy] using hr _ hx
  · intro u hl hu
    have hx := e.source u hl hu
    rw [hsrc] at hx
    exact h.near (hs u hx) (fun j hj => hb j hj _ hx)
  · intro j hj u hu
    exact hb _ (hj.trans (le_max_right _ _)) _ (shell_closed_core hu)

end StationaryEnds.RiemannianAppendix.Blowdown
