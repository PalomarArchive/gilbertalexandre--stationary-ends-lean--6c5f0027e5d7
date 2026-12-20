module

public import StationaryEnds.Completion.ComparisonSegments

/-!
# The endpoint derivative of the short geodesic action

Differentiation in an arbitrary direction of the endpoint pair gives
the first variation. Expressing this differential by endpoint velocities
recovers C² regularity of the action from the C¹ family of profiles.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison.LocalDistance

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open scoped ContDiff

set_option maxSynthPendingDepth 7

variable {V : Pair → VProfile} {p : Pair} {g : Point → Form}

def shift (V : Pair → VProfile) (p d : Pair) (t : ℝ) :=
  d.1 + integral (fderiv ℝ V p d) t

def rate (V : Pair → VProfile) (p d : Pair) (t : ℝ) :=
  clipped zero_le_one (fderiv ℝ V p d) t

theorem shift_deriv (V : Pair → VProfile) (p d : Pair) (t : ℝ) :
    HasDerivAt (shift V p d) (rate V p d t) t :=
  (integral_deriv _ _).const_add _

theorem shift_zero (V : Pair → VProfile) (p d : Pair) : shift V p d 0 = d.1 := by
  simp [shift,integral]

theorem Segment.smooth_velocity (h : Segment g V p) (t : ℝ) :
    ContDiffAt ℝ 1 (fun z => speed V z t) p :=
  (atTime (projIcc 0 1 zero_le_one t)).contDiff.contDiffAt.comp p h.smooth

theorem Segment.action_c1 (h : Segment g V p) : ContDiffAt ℝ 1 (action g V) p := by
  have hg : ContDiffAt ℝ 1 (fun z : Pair => g z.1) p :=
    (h.regLeft.smooth.of_le (by norm_num)).comp p contDiffAt_fst
  exact (hg.clm_apply (h.smooth_velocity 0)).clm_apply (h.smooth_velocity 0)

def line (p d : Pair) (r : ℝ) := p + r • d

@[simp] theorem line_zero (p d : Pair) : line p d 0 = p := by simp [line]

theorem line_deriv (p d : Pair) : HasDerivAt (line p d) d 0 := by
  simpa only [line,one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p

theorem along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Pair → E} (h : DifferentiableAt ℝ W p) (d : Pair) :
    HasDerivAt (fun r => W (line p d r)) (fderiv ℝ W p d) 0 := by
  have hd : DifferentiableAt ℝ W (line p d 0) := by simpa using h
  simpa only [line_zero,Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt 0 (line_deriv p d)

theorem Segment.line_velocity (h : Segment g V p) (d : Pair) (t : ℝ) :
    HasDerivAt (fun r => speed V (line p d r) t) (rate V p d t) 0 :=
  (atTime (projIcc 0 1 zero_le_one t)).hasFDerivAt.comp_hasDerivAt 0
    (along (h.smooth.differentiableAt (by simp)) d)

theorem Segment.line_path (h : Segment g V p) (d : Pair) (t : ℝ) (ht : t ∈ Time) :
    HasDerivAt (fun r => path V (line p d r) t) (shift V p d t) 0 :=
  ((ContinuousLinearMap.fst ℝ Point Point).hasFDerivAt.comp_hasDerivAt 0
    (line_deriv p d)).add
    (((atTime ⟨t,ht⟩).comp J).hasFDerivAt.comp_hasDerivAt 0
      (along (h.smooth.differentiableAt (by simp)) d))

theorem along_line (h : ∀ᶠ z in 𝓝 p, Segment g V z) (d : Pair) :
    ∀ᶠ r in 𝓝 (0 : ℝ), Segment g V (line p d r) :=
  (line_deriv p d).continuousAt.eventually (by simpa using h)

theorem shift_one (h : ∀ᶠ z in 𝓝 p, Segment g V z) (d : Pair) :
    shift V p d 1 = d.2 := by
  have H := h.self_of_nhds.line_path d 1 (right_mem_Icc.mpr zero_le_one)
  have hd : HasDerivAt (fun r => path V (line p d r) 1) d.2 0 :=
    ((ContinuousLinearMap.snd ℝ Point Point).hasFDerivAt.comp_hasDerivAt 0
      (line_deriv p d)).congr_of_eventuallyEq ((along_line h d).mono fun _ e => e.finish)
  exact H.unique hd

set_option maxHeartbeats 600000 in
theorem action_variation (h : ∀ᶠ z in 𝓝 p, Segment g V z) (d : Pair)
    (t : ℝ) (ht : t ∈ Time) :
    fderiv ℝ (action g V) p d =
      fderiv ℝ g (path V p t) (shift V p d t) (speed V p t) (speed V p t) +
      2 * g (path V p t) (speed V p t) (rate V p d t) := by
  have hs := h.self_of_nhds
  have hr := hs.regular t ht
  have hd : DifferentiableAt ℝ g (path V (line p d 0) t) := by
    rw [line_zero]
    exact hr.smooth.differentiableAt (by norm_num)
  have hv := hs.line_velocity d t
  have he := ((hd.hasFDerivAt.comp_hasDerivAt 0 (hs.line_path d t ht)).clm_apply hv).clm_apply hv
  have hA := along (hs.action_c1.differentiableAt (by simp)) d
  have hB : HasDerivAt (fun r => g (path V (line p d r) t)
      (speed V (line p d r) t) (speed V (line p d r) t)) (fderiv ℝ (action g V) p d) 0 :=
    hA.congr_of_eventuallyEq ((along_line h d).mono fun _ e => e.energy t ht)
  have hh := hB.unique he
  simp only [Function.comp_apply,line_zero,add_apply] at hh
  rw [hh,hr.symm (rate V p d t)]
  ring

def boundary (g : Point → Form) (V : Pair → VProfile) (p : Pair) : Pair →L[ℝ] ℝ :=
  (2:ℝ) • ((g p.2 (speed V p 1)).comp (ContinuousLinearMap.snd ℝ Point Point) -
    (g p.1 (speed V p 0)).comp (ContinuousLinearMap.fst ℝ Point Point))

theorem boundary_apply (g : Point → Form) (V : Pair → VProfile) (p d : Pair) :
    boundary g V p d =
      2 * (g p.2 (speed V p 1) d.2 - g p.1 (speed V p 0) d.1) := rfl

theorem action_deriv (h : ∀ᶠ z in 𝓝 p, Segment g V z) :
    HasFDerivAt (action g V) (boundary g V p) p := by
  have hs := h.self_of_nhds
  suffices fderiv ℝ (action g V) p = boundary g V p from
    this ▸ (hs.action_c1.differentiableAt (by simp)).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro d
  let E := fderiv ℝ (action g V) p d
  let A := fun t => g (path V p t) (speed V p t) (shift V p d t)
  have ht (t : ℝ) (ht : t ∈ Time) : HasDerivWithinAt (fun r => 2 * A r - r * E) 0 Time t := by
    have h₁ := hs.pair_deriv ht (shift_deriv V p d t).hasDerivWithinAt
    have h₂ := ((hasDerivAt_id' t).mul_const E).hasDerivWithinAt (s := Time)
    refine ((h₁.const_mul 2).sub h₂).congr_deriv ?_
    dsimp only [E]
    rw [action_variation h d t ht]
    ring
  have he := constant_time ht (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simp only [A,hs.finish,path_start,shift_one h,shift_zero,E,one_mul,zero_mul,sub_zero] at he
  rw [boundary_apply]
  linarith

theorem Segment.boundary_c1 (h : Segment g V p) :
    ContDiffAt ℝ 1 (boundary g V) p := by
  have hl : ContDiffAt ℝ 1 (fun z : Pair => g z.1) p :=
    (h.regLeft.smooth.of_le (by norm_num)).comp p contDiffAt_fst
  have hr : ContDiffAt ℝ 1 (fun z : Pair => g z.2) p :=
    (h.regRight.smooth.of_le (by norm_num)).comp p contDiffAt_snd
  exact ((((hr.clm_apply (h.smooth_velocity 1)).clm_comp contDiffAt_const).sub
    ((hl.clm_apply (h.smooth_velocity 0)).clm_comp contDiffAt_const)).const_smul (2:ℝ))

theorem action_c2 (h : ∀ᶠ z in 𝓝 p, Segment g V z) :
    ContDiffAt ℝ 2 (action g V) p := by
  rw [show (2:WithTop ℕ∞) = 1 + 1 by norm_num]
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨boundary g V,⟨_,h.eventually_nhds,fun _ hz => action_deriv hz⟩,
      h.self_of_nhds.boundary_c1⟩

end StationaryEnds.Comparison.LocalDistance
