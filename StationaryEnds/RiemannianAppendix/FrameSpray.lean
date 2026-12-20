module

public import StationaryEnds.RiemannianAppendix.SmoothExponential
public import StationaryEnds.RiemannianAppendix.ParallelFrame

/-!
# Smooth simultaneous transport of frames

We add parallel transport to the geodesic spray. The augmented system
inherits the geodesic bound on positions and velocities. Conservation
of the length of each transported column supplies the additional
operator bound on frames, uniformly for nearby initial points.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.MetricConnection

open Set Filter Topology MeasureTheory Metric Blowdown Evolutions
open scoped ContDiff RealInnerProductSpace

variable {g : E3 → Bil3} (C : MetricConnection g)

abbrev FrameSpace := (E3 × E3) × Frame

def frameSpray (p : FrameSpace) : FrameSpace :=
  (C.spray p.1, -((C.Γ p.1.1 p.1.2).comp p.2))

theorem frameSpray_smooth : ContDiff ℝ ∞ C.frameSpray :=
  (C.spray_smooth.comp contDiff_fst).prodMk
    ((((C.smoothΓ.comp contDiff_fst.fst).clm_apply contDiff_fst.snd).clm_comp
      contDiff_snd).neg)

theorem frameSpray_base {T : ℝ} {Y : ℝ → FrameSpace}
    (h : ∀ t ∈ Icc 0 T, HasDerivAt Y (C.frameSpray (Y t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => (Y s).1) (C.spray (Y t).1) t :=
  (ContinuousLinearMap.fst ℝ (E3 × E3) Frame).hasFDerivAt.comp_hasDerivAt t (h t ht)

theorem frameSpray_column {T : ℝ} {Y : ℝ → FrameSpace}
    (h : ∀ t ∈ Icc 0 T, HasDerivAt Y (C.frameSpray (Y t)) t) (v : E3) :
    C.Parallel (fun t => (Y t).1.1) (fun t => (Y t).1.2) T (fun t => (Y t).2 v) := by
  intro t ht
  have hd : HasDerivAt (fun s => (Y s).2) (C.frameSpray (Y t)).2 t :=
    (ContinuousLinearMap.snd ℝ (E3 × E3) Frame).hasFDerivAt.comp_hasDerivAt t (h t ht)
  simpa [frameSpray] using hd.clm_apply (hasDerivAt_const t v)


variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {Φ : E3 ≃ₜ X}
  [ProperSpace X]

theorem frameSpray_bounds (h : Physical μ Φ g) {T : ℝ} (hT : 0 ≤ T) :
    LocalBounds C.frameSpray T := by
  intro p
  obtain ⟨A,hA,R,_,hr⟩ := C.spray_local_bounds h hT p.1
  obtain ⟨M,hM,hm⟩ := C.velocity_bound (isCompact_closedBall (0 : E3) R)
  have hp := isCompact_closedBall p 1
  obtain ⟨B,hB⟩ := hp.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  obtain ⟨L,hL⟩ := (hp.prod (isCompact_closedBall (0 : E3) 1)).exists_bound_of_continuousOn
    (f := fun z => normAt g (z.1.1.1, z.1.2 z.2)) (C.continuous_normAt.comp
      (continuous_fst.fst.fst.prodMk (continuous_fst.snd.clm_apply continuous_snd))).continuousOn
  refine ⟨closedBall p 1 ∩ Prod.fst ⁻¹' A, inter_mem (closedBall_mem_nhds _ one_pos)
    (continuousAt_fst.preimage_mem_nhds hA), max B (max R (M * max L 0)) + 1, ?_, ?_⟩
  · exact fun v hv => ((hB _ hv.1).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  intro v hv t ht Y hy hd
  have hb : ‖(Y t).1‖ < R :=
    hr v.1 hv.2 t ht (fun s => (Y s).1) (congrArg Prod.fst hy) (C.frameSpray_base hd)
  have hx : (Y t).1.1 ∈ closedBall (0 : E3) R := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_fst_le _).trans hb.le
  have hw : ‖(Y t).2‖ ≤ M * max L 0 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro w hw
    have hw' : w ∈ closedBall (0 : E3) 1 := by simp [hw]
    have hh : normAt g ((Y t).1.1, (Y t).2 w) = normAt g (v.1.1,v.2 w) := by
      rw [←hy]
      have hc := C.frameSpray_column hd w
      exact congrArg Real.sqrt
        (hc.pairing hc (C.geodesic_of_spray (C.frameSpray_base hd)) (right_mem_Icc.mpr ht.1))
    apply (hm _ hx _).trans
    rw [hh]
    exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans (hL (v,w) ⟨hv.1,hw'⟩)).trans
      (le_max_left _ _)) hM
  rw [Prod.norm_def]
  exact ((max_le_max hb.le hw).trans (le_max_right _ _)).trans_lt (lt_add_one _)

private theorem finite_complete (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem smooth_frames (h : Physical μ Φ g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ Y : FrameSpace → ℝ → FrameSpace, (∀ v, Y v 0 = v) ∧
      (∀ v t, t ∈ Icc 0 T → HasDerivAt (Y v) (C.frameSpray (Y v t)) t) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun v => Y v t) := by
  have : CompleteSpace FrameSpace := finite_complete FrameSpace
  exact smooth_solution_of_local_bounds hT C.frameSpray_smooth (C.frameSpray_bounds h hT)

end StationaryEnds.RiemannianAppendix.MetricConnection
