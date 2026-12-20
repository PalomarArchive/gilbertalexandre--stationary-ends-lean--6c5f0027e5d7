module

public import StationaryEnds.RiemannianAppendix.GeodesicExponential
public import StationaryEnds.RiemannianAppendix.CompactEvolution

/-!
# Parallel orthonormal frames on compact geodesic segments

Solve the linear transport equation on the whole segment. Its initial
radial axis is chosen by a reflection. Metric compatibility preserves
orthonormality and identifies that axis with the geodesic velocity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)

abbrev Frame := E3 →L[ℝ] E3

theorem initial_axes {u : E3} (hu : ‖u‖ = 1) :
    ∃ U : Frame, OrthonormalAt flatMetric U ∧ U (axes 0) = u := by
  let Q := (Submodule.span ℝ {axes 0 - u})ᗮ.reflection
  refine ⟨Q.toContinuousLinearEquiv.toContinuousLinearMap,?_,?_⟩
  · refine ContinuousLinearMap.ext (fun v => ContinuousLinearMap.ext (fun w => ?_))
    exact Q.inner_map_map v w
  · have he : ‖axes 0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one _
    exact Submodule.reflection_sub (he.trans hu.symm)

theorem frame_pairing {G : Bil3} {W : Frame} (h : OrthonormalAt G W) (v w : E3) :
    G (W v) (W w) = ⟪v,w⟫ :=
  congrArg (fun B : Bil3 => B v w) h

theorem frame_onto {G : Bil3} {W : Frame} (h : OrthonormalAt G W) : Function.Surjective W := by
  apply (LinearMap.injective_iff_surjective (f := W.toLinearMap)).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hh := frame_pairing h v v
  change W v = 0 at hv
  rw [hv,map_zero,real_inner_self_eq_norm_sq] at hh
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

/-- A vector field with zero covariant derivative on an interval. -/
def Parallel (q u : ℝ → E3) (T : ℝ) (v : ℝ → E3) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt v (-(C.Γ (q t) (u t) (v t))) t

variable {C} {T : ℝ} {q u v w : ℝ → E3}

theorem Parallel.sub (hv : C.Parallel q u T v) (hw : C.Parallel q u T w) :
    C.Parallel q u T (v-w) := by
  intro t ht
  refine ((hv t ht).sub (hw t ht)).congr_deriv ?_
  simp [map_sub]
  abel

theorem Parallel.pairing (hv : C.Parallel q u T v) (hw : C.Parallel q u T w)
    (hq : C.Geodesic 0 T q u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    g (q t) (v t) (w t) = g (q 0) (v 0) (w 0) := by
  rcases lt_or_eq_of_le ht.1 with h | h
  · have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt (fun s => g (q s) (v s) (w s)) 0 s := by
      simpa using C.product_rule (hq.tangent _ hs) (hv _ hs) (hw _ hs)
    exact (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (f := fun s => g (q s) (v s) (w s))
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [((hd s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_Icc (h.trans_le ht.2) s hs)]
        simp) ht ⟨le_rfl,ht.1.trans ht.2⟩
  · rw [←h]

theorem Parallel.uniq (hv : C.Parallel q u T v) (hw : C.Parallel q u T w)
    (hq : C.Geodesic 0 T q u) (he : v 0 = w 0) : EqOn v w (Icc 0 T) := by
  intro t ht
  have hd := hv.sub hw
  have h := hd.pairing hd hq ht
  simp only [Pi.sub_apply,he,sub_self,map_zero] at h
  exact sub_eq_zero.mp (by
    by_contra hn
    exact (C.pos _ _ hn).ne' h)

structure ParallelFrame (C : MetricConnection g) (q u : ℝ → E3) (T : ℝ) (W : ℝ → Frame) :
    Prop where
  equation : ∀ t ∈ Icc 0 T, HasDerivAt W (-((C.Γ (q t) (u t)).comp (W t))) t
  ortho : ∀ t ∈ Icc 0 T, OrthonormalAt (g (q t)) (W t)
  axis : ∀ t ∈ Icc 0 T, W t (axes 0) = u t

variable {W : ℝ → Frame}

theorem ParallelFrame.column (h : C.ParallelFrame q u T W) (v : E3) :
    C.Parallel q u T (fun t => W t v) := by
  intro t ht
  simpa using (h.equation t ht).clm_apply (hasDerivAt_const t v)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem Geodesic.parallel_frame (h : C.Geodesic 0 T q u) (ht : 0 ≤ T)
    (hq : Continuous q) (hu : Continuous u)
    {B : Frame} (hB : OrthonormalAt (g (q 0)) B) (hb : B (axes 0) = u 0) :
    ∃ W : ℝ → Frame, W 0 = B ∧ C.ParallelFrame q u T W := by
  let A t := C.Γ (q t) (u t)
  let F (t : ℝ) (D : Frame) := -((A t).comp D)
  have ha : Continuous A := (C.smoothΓ.continuous.comp hq).clm_apply hu
  have hf : Continuous (Function.uncurry F) :=
    ((ha.comp continuous_fst).clm_comp continuous_snd).neg
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.continuousOn (s := Icc 0 T))
  have hk := (norm_nonneg _).trans (hK 0 ⟨le_rfl,ht⟩)
  have hlip (t : ℝ) (ht : t ∈ Icc 0 T) (U V : Frame) :
      ‖F t U - F t V‖ ≤ K * ‖U-V‖ := by
    have he : F t U - F t V = -((A t).comp (U - V)) := by
      ext v
      simp [F]
      abel
    rw [he,norm_neg]
    exact ((A t).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
  obtain ⟨W,h0,hw⟩ := Evolutions.exists_solution ht K B F hf hk hlip
  have hp (v : E3) : C.Parallel q u T (fun t => W t v) := by
    intro t ht
    simpa [F,A] using (hw t ht).clm_apply (hasDerivAt_const t v)
  refine ⟨W,h0,hw,?_,?_⟩
  · intro t ht
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    exact ((hp v).pairing (hp w) h ht).trans
      (frame_pairing (show OrthonormalAt (g (q 0)) (W 0) by rwa [h0]) v w)
  · exact fun _ ht => (hp (axes 0)).uniq h.motion h (by rw [h0,hb]) ht

end MetricConnection
end StationaryEnds.RiemannianAppendix
