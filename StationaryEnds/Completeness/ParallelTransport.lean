module

public import StationaryEnds.RiemannianAppendix.GeodesicComparison
public import StationaryEnds.RiemannianAppendix.TangentFrame

/-!
# Parallel normal fields on a finite segment

The geodesic may fail to extend through its limiting endpoint. Extend
only the continuous coefficient of the transport equation off the
closed segment, and recover orthogonality by metric compatibility.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.Completeness

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace

open RiemannianAppendix RiemannianAppendix.Blowdown RiemannianAppendix.MetricConnection

variable {g : E3 → Bil3} {C : MetricConnection g} {a b T : ℝ} {q u : ℝ → E3}

lemma tangent_basis {x v : E3} (C : MetricConnection g) (hv : g x v v = 1) :
    ∃ B : Frame, OrthonormalAt (g x) B ∧ B (axes 0) = v := by
  obtain ⟨W,hW⟩ := C.exists_orthonormal x
  obtain ⟨w,rfl⟩ := frame_onto hW v
  rw [frame_pairing hW,real_inner_self_eq_norm_sq] at hv
  obtain ⟨U,hU,he⟩ := initial_axes (show ‖w‖ = 1 by nlinarith [norm_nonneg w])
  refine ⟨W.comp U,?_,by simp [he]⟩
  exact ContinuousLinearMap.ext fun d => ContinuousLinearMap.ext fun e =>
    (frame_pairing hW (U d) (U e)).trans (frame_pairing hU d e)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
lemma transport_exists (h : C.Geodesic 0 T q u) (ht : 0 ≤ T) {B : Frame}
    (hB : OrthonormalAt (g (q 0)) B) :
    ∃ W : ℝ → Frame, W 0 = B ∧
      (∀ t ∈ Icc 0 T, HasDerivAt W (-((C.Γ (q t) (u t)).comp (W t))) t) ∧
      ∀ t ∈ Icc 0 T, OrthonormalAt (g (q t)) (W t) := by
  let K₀ t := C.Γ (q t) (u t)
  have hq : ContinuousOn q (Icc 0 T) := fun t h' =>
    (h.tangent t h').continuousAt.continuousWithinAt
  have hc : ContinuousOn K₀ (Icc 0 T) :=
    (C.smoothΓ.continuous.comp_continuousOn hq).clm_apply h.admissible.2
  let A := Set.IccExtend ht (fun t => K₀ t)
  let F (t : ℝ) (D : Frame) := -((A t).comp D)
  have ha : Continuous A := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hc)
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
  have he (t : ℝ) (hx : t ∈ Icc 0 T) :
      HasDerivAt W (-((C.Γ (q t) (u t)).comp (W t))) t := by
    have hh := hw t hx
    unfold F A at hh
    rw [IccExtend_of_mem ht _ hx] at hh
    exact hh
  have hp (v : E3) : C.Parallel q u T (fun t => W t v) := by
    intro t hx
    simpa using (he t hx).clm_apply (hasDerivAt_const t v)
  refine ⟨W,h0,he,?_⟩
  intro t hx
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  exact ((hp v).pairing (hp w) h hx).trans
    (frame_pairing (show OrthonormalAt (g (q 0)) (W 0) by rwa [h0]) v w)

lemma parallel_zero (h : C.UnitArc 0 T q u) (ht : 0 ≤ T) :
    ∃ W : ℝ → Frame, C.ParallelFrame q u T W := by
  obtain ⟨B,hB,hb⟩ := tangent_basis C (h.unit 0 ⟨le_rfl,ht⟩)
  obtain ⟨W,h0,he,ho⟩ := transport_exists h.toGeodesic ht hB
  have hp : C.Parallel q u T (fun t => W t (axes 0)) := by
    intro t hx
    simpa using (he t hx).clm_apply (hasDerivAt_const t (axes 0))
  exact ⟨W,he,ho,fun _ hx => hp.uniq h.motion h.toGeodesic (by rw [h0,hb]) hx⟩

structure Along (C : MetricConnection g) (q u : ℝ → E3) (a b : ℝ) (W : ℝ → Frame) :
    Prop where
  column : ∀ i : Fin 3, ∀ t ∈ Icc a b,
    HasDerivAt (fun x => W x (axes i)) (-(C.Γ (q t) (u t) (W t (axes i)))) t
  ortho : ∀ t ∈ Icc a b, OrthonormalAt (g (q t)) (W t)
  axis : ∀ t ∈ Icc a b, W t (axes 0) = u t

theorem parallel_exists (h : C.UnitArc a b q u) (hab : a ≤ b) :
    ∃ W : ℝ → Frame, Along C q u a b W := by
  let Q := fun x => q (x+a)
  let U := fun x => u (x+a)
  have hi (t : ℝ) (ht : t ∈ Icc 0 (b-a)) : t+a ∈ Icc a b :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hj : C.UnitArc 0 (b-a) Q U := by
    refine ⟨⟨fun t ht => ?_,fun t ht => ?_⟩,fun t ht => h.unit _ (hi t ht)⟩
    · have hd := (h.tangent _ (hi t ht)).scomp t ((hasDerivAt_id' t).add_const a)
      rwa [one_smul] at hd
    have hd := (h.motion _ (hi t ht)).scomp t ((hasDerivAt_id' t).add_const a)
    rwa [one_smul] at hd
  obtain ⟨W,hW⟩ := parallel_zero hj (sub_nonneg.mpr hab)
  have hx (t : ℝ) (ht : t ∈ Icc a b) : t-a ∈ Icc 0 (b-a) :=
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  refine ⟨fun t => W (t-a),?_,?_,?_⟩
  · intro i t ht
    have hd := (hW.column (axes i) _ (hx t ht)).scomp t ((hasDerivAt_id' t).sub_const a)
    simpa only [Q,U,sub_add_cancel,one_smul,Function.comp_def] using hd
  · intro t ht
    simpa only [Q,sub_add_cancel] using hW.ortho _ (hx t ht)
  intro t ht
  simpa only [U,sub_add_cancel] using hW.axis _ (hx t ht)

end StationaryEnds.Completeness
