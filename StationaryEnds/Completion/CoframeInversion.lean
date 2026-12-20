module

public import StationaryEnds.Completion.CoframeOscillation

/-!
# Global inversion of the integrated exterior coframe

For each distant target, a contraction centered at the inverse of the
frozen linear map gives a preimage. Its ball contains every preimage in
the chosen tail. The inverse function theorem supplies smoothness.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



namespace ClosedCoframe

variable {Q : MetricField} {F : R3 → R3 →L[ℝ] R3} {Y : R3 → R3}
  {A : R3 →L[ℝ] R3} {r : ℝ} {x y : R3}

/-- Solve for the inverse using a fixed linear map on the annulus. -/
noncomputable def step (Y : R3 → R3) (A : R3 →L[ℝ] R3) (y x : R3) : R3 :=
  Ring.inverse A (y + (A x - Y x))

theorem fixed_iff (ha : Regular A) : step Y A y x = x ↔ Y x = y := by
  constructor
  · intro hx
    have he := congrArg A hx
    rw [step,ha.right] at he
    exact sub_eq_zero.mp (by rw [show Y x - y = A x - (y + (A x - Y x)) by abel,he,sub_self])
  · intro he
    rw [step,he,add_sub_cancel,ha.left]

theorem step_mem (ha : Regular A) (hx : Good Y F x) (hd : ‖F x - A‖ ≤ 1/64)
    (hu : ‖x‖ ≤ 4*‖y‖) : step Y A y x ∈ closedBall (Ring.inverse A y) (‖y‖/4) := by
  have h₀ := ((F x - A).le_opNorm x).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [sub_apply,norm_sub_rev] at h₀
  have h₁ := hx.small
  rw [norm_sub_rev] at h₁
  rw [mem_closedBall,dist_eq_norm,step,map_add,add_sub_cancel_left]
  refine (ha.inverse_bounds _).2.trans ?_
  linarith [norm_sub_le_norm_sub_add_norm_sub (A x) (F x x) (Y x)]

theorem step_control (ha : Regular A) (hx : Good Y F x) (hd : ‖F x - A‖ ≤ 1/64)
    (y : R3) :
    DifferentiableAt ℝ (step Y A y) x ∧ ‖fderiv ℝ (step Y A y) x‖ ≤ 1/2 := by
  have he : HasFDerivAt (step Y A y) ((Ring.inverse A).comp (A - F x)) x :=
    (Ring.inverse A).hasFDerivAt.comp x ((A.hasFDerivAt.sub hx.derivative).const_add y)
  refine ⟨he.differentiableAt,?_⟩
  rw [he.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_sub_rev A]
  exact (mul_le_mul ha.inverse_norm hd (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- The local contraction also bounds every possible preimage in the
exterior. This gives global inversion even if the coframe rotates slowly
with radius. -/
theorem unique_preimage (hr : 0 < r) (hg : ∀ x, r < ‖x‖ → Good Y F x)
    (hy : 4*r < ‖y‖) (ha : Regular A)
    (hd : ∀ x, ‖y‖/4 ≤ ‖x‖ → ‖x‖ ≤ 4*‖y‖ → ‖F x - A‖ ≤ 1/64) :
    ∃ x, r < ‖x‖ ∧ Y x = y ∧ ∀ z, r < ‖z‖ → Y z = y → z = x := by
  let B := closedBall (Ring.inverse A y) (‖y‖/4)
  have hb (x) (hx : x ∈ B) :
      r < ‖x‖ ∧ Good Y F x ∧ ‖F x - A‖ ≤ 1/64 ∧ ‖x‖ ≤ 4*‖y‖ := by
    unfold B at hx
    rw [mem_closedBall,dist_eq_norm] at hx
    have hl := norm_le_norm_sub_add (Ring.inverse A y) x
    rw [norm_sub_rev] at hl
    have hh := ha.inverse_bounds y
    have h₁ : ‖y‖/4 ≤ ‖x‖ := by linarith
    have h₂ : ‖x‖ ≤ 4*‖y‖ := by linarith [norm_le_norm_sub_add x (Ring.inverse A y)]
    exact ⟨by linarith,hg _ (by linarith),hd _ h₁ h₂,h₂⟩
  let T : B → B := fun x =>
    ⟨step Y A y x,step_mem ha (hb x x.2).2.1 (hb x x.2).2.2.1 (hb x x.2).2.2.2⟩
  have hs (x) (hx : x ∈ B) := step_control ha (hb x hx).2.1 (hb x hx).2.2.1 y
  have hT : ContractingWith (1/2) T := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    rw [Subtype.dist_eq,Subtype.dist_eq,show ((1/2 : NNReal) : ℝ) = 1/2 by norm_num,
      dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall (Ring.inverse A y) (‖y‖/4)).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => (hs v hv).1) (fun v hv => (hs v hv).2) z.2 x.2
  let : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  let : Nonempty B := ⟨⟨Ring.inverse A y,mem_closedBall_self (by positivity)⟩⟩
  let x := ContractingWith.fixedPoint T hT
  have hx : step Y A y x = x := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hT)
  refine ⟨x,(hb x x.2).1,(fixed_iff ha).mp hx,?_⟩
  intro z hz hz'
  have hz₁ := (hg z hz).bounds
  rw [hz'] at hz₁
  have hz₂ : step Y A y z = z := (fixed_iff ha).mpr hz'
  have hz₃ : z ∈ B := by
    have he := step_mem (y:=y) ha (hg z hz) (hd z (by linarith) (by linarith)) (by linarith)
    rwa [hz₂] at he
  have hfix : Function.IsFixedPt T ⟨z,hz₃⟩ := Subtype.ext hz₂
  exact congrArg Subtype.val (ContractingWith.fixedPoint_unique hT hfix)

structure Integration (F : R3 → R3 →L[ℝ] R3) (e : OpenPartialHomeomorph R3 R3) : Prop where
  source : ∀ᶠ x in infinity, x ∈ e.source
  target : ∀ᶠ y in infinity, y ∈ e.target
  good : ∀ x ∈ e.source, Good e F x
  smooth_inv : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y

theorem integrate (h : ClosedCoframe Q F) (hq : FlatChart Q) :
    ∃ e, Integration F e := by
  obtain ⟨Y,hy⟩ := h.primitive
  obtain ⟨r,hr,hg⟩ := ADM.eventually_iff.mp (h.good hq hy)
  obtain ⟨s,hs⟩ := eventually_atTop.mp
    (h.angular (show (0:ℝ) < 1/64 by norm_num))
  let L := max s (4*r)
  have hl : 4*r ≤ L := le_max_right _ _
  let S := {x : R3 | r < ‖x‖ ∧ L < ‖Y x‖}
  let T := {y : R3 | L < ‖y‖}
  have he (y : R3) : ∃ x, y ∈ T →
      r < ‖x‖ ∧ Y x = y ∧ ∀ z, r < ‖z‖ → Y z = y → z = x := by
    by_cases ht : y ∈ T
    · have hh : L < ‖y‖ := ht
      have ha := (hg (Orbit.axis ‖y‖) (by rw [Orbit.norm_axis (norm_nonneg _)];linarith)).regular
      obtain ⟨x,hx⟩ := unique_preimage hr hg (hl.trans_lt hh) ha
        (hs _ ((le_max_left _ _).trans hh.le))
      exact ⟨x,fun _ => hx⟩
    exact ⟨y,fun hy => (ht hy).elim⟩
  choose G hG using he
  have hS : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact inter_mem (continuous_norm.continuousAt.eventually (lt_mem_nhds hx.1))
      ((hg _ hx.1).smooth.continuousAt.norm.preimage_mem_nhds (Ioi_mem_nhds hx.2))
  have hT : IsOpen T := isOpen_lt continuous_const continuous_norm
  have hGT (y) (ht : y ∈ T) : G y ∈ S :=
    ⟨(hG _ ht).1,by rw [(hG _ ht).2.1]; exact ht⟩
  have hleft (x) (hx : x ∈ S) : G (Y x) = x :=
    ((hG _ hx.2).2.2 x hx.1 rfl).symm
  have him (y) (ht : y ∈ T) : ContDiffAt ℝ ∞ G y := by
    have hx := hGT _ ht
    have hg' := hg (G y) hx.1
    have hinj : Function.Injective (fderiv ℝ Y (G y)) := by
      rw [hg'.derivative.fderiv]
      exact hg'.regular.injective
    have hi := ADM.regular_left_inverse (g:=G) hg'.smooth (by simp) hinj
      (Eventually.mono (hS.mem_nhds hx) hleft)
    rw [(hG _ ht).2.1] at hi
    exact hi
  let e : OpenPartialHomeomorph R3 R3 := {
    toFun := Y
    invFun := G
    source := S
    target := T
    map_source' := fun _ hx => hx.2
    map_target' := fun _ hy => hGT _ hy
    left_inv' := fun _ hx => hleft _ hx
    right_inv' := fun _ hy => (hG _ hy).2.1
    continuousOn_toFun := fun _ hx => (hg _ hx.1).smooth.continuousAt.continuousWithinAt
    continuousOn_invFun := fun _ ht => (him _ ht).continuousAt.continuousWithinAt
    open_source := hS
    open_target := hT }
  refine ⟨e,?_,ADM.eventually_gt L,fun _ hx => hg _ hx.1,him⟩
  filter_upwards [ADM.eventually_gt r,ADM.eventually_gt (2*L)] with x hx ht
  exact ⟨hx,show L < ‖Y x‖ by linarith [(hg x hx).bounds.1]⟩

namespace Integration

variable {e : OpenPartialHomeomorph R3 R3}

theorem forward (h : Integration F e) : Tendsto e infinity infinity := by
  rw [ADM.infinity,tendsto_comap_iff,Filter.tendsto_atTop]
  intro R
  filter_upwards [h.source,ADM.eventually_gt (2*R)] with x hx hr
  change R ≤ ‖e x‖
  linarith [(h.good x hx).bounds.1]

theorem bounds (h : Integration F e) (hy : y ∈ e.target) :
    ‖y‖/2 ≤ ‖e.symm y‖ ∧ ‖e.symm y‖ ≤ 2*‖y‖ := by
  have he := (h.good _ (e.map_target hy)).bounds
  rw [e.right_inv hy] at he
  constructor <;> linarith

theorem backward (h : Integration F e) : Tendsto e.symm infinity infinity := by
  rw [ADM.infinity,tendsto_comap_iff,Filter.tendsto_atTop]
  intro R
  filter_upwards [h.target,ADM.eventually_gt (2*R)] with y hy hr
  change R ≤ ‖e.symm y‖
  linarith [(h.bounds hy).1]

theorem derivative (h : Integration F e) (hy : y ∈ e.target) :
    HasFDerivAt e.symm (Ring.inverse (F (e.symm y))) y := by
  have hx := h.good _ (e.map_target hy)
  have hs := ((h.smooth_inv _ hy).differentiableAt (by simp)).hasFDerivAt
  have hh := hx.derivative.comp y hs
  have hg : (e ∘ e.symm) =ᶠ[𝓝 y] id :=
    Eventually.mono (e.open_target.mem_nhds hy) (fun _ hz => e.right_inv hz)
  have hid : (F (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ R3 :=
    hh.fderiv.symm.trans (hg.fderiv_eq.trans (hasFDerivAt_id y).fderiv)
  have he : fderiv ℝ e.symm y = Ring.inverse (F (e.symm y)) := by
    ext v : 1
    apply hx.regular.injective
    rw [hx.regular.right]
    exact DFunLike.congr_fun hid v
  rw [← he]
  exact hs

end Integration

end ClosedCoframe

end StationaryEnds.Completion.Coupled.Ernst
