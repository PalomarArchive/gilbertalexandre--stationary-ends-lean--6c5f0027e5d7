module

public import StationaryEnds.Completion.DecayCalculus

/-!
# Uniform decay of solutions to a parameter-dependent contraction

A Cⁿ integral operator with strictly negative order on a fixed ball has a
unique small fixed point at large radius. Its derivatives have the same
decay estimates. We apply the implicit function theorem at each point of
the branch and differentiate its linearized inverse.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set ADM
open scoped ContDiff

set_option maxSynthPendingDepth 6

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : E3 × B → B} {W : E3 → B} {n : ℕ} {p : ℝ}

theorem joint_fst (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (n : ℕ) :
    Estimate (cartesian.joint B) n 1 (fun z => z.1) :=
  Estimate.linear (ContinuousLinearMap.fst ℝ E3 B)
    ⟨1, zero_le_one, Eventually.of_forall fun z => by simp [cartesian, Scale.joint]⟩ n

theorem joint_snd (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (n : ℕ) :
    Estimate (cartesian.joint B) n 1 (fun z => z.2) := by
  refine Estimate.linear (ContinuousLinearMap.snd ℝ E3 B)
    ⟨2, by norm_num, Scale.joint_iff.mpr ?_⟩ n
  filter_upwards [cartesian.large_one] with x hx
  intro y hy
  change ‖y‖ ≤ 2 * cartesian.radius x ^ (1 : ℝ)
  rw [Real.rpow_one]
  linarith

/-- Single-valued branch of fixed points in the closed unit ball. -/
def ContractiveBranch (T : E3 × B → B) (W : E3 → B) : Prop :=
  ∀ᶠ x in infinity, ‖W x‖ < 1 ∧ T (x, W x) = W x ∧
    ∀ u, ‖u‖ ≤ 1 → T (x, u) = u → u = W x

omit [NormedSpace ℝ B] in
theorem ContractiveBranch.graph (h : ContractiveBranch T W) :
    Tendsto (fun x => (x, W x)) cartesian.tail (cartesian.joint B).tail := by
  intro P hP
  change ∀ᶠ x in cartesian.tail, (x, W x) ∈ P
  filter_upwards [h, Scale.joint_iff.mp
    (show ∀ᶠ z in (cartesian.joint B).tail, z ∈ P from hP)] with x hx hp
  exact hp (W x) (by linarith [hx.1])

omit [NormedSpace ℝ B] in
theorem ContractiveBranch.growth (h : ContractiveBranch T W)
    (hb : Growth (cartesian.joint B) p T) : Growth cartesian p W := by
  obtain ⟨C, hC, h'⟩ := hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, h.graph.eventually h'] with x hx hx'
  rw [← hx.2.1]
  exact hx'

variable [CompleteSpace B]

/-- A small linearization makes the implicit derivative invertible, with
a uniform inverse bound of two. -/
theorem linearized_inverse {A : B →L[ℝ] B} (ha : ‖A‖ ≤ 1 / 2) :
    IsUnit (1 - A) ∧ (1 - A).IsInvertible ∧ ‖Ring.inverse (1 - A)‖ ≤ 2 := by
  have hu := isUnit_one_sub_of_norm_lt_one (show ‖A‖ < 1 by linarith)
  have hi : (1 - A).IsInvertible := by
    obtain ⟨u, hu⟩ := hu
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ B u, hu⟩
  refine ⟨hu, hi, ?_⟩
  rw [ContinuousLinearMap.ringInverse_eq_inverse]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  let u := (1 - A).inverse v
  have he : u - A u = v := hi.self_apply_inverse v
  have h := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  change ‖u‖ ≤ _
  linarith [norm_sub_norm_le u (A u), congrArg norm he]

omit [CompleteSpace B] in
theorem right_linearization_bound {D : E3 × B →L[ℝ] B} (hD : ‖D‖ ≤ 1 / 2) :
    ‖D ∘L ContinuousLinearMap.inr ℝ E3 B‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  simpa [Prod.norm_def] using (D.le_opNorm (0, u)).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

omit [CompleteSpace B] in
theorem small_contraction (hT : Estimate (cartesian.joint B) (n + 1) p T) (hp : p < 0) :
    ∀ᶠ x in infinity, ∀ u : B, ‖u‖ ≤ 1 →
      ContDiffAt ℝ (↑n + 1) T (x, u) ∧ ‖T (x, u)‖ < 1 ∧ ‖fderiv ℝ T (x, u)‖ ≤ 1 / 2 := by
  have h : ∀ᶠ z in (cartesian.joint B).tail,
      ContDiffAt ℝ (↑n + 1) T z ∧ ‖T z‖ < 1 ∧ ‖fderiv ℝ T z‖ ≤ 1 / 2 := by
    filter_upwards [hT.smooth, (hT.tendsToZero hp).eventually (ball_mem_nhds _ zero_lt_one),
      (hT.derivative.tendsToZero (by linarith)).eventually
        (closedBall_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))] with z hs hz hd
    simpa [mem_ball, mem_closedBall] using And.intro hs (And.intro hz hd)
  filter_upwards [Scale.joint_iff.mp h] with x hx
  exact fun u hu => hx u (by linarith)

theorem contractive_branch_exists (hT : Estimate (cartesian.joint B) (n + 1) p T) (hp : p < 0) :
    ∃ W, ContractiveBranch T W := by
  let P := fun x : E3 => ∀ u : B, ‖u‖ ≤ 1 →
    ContDiffAt ℝ (↑n + 1) T (x, u) ∧ ‖T (x, u)‖ < 1 ∧ ‖fderiv ℝ T (x, u)‖ ≤ 1 / 2
  have hx (x : E3) : ∃ y, P x → ‖y‖ < 1 ∧ T (x, y) = y ∧
      ∀ u, ‖u‖ ≤ 1 → T (x, u) = u → u = y := by
    by_cases h : P x
    · have h' (u : B) (hu : u ∈ closedBall (0 : B) 1) := h u (by simpa [mem_closedBall] using hu)
      have hm : MapsTo (fun u => T (x, u)) (closedBall 0 1) (closedBall 0 1) := by
        intro u hu
        simpa [mem_closedBall] using (h' u hu).2.1.le
      have hd (u : B) (hu : u ∈ closedBall (0 : B) 1) :
          HasFDerivAt (fun v => T (x, v))
            (fderiv ℝ T (x, u) ∘L ContinuousLinearMap.inr ℝ E3 B) u :=
        (((h' u hu).1.differentiableAt (by simp)).hasFDerivAt).comp u
          ((hasFDerivAt_const (𝕜 := ℝ) x u).prodMk (hasFDerivAt_id u))
      obtain ⟨y, hy, he, hu⟩ := half_contraction_ball hm
        (fun u hu => (hd u hu).differentiableAt)
        (fun u hu => by rw [(hd u hu).fderiv]; exact right_linearization_bound (h' u hu).2.2)
      refine ⟨y, fun _ => ⟨?_, he, fun v hv => hu v (by simpa [mem_closedBall] using hv)⟩⟩
      exact he ▸ (h' y hy).2.1
    exact ⟨0, fun h' => (h h').elim⟩
  choose W hW using hx
  exact ⟨W, (small_contraction hT hp).mono fun x h => hW x h⟩

/-- The two partial linearizations along the branch. -/
noncomputable def branchJacobian (T : E3 × B → B) (W : E3 → B) (x : E3) : B →L[ℝ] B :=
  1 - fderiv ℝ T (x, W x) ∘L ContinuousLinearMap.inr ℝ E3 B

noncomputable def branchInput (T : E3 × B → B) (W : E3 → B) (x : E3) : E3 →L[ℝ] B :=
  fderiv ℝ T (x, W x) ∘L ContinuousLinearMap.inl ℝ E3 B

theorem ContractiveBranch.regular (h : ContractiveBranch T W)
    (hT : Estimate (cartesian.joint B) (n + 1) p T) (hp : p < 0) :
    ∀ᶠ x in infinity, ContDiffAt ℝ (↑n + 1) W x ∧
      fderiv ℝ W x = Ring.inverse (branchJacobian T W x) ∘L branchInput T W x ∧
      IsUnit (branchJacobian T W x) ∧ ‖Ring.inverse (branchJacobian T W x)‖ ≤ 2 := by
  filter_upwards [eventually_local h, small_contraction hT hp] with x hx ht
  have hb := hx.self_of_nhds
  obtain ⟨hs, _, hd⟩ := ht (W x) hb.1.le
  obtain ⟨hu, hi, hi'⟩ := linearized_inverse (right_linearization_bound hd)
  let f : E3 × B → B := fun z => z.2 - T z
  have hk : (↑n + 1 : WithTop ℕ∞) ≠ 0 := by simp
  have hf : ContDiffAt ℝ (↑n + 1) f (x, W x) := contDiffAt_snd.sub hs
  have hdf : fderiv ℝ f (x, W x) = ContinuousLinearMap.snd ℝ E3 B - fderiv ℝ T (x, W x) :=
    ((ContinuousLinearMap.snd ℝ E3 B).hasFDerivAt.sub (hs.differentiableAt hk).hasFDerivAt).fderiv
  have hright : fderiv ℝ f (x, W x) ∘L ContinuousLinearMap.inr ℝ E3 B =
      branchJacobian T W x := by rw [hdf]; rfl
  have hleft : fderiv ℝ f (x, W x) ∘L ContinuousLinearMap.inl ℝ E3 B =
      -branchInput T W x := by
    rw [hdf]
    ext v
    simp [branchInput]
  have hfi : (fderiv ℝ f (x, W x) ∘L ContinuousLinearMap.inr ℝ E3 B).IsInvertible := by
    rw [hright]; exact hi
  let U := hf.implicitFunction hk hfi
  have hU : ContDiffAt ℝ (↑n + 1) U x := hf.contDiffAt_implicitFunction hk hfi
  have hU0 : U x = W x := hf.implicitFunction_apply_self hk hfi
  have hnear : ∀ᶠ y in 𝓝 x, ‖U y‖ < 1 :=
    hU.continuousAt.norm.eventually (gt_mem_nhds (show ‖U x‖ < 1 by rw [hU0]; exact hb.1))
  have he : W =ᶠ[𝓝 x] U := by
    filter_upwards [hx, hnear, hf.eventually_apply_implicitFunction hk hfi] with y hy hy' heq
    change U y - T (y, U y) = W x - T (x, W x) at heq
    rw [hb.2.1, sub_self, sub_eq_zero] at heq
    exact (hy.2.2 (U y) hy'.le heq.symm).symm
  refine ⟨hU.congr_of_eventuallyEq he, ?_, hu, hi'⟩
  rw [he.fderiv_eq, (hf.hasStrictFDerivAt_implicitFunction hk hfi).hasFDerivAt.fderiv,
    hright, hleft, ContinuousLinearMap.ringInverse_eq_inverse]
  ext v
  simp

/-- All mixed derivatives of the small solution inherit the order of the
operator. The derivative loss in the implicit equation is recovered by
the negative order of its first partial derivative. -/
theorem ContractiveBranch.estimate (h : ContractiveBranch T W)
    (hT : Estimate (cartesian.joint B) (n + 1) p T) (hp : p < 0) :
    Estimate cartesian (n + 1) p W := by
  have hr := h.regular hT hp
  have hg := h.growth hT.growth
  have hstep (j : ℕ) (hj : j ≤ n + 1) : Estimate cartesian j p W := by
    induction j with
    | zero =>
      exact Estimate.zero (hr.mono fun _ hx => hx.1.of_le (by simp)) hg
    | succ j ih =>
      have hw := ih (by omega)
      have hgraph := (Estimate.cartesian_id j).prodMk (hw.weaken (q := 1) (by linarith))
      have hd := (hT.derivative.of_le (show j ≤ n by omega)).comp hgraph (by linarith) h.graph
        (Eventually.of_forall fun x => show ‖x‖ / 2 ≤ ‖x‖ by linarith [norm_nonneg x])
      have hv : Estimate cartesian j (p - 1) (branchInput T W) := by
        have h' := hd.clm_comp (Estimate.const cartesian j (ContinuousLinearMap.inl ℝ E3 B))
        rw [add_zero] at h'
        exact h'
      have hm : Estimate cartesian j 0 (branchJacobian T W) := by
        have h' := hd.clm_comp (Estimate.const cartesian j (ContinuousLinearMap.inr ℝ E3 B))
        exact (Estimate.const cartesian j (1 : B →L[ℝ] B)).sub (h'.weaken (by linarith))
      have hi := hm.ring_inverse (hr.mono fun _ hx => hx.2.2.1)
        ⟨2, by norm_num, hr.mono fun x hx => by simpa using hx.2.2.2⟩
      have hfd := hi.clm_comp hv
      rw [zero_add] at hfd
      exact Estimate.succ (hr.mono fun _ hx => hx.1.differentiableAt (by simp)) hg
        (hfd.congr (hr.mono fun _ hx => hx.2.1.symm))
  exact hstep _ le_rfl

theorem fixed_point_decay (hT : Estimate (cartesian.joint B) (n + 1) p T) (hp : p < 0) :
    ∃ W, ContractiveBranch T W ∧ Estimate cartesian (n + 1) p W := by
  obtain ⟨W, hw⟩ := contractive_branch_exists hT hp
  exact ⟨W, hw, hw.estimate hT hp⟩

end StationaryEnds.Completion
