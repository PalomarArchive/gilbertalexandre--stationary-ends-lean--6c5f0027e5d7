module

public import StationaryEnds.Completion.ContinuousProfiles
public import StationaryEnds.RiemannianAppendix.CompactEvolution

/-!
# Smooth dependence on initial data on a compact time interval

The exponentially weighted Picard map is a strict contraction regardless
of the time horizon. Its nonlinear term is smooth in the supremum norm by
the calculus of continuous profiles. The derivative of the identity minus
this term has an inverse by the Neumann series. The inverse function theorem
therefore makes the unique solution smooth in its initial value.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Evolutions

open Set Filter Topology Metric MeasureTheory Completion
open scoped ContDiff NNReal

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

section Superposition

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

theorem smooth_postcomp_nat {f : C(E,F)} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ n (f.comp : C(K,E) → C(K,F)) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact ContinuousMap.continuous_postcomp _
  | succ n ih =>
    let D : C(E, E →L[ℝ] F) := ⟨_, hf.continuous_fderiv (by simp)⟩
    have hs := ih (f := D) (hf.fderiv_right (by simp))
    rw [Nat.cast_succ, contDiff_iff_contDiffAt]
    intro u
    let H := f.comp (⟨Prod.snd, continuous_snd⟩ : C(K × E, E))
    let H' := D.comp (⟨Prod.snd, continuous_snd⟩ : C(K × E, E))
    refine contDiffAt_superpose_succ (H := H) (D := H') ?_ hs.contDiffAt
    exact Eventually.of_forall fun v t => (hf.differentiable (by simp) (v t)).hasFDerivAt

theorem smooth_postcomp {f : C(E,F)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (f.comp : C(K,E) → C(K,F)) :=
  contDiff_infty.mpr (smooth_postcomp_nat hf)

end Superposition

/-- A smooth contraction has a smooth inverse for its difference from
the identity. The function `u` may be any choice of solutions. -/
theorem smooth_resolvent [CompleteSpace E] {f u : E → E} {q : ℝ≥0}
    (hf : ContDiff ℝ ∞ f) (hc : ContractingWith q f)
    (hu : ∀ x, u x - f (u x) = x) : ContDiff ℝ ∞ u := by
  let G := fun y => y - f y
  have hs : ContDiff ℝ ∞ G := contDiff_id.sub hf
  have hG : Function.Injective G := by
    intro x y he
    have hd : dist x y = dist (f x) (f y) := by
      change x - f x = y - f y at he
      have eq : x - y = f x - f y := by
        calc
          _ = (y - f y + f x) - y := congrArg (· - y) (sub_eq_iff_eq_add.mp he)
          _ = _ := by abel
      rw [dist_eq_norm, dist_eq_norm, eq]
    by_contra hne
    have hp := dist_pos.mpr hne
    exact (hc.toLipschitzWith.dist_le_mul x y).not_gt
      (by rw [← hd]; exact mul_lt_of_lt_one_left hp hc.1)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  let y := u x
  have he : G y = x := hu x
  have hn : ‖fderiv ℝ f y‖ < 1 :=
    (norm_fderiv_le_of_lipschitz ℝ hc.toLipschitzWith).trans_lt hc.1
  let L := ContinuousLinearEquiv.ofUnit (Units.oneSub (fderiv ℝ f y) hn)
  have hd : HasFDerivAt G (L : E →L[ℝ] E) y :=
    (hasFDerivAt_id y).sub (hf.differentiable (by simp) y).hasFDerivAt
  have hs' := hs.contDiffAt (x := y)
  have hi := hs'.to_localInverse hd (by simp)
  have hr := (hs'.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  rw [he] at hi hr
  exact hi.congr_of_eventuallyEq (hr.mono fun z hz => hG ((hu z).trans hz.symm))

variable {T : ℝ} (hT : 0 ≤ T)

section LinearMaps

/-- Embed a starting value as a constant path. -/
def constantPath (K E : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] C(K,E) := by
  let L : E →ₗ[ℝ] C(K,E) := {
    toFun := ContinuousMap.const K
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine L.mkContinuous 1 (fun v => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl

/-- Multiplication by the exponential weight on the compact interval. -/
def weight (T K : ℝ) : C(Icc 0 T,E) →L[ℝ] C(Icc 0 T,E) :=
  pointwise (Icc 0 T) E E
    ⟨fun t => Real.exp (2*K*t.1) • ContinuousLinearMap.id ℝ E, by fun_prop⟩

theorem weight_apply (K : ℝ) (u : C(Icc 0 T,E)) (t : Icc 0 T) :
    weight T K u t = Real.exp (2*K*t.1) • u t := rfl

variable [CompleteSpace E]

def clipped (u : C(Icc 0 T,E)) (s : ℝ) : E := u (Set.projIcc 0 T hT s)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem continuous_clipped (u : C(Icc 0 T,E)) : Continuous (clipped hT u) :=
  u.continuous.comp continuous_projIcc

/-- The primitive from time zero on the space of continuous paths. -/
def primitive : C(Icc 0 T,E) →L[ℝ] C(Icc 0 T,E) := by
  let L : C(Icc 0 T,E) →ₗ[ℝ] C(Icc 0 T,E) := {
    toFun := fun u => {
      toFun := fun t => ∫ s in (0:ℝ)..t.1, clipped hT u s
      continuous_toFun := by
        have hc := continuous_clipped hT u
        have hd : Continuous (fun t => ∫ s in (0:ℝ)..t, clipped hT u s) :=
          continuous_iff_continuousAt.mpr fun t =>
            (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
              hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
        exact hd.comp continuous_subtype_val }
    map_add' := by
      intro u v
      ext t
      exact intervalIntegral.integral_add ((continuous_clipped hT u).intervalIntegrable 0 t.1)
        ((continuous_clipped hT v).intervalIntegrable 0 t.1)
    map_smul' := by
      intro a u
      ext t
      exact intervalIntegral.integral_smul a (clipped hT u) }
  refine L.mkContinuous T (fun u => ?_)
  apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg _))).mpr
  intro t
  have hb (x : ℝ) (_ : x ∈ uIoc 0 t.1) : ‖clipped hT u x‖ ≤ ‖u‖ := u.norm_coe_le_norm _
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg t.2.1, mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _))

theorem primitive_apply (u : C(Icc 0 T,E)) (t : Icc 0 T) :
    primitive hT u t = ∫ s in (0:ℝ)..t.1, clipped hT u s := rfl

end LinearMaps

variable [CompleteSpace E]

/-- The inverse of `id - f` for a smooth contraction `f`. -/
theorem exists_smooth_resolvent {f : E → E} {q : ℝ≥0}
    (hf : ContDiff ℝ ∞ f) (hc : ContractingWith q f) :
    ∃ G : E → E, ContDiff ℝ ∞ G ∧ ∀ v, v + f (G v) = G v := by
  have hs (v : E) : ContractingWith q (fun u => v + f u) := by
    refine ⟨hc.1, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    rw [dist_add_left]
    exact hc.toLipschitzWith.dist_le_mul _ _
  let G v := ContractingWith.fixedPoint _ (hs v)
  have he (v) : v + f (G v) = G v := ContractingWith.fixedPoint_isFixedPt (hs v)
  exact ⟨G, smooth_resolvent hf hc (fun v => sub_eq_iff_eq_add.mpr (he v).symm), he⟩

omit [CompleteSpace E] in
theorem weight_neg (K : ℝ) (u : C(Icc 0 T,E)) (t : Icc 0 T) :
    weight T (-K) u t = (Real.exp (2*K*t.1))⁻¹ • u t := by
  rw [weight_apply, mul_neg, neg_mul, Real.exp_neg]

variable {f : E → E} (hf : ContDiff ℝ ∞ f)
include hf

omit [CompleteSpace E] in
theorem autonomous_continuous : Continuous (Function.uncurry (fun _ : ℝ => f)) :=
  hf.continuous.comp continuous_snd

theorem smooth_iterate (K : ℝ) :
    ContDiff ℝ ∞ (iterate hT K 0 (fun _ : ℝ => f) (autonomous_continuous hf)) := by
  let F : C(E,E) := ⟨f, hf.continuous⟩
  have he : iterate hT K 0 (fun _ : ℝ => f) (autonomous_continuous hf) =
      weight T (-K) ∘ (primitive hT) ∘ F.comp ∘ weight T K := by
    ext u t
    rw [Function.comp_apply, weight_neg, Function.comp_apply, Function.comp_apply, primitive_apply]
    change (Real.exp (2*K*t.1))⁻¹ • ((0:E) + ∫ s in (0:ℝ)..t.1, f (extend hT K u s)) = _
    rw [zero_add]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc 0 T := by
      rw [uIcc_of_le t.2.1] at hs
      exact ⟨hs.1,hs.2.trans t.2.2⟩
    simp only [extend, clipped, projIcc_of_mem hT hs', ContinuousMap.comp_apply, weight_apply]
    rfl
  rw [he]
  exact (weight T (-K)).contDiff.comp ((primitive hT).contDiff.comp
    ((smooth_postcomp (f := F) hf).comp (weight T K).contDiff))

include hT in
/-- Autonomous solutions on the entire closed interval. Time derivatives
hold at both endpoints. Each fixed-time map is smooth in the initial value. -/
theorem smooth_solution {K : ℝ≥0} (hl : LipschitzWith K f) :
    ∃ y : E → ℝ → E, (∀ v, Continuous (y v)) ∧ (∀ v, y v 0 = v) ∧
      (∀ v t, t ∈ Icc 0 T → HasDerivAt (y v) (f (y v t)) t) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun v => y v t) := by
  let H := fun _ : ℝ => f
  have hh := autonomous_continuous hf
  let S := iterate hT K 0 H hh
  have hc : ContractingWith (1/2 : ℝ≥0) S := by
    apply contracting hT _ _ _ hh K.coe_nonneg
    intro t _ x y
    simpa only [dist_eq_norm] using hl.dist_le_mul x y
  obtain ⟨G, hs, he⟩ := exists_smooth_resolvent (smooth_iterate hT hf K) hc
  let L := (weight T (-(K:ℝ))).comp (constantPath (Icc 0 T) E)
  let U := G ∘ L
  let Y (v : E) := update hT K v H (U v)
  have hy (v : E) (t : ℝ) (ht : t ∈ Icc 0 T) : extend hT K (U v) t = Y v t := by
    have hz := congrArg (fun p : C(Icc 0 T,E) => p ⟨t,ht⟩) (he (L v))
    rw [ContinuousMap.add_apply, show L v = weight T (-(K:ℝ)) (constantPath (Icc 0 T) E v)
      from rfl, weight_neg] at hz
    change (Real.exp (2*(K:ℝ)*t))⁻¹ • v + (Real.exp (2*(K:ℝ)*t))⁻¹ •
      ((0:E) + ∫ s in (0:ℝ)..t, f (extend hT K (U v) s)) = U v ⟨t,ht⟩ at hz
    rw [zero_add, ← smul_add] at hz
    unfold extend
    rw [projIcc_of_mem hT ht, ← hz, smul_inv_smul₀ (Real.exp_pos _).ne']
    rfl
  refine ⟨Y, fun v => ?_, fun _ => by simp [Y, update], fun v t ht => ?_, fun t ht => ?_⟩
  · exact continuous_iff_continuousAt.mpr fun t =>
      (deriv_update hT K v H hh (U v) t).continuousAt
  · have hd := deriv_update hT K v H hh (U v) t
    rw [hy v t ht] at hd
    exact hd
  · have hu : ContDiff ℝ ∞ U := hs.comp L.contDiff
    have hc' : ContDiff ℝ ∞ (fun v => extend hT K (U v) t) :=
      contDiff_const.smul ((ContinuousMap.evalCLM ℝ (M := E) (Set.projIcc 0 T hT t)).contDiff.comp hu)
    simpa only [hy _ t ht] using hc'

omit [CompleteSpace E] in
/-- A smooth vector field in finite dimension agrees on any closed ball
with a globally Lipschitz smooth vector field. -/
theorem smooth_truncation [FiniteDimensional ℝ E] (R : ℝ) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∃ K, LipschitzWith K F) ∧ EqOn F f (closedBall 0 R) := by
  obtain ⟨χ, hs, _, hc, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_ball (x := (0:E)) (ε := R+1)) isClosed_closedBall
    (closedBall_subset_ball (lt_add_one R))
  have hk : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hc]
    exact (isCompact_closedBall (0:E) (R+1)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hs' : ContDiff ℝ ∞ (χ • f) := hs.smul hf
  have hc' : HasCompactSupport (χ • f) := hk.smul_right
  obtain ⟨C, hC⟩ := (hs'.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc'.fderiv ℝ)
  refine ⟨χ • f, hs', ⟨⟨max 0 C, le_max_left _ _⟩, ?_⟩, fun x hx => ?_⟩
  · refine lipschitzWith_of_nnNorm_fderiv_le (hs'.differentiable (by simp)) fun x => ?_
    exact (hC x).trans (le_max_right _ _)
  · simp [(he x).mp hx]

include hT in
/-- A uniform a priori estimate on every partial solution gives a common
smooth family over the whole interval. Outside the chosen set of starting
values the family solves the truncated equation. -/
theorem smooth_solution_of_bound [FiniteDimensional ℝ E] {A : Set E} {R : ℝ}
    (h₀ : ∀ v ∈ A, ‖v‖ < R)
    (hb : ∀ v ∈ A, ∀ t ∈ Icc 0 T, ∀ y : ℝ → E, y 0 = v →
      (∀ s ∈ Icc 0 t, HasDerivAt y (f (y s)) s) → ‖y t‖ < R) :
    ∃ y : E → ℝ → E, (∀ v, y v 0 = v) ∧
      (∀ v ∈ A, ∀ t ∈ Icc 0 T, HasDerivAt (y v) (f (y v t)) t) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun v => y v t) := by
  obtain ⟨F, hs, ⟨K, hl⟩, he⟩ := smooth_truncation hf R
  obtain ⟨y, hc, hy, hd, hsm⟩ := smooth_solution hT hs hl
  refine ⟨y, hy, ?_, hsm⟩
  intro v hv
  let H := fun t => ‖y v t‖
  have hH : Continuous H := (hc v).norm
  have hinit : H 0 < R := by simpa [H, hy] using h₀ v hv
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 T) (hu : H t ≤ R) :
      HasDerivAt (y v) (f (y v t)) t := by
    rw [← he (show y v t ∈ closedBall 0 R by simpa [mem_closedBall, H] using hu)]
    exact hd v t ht
  have hit (t : ℝ) (ht : 0 ≤ t) (hu : R ≤ H t) :
      ∃ s ∈ Icc 0 t, H s = R :=
    intermediate_value_Icc ht hH.continuousOn (show R ∈ Icc (H 0) (H t) from ⟨hinit.le, hu⟩)
  intro t ht
  apply hderiv t ht
  by_contra! hbad
  let S := Icc (0:ℝ) T ∩ {s | H s = R}
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hH continuous_const)
  obtain ⟨u, hu, hue⟩ := hit t ht.1 hbad.le
  obtain ⟨r, hr, hrmin⟩ := hk.exists_isLeast ⟨u, ⟨hu.1, hu.2.trans ht.2⟩, hue⟩
  have hr' : H r = R := hr.2
  apply (show H r < R from ?_).ne hr'
  refine hb v hv r hr.1 (y v) (hy v) fun x hx =>
    hderiv x ⟨hx.1, hx.2.trans hr.1.2⟩ ?_
  by_contra! hx'
  obtain ⟨s, hs', hse⟩ := hit x hx.1 hx'.le
  have hle : r ≤ s := hrmin ⟨⟨hs'.1, hs'.2.trans (hx.2.trans hr.1.2)⟩, hse⟩
  exact hx'.ne (hse.symm.trans (congrArg H (le_antisymm hs'.2 (hx.2.trans hle))))

omit [CompleteSpace E] in
/-- Compact-interval uniqueness needs only local Lipschitz regularity. -/
theorem solution_unique {a b : ℝ} {u v : ℝ → E}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (f (u t)) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (f (v t)) t)
    (he : u a = v a) : EqOn u v (Icc a b) := by
  have huc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  let K := u '' Icc a b ∪ v '' Icc a b
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn huc).union
    (isCompact_Icc.image_of_continuousOn hvc)
  have hs := hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  obtain ⟨_, hl⟩ := hs.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => K) (v := fun _ => f)
    (fun _ _ => hl) huc (fun t ht => (hu t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    hvc (fun t ht => (hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) he

/-- A priori control, locally uniform in the initial point. -/
def LocalBounds (f : E → E) (T : ℝ) : Prop :=
  ∀ x, ∃ A ∈ 𝓝 x, ∃ R : ℝ, (∀ v ∈ A, ‖v‖ < R) ∧
    (∀ v ∈ A, ∀ t ∈ Icc 0 T, ∀ y : ℝ → E, y 0 = v →
      (∀ s ∈ Icc 0 t, HasDerivAt y (f (y s)) s) → ‖y t‖ < R)

include hT in
/-- Local bounds suffice for a smooth family on an entire time interval.
Overlapping choices of truncation give the same endpoint by uniqueness. -/
theorem smooth_solution_of_local_bounds [FiniteDimensional ℝ E] (hb : LocalBounds f T) :
    ∃ y : E → ℝ → E, (∀ v, y v 0 = v) ∧
      (∀ v t, t ∈ Icc 0 T → HasDerivAt (y v) (f (y v t)) t) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun v => y v t) := by
  choose A ha R hr₀ hr using hb
  choose Y hy hd hs using fun v => smooth_solution_of_bound hT hf (hr₀ v) (hr v)
  let y v := Y v v
  have hy' (v) : y v 0 = v := hy v v
  have hd' (v) (t) (ht : t ∈ Icc 0 T) : HasDerivAt (y v) (f (y v t)) t :=
    hd v v (mem_of_mem_nhds (ha v)) t ht
  refine ⟨y, hy', hd', fun t ht => contDiff_iff_contDiffAt.mpr fun v => ?_⟩
  apply (hs v t ht).contDiffAt.congr_of_eventuallyEq
  filter_upwards [ha v] with w hw
  exact solution_unique hf (hd' w) (hd v w hw) ((hy' w).trans (hy v w).symm) ht

end StationaryEnds.RiemannianAppendix.Evolutions
