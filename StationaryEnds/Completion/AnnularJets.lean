module

public import StationaryEnds.Completion.ExteriorConnection

/-! # Uniform families of rescaled derivatives

All estimates are evaluated along a filter of changing basepoints. A flag
records whether the bounds tend to zero or are only uniformly bounded.
The chain rules below allow the charts themselves to vary with the scale.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric
open scoped ContDiff

set_option maxSynthPendingDepth 6

variable {ι X Y Z W : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Filter ι} {c d : Bool} {n : ℕ}

/-- Uniformly bounded family, tending to zero when the flag is true. -/
structure Rate (L : Filter ι) (c : Bool) {X : Type} [NormedAddCommGroup X] (a : ι → X) : Prop where
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in L, ‖a i‖ ≤ C
  small : c = true → Tendsto a L (𝓝 0)

namespace Rate

variable {a b : ι → X}

omit [NormedSpace ℝ X] in
theorem of_limit (h : Tendsto a L (𝓝 0)) : Rate L true a := by
  refine ⟨⟨1,zero_le_one,?_⟩,fun _ => h⟩
  filter_upwards [h.eventually (closedBall_mem_nhds 0 zero_lt_one)] with i hi
  simpa using hi

omit [NormedSpace ℝ X] in
theorem of_bound {C : ℝ} (hc : 0 ≤ C) (h : ∀ᶠ i in L, ‖a i‖ ≤ C) : Rate L false a :=
  ⟨⟨C,hc,h⟩,by simp⟩

omit [NormedSpace ℝ X] in
theorem bounded (h : Rate L c a) : Rate L false a := ⟨h.bound, by simp⟩

omit [NormedSpace ℝ X] in
theorem of_norm_le {Y : Type} [NormedAddCommGroup Y] {b : ι → Y}
    (h : Rate L c a) (he : ∀ᶠ i in L, ‖b i‖ ≤ ‖a i‖) : Rate L c b := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨⟨C,hC,(he.and hb).mono fun _ hi => hi.1.trans hi.2⟩,
    fun hc => squeeze_zero_norm' he (by simpa using (h.small hc).norm)⟩

omit [NormedSpace ℝ X] in
theorem congr (h : Rate L c a) (he : a =ᶠ[L] b) : Rate L c b :=
  h.of_norm_le (he.mono fun _ hi => le_of_eq (congrArg norm hi.symm))

omit [NormedSpace ℝ X] in
theorem add (ha : Rate L c a) (hb : Rate L c b) : Rate L c (fun i => a i + b i) := by
  obtain ⟨C,hC,h⟩ := ha.bound
  obtain ⟨D,hD,h'⟩ := hb.bound
  refine ⟨⟨C+D,by positivity,?_⟩,fun hc => ?_⟩
  · filter_upwards [h,h'] with i hi hi'
    exact (norm_add_le _ _).trans (add_le_add hi hi')
  · simpa using (ha.small hc).add (hb.small hc)

theorem map (ha : Rate L c a) (A : X →L[ℝ] Y) : Rate L c (fun i => A (a i)) := by
  obtain ⟨C,hC,h⟩ := ha.bound
  refine ⟨⟨‖A‖ * C,by positivity,?_⟩,fun hc => ?_⟩
  · filter_upwards [h] with i hi
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  · simpa only [map_zero, Function.comp_def] using
      (A.continuous.continuousAt (x:=0)).tendsto.comp (ha.small hc)

theorem bilinear {b : ι → Y} (ha : Rate L c a) (hb : Rate L d b)
    (A : X →L[ℝ] Y →L[ℝ] Z) : Rate L (c || d) (fun i => A (a i) (b i)) := by
  obtain ⟨C,hC,h⟩ := ha.bound
  obtain ⟨D,hD,h'⟩ := hb.bound
  refine ⟨⟨‖A‖ * C * D,by positivity,?_⟩,fun hc => ?_⟩
  · filter_upwards [h,h'] with i hi hi'
    exact (A.le_opNorm₂ _ _).trans (by gcongr)
  · rcases Bool.or_eq_true_iff.mp hc with hc | hd
    · refine squeeze_zero_norm' ?_ (show Tendsto (fun i => ‖A‖ * ‖a i‖ * D) L (𝓝 0) by
        simpa using (tendsto_const_nhds (x:=‖A‖) |>.mul (ha.small hc).norm).mul_const D)
      filter_upwards [h'] with i hi
      exact (A.le_opNorm₂ _ _).trans (by gcongr)
    · refine squeeze_zero_norm' ?_ (show Tendsto (fun i => ‖A‖ * C * ‖b i‖) L (𝓝 0) by
        simpa using ((hb.small hd).norm.const_mul (‖A‖ * C)))
      filter_upwards [h] with i hi
      exact (A.le_opNorm₂ _ _).trans (by gcongr)

end Rate

/-- Joint control of the value and all derivatives through order n at a
moving family of basepoints. -/
def Jet (L : Filter ι) (x : ι → X) (n : ℕ) (c : Bool) {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : ι → X → Y) : Prop :=
  (∀ᶠ i in L, ContDiffAt ℝ n (f i) (x i)) ∧ Rate L c (fun i => f i (x i)) ∧
    match n with
    | 0 => True
    | k + 1 => Jet L x k c (fun i => fderiv ℝ (f i))
termination_by structural n

variable {x : ι → X} {f g : ι → X → Y}

namespace Jet

theorem smooth (h : Jet L x n c f) : ∀ᶠ i in L, ContDiffAt ℝ n (f i) (x i) := by
  rw [Jet.eq_def] at h; exact h.1

theorem rate (h : Jet L x n c f) : Rate L c (fun i => f i (x i)) := by
  rw [Jet.eq_def] at h; exact h.2.1

theorem derivative (h : Jet L x (n+1) c f) :
    Jet L x n c (fun i => fderiv ℝ (f i)) := by
  rw [Jet.eq_def] at h; exact h.2.2

theorem succ (hs : ∀ᶠ i in L, ∀ᶠ y in 𝓝 (x i), DifferentiableAt ℝ (f i) y)
    (ha : Rate L c (fun i => f i (x i)))
    (hd : Jet L x n c (fun i => fderiv ℝ (f i))) : Jet L x (n+1) c f := by
  rw [Jet]
  refine ⟨?_,ha,hd⟩
  filter_upwards [hs,hd.smooth] with i h₁ h₂
  rw [Nat.cast_succ]
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fderiv ℝ (f i), ⟨_, h₁, fun _ hy => hy.hasFDerivAt⟩, h₂⟩

theorem of_iterated (hs : ∀ᶠ i in L, ContDiffAt ℝ n (f i) (x i))
    (he : ∀ j ≤ n, Rate L c (fun i => iteratedFDeriv ℝ j (f i) (x i))) :
    Jet L x n c f := by
  induction n generalizing Y
  all_goals
    rw [Jet]
    have hb := he 0 (Nat.zero_le _)
    refine ⟨hs,hb.of_norm_le (Eventually.of_forall fun i => ?_),?_⟩
    · simp
  case zero => trivial
  case succ n ih _ _ =>
    refine ih (hs.mono fun _ h => h.fderiv_right (by simp)) ?_
    intro j hj
    exact (he (j+1) (Nat.succ_le_succ hj)).of_norm_le (Eventually.of_forall fun i => by
      simp only [norm_iteratedFDeriv_fderiv,le_refl])

theorem iterated (h : Jet L x n c f) (j : ℕ) (hj : j ≤ n) :
    Rate L c (fun i => iteratedFDeriv ℝ j (f i) (x i)) := by
  induction j generalizing n Y with
  | zero => exact h.rate.of_norm_le (Eventually.of_forall fun i => by simp)
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact (ih h.derivative (by omega)).of_norm_le (Eventually.of_forall fun i => by
        simp only [norm_iteratedFDeriv_fderiv,le_refl])

theorem lower (h : Jet L x (n+1) c f) : Jet L x n c f :=
  of_iterated (h.smooth.mono fun _ hx => hx.of_le (by simp))
    fun j hj => h.iterated j (by omega)

theorem bounded (h : Jet L x n c f) : Jet L x n false f :=
  of_iterated h.smooth fun j hj => (h.iterated j hj).bounded

theorem congr (h : Jet L x n c f) (he : ∀ᶠ i in L, f i =ᶠ[𝓝 (x i)] g i) :
    Jet L x n c g := by
  apply of_iterated
  · filter_upwards [h.smooth,he] with i hs he'
    exact hs.congr_of_eventuallyEq he'.symm
  · intro j hj
    apply (h.iterated j hj).congr
    filter_upwards [he] with i hi
    exact (EventuallyEq.iteratedFDeriv ℝ hi j).eq_of_nhds

theorem zero (L : Filter ι) (x : ι → X) (n : ℕ) (c : Bool) :
    Jet L x n c (fun _ _ => (0:Y)) := by
  induction n generalizing Y
  all_goals
    rw [Jet]
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const,
      ⟨⟨0,le_rfl, by simp⟩,fun _ => tendsto_const_nhds⟩,?_⟩
  case zero => trivial
  case succ n ih _ _ =>
    change Jet L x n c (fun _ => fderiv ℝ (Function.const X (0:Y)))
    rw [fderiv_const]
    exact ih

theorem const {a : ι → Y} (ha : Rate L c a) (x : ι → X) (n : ℕ) :
    Jet L x n c (fun i _ => a i) := by
  cases n
  all_goals
    rw [Jet]
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const,ha,?_⟩
  case zero => trivial
  case succ n =>
    change Jet L x n c (fun i => fderiv ℝ (Function.const X (a i)))
    simp only [fderiv_const]
    exact zero L x n c

theorem identity (hx : Rate L false x) (n : ℕ) :
    Jet L x n false (fun _ => id) := by
  cases n
  all_goals
    rw [Jet]
    refine ⟨Eventually.of_forall fun _ => contDiffAt_id,hx,?_⟩
  case zero => trivial
  case succ n =>
    rw [show fderiv ℝ (id : X → X) = fun _ => ContinuousLinearMap.id ℝ X by funext; rw [fderiv_id]]
    exact const (Rate.of_bound (norm_nonneg _) (Eventually.of_forall fun _ => le_rfl)) x n

theorem add (hf : Jet L x n c f) (hg : Jet L x n c g) : Jet L x n c (fun i y => f i y + g i y) := by
  induction n generalizing Y
  all_goals
    rw [Jet]
    refine ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.add h.2,hf.rate.add hg.rate,?_⟩
  case zero => trivial
  case succ n ih _ _ =>
    apply (ih hf.derivative hg.derivative).congr
    filter_upwards [hf.smooth,hg.smooth] with i h₁ h₂
    filter_upwards [h₁.eventually (by simp),h₂.eventually (by simp)] with y h h'
    exact ((h.differentiableAt (by simp)).hasFDerivAt.add
      (h'.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem map (hf : Jet L x n c f) (A : Y →L[ℝ] Z) : Jet L x n c (fun i y => A (f i y)) := by
  induction n generalizing Y Z
  all_goals
    rw [Jet]
    refine ⟨hf.smooth.mono fun _ h => A.contDiff.contDiffAt.comp _ h,hf.rate.map A,?_⟩
  case zero => trivial
  case succ n ih _ _ _ _ =>
    apply (ih hf.derivative (A.postcomp X)).congr
    filter_upwards [hf.smooth] with i hs
    filter_upwards [hs.eventually (by simp)] with y h
    exact (A.hasFDerivAt.comp y (h.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem neg (hf : Jet L x n c f) : Jet L x n c (fun i y => -f i y) :=
  hf.map (-ContinuousLinearMap.id ℝ Y)

theorem sub (hf : Jet L x n c f) (hg : Jet L x n c g) : Jet L x n c (fun i y => f i y - g i y) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem bilinear {g : ι → X → Z} (hf : Jet L x n c f) (hg : Jet L x n d g)
    (A : Y →L[ℝ] Z →L[ℝ] W) :
    Jet L x n (c || d) (fun i y => A (f i y) (g i y)) := by
  induction n generalizing Y Z W c d
  all_goals
    rw [Jet]
    refine ⟨?_,hf.rate.bilinear hg.rate A,?_⟩
    · filter_upwards [hf.smooth,hg.smooth] with i h₁ h₂
      exact (A.contDiff.contDiffAt.comp _ h₁).clm_apply h₂
  case zero => trivial
  case succ n ih _ _ _ _ _ _ =>
    have hu := ih (hf.lower.map A) hg.derivative (ContinuousLinearMap.compL ℝ X Z W)
    have hv := ih (hg.lower.map A.flip) hf.derivative (ContinuousLinearMap.compL ℝ X Y W)
    rw [Bool.or_comm] at hv
    apply (hu.add hv).congr
    filter_upwards [hf.smooth,hg.smooth] with i h₁ h₂
    filter_upwards [h₁.eventually (by simp),h₂.eventually (by simp)] with y h h'
    exact ((A.hasFDerivAt.comp y (h.differentiableAt (by simp)).hasFDerivAt).clm_apply
      (h'.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem clm_apply {a : ι → X → Y →L[ℝ] Z} (ha : Jet L x n c a) (hf : Jet L x n d f) :
    Jet L x n (c || d) (fun i y => a i y (f i y)) :=
  ha.bilinear hf (ContinuousLinearMap.id ℝ _)

theorem clm_comp {a : ι → X → Z →L[ℝ] W} {b : ι → X → Y →L[ℝ] Z}
    (ha : Jet L x n c a) (hb : Jet L x n d b) :
    Jet L x n (c || d) (fun i y => a i y ∘L b i y) :=
  ha.bilinear hb (ContinuousLinearMap.compL ℝ Y Z W)

theorem flip {a : ι → X → Y →L[ℝ] Z →L[ℝ] W} (ha : Jet L x n c a) :
    Jet L x n c (fun i y => (a i y).flip) :=
  ha.map (ContinuousLinearMap.flipₗᵢ ℝ Y Z W).toContinuousLinearEquiv.toContinuousLinearMap

theorem comp {a : ι → Y → Z} (ha : Jet L (fun i => f i (x i)) n c a)
    (hf : Jet L x n false f) : Jet L x n c (fun i => a i ∘ f i) := by
  induction n generalizing Z
  all_goals
    rw [Jet]
    refine ⟨(ha.smooth.and hf.smooth).mono fun _ h => h.1.comp _ h.2,ha.rate,?_⟩
  case zero => trivial
  case succ n ih _ _ =>
    have h := (ih ha.derivative hf.lower).clm_comp hf.derivative
    rw [Bool.or_false] at h
    apply h.congr
    filter_upwards [hf.smooth,ha.smooth] with i h₁ h₂
    filter_upwards [h₁.eventually (by simp),h₁.continuousAt.eventually (h₂.eventually (by simp))]
      with y h h'
    exact (fderiv_comp y (h'.differentiableAt (by simp)) (h.differentiableAt (by simp))).symm

theorem ring_inverse {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {a : ι → X → R} (ha : Jet L x n false a) (hu : ∀ᶠ i in L, IsUnit (a i (x i)))
    (hb : Rate L false (fun i => Ring.inverse (a i (x i)))) :
    Jet L x n false (fun i y => Ring.inverse (a i y)) := by
  induction n
  all_goals
    rw [Jet]
    refine ⟨?_,hb,?_⟩
    · filter_upwards [ha.smooth,hu] with i hs he
      obtain ⟨u,he⟩ := he
      have hi := contDiffAt_ringInverse (n:=∞) ℝ u
      rw [he] at hi
      exact (hi.of_le (by simp)).comp _ hs
  case zero => trivial
  case succ n ih =>
    have hi := ih ha.lower
    have hd := (hi.bilinear hi (ContinuousLinearMap.mulLeftRight ℝ R)).neg.clm_comp ha.derivative
    apply hd.congr
    filter_upwards [ha.smooth,hu] with i hs he
    filter_upwards [hs.eventually (by simp),
      hs.continuousAt.eventually (Units.isOpen.mem_nhds he)] with y hy hu'
    obtain ⟨u, h⟩ := hu'
    have h' : HasFDerivAt Ring.inverse
        (-(ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (a i y)) (Ring.inverse (a i y))))
        (a i y) := by
      rw [← h, Ring.inverse_unit]
      exact hasFDerivAt_ringInverse u
    exact (h'.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem fixed (L : Filter ι) (x : ι → X) (n : ℕ) (v : Y) :
    Jet L x n false (fun _ _ => v) :=
  const (Rate.of_bound (norm_nonneg _) (Eventually.of_forall fun _ => le_rfl)) x n

theorem eval {a : ι → X → Y →L[ℝ] Z} (ha : Jet L x n c a) (v : Y) :
    Jet L x n c (fun i y => a i y v) := by
  have h := ha.clm_apply (fixed L x n v)
  rw [Bool.or_false] at h
  exact h

theorem test {a : ι → X → E3 →L[ℝ] Y}
    (ha : ∀ v, Jet L x n c (fun i y => a i y v)) : Jet L x n c a := by
  let e := fun j : Fin 3 => EuclideanSpace.single j (1:ℝ)
  let M (j : Fin 3) : Y →L[ℝ] E3 →L[ℝ] Y :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (E:=Y)).comp (EuclideanSpace.proj j)).flip
  have he (v : E3) : (∑ j, v j • e j) = v := by
    ext j
    simp [e, Pi.single_apply]
  have eq (A : E3 →L[ℝ] Y) : ∑ j, M j (A (e j)) = A := by
    ext1 v
    rw [sum_apply]
    change (∑ j : Fin 3, v j • A (e j)) = A v
    simp only [← map_smul, ← map_sum,he]
  have hj (j : Fin 3) := (ha (e j)).map (M j)
  apply (((hj 0).add (hj 1)).add (hj 2)).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun y =>
    by simpa only [Fin.sum_univ_three] using eq (a i y)

theorem of_difference {a : ι → Y} (h : Jet L x n true (fun i y => f i y - a i))
    (ha : Rate L false a) : Jet L x n false f := by
  apply (h.bounded.add (const ha x n)).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun y => sub_add_cancel _ _

theorem derivative_difference {a : ι → Y}
    (h : Jet L x (n+1) true (fun i y => f i y - a i)) :
    Jet L x n true (fun i => fderiv ℝ (f i)) := by
  apply h.derivative.congr
  filter_upwards [h.smooth] with i hi
  filter_upwards [hi.eventually (by simp)] with y hy
  have hd := ((hy.differentiableAt (by simp)).hasFDerivAt.add_const (a i)).fderiv
  simpa only [sub_add_cancel] using hd.symm

theorem of_smooth_succ (hs : ∀ᶠ i in L, ContDiffAt ℝ (n+1) (f i) (x i))
    (ha : Rate L c (fun i => f i (x i)))
    (hd : Jet L x n c (fun i => fderiv ℝ (f i))) : Jet L x (n+1) c f := by
  rw [Jet]
  exact ⟨by simpa using hs,ha,hd⟩

end Jet

end StationaryEnds.Completion
