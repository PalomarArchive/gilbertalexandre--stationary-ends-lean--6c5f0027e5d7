module

public import StationaryEnds.Completion.DecayCalculus
public import StationaryEnds.Completion.DirichletRadial

/-! # Estimates on angular sectors

The scales here restrict Cartesian estimates to open angular sectors.
They retain derivative estimates on overlaps, so a smooth angular cutoff
can combine the parallel frames.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric Elliptic ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {K : Type} [TopologicalSpace K] [CompactSpace K]

variable {n : ℕ} {S T : Scale X} {p q : ℝ} {f : X → Y}

/-- Restriction to an open region, with the original scale function. -/
noncomputable def Scale.onOpen (S : Scale X) {U : Set X} (hU : IsOpen U) : Scale X where
  tail := S.tail ⊓ 𝓟 U
  radius := S.radius
  large := S.large.mono_left inf_le_left
  localize := by
    intro P hP
    rw [eventually_inf_principal] at hP ⊢
    filter_upwards [S.localize hP] with x hx
    intro hx'
    filter_upwards [hx,hU.mem_nhds hx'] with y hy hy' using hy hy'

theorem Estimate.restrict (h : Estimate S n p f) (ht : T.tail ≤ S.tail)
    (hr : T.radius = S.radius) : Estimate T n p f := by
  induction n generalizing Y p
  all_goals
    rw [Estimate]
    obtain ⟨C,hC,hb⟩ := h.growth
    refine ⟨h.smooth.filter_mono ht,⟨C,hC,?_⟩,?_⟩
    · rw [hr]
      exact hb.filter_mono ht
  case zero => trivial
  case succ n ih _ _ => exact ih h.derivative

theorem Estimate.onOpen (h : Estimate S n p f) {U : Set X} (hU : IsOpen U) :
    Estimate (S.onOpen hU) n p f := h.restrict inf_le_left rfl

theorem Estimate.cover (h : Estimate S n p f) (h' : Estimate T n p f)
    {A : Scale X} (ht : A.tail ≤ S.tail ⊔ T.tail)
    (hs : S.radius = A.radius) (hr : T.radius = A.radius) :
    Estimate A n p f := by
  induction n generalizing Y p
  all_goals
    rw [Estimate]
    obtain ⟨C,hC,hb⟩ := h.growth
    obtain ⟨D,hD,hb'⟩ := h'.growth
    refine ⟨(eventually_sup.mpr ⟨h.smooth,h'.smooth⟩).filter_mono ht,⟨C+D,by positivity,?_⟩,?_⟩
    · apply Eventually.filter_mono ht
      rw [eventually_sup]
      rw [hs] at hb
      rw [hr] at hb'
      constructor
      · filter_upwards [hb,S.large_one] with x hx hx'
        rw [hs] at hx'
        exact hx.trans (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg (zero_le_one.trans hx') _))
      · filter_upwards [hb',T.large_one] with x hx hx'
        rw [hr] at hx'
        exact hx.trans (mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg (zero_le_one.trans hx') _))
  case zero => trivial
  case succ n ih _ _ => exact ih h.derivative h'.derivative

theorem Estimate.smul {g : X → ℝ} (hg : Estimate S n p g) (hf : Estimate S n q f) :
    Estimate S n (p+q) (fun x => g x • f x) :=
  hg.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

/-- A smooth function of a bounded finite-dimensional argument. -/
theorem Estimate.comp_bounded [ProperSpace Y] (h : Estimate S n 0 f)
    {a : Y → Z} (ha : ContDiff ℝ ∞ a) : Estimate S n 0 (a ∘ f) := by
  induction n generalizing Z
  all_goals
    have hb : Growth S 0 (a ∘ f) := by
      obtain ⟨C,hC,hf⟩ := h.growth
      obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Y) C).bddAbove_image ha.continuous.norm.continuousOn
      refine ⟨max B 0,le_max_right _ _,?_⟩
      filter_upwards [hf] with x hx
      rw [Real.rpow_zero,mul_one] at hx ⊢
      exact (hB ⟨f x,mem_closedBall_zero_iff.mpr hx,rfl⟩).trans (le_max_left _ _)
    have hs := h.smooth.mono fun x hx =>
      (show ∀ {m : ℕ}, ContDiffAt ℝ m f x → ContDiffAt ℝ m (a ∘ f) x from
        fun {m} hf => (ha.of_le (by simp : (m:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp x hf) hx
  case zero => exact Estimate.zero hs hb
  case succ n ih _ _ =>
    have hd := (ih h.lower (ha.fderiv_right (by simp))).clm_comp h.derivative
    rw [zero_add] at hd
    apply Estimate.succ (hs.mono fun _ hx => hx.differentiableAt (by simp)) hb
    apply hd.congr
    filter_upwards [h.smooth] with x hx
    exact (fderiv_comp x (ha.differentiable (by simp) _) (hx.differentiableAt (by simp))).symm

private theorem radius_growth :
    Growth cartesian 1 (fun x => ‖x‖) ∧ Growth cartesian (-1) (fun x => ‖x‖⁻¹) := by
  constructor <;> refine ⟨1,zero_le_one,?_⟩ <;> filter_upwards with x <;>
    simp [cartesian,Real.rpow_neg]

/-- Both the radius and its reciprocal have their Euclidean rates. -/
theorem radius_estimates (n : ℕ) :
    Estimate cartesian n 1 (fun x => ‖x‖) ∧ Estimate cartesian n (-1) (fun x => ‖x‖⁻¹) := by
  have hs : ∀ᶠ x in infinity, DifferentiableAt ℝ (fun y : R3 => ‖y‖) x ∧
      DifferentiableAt ℝ (fun y : R3 => ‖y‖⁻¹) x := by
    filter_upwards [ADM.eventually_gt 0] with x hx
    have h := (Green.hasFDerivAt_radius (norm_pos_iff.mp hx)).differentiableAt
    exact ⟨h,h.inv hx.ne'⟩
  induction n with
  | zero =>
    constructor
    · apply Estimate.zero _ radius_growth.1
      filter_upwards [ADM.eventually_gt 0] with x hx
      exact contDiffAt_id.norm ℝ (norm_pos_iff.mp hx)
    · apply Estimate.zero _ radius_growth.2
      filter_upwards [ADM.eventually_gt 0] with x hx
      exact (contDiffAt_id.norm ℝ (norm_pos_iff.mp hx)).inv hx.ne'
  | succ n ih =>
    have h₁ : Estimate cartesian n (1-1) (fderiv ℝ (fun x : R3 => ‖x‖)) := by
      have he := ih.2.smul ((Estimate.cartesian_id n).map (innerSL ℝ))
      rw [neg_add_cancel] at he
      rw [sub_self]
      apply he.congr
      filter_upwards [ADM.eventually_gt 0] with x hx
      exact (Green.hasFDerivAt_radius (norm_pos_iff.mp hx)).fderiv.symm
    refine ⟨Estimate.succ (hs.mono fun _ hx => hx.1) radius_growth.1 h₁,
      Estimate.succ (hs.mono fun _ hx => hx.2) radius_growth.2 ?_⟩
    have he := (ih.2.smul ih.2).neg.smul h₁
    rw [sub_self,add_zero,← sub_eq_add_neg] at he
    apply he.congr
    filter_upwards [ADM.eventually_gt 0] with x hx
    have h := Green.hasFDerivAt_radius (norm_pos_iff.mp hx)
    have hd := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x h
    rw [h.fderiv]
    convert hd.fderiv.symm using 1
    · simp [sq]
    · rfl

/-- Replace interior values by a smooth cutoff, preserving all data
on a possibly smaller exterior. -/
theorem smooth_exterior_extension {a : R3 → Y}
    (h : ∀ᶠ x in infinity, ContDiffAt ℝ ∞ a x) :
    ∃ b : R3 → Y, ContDiff ℝ ∞ b ∧ b =ᶠ[infinity] a := by
  obtain ⟨R,hR,ha⟩ := ADM.eventually_iff.mp h
  let b := fun x => Real.smoothTransition (‖x‖ - (R+1)) • a x
  refine ⟨b,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases hx : R < ‖x‖
    · have hn := norm_pos_iff.mp (hR.trans hx)
      exact (Real.smoothTransition.contDiffAt.comp x
        ((contDiffAt_id.norm ℝ hn).sub contDiffAt_const)).smul (ha x hx)
    · apply (contDiffAt_const (c:=(0:Y))).congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖x‖ < R + 1 by linarith))] with y hy
      unfold b
      rw [Real.smoothTransition.zero_of_nonpos
        (show ‖y‖ - (R+1) ≤ 0 by linarith),zero_smul]
  · filter_upwards [ADM.eventually_gt (R+2)] with x hx
    exact (show Real.smoothTransition (‖x‖ - (R+1)) • a x = a x by
      rw [Real.smoothTransition.one_of_one_le (by linarith),one_smul])

theorem Estimate.sum {ι : Type*} [Fintype ι] {u : ι → X → Y}
    (h : ∀ i, Estimate S n p (u i)) : Estimate S n p (fun x => ∑ i, u i x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Estimate.zero_fun _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end StationaryEnds.Completion
