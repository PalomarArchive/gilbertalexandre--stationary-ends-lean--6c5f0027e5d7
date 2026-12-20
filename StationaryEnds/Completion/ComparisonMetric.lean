module

public import StationaryEnds.Completion.ComparisonProfiles

/-!
# Geodesic acceleration and positive forms in local coordinates

Only the metric itself and its first two derivatives are used. The
coefficient is cut off in position and velocity solely for solving the
profile equation in an open Banach space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.Comparison.LocalDistance

open Filter Topology Set Metric ADM Completion RiemannianAppendix.Evolutions
open scoped ContDiff

set_option maxSynthPendingDepth 7

structure Regular (g : Point → Form) (x : Point) : Prop where
  smooth : ContDiffAt ℝ 2 g x
  symm : ∀ v w, g x v w = g x w v
  positive : ∀ v, v ≠ 0 → 0 < g x v v

variable {g : Point → Form} {x : Point}

theorem Regular.nonneg (h : Regular g x) (v : Point) : 0 ≤ g x v v := by
  by_cases h₀ : v = 0
  · simp [h₀]
  exact (h.positive _ h₀).le

theorem Regular.invertible (h : Regular g x) : (g x).IsInvertible := by
  have hi : Function.Injective (g x).toLinearMap := by
    intro u v he
    by_contra hn
    have h' := h.positive (u-v) (sub_ne_zero.mpr hn)
    rw [map_sub (g x) u v,show g x u = g x v from he,sub_self,zero_apply] at h'
    exact lt_irrefl _ h'
  have hf : Module.finrank ℝ Point = Module.finrank ℝ (Point →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := Point)).symm.trans
      (LinearMap.toContinuousLinearMap.finrank_eq)
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi hf).toContinuousLinearEquiv,rfl⟩

def acceleration (g : Point → Form) (p : Pair) : Point :=
  let v := p.2
  let Q := fderiv ℝ g p.1
  (g p.1).inverse ((1/2:ℝ) • ((Q.flip v).flip v) - Q v v)

theorem Regular.acceleration_pair (h : Regular g x) (v w : Point) :
    g x (acceleration g (x,v)) w =
      (1/2:ℝ)*fderiv ℝ g x w v v - fderiv ℝ g x v v w := by
  let Q := fderiv ℝ g x
  let L := (1/2:ℝ) • ((Q.flip v).flip v) - Q v v
  have he : g x (acceleration g (x,v)) = L := (h.invertible.inverse_apply_eq.mp rfl).symm
  rw [he]
  rfl

theorem acceleration_zero (g : Point → Form) (x : Point) : acceleration g (x,0) = 0 := by
  simp [acceleration]

abbrev Gradient := Point →L[ℝ] Form
abbrev Covector := Point →L[ℝ] ℝ

theorem Regular.acceleration_jet (h : Regular g x) :
    ContDiffAt ℝ 1 (acceleration g) (x,0) ∧
      HasFDerivAt (𝕜 := ℝ) (acceleration g) 0 (x,0) := by
  let p : Pair := (x,0)
  let Q (y : Pair) := fderiv ℝ g y.1
  let T (y : Pair) : Gradient :=
    (ContinuousLinearMap.flipₗᵢ ℝ Point Point ℝ).toContinuousLinearMap.comp (Q y).flip
  have hQ : ContDiffAt ℝ 1 Q p :=
    (h.smooth.fderiv_right (by norm_num)).comp p contDiffAt_fst
  have hT : ContDiffAt ℝ 1 T p :=
    contDiffAt_const.clm_comp ((ContinuousLinearMap.flipₗᵢ ℝ Point Point Covector).contDiff.contDiffAt.comp p hQ)
  have hG : ContDiffAt ℝ 1 (fun y : Pair => (g y.1).inverse) p :=
    h.invertible.contDiffAt_map_inverse.comp p
      ((h.smooth.of_le (by norm_num)).comp p contDiffAt_fst)
  let B (y : Pair) := (1/2:ℝ) • T y - Q y
  have hB : ContDiffAt ℝ 1 B p := (hT.const_smul _).sub hQ
  refine ⟨hG.clm_apply ((hB.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd),?_⟩
  have hv := (ContinuousLinearMap.snd ℝ Point Point).hasFDerivAt (x := p)
  have hu := ((hB.differentiableAt (by simp)).hasFDerivAt.clm_apply hv).clm_apply hv
  have hl := (hG.differentiableAt (by simp)).hasFDerivAt.clm_apply hu
  change HasFDerivAt (acceleration g) _ p at hl
  simpa only [show ContinuousLinearMap.snd ℝ Point Point p = 0 from rfl,map_zero,ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero,add_zero] using! hl

theorem Regular.local_acceleration (h : Regular g x) :
    ∃ f : C(Pair,Point), ContDiff ℝ 1 f ∧ f (x,0) = 0 ∧
      HasFDerivAt (𝕜 := ℝ) f 0 (x,0) ∧ f =ᶠ[𝓝 (x,0)] acceleration g := by
  obtain ⟨hs,hd⟩ := h.acceleration_jet
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hs.eventually (by norm_num))
  let p : Pair := (x,0)
  let b : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  let F (q : Pair) := b q • acceleration g q
  have he : F =ᶠ[𝓝 p] acceleration g := by
    filter_upwards [closedBall_mem_nhds p b.rIn_pos] with q hq
    dsimp only [F]
    rw [b.one_of_mem_closedBall hq,one_smul]
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : dist q p < r
    · exact (b.contDiff (n := 1)).contDiffAt.smul (hb hq)
    have h₀ : b.rOut < dist q p :=
      lt_of_lt_of_le (show r/2 < r by linarith) (le_of_not_gt hq)
    refine (contDiffAt_const (c := (0:Point))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.dist (continuous_const (y := p))).continuousAt.eventually
      (lt_mem_nhds h₀)] with y hy
    dsimp only [F]
    change b.rOut < dist y p at hy
    rw [b.zero_of_le_dist hy.le,zero_smul]
  exact ⟨⟨_,hF.continuous⟩,hF,he.eq_of_nhds.trans (acceleration_zero _ _),
    hd.congr_of_eventuallyEq he,he⟩

theorem Regular.cauchy (h : Regular g x) (v w : Point) :
    |g x v w| ≤ √(g x v v) * √(g x w w) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,
    Real.sq_sqrt (h.nonneg v), Real.sq_sqrt (h.nonneg w)]
  by_cases hw : w = 0
  · simp [hw]
  have hb := h.nonneg ((g x w w) • v - (g x v w) • w)
  simp only [map_sub,map_smul,sub_apply,smul_apply,
    smul_eq_mul,h.symm w v] at hb
  apply le_of_mul_le_mul_left _ (h.positive w hw)
  nlinarith

theorem Regular.length_lower (h : Regular g x) (v : Point) :
    ‖v‖ ≤ ‖(g x).inverse‖ * √‖g x‖ * √(g x v v) := by
  have hb : ‖g x v‖ ≤ √‖g x‖ * √(g x v v) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [Real.norm_eq_abs,mul_right_comm,mul_comm]
    apply (h.cauchy v w).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← sq_le_sq₀ (by positivity) (by positivity),Real.sq_sqrt (h.nonneg w),
      mul_pow,Real.sq_sqrt (norm_nonneg _),sq,← mul_assoc]
    exact (le_abs_self _).trans ((g x).le_opNorm₂ w w)
  have hi := (g x).inverse.le_opNorm (g x v)
  rw [h.invertible.inverse_apply_eq.mpr rfl] at hi
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem uniform_lower (h : ∀ᶠ y in 𝓝 x, Regular g y) :
    ∃ L > 0, ∀ᶠ y in 𝓝 x, ∀ v, ‖v‖ ≤ L * √(g y v v) := by
  have ht := h.self_of_nhds
  have hc := ht.smooth.continuousAt
  have hd : ContinuousAt (fun y => ‖(g y).inverse‖ * √‖g y‖) x :=
    ((ht.invertible.contDiffAt_map_inverse (n := 1)).continuousAt.comp hc).norm.mul hc.norm.sqrt
  obtain ⟨L,hLL⟩ := exists_gt (max 0 (‖(g x).inverse‖ * √‖g x‖))
  obtain ⟨hL,hB⟩ := max_lt_iff.mp hLL
  refine ⟨L,hL,?_⟩
  filter_upwards [h,hd.eventually (gt_mem_nhds hB)] with y hy h'
  exact fun v => (hy.length_lower v).trans (mul_le_mul_of_nonneg_right h'.le (by positivity))

end StationaryEnds.Comparison.LocalDistance
