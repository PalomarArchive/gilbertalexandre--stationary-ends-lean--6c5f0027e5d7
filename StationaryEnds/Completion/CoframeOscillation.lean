module

public import StationaryEnds.Completion.ClosedCoframe
public import StationaryEnds.Completion.OrbitOscillation

/-!
# Control of an exterior coframe and its primitive

The radial error is sublinear. On every annulus of fixed aspect ratio,
the coframe can be frozen at one point of a reference ray with arbitrarily
small error. Both estimates are uniform in direction.
-/

@[expose] public section

namespace StationaryEnds.Completion.Coupled.Ernst

open StationaryEnds.Elliptic MeasureTheory Filter Topology Metric Set
open ADM (infinity)
open scoped ContDiff RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 6



open Orbit

namespace ClosedCoframe

variable {Q : MetricField} {F : R3 → R3 →L[ℝ] R3} {Y : R3 → R3}

/-- A derivative tending to zero gives sublinear growth on the whole
exterior. The integration constant may vary along the initial sphere. -/
theorem sublinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : R3 → V} (hd : ∀ᶠ x in infinity, DifferentiableAt ℝ f x)
    (ht : Tendsto (fderiv ℝ f) infinity (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in infinity, ‖f x‖ ≤ δ * ‖x‖ := by
  have hs : ∀ᶠ x in infinity, ‖fderiv ℝ f x‖ < δ/4 :=
    ht.norm.eventually (gt_mem_nhds (by simpa using (show 0 < δ/4 by positivity)))
  obtain ⟨R,hR,h⟩ := ADM.eventually_iff.mp (hd.and hs)
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:R3) (4*R)).exists_bound_of_continuousOn
    (show ContinuousOn f _ from fun x hx => by
      rw [mem_sphere_zero_iff_norm] at hx
      exact (h x (by linarith)).1.continuousAt.continuousWithinAt)
  filter_upwards [ADM.eventually_gt (4*R), ADM.eventually_gt (2*C/δ)] with x hx hx'
  have hx0 : 0 < ‖x‖ := by linarith
  let w := (4*R/‖x‖) • x
  have hw : ‖w‖ = 4*R := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  have ha : 0 ≤ ⟪w,x⟫ := by
    unfold w
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    positivity
  have hb (z) (hz : z ∈ segment ℝ w x) : R < ‖z‖ := by
    have ht := chord (by positivity : 0 < 4*R) hw.ge hx.le ha hz
    linarith
  have he := (convex_segment w x).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z (hb z hz)).1) (fun z hz => (h z (hb z hz)).2.le)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hg : ‖x-w‖ ≤ 2 * ‖x‖ := by linarith [norm_sub_le x w]
  have hw' := hC w (mem_sphere_zero_iff_norm.mpr hw)
  rw [div_lt_iff₀ hδ] at hx'
  linarith [norm_le_norm_sub_add (f x) (f w),mul_le_mul_of_nonneg_left hg hδ.le]

/-- Integration of `F` determines the radial leading term pointwise. -/
theorem radial (h : ClosedCoframe Q F) (hy : ∀ᶠ x in infinity, HasFDerivAt Y (F x) x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in infinity, ‖Y x - F x x‖ ≤ δ * ‖x‖ := by
  let f := fun x => Y x - F x x
  have hd : ∀ᶠ x in infinity, HasFDerivAt f (-(fderiv ℝ F x).flip x) x := by
    filter_upwards [h.smooth,hy] with x hs hx
    have he := hx.sub (((hs.differentiableAt (by simp)).hasFDerivAt).clm_apply
      (hasFDerivAt_id (𝕜:=ℝ) x))
    have hh : F x - (F x ∘L ContinuousLinearMap.id ℝ R3 + (fderiv ℝ F x).flip x) =
        -(fderiv ℝ F x).flip x := by
      rw [ContinuousLinearMap.comp_id]
      abel
    exact hh ▸ he
  apply sublinear (f:=f) (hd.mono fun _ hx => hx.differentiableAt) _ hδ
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h.derivative
  filter_upwards [hd] with x hx
  rw [hx.fderiv,norm_neg,mul_comm]
  exact ((fderiv ℝ F x).flip.le_opNorm _).trans
    (by rw [ContinuousLinearMap.opNorm_flip])

/-- On a fixed-ratio annulus the leading linear map may be frozen at a
single reference ray. Two non-obtuse chords suffice in every direction. -/
theorem angular (h : ClosedCoframe Q F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ x : R3, R/4 ≤ ‖x‖ → ‖x‖ ≤ 4*R →
      ‖F x - F (axis R)‖ ≤ δ := by
  obtain ⟨r,hr,hh⟩ := ADM.eventually_iff.mp (h.smooth.and
    (h.derivative.eventually (gt_mem_nhds (show 0 < δ/128 by positivity))))
  filter_upwards [eventually_gt_atTop (8*r)] with R hR
  have hp : 0 < R := by linarith
  have hd {x y : R3} (hx : R/4 ≤ ‖x‖) (hx' : ‖x‖ ≤ 4*R)
      (hy : R/4 ≤ ‖y‖) (hy' : ‖y‖ ≤ 4*R) (he : 0 ≤ ⟪x,y⟫) :
      ‖F y - F x‖ ≤ δ/2 := by
    have hz {z} (h : z ∈ segment ℝ x y) : R/8 ≤ ‖z‖ := by
      linarith [chord (by positivity : 0 < R/4) hx hy he h]
    have hb (z) (hs : z ∈ segment ℝ x y) : ‖fderiv ℝ F z‖ ≤ δ/(16*R) := by
      have hh' := (hh z (by linarith [hz hs])).2
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (hz hs) (norm_nonneg (fderiv ℝ F z))]
    have hi := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hs => (hh z (by linarith [hz hs])).1.differentiableAt (by simp))
      hb (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    refine hi.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (show ‖y-x‖ ≤ 8*R by linarith [norm_sub_le y x]) hδ.le]
  intro x hx hx'
  let b := R • ev 1
  have hb : ‖b‖ = R := by rw [show b = R • ev 1 from rfl,norm_smul,norm_ev,mul_one,
    Real.norm_of_nonneg hp.le]
  have hab : ⟪axis R,b⟫ = 0 := by
    unfold b
    rw [real_inner_smul_right,inner_ev_right]
    simp [axis,ev]
  have exists_bridge : ∃ z : R3, ‖z‖ = R ∧ 0 ≤ ⟪axis R,z⟫ ∧ 0 ≤ ⟪z,x⟫ := by
    rcases le_total 0 ⟪b,x⟫ with h₁|h₁
    · exact ⟨b,hb,hab.ge,h₁⟩
    exact ⟨-b,by rw [norm_neg,hb],by rw [inner_neg_right,hab];simp,
      by rw [inner_neg_left];exact neg_nonneg.mpr h₁⟩
  obtain ⟨z,hz,h₁,h₂⟩ := exists_bridge
  have ha := norm_axis hp.le
  have h₃ := hd (by linarith) (by linarith) (by linarith) (by linarith) h₁
  have h₄ := hd (by linarith) (by linarith) hx hx' h₂
  linarith [norm_sub_le_norm_sub_add_norm_sub (F x) (F z) (F (axis R))]

/-- Quantitative pointwise information for the inverse construction. -/
structure Good (Y : R3 → R3) (F : R3 → R3 →L[ℝ] R3) (x : R3) : Prop where
  regular : Regular (F x)
  derivative : HasFDerivAt Y (F x) x
  smooth : ContDiffAt ℝ ∞ Y x
  small : ‖Y x - F x x‖ ≤ 1/64 * ‖x‖

theorem good (h : ClosedCoframe Q F) (hq : FlatChart Q)
    (hy : ∀ᶠ x in infinity, HasFDerivAt Y (F x) x) :
    ∀ᶠ x in infinity, Good Y F x := by
  filter_upwards [h.regular hq,hy,h.smooth_primitive hy,
    h.radial hy (by norm_num : (0:ℝ)<1/64)] with x hr hd hs he
  exact ⟨hr,hd,hs,he⟩

theorem Good.bounds {x : R3} (h : Good Y F x) :
    ‖x‖/2 ≤ ‖Y x‖ ∧ ‖Y x‖ ≤ 2*‖x‖ := by
  have hr := h.regular x
  have hs := h.small
  have hh := norm_le_norm_sub_add (F x x) (Y x)
  rw [norm_sub_rev] at hh
  constructor <;> linarith [norm_le_norm_sub_add (Y x) (F x x),norm_nonneg x]

end ClosedCoframe

end StationaryEnds.Completion.Coupled.Ernst
