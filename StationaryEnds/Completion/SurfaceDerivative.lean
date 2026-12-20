module

public import StationaryEnds.Completion.SurfaceWeak
public import StationaryEnds.Completion.SurfaceTube

/-!
# Tangential derivatives of layer integrals

Evaluating the differential on the tangent projection gives an ambient
covector with the correct norm growth. The layer and its projected
differential are weak kernels, so their integrals depend continuously on
the regularization parameter and the center point.
-/

@[expose] public section

namespace StationaryEnds.RiemannianAppendix.Cut.Surface

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {S : Set E3} {N : E3 → E3} {C : ℝ} {σ : Measure S} {f : Family}
variable {t : ℝ} {x y : E3}

def tangent (N : E3 → E3) (x : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (N x)).smulRight (N x)

theorem tangent_apply (N : E3 → E3) (x v : E3) : tangent N x v = project N x v := by
  simp [tangent,project,real_inner_comm v]

theorem Embedded.tangent_smooth (G : Embedded S N) (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (tangent N) x := by
  have hN := G.smooth hx
  have hd := (innerSL ℝ).contDiff.contDiffAt.comp _ hN
  exact contDiffAt_const.sub (((ContinuousLinearMap.smulRightL ℝ E3 E3).contDiff.contDiffAt.comp
    _ hd).clm_apply hN)

def insertTangent (N : E3 → E3) (x : E3) : E3 →L[ℝ] ℝ × E3 × E3 :=
  ((0 : E3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] E3))).comp (tangent N x)

theorem Embedded.tangent_cont (G : Embedded S N) (hx : x ∈ S) :
    ContinuousAt (insertTangent N) x := by
  have hh := (G.tangent_smooth hx).continuousAt
  exact continuousAt_const.clm_comp hh

def diff (f : Family) (N : E3 → E3) (t : ℝ) (x y : E3) : E3 →L[ℝ] ℝ :=
  (fderiv ℝ (together f) (t,x,y)).comp (insertTangent N x)

theorem diff_eq (h : ContDiffAt ℝ 1 (together f) (t,x,y)) (v : E3) :
    diff f N t x y v = fderiv ℝ (fun z => f t z y) x (project N x v) := by
  rw [first_fderiv h,← tangent_apply]
  simp [diff,insertTangent]

abbrev Density (S : Set E3) := C(S,ℝ)

def scalar (f : Family) (h : Density S) (p : Center S) (y : S) : ℝ :=
  f p.1 p.2 y * h y

def derivative (f : Family) (N : E3 → E3) (h : Density S) (p : Center S) (y : S) :
    E3 →L[ℝ] ℝ := h y • diff f N p.1 p.2 y

theorem Mild.scalar_weak (T : Mild S N f) (G : Embedded S N) (h : Density S) :
    Weak S (scalar f h) := by
  have := isCompact_iff_compactSpace.mp G.compact
  obtain ⟨A,hA,a⟩ := T.size
  refine ⟨?_,A * (‖h‖+1),by positivity,?_⟩
  · rintro ⟨t,x⟩ y he
    have hn : x.val ≠ y.val := fun e => he (Subtype.ext e)
    have hc := (T.joint _ t.property _ x.property _ y.property
      (add_pos_of_pos_of_nonneg (chord_pos hn) t.property.1)).continuousAt
    exact (hc.comp (x := ((t,x),y)) (f := fun p : Center S × S => (p.1.1.val,p.1.2.val,p.2.val))
      (by fun_prop)).mul (h.continuous.comp continuous_snd).continuousAt
  · rintro ⟨t,x⟩ y
    simp only [scalar,norm_mul,Subtype.dist_eq,dist_eq_norm]
    rw [mul_right_comm]
    exact mul_le_mul (a _ t.property _ x.property _ y.property)
      ((h.norm_coe_le_norm y).trans (by linarith)) (norm_nonneg _) hA.le

theorem Regular.derivative_weak (T : Regular S N f) (G : Embedded S N) (h : Density S) :
    Weak S (derivative f N h) := by
  have := isCompact_iff_compactSpace.mp G.compact
  obtain ⟨A,hA,a⟩ := T.slope
  refine ⟨?_,(‖h‖+1)*A,by positivity,?_⟩
  · rintro ⟨t,x⟩ y he
    have hn : x.val ≠ y.val := fun e => he (Subtype.ext e)
    have hc := (T.joint _ t.property _ x.property _ y.property
      (add_pos_of_pos_of_nonneg (chord_pos hn) t.property.1)).continuousAt_fderiv one_ne_zero
    exact (h.continuous.comp continuous_snd).continuousAt.smul
      ((hc.comp (x := ((t,x),y)) (f := fun p : Center S × S => (p.1.1.val,p.1.2.val,p.2.val))
        (by fun_prop)).clm_comp ((G.tangent_cont x.property).comp (x := ((t,x),y))
          (f := fun p : Center S × S => p.1.2.val) (by fun_prop)))
  · rintro ⟨t,x⟩ y
    simp only [derivative,norm_smul,mul_assoc]
    apply mul_le_mul ((h.norm_coe_le_norm y).trans (by linarith)) _ (by positivity) (by positivity)
    by_cases he : x = y
    · simp [he,hA.le]
    have hd := dist_pos.mpr he
    rw [← le_div_iff₀ hd]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hn : x.val ≠ y.val := fun e => he (Subtype.ext e)
    have hc := T.joint _ t.property _ x.property _ y.property
      (add_pos_of_pos_of_nonneg (chord_pos hn) t.property.1)
    rw [diff_eq hc,Real.norm_eq_abs,le_div_iff₀ hd,Subtype.dist_eq,dist_eq_norm]
    have hu := G.unit x.property
    have hv' := (project_norm hu v).trans hv.le
    by_cases ht : 0 < t.val
    · exact a _ ⟨ht,t.property.2⟩ _ x.property _ y.property _ hv' (project_normal hu v)
    have he' : t.val = 0 := le_antisymm (le_of_not_gt ht) t.property.1
    have hi : ContinuousAt (fun s : ℝ =>
        |Surface.diff f N s x y v| * ‖x.val-y.val‖) t.val := by
      have hh := hc.continuousAt_fderiv one_ne_zero
      unfold Surface.diff
      exact ((((hh.comp (x := t.val) (f := fun s : ℝ => (s,x.val,y.val)) (by fun_prop)).clm_comp
        continuousAt_const).clm_apply continuousAt_const).abs).mul continuousAt_const
    rw [← diff_eq hc]
    have hl := hi.continuousWithinAt (s := Ioi t.val)
    apply le_of_tendsto hl
    rw [he']
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with s hs hs'
    have hm := T.joint s ⟨(show 0 < s from hs).le,(show s < 1 from hs').le⟩ _ x.property _
      y.property (add_pos_of_nonneg_of_pos (chord_nn x y) hs)
    rw [diff_eq hm]
    exact a _ ⟨hs,(show s < 1 from hs').le⟩ _ x.property _ y.property _ hv' (project_normal hu v)

end

end StationaryEnds.RiemannianAppendix.Cut.Surface
