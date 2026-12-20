module

public import StationaryEnds.RiemannianAppendix.BlowdownLocalConnection

/-!
# Curvature under rescaled coordinate changes

The skew part of the differentiated connection relation eliminates the
third derivatives of the coordinate change. The curvature transforms
without any residual power of the constant scaling factor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Blowdown

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal RealInnerProductSpace

open MetricConnection

set_option maxSynthPendingDepth 8

namespace Chart

variable {g H : E3 → Bil3} {F : E3 → E3} {x : E3} {s : ℝ}

def R (H : E3 → Bil3) := Completion.Frame.curvature (MetricConnection.christoffel H)

lemma R_apply (H : E3 → Bil3) (x a b c : E3) :
    R H x a b c =
      let Γ := MetricConnection.christoffel H
      fderiv ℝ Γ x a b c - fderiv ℝ Γ x b a c + Γ x a (Γ x b c) - Γ x b (Γ x a c) :=
  rfl

lemma R_swap (H : E3 → Bil3) (x a b c : E3) :
    R H x a b c = -R H x b a c := by
  rw [R_apply,R_apply]
  dsimp only
  abel

lemma R_zero (H : E3 → Bil3) (x a c : E3) : R H x a a c = 0 := by
  rw [R_apply]
  simp

lemma third_deriv (hr : RegularAt F x) (a b c : E3) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fderiv ℝ F) (x + t • a) b c)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x a b c) 0 := by
  have hd := along_at (((hr.1.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)) a
  simpa using (hd.clm_apply (hasDerivAt_const _ b)).clm_apply (hasDerivAt_const _ c)

lemma gamma_deriv (hp : ∀ v, v ≠ 0 → 0 < H x v v) (h : ContDiffAt ℝ ∞ H x) (a b c : E3) :
    let Γ := MetricConnection.christoffel H
    HasDerivAt (fun t : ℝ => Γ (x + t • a) b c) (fderiv ℝ Γ x a b c) 0 := by
  have hd := along_at ((smooth hp h).differentiableAt (by simp)) a
  simpa using (hd.clm_apply (hasDerivAt_const _ b)).clm_apply (hasDerivAt_const _ c)

lemma transform_deriv (C : MetricConnection g) (hs : 0 < s)
    (hr : ∀ᶠ y in 𝓝 x, RegularAt F y) (a b c : E3) :
    let Γ := MetricConnection.christoffel (scaledPullback g s F)
    let L := fderiv ℝ F x
    let D := fderiv ℝ (fderiv ℝ F) x
    D a (Γ x b c) + L (fderiv ℝ Γ x a b c) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x a b c +
        (fderiv ℝ C.Γ (F x) (L a) (L b) (L c) +
          C.Γ (F x) (D a b) (L c) + C.Γ (F x) (L b) (D a c)) := by
  have hx := hr.self_of_nhds
  have h₁ := along_at ((hx.1.fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)) a
  have h₂ := gamma_deriv (pull_positive C hs hx) (smooth_pullback C.smooth hx.1) a b c
  have hl := h₁.clm_apply h₂
  have hq := along_at (hx.1.differentiableAt (by simp)) a
  have hh := (third_deriv hx a b c).fun_add (C.connection_rule hq
    (tangent_deriv hx a b) (tangent_deriv hx a c))
  simp only [zero_smul,add_zero] at hl hh
  have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝 (0:ℝ)) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • a) := by fun_prop
    simpa only [zero_smul,add_zero] using hc.tendsto 0
  exact hl.unique (hh.congr_of_eventuallyEq ((ht.eventually hr).mono fun _ hy =>
    transform C hs hy b c))

theorem natural (C : MetricConnection g) (hs : 0 < s)
    (hr : ∀ᶠ y in 𝓝 x, RegularAt F y) (a b c : E3) :
    fderiv ℝ F x (R (scaledPullback g s F) x a b c) =
      C.curvature (F x) (fderiv ℝ F x a) (fderiv ℝ F x b) (fderiv ℝ F x c) := by
  have hx := hr.self_of_nhds
  have h₁ := transform_deriv C hs hr a b c
  have h₂ := transform_deriv C hs hr b a c
  dsimp only at h₁ h₂
  have h₃ := (hx.1.isSymmSndFDerivAt (by simp)).eq b a
  have h₄ := ((hx.1.fderiv_right (m := ∞)
    (by simp)).isSymmSndFDerivAt (by simp)).eq b a
  rw [h₃,h₄] at h₂
  rw [R_apply,MetricConnection.curvature]
  dsimp only
  rw [map_sub,map_add,map_sub,eq_sub_of_add_eq' h₁,eq_sub_of_add_eq' h₂,
    transform C hs hx,transform C hs hx,second,second,transform C hs hx,
    transform C hs hx,second,second,map_add,map_add]
  abel

end Chart

end StationaryEnds.RiemannianAppendix.Blowdown
