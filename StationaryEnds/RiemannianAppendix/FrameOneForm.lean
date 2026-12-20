module

public import StationaryEnds.RiemannianAppendix.SurfaceFrames

/-!
# Connection forms and changes of local frame

The connection form is evaluated on ambient coordinate vectors.
For a common rotation of two orthonormal frames the inhomogeneous
terms agree, including their signs.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real



open scoped ContDiff RealInnerProductSpace
open MetricConnection

namespace Cut.Surface

abbrev Frame := E3 → Basis2

def first (Q : Frame) (x : E3) := (Q x).1
def second (Q : Frame) (x : E3) := (Q x).2

variable {g : E3 → Bil3} (C : MetricConnection g)
variable {x : E3} {A B : E3 → E3} {Q P : Frame}

def connection (Q : Frame) : Stokes.Form E3 := fun y =>
  (g y (first Q y)).comp (C.covD (second Q) y)

theorem connection_apply (Q : Frame) (x v : E3) :
    connection C Q x v = g x (first Q x) (C.covD (second Q) x v) := rfl

theorem form_smooth (hq : ContDiffAt ℝ ∞ Q x) :
    ContDiffAt ℝ ∞ (connection C Q) x :=
  (C.smooth.contDiffAt.clm_apply hq.fst).clm_comp
    ((hq.snd.fderiv_right (by simp)).add (C.smoothΓ.contDiffAt.clm_apply hq.snd))

include C

theorem metric_derivative (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (u : E3) :
    fderiv ℝ (fun y => g y (A y) (B y)) x u =
      g x (C.covD A x u) (B x) + g x (A x) (C.covD B x u) := by
  have he := (((C.smooth.differentiable (by simp) x).hasFDerivAt.clm_apply
    hA.hasFDerivAt).clm_apply hB.hasFDerivAt).fderiv
  rw [he]
  simp [C.metric,C.covD_apply]
  ring

theorem perpendicular_pair (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    {c : ℝ} (h : ∀ᶠ y in 𝓝 x, g y (A y) (B y) = c) (v : E3) :
    g x (B x) (C.covD A x v) = -g x (A x) (C.covD B x v) := by
  have he : (fun y => g y (A y) (B y)) =ᶠ[𝓝 x] fun _ => c := h
  have hh := metric_derivative C hA hB v
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply,C.symm x (C.covD A x v)] at hh
  linarith

theorem length_derivative (hA : DifferentiableAt ℝ A x) {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, g y (A y) (A y) = c) (u : E3) :
    g x (A x) (C.covD A x u) = 0 := by
  linarith [perpendicular_pair C hA hA h u]

variable {c s : E3 → ℝ}

theorem derivative_turn (hq : DifferentiableAt ℝ Q x)
    (hc : DifferentiableAt ℝ c x) (hs : DifferentiableAt ℝ s x)
    (h : ∀ᶠ y in 𝓝 x, P y = turn (Q y) (c y) (s y)) (v : E3) :
    C.covD (second P) x v =
      (-fderiv ℝ s x v) • first Q x + fderiv ℝ c x v • second Q x +
      ((-s x) • C.covD (first Q) x v + c x • C.covD (second Q) x v) := by

  have he : second P =ᶠ[𝓝 x] (-s) • first Q + c • second Q :=
    h.mono fun _ hy => congrArg Prod.snd hy
  have ha : DifferentiableAt ℝ (first Q) x := hq.fst
  have hb : DifferentiableAt ℝ (second Q) x := hq.snd
  have hd := ((hs.hasFDerivAt.neg.smul ha.hasFDerivAt).add
    (hc.hasFDerivAt.smul hb.hasFDerivAt)).fderiv
  have h₀ : second P x = (-s x) • first Q x + c x • second Q x := he.self_of_nhds
  rw [C.covD_apply,he.fderiv_eq,h₀,hd,C.covD_apply,C.covD_apply]
  simp only [Pi.neg_apply,add_apply,neg_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul]
  module

theorem connection_turn (hq : DifferentiableAt ℝ Q x)
    (ho : ∀ᶠ y in 𝓝 x, Ortho (g y) (Q y))
    (hc : DifferentiableAt ℝ c x) (hs : DifferentiableAt ℝ s x)
    (hcs : c x^2+s x^2 = 1)
    (h : ∀ᶠ y in 𝓝 x, P y = turn (Q y) (c y) (s y)) (v : E3) :
    connection C P x v =
      connection C Q x v + s x * fderiv ℝ c x v - c x * fderiv ℝ s x v := by
  have ha : DifferentiableAt ℝ (first Q) x := hq.fst
  have hb : DifferentiableAt ℝ (second Q) x := hq.snd
  have H := ho.self_of_nhds
  have h₁ := length_derivative C ha (ho.mono fun _ h => h.aa) v
  have h₂ := length_derivative C hb (ho.mono fun _ h => h.bb) v
  have h₃ := perpendicular_pair C ha hb (ho.mono fun _ h => h.ab) v

  have hf : first P x = c x • first Q x + s x • second Q x :=
    congrArg Prod.fst h.self_of_nhds
  have h₄ : g x (first Q x) (first Q x) = 1 := H.aa
  have h₅ : g x (first Q x) (second Q x) = 0 := H.ab
  have h₆ : g x (second Q x) (first Q x) = 0 := H.ba
  have h₇ : g x (second Q x) (second Q x) = 1 := H.bb
  rw [connection_apply,connection_apply,derivative_turn C hq hc hs h,hf]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  linear_combination g x (first Q x) (C.covD (second Q) x v) * hcs


theorem connection_differential (hq : ContDiffAt ℝ ∞ Q x) (u v : E3) :
    fderiv ℝ (connection C Q) x u v =
      g x (C.covD (C.covAlong (second Q) v) x u) (first Q x) +
      g x (C.covD (second Q) x v) (C.covD (first Q) x u) := by
  have ha : ContDiffAt ℝ ∞ (first Q) x := hq.fst
  have hb : ContDiffAt ℝ ∞ (second Q) x := hq.snd
  have hd := (form_smooth C hq).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)).fderiv
  have hf : (fun y => connection C Q y v) = fun y =>
      g y (C.covAlong (second Q) v y) (first Q y) :=
    funext fun y => C.symm _ _ _
  have hh := metric_derivative C
    ((C.covAlong_smooth hb v).differentiableAt (by simp)) (ha.differentiableAt (by simp)) u
  rw [← hf,he] at hh
  simpa only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add,
    ContinuousLinearMap.flip_apply,covAlong] using hh


theorem connection_exterior (hq : ContDiffAt ℝ ∞ Q x) (u v : E3) :
    fderiv ℝ (connection C Q) x u v - fderiv ℝ (connection C Q) x v u =
      g x (C.curvature x u v (second Q x)) (first Q x) +
        g x (C.covD (second Q) x v) (C.covD (first Q) x u) -
        g x (C.covD (second Q) x u) (C.covD (first Q) x v) := by
  have hb : ContDiffAt ℝ ∞ (second Q) x := hq.snd
  rw [connection_differential C hq,connection_differential C hq,
    ← C.covAlong_commute hb,map_sub,sub_apply]
  ring

end Cut.Surface

end StationaryEnds.RiemannianAppendix
