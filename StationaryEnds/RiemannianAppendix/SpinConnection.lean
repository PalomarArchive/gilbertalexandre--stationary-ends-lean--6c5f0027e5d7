module

public import StationaryEnds.RiemannianAppendix.SpinEstimate

/-!
# Angular connection along a parametrization

The two tangent frames can live over any normed parameter space.
The connection form takes values on that space, including vectors
which point across a torus coordinate seam.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

open Degree renaming triple → det3

set_option maxHeartbeats 600000

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E3 → Bil3} (C : MetricConnection g) {x : E}
    {Y A B : E → E3} {Q P : E → Basis2} {c s : E → ℝ}

def along (Y A : E → E3) (x : E) : E →L[ℝ] E3 :=
  fderiv ℝ A x + (C.Γ (Y x) (A x)).comp (fderiv ℝ Y x)

def angular (Y : E → E3) (Q : E → Basis2) (x : E) : E →L[ℝ] ℝ :=
  (g (Y x) (Q x).2).comp (along C Y (fun y => (Q y).1) x)

def pairField (N A : E → E3) (x : E) : Basis2 := (A x,cross (N x) (A x))

lemma Pair.reference {u v : E3} (h : Pair u v) : Surface.Reference u (v,cross u v) :=
  canonical h.1 h.2 h.3

lemma along_apply (Y A : E → E3) (x v : E) :
    along C Y A x v = fderiv ℝ A x v + C.Γ (Y x) (fderiv ℝ Y x v) (A x) := by
  rw [along,add_apply,ContinuousLinearMap.comp_apply,C.torsion]

lemma angular_apply (Y : E → E3) (Q : E → Basis2) (x v : E) :
    angular C Y Q x v = g (Y x) (Q x).2 (along C Y (fun y => (Q y).1) x v) := rfl

lemma along_continuous (hY : ContDiffAt ℝ 1 Y x) (hA : ContDiffAt ℝ 1 A x) :
    ContinuousAt (along C Y A) x :=
  (hA.continuousAt_fderiv (by simp)).add
    (((C.smoothΓ.continuous.continuousAt.comp hY.continuousAt).clm_apply hA.continuousAt).clm_comp
      (hY.continuousAt_fderiv (by simp)))

lemma angular_continuous (hY : ContDiffAt ℝ 1 Y x) (hQ : ContDiffAt ℝ 1 Q x) :
    ContinuousAt (angular C Y Q) x :=
  ((C.smooth.continuous.continuousAt.comp hY.continuousAt).clm_apply
    hQ.snd.continuousAt).clm_comp (along_continuous C hY hQ.fst)

lemma along_metric (hY : DifferentiableAt ℝ Y x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (u : E) :
    fderiv ℝ (fun y => g (Y y) (A y) (B y)) x u =
      g (Y x) (along C Y A x u) (B x) + g (Y x) (A x) (along C Y B x u) := by
  have hd := (C.smooth.differentiable (by simp) (Y x)).hasFDerivAt.comp x hY.hasFDerivAt
  have he := ((hd.clm_apply hA.hasFDerivAt).clm_apply hB.hasFDerivAt).fderiv
  simp only [Function.comp_apply] at he
  rw [he]
  simp [C.metric,along_apply]
  ring

lemma along_perp (hY : DifferentiableAt ℝ Y x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    {c : ℝ} (h : ∀ᶠ y in 𝓝 x, g (Y y) (A y) (B y) = c) (v : E) :
    g (Y x) (B x) (along C Y A x v) =
      -g (Y x) (A x) (along C Y B x v) := by
  have he : (fun y => g (Y y) (A y) (B y)) =ᶠ[𝓝 x] fun _ => c := h
  have hh := along_metric C hY hA hB v
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply,C.symm _ (along _ _ _ _ _)] at hh
  linarith

lemma along_self (hY : DifferentiableAt ℝ Y x) (hA : DifferentiableAt ℝ A x)
    {c : ℝ} (h : ∀ᶠ y in 𝓝 x, g (Y y) (A y) (A y) = c) (v : E) :
    g (Y x) (A x) (along C Y A x v) = 0 := by
  linarith [along_perp C hY hA hA h v]

lemma along_pull {Q : E3 → E3} (hY : DifferentiableAt ℝ Y x)
    (hQ : DifferentiableAt ℝ Q (Y x)) (v : E) :
    along C Y (Q ∘ Y) x v = C.covD Q (Y x) (fderiv ℝ Y x v) := by
  rw [along_apply,C.covD_apply,fderiv_comp x hQ hY]
  rfl

lemma along_turn (hq : DifferentiableAt ℝ Q x) (hc : DifferentiableAt ℝ c x)
    (hs : DifferentiableAt ℝ s x) (h : ∀ᶠ y in 𝓝 x, P y = Surface.turn (Q y) (c y) (s y))
    (v : E) :
    along C Y (fun y => (P y).1) x v =
      fderiv ℝ c x v • (Q x).1 + fderiv ℝ s x v • (Q x).2 +
      (c x • along C Y (fun y => (Q y).1) x v +
        s x • along C Y (fun y => (Q y).2) x v) := by
  have he : (fun y => (P y).1) =ᶠ[𝓝 x] c • (fun y => (Q y).1) + s • (fun y => (Q y).2) :=
    h.mono fun _ hy => congrArg Prod.fst hy
  have hd := ((hc.hasFDerivAt.smul hq.fst.hasFDerivAt).add
    (hs.hasFDerivAt.smul hq.snd.hasFDerivAt)).fderiv
  have hh : (P x).1 = c x • (Q x).1 + s x • (Q x).2 := he.self_of_nhds
  rw [along_apply,he.fderiv_eq,hh,hd,along_apply,along_apply]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul]
  module

lemma angular_turn (hY : DifferentiableAt ℝ Y x) (hQ : DifferentiableAt ℝ Q x)
    (ho : ∀ᶠ y in 𝓝 x, Ortho (g (Y y)) (Q y))
    (hc : DifferentiableAt ℝ c x) (hs : DifferentiableAt ℝ s x)
    (hcs : c x^2 + s x^2 = 1)
    (h : ∀ᶠ y in 𝓝 x, P y = Surface.turn (Q y) (c y) (s y)) (v : E) :
    angular C Y P x v = angular C Y Q x v +
      c x * fderiv ℝ s x v - s x * fderiv ℝ c x v := by
  have ha := along_self C hY hQ.fst (ho.mono fun _ h => h.aa) v
  have hb := along_self C hY hQ.snd (ho.mono fun _ h => h.bb) v
  have hab := along_perp C hY hQ.snd hQ.fst (ho.mono fun _ h => h.ba) v
  have hp : (P x).2 = (-s x) • (Q x).1 + c x • (Q x).2 :=
    congrArg Prod.snd h.self_of_nhds
  have hx := ho.self_of_nhds
  rw [angular_apply,angular_apply,along_turn C hQ hc hs h,hp]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,ha,hb,hab,
    hx.aa,hx.ab,hx.ba,hx.bb]
  linear_combination (g (Y x) (Q x).2 (along C Y (fun y => (Q y).1) x v)) * hcs

lemma angular_pull {U : Surface.Frame} (hY : DifferentiableAt ℝ Y x)
    (hU : DifferentiableAt ℝ U (Y x))
    (ho : ∀ᶠ y in 𝓝 (Y x), Ortho (g y) (U y)) (v : E) :
    angular C Y (U ∘ Y) x v = -connection C U (Y x) (fderiv ℝ Y x v) := by
  have hh := perpendicular_pair C hU.fst hU.snd
    (ho.mono fun _ h => h.ab) (fderiv ℝ Y x v)
  rw [angular_apply]
  change g (Y x) (U (Y x)).2 (along C Y (first U ∘ Y) x v) = _
  rw [along_pull C hY (show DifferentiableAt ℝ (first U) (Y x) from hU.fst)]
  exact hh

lemma angular_flat (N A Y : E → E3) (x v : E) :
    angular Blowdown.Round.flatConn Y (pairField N A) x v = alpha N A x v := by
  simp [angular_apply,along_apply,Blowdown.Round.flatConn,pairField]
  rfl

end Spin

end StationaryEnds.RiemannianAppendix.Cut
