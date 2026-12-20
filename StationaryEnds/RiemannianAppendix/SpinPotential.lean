module

public import StationaryEnds.RiemannianAppendix.SpinConnection

/-!
# Pulling back the transgression

A common rotation changes the two angular forms by the same
additive term. Their difference pulls back through immersions and
is smooth on the locus of regular phases.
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

open Surface Blowdown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E3 → Bil3} (C : MetricConnection g) {x : E}
    {Y A B : E → E3} {Q P : E → Basis2}

def lifted (g : E3 → Bil3) (Y : E → E3) (Q : E → Basis2) (x : E) := Surface.polar (g (Y x)) (Q x)

def change (Y : E → E3) (Q : E → Basis2) (x : E) : E →L[ℝ] ℝ :=
  angular Round.flatConn Y Q x - angular C Y (lifted g Y Q) x

include C in
lemma lifted_smooth {p : ℕ∞ω} (hp : p ≤ ∞) {n : E3}
    (h : Surface.Reference n (Q x)) (hY : ContDiffAt ℝ p Y x) (hQ : ContDiffAt ℝ p Q x) :
    ContDiffAt ℝ p (lifted g Y Q) x := by
  have h₁ := h.positive_first C (Y x)
  have h₂ := h.positive_second C (Y x)
  have h₃ := h.area_pos C (Y x)
  have hg := (C.smooth.of_le hp).contDiffAt.comp x hY
  have ha := (hg.clm_apply hQ.fst).clm_apply hQ.fst
  have hb := (hg.clm_apply hQ.snd).clm_apply hQ.snd
  have hc := (hg.clm_apply hQ.fst).clm_apply hQ.snd
  have hr : ContDiffAt ℝ p (fun y => areaRatio (g (Y y)) (Q y)) x :=
    ((ha.mul hb).sub (hc.pow 2)).sqrt (h.det_pos C (Y x)).ne'
  have hs : ContDiffAt ℝ p (fun y => scale (g (Y y)) (Q y)) x :=
    hr.mul (((ha.add hb).add ((contDiffAt_const (c := (2:ℝ))).mul hr)).sqrt
      (by dsimp; positivity))
  exact (hs.inv (h.scale_pos C (Y x)).ne').smul
    ((((hb.add hr).smul hQ.fst).add (hc.neg.smul hQ.snd)).prodMk
      ((hc.neg.smul hQ.fst).add ((ha.add hr).smul hQ.snd)))

lemma change_switch (hY : ContDiffAt ℝ 1 Y x) (hQ : ContDiffAt ℝ 1 Q x)
    (hP : ContDiffAt ℝ 1 P x)
    (hq : ∀ᶠ y in 𝓝 x, Surface.Reference (A y) (Q y))
    (hp : ∀ᶠ y in 𝓝 x, Surface.Reference (A y) (P y)) :
    change C Y P x = change C Y Q x := by
  let c := fun y => ⟪(Q y).1,(P y).1⟫
  let s := fun y => ⟪(Q y).2,(P y).1⟫
  have hc : DifferentiableAt ℝ c x := (hQ.fst.inner ℝ hP.fst).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ s x := (hQ.snd.inner ℝ hP.fst).differentiableAt (by simp)
  have he : ∀ᶠ y in 𝓝 x, c y^2+s y^2 = 1 ∧ P y = Surface.turn (Q y) (c y) (s y) :=
    (hq.and hp).mono fun _ h => h.1.switch h.2
  have hl : ∀ᶠ y in 𝓝 x, lifted g Y P y = Surface.turn (lifted g Y Q y) (c y) (s y) := by
    filter_upwards [he] with y hy
    unfold lifted
    rw [hy.2,polar_turn C _ _ hy.1]
  have hd := hY.differentiableAt (by simp)
  have hg := (lifted_smooth C (by simp) hq.self_of_nhds hY hQ).differentiableAt (by simp)
  ext v
  have h₁ := angular_turn C hd hg (hq.mono fun y h => h.polar_ortho C (Y y))
    hc hs he.self_of_nhds.1 hl v
  have h₂ := angular_turn Round.flatConn hd (hQ.differentiableAt (by simp))
    (hq.mono fun _ h => h.toOrtho) hc hs he.self_of_nhds.1 (he.mono fun _ h => h.2) v
  simp only [change,sub_apply,h₁,h₂]
  ring

variable {N : E3 → E3} {z : E3} {v : E3}

lemma change_pull {U : Surface.Frame} (hY : DifferentiableAt ℝ Y x)
    (hU : ContDiffAt ℝ 1 U (Y x))
    (ho : ∀ᶠ y in 𝓝 (Y x), Surface.Reference (N y) (U y)) (v : E) :
    change C Y (U ∘ Y) x v = difference C U (Y x) (fderiv ℝ Y x v) := by
  have h₁ := angular_pull Round.flatConn hY (hU.differentiableAt (by simp))
    (ho.mono fun _ h => h.toOrtho) v
  have h₂ := angular_pull C hY (U := lift g U)
    ((lifted_smooth C (by simp) ho.self_of_nhds (contDiffAt_id (x:=Y x)) hU).differentiableAt (by simp))
    (ho.mono fun _ h => h.polar_ortho C _) v
  change angular Round.flatConn Y (U ∘ Y) x v - angular C Y (lift g U ∘ Y) x v =
    connection C (lift g U) (Y x) (fderiv ℝ Y x v) -
      connection Round.flatConn U (Y x) (fderiv ℝ Y x v)
  rw [h₁,h₂]
  ring

lemma smooth_ref {p : ℕ∞ω} (hp : p ≤ ∞) (hn : ContDiffAt ℝ p N z)
    (hv : Surface.project N z v ≠ 0) :
    ContDiffAt ℝ p (reference N v) z := by
  have hs : ContDiffAt ℝ p (fun y => Surface.project N y v) z :=
    contDiffAt_const.sub ((contDiffAt_const.inner ℝ hn).smul hn)
  have ha := ((hs.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul hs
  exact ha.prodMk ((smooth_cross.of_le hp).contDiffAt.comp z (hn.prodMk ha))

lemma local_ref (hn : ContDiffAt ℝ 1 N z)
    (hu : ∀ᶠ y in 𝓝 z, ‖N y‖ = 1) (hv : Surface.project N z v ≠ 0) :
    ∀ᶠ y in 𝓝 z, Surface.project N y v ≠ 0 ∧ Surface.Reference (N y) (reference N v y) := by
  have hc : ContinuousAt (fun y => Surface.project N y v) z :=
    continuousAt_const.sub (((continuousAt_const (y := v)).inner (𝕜 := ℝ)
      hn.continuousAt).smul hn.continuousAt)
  filter_upwards [hu,hc.eventually_ne hv] with y hy h
  exact ⟨h,reference_basis hy h⟩

lemma transgression_pull (hY : ContDiffAt ℝ 1 Y x)
    (hn : ContDiffAt ℝ 1 N (Y x)) (hu : ∀ᶠ y in 𝓝 (Y x), ‖N y‖ = 1)
    (hP : ContDiffAt ℝ 1 P x)
    (hp : ∀ᶠ y in 𝓝 x, Surface.Reference (N (Y y)) (P y)) (u : E) :
    Surface.transgression C N (Y x) (fderiv ℝ Y x u) = change C Y P x u := by
  let v := seed (N (Y x))
  have hv : Surface.project N (Y x) v ≠ 0 := seed_ne N _
  have hr := smooth_ref (by simp) hn hv
  have hh := (local_ref hn hu hv).mono fun _ h => h.2
  have hq : ∀ᶠ y in 𝓝 x, Surface.Reference ((N ∘ Y) y) ((reference N v ∘ Y) y) :=
    hY.continuousAt.eventually hh
  rw [change_switch C hY (hr.comp x hY) hP hq hp,
    change_pull C (hY.differentiableAt (by simp)) hr hh]
  rfl

lemma transgression_germ (hn : ContDiffAt ℝ 1 N z)
    (hu : ∀ᶠ y in 𝓝 z, ‖N y‖ = 1) (hv : Surface.project N z v ≠ 0) :
    Surface.transgression C N =ᶠ[𝓝 z] difference C (reference N v) := by
  have he := local_ref hn hu hv
  filter_upwards [he,he.eventually_nhds,hn.eventually (by simp),hu.eventually_nhds]
    with y hy hy' hd hu'
  ext w
  have hr := smooth_ref (by simp) hd hy.1
  have hh := hy'.mono fun _ h => h.2
  have ht := transgression_pull C (P := reference N v ∘ id) (contDiffAt_id (x:=y)) hd hu'
    (hr.comp y contDiffAt_id) hh w
  rw [change_pull C (U:=reference N v) (N:=N) (differentiableAt_id (x:=y)) hr hh] at ht
  simpa using ht

lemma transgression_regular (hn : ContDiffAt ℝ ∞ N z)
    (hu : ∀ᶠ y in 𝓝 z, ‖N y‖ = 1) :
    ContDiffAt ℝ ∞ (Surface.transgression C N) z := by
  have hv := seed_ne N z
  have hr := reference_smooth hn hv
  have h := difference_smooth C hr (reference_basis hu.self_of_nhds hv)
  exact h.congr_of_eventuallyEq (transgression_germ C (hn.of_le (by simp)) hu hv)

end Spin

end StationaryEnds.RiemannianAppendix.Cut
