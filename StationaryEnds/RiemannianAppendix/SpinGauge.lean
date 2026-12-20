module

public import StationaryEnds.RiemannianAppendix.SpinIntegral

/-!
# Angular integrals and a change of tangent frame

On a band confined to a single angle chart the inhomogeneous
term in a rotation is the derivative of a periodic scalar. The
integral of that term vanishes by the torus divergence formula.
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

variable {R : Ramp} {Y N M Z : Plane → E3} {Q P : Plane → Basis2}
    {F c s : Plane → ℝ} {a b : ℤ} {z : Plane}
    {g : E3 → Bil3} (C : MetricConnection g)

def angleRatio (c s : Plane → ℝ) (z : Plane) := Real.arctan (s z / c z)

lemma angleRatio_smooth (hc : ContDiffAt ℝ 1 c z) (hs : ContDiffAt ℝ 1 s z) (h : c z ≠ 0) :
    ContDiffAt ℝ 1 (angleRatio c s) z :=
  Real.contDiff_arctan.contDiffAt.comp z (hs.div hc h)

lemma plane_line {u : Plane → ℝ} (hu : DifferentiableAt ℝ u z) (v : Plane) :
    HasDerivAt (fun t : ℝ => u (z + t • v)) (fderiv ℝ u z v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have h : DifferentiableAt ℝ u (z + (0:ℝ) • v) := by simpa
  simpa [Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt 0 hd

lemma angleRatio_deriv (hc : ContDiffAt ℝ 1 c z) (hs : ContDiffAt ℝ 1 s z)
    (h : c z ≠ 0) (hu : c z^2 + s z^2 = 1) (v : Plane) :
    fderiv ℝ (angleRatio c s) z v =
      c z * fderiv ℝ s z v - s z * fderiv ℝ c z v := by
  have hd := (plane_line (hs.differentiableAt (by simp)) v).div
    (plane_line (hc.differentiableAt (by simp)) v) (by simpa)
  have he := (Real.hasDerivAt_arctan _).comp 0 hd
  have hh := plane_line ((angleRatio_smooth hc hs h).differentiableAt (by simp)) v
  rw [hh.unique he]
  simp only [zero_smul,add_zero,Pi.div_apply]
  have hr : 1+(s z/c z)^2 = 1/c z^2 := by
    field_simp
    linarith
  rw [hr]
  field_simp

lemma angleRatio_periodic (hc : TorusMap c) (hs : TorusMap s) :
    TorusMap (angleRatio c s) := by
  constructor
  · intro z; simp [angleRatio,hc.1 z,hs.1 z]
  · intro z; simp [angleRatio,hc.2 z,hs.2 z]

lemma angular_potential (hc : TorusMap c) (hs : TorusMap s)
    (hc' : ∀ z, R.active (F z) → ContDiffAt ℝ 1 c z)
    (hs' : ∀ z, R.active (F z) → ContDiffAt ℝ 1 s z)
    (hu : ∀ z, R.active (F z) → c z^2+s z^2 = 1)
    (h : (∀ z, R.active (F z) → c z ≠ 0) ∨ (∀ z, R.active (F z) → s z ≠ 0)) :
    ∃ θ : Plane → ℝ, TorusMap θ ∧
      (∀ z, R.active (F z) → ContDiffAt ℝ 1 θ z) ∧
      ∀ z, R.active (F z) → ∀ v, fderiv ℝ θ z v =
        c z * fderiv ℝ s z v - s z * fderiv ℝ c z v := by
  rcases h with h|h
  · exact ⟨angleRatio c s,angleRatio_periodic hc hs,
      fun _ hz => angleRatio_smooth (hc' _ hz) (hs' _ hz) (h _ hz),
      fun _ hz => angleRatio_deriv (hc' _ hz) (hs' _ hz) (h _ hz) (hu _ hz)⟩
  have hp := angleRatio_periodic hs hc
  refine ⟨-angleRatio s c,⟨fun z => congrArg Neg.neg (hp.1 z),
    fun z => congrArg Neg.neg (hp.2 z)⟩,
    fun _ hz => (angleRatio_smooth (hs' _ hz) (hc' _ hz) (h _ hz)).neg,?_⟩
  intro z hz v
  rw [fderiv_neg,neg_apply,angleRatio_deriv (hs' _ hz) (hc' _ hz)
    (h _ hz) ((add_comm _ _).trans (hu z hz))]
  ring

theorem flux_rotation (hF : PeriodicLift F a b) (hY : ContDiff ℝ 1 Y)
    (hQ : ∀ z, R.active (F z) → ContDiffAt ℝ 1 Q z)
    (ho : ∀ z, R.active (F z) → Ortho (g (Y z)) (Q z))
    (hc : TorusMap c) (hs : TorusMap s)
    (hc' : ∀ z, R.active (F z) → ContDiffAt ℝ 1 c z)
    (hs' : ∀ z, R.active (F z) → ContDiffAt ℝ 1 s z)
    (hu : ∀ z, R.active (F z) → c z^2+s z^2 = 1)
    (ht : ∀ z, R.active (F z) → P z = Surface.turn (Q z) (c z) (s z))
    (h : (∀ z, R.active (F z) → c z ≠ 0) ∨ (∀ z, R.active (F z) → s z ≠ 0)) :
    R.flux F C Y P = R.flux F C Y Q := by
  obtain ⟨θ,hp,hθ,hd⟩ := angular_potential hc hs hc' hs' hu h
  apply (angular_controlled C hY hQ).exact hF hp hθ
  intro z hz v
  have ha := hF.smooth.continuous.continuousAt.eventually (Ramp.near_active hz)
  rw [hd _ hz,angular_turn C (hY.differentiable (by simp) z)
    ((hQ _ hz).differentiableAt (by simp)) (ha.mono ho)
    ((hc' _ hz).differentiableAt (by simp))
    ((hs' _ hz).differentiableAt (by simp)) (hu _ hz) (ha.mono ht)]
  ring

lemma pairField_periodic (h : BandFrame R F N M) : TorusMap (pairField N M) := by
  constructor
  · intro z; simp [pairField,h.axis.1 z,h.tangent.1 z]
  · intro z; simp [pairField,h.axis.2 z,h.tangent.2 z]

theorem flux_switch (hF : PeriodicLift F a b) (hY : ContDiff ℝ 1 Y)
    (hm : BandFrame R F N M) (hz : BandFrame R F N Z)
    (h : (∀ z, R.active (F z) → ⟪M z,Z z⟫ ≠ 0) ∨
      (∀ z, R.active (F z) → ⟪cross (N z) (M z),Z z⟫ ≠ 0)) :
    R.flux F C Y (liftPair g Y N Z) = R.flux F C Y (liftPair g Y N M) := by
  let c := fun z => ⟪M z,Z z⟫
  let s := fun z => ⟪cross (N z) (M z),Z z⟫
  have hc : TorusMap c := ⟨fun z => congrArg₂ (inner ℝ) (hm.tangent.1 z) (hz.tangent.1 z),
    fun z => congrArg₂ (inner ℝ) (hm.tangent.2 z) (hz.tangent.2 z)⟩
  have hs : TorusMap s :=
    ⟨fun z => congrArg₂ (inner ℝ) (congrArg Prod.snd ((pairField_periodic hm).1 z))
        (hz.tangent.1 z),
      fun z => congrArg₂ (inner ℝ) (congrArg Prod.snd ((pairField_periodic hm).2 z))
        (hz.tangent.2 z)⟩
  have hh (z) (ha : R.active (F z)) :=
    (hm.reference ha).switch (hz.reference ha)
  refine flux_rotation C hF hY (fun _ ha => hm.lifted C hY ha)
    (fun _ ha => (hm.reference ha).polar_ortho C _) hc hs
    (fun _ ha => (hm.smooth _ ha).inner ℝ (hz.smooth _ ha))
    (fun _ ha => (hm.pair_smooth ha).snd.inner ℝ (hz.smooth _ ha))
    (fun z ha => (hh z ha).1) ?_ h
  intro z ha
  rw [liftPair,lifted,(hh z ha).2,polar_turn C _ _ (hh z ha).1]
  rfl

end Spin

end StationaryEnds.RiemannianAppendix.Cut
