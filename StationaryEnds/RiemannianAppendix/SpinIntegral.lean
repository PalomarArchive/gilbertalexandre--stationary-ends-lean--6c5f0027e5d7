module

public import StationaryEnds.RiemannianAppendix.SpinTrace

/-!
# Weighted connection integrals on tori

The phase differential localizes all angular integrals to the
regular set. There the pointwise expressions are continuous. Across
the complementary set they vanish on open neighborhoods.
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

variable {R : Ramp} {Y N M Z : Plane → E3} {Q : Plane → Basis2}
    {F : Plane → ℝ} {a b : ℤ} {z : Plane} {A : Plane → Plane → ℝ}
    {g : E3 → Bil3} (C : MetricConnection g)

def Ramp.line (R : Ramp) (F : Plane → ℝ) (A : Plane → Plane → ℝ) (z : Plane) :=
  wedge (R.degree ∘ F) A z (1,0) (0,1)

def Ramp.total (R : Ramp) (F : Plane → ℝ) (A : Plane → Plane → ℝ) :=
  ∫ z in square, R.line F A z

def Controlled (R : Ramp) (F : Plane → ℝ) (A : Plane → Plane → ℝ) : Prop :=
  ∀ z, R.active (F z) → ∀ v, ContinuousAt (fun y => A y v) z

def Ramp.flux (R : Ramp) (F : Plane → ℝ) (C : MetricConnection g)
    (Y : Plane → E3) (Q : Plane → Basis2) :=
  R.total F (fun z v => angular C Y Q z v)

lemma Ramp.line_off (R : Ramp) (hF : Continuous F) (A : Plane → Plane → ℝ)
    (hz : ¬ R.active (F z)) : ∀ᶠ y in 𝓝 z, R.line F A y = 0 := by
  rcases R.support (hF.continuousAt (x:=z)) with h | h
  · exact False.elim (hz h)
  filter_upwards [h] with y hy
  simp [line,wedge,hy]

lemma Controlled.continuous (h : Controlled R F A) (hF : PeriodicLift F a b) :
    Continuous (R.line F A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : R.active (F x)
  · have hd (v : Plane) : ContinuousAt (fun y => fderiv ℝ (R.degree ∘ F) y v) x :=
      ((periodic_degree R hF).smooth.continuous_fderiv (by norm_num)).continuousAt.clm_apply
        continuousAt_const
    exact ((hd _).mul (h x hx _)).sub ((hd _).mul (h x hx _))
  exact continuousAt_const.congr (Filter.EventuallyEq.symm (R.line_off hF.smooth.continuous A hx))

lemma Controlled.integrable (h : Controlled R F A) (hF : PeriodicLift F a b) :
    IntegrableOn (R.line F A) square :=
  (h.continuous hF).continuousOn.integrableOn_compact isCompact_Icc

lemma Controlled.exact {B : Plane → Plane → ℝ} {θ : Plane → ℝ}
    (h : Controlled R F A) (hF : PeriodicLift F a b) (hp : TorusMap θ)
    (hθ : ∀ z, R.active (F z) → ContDiffAt ℝ 1 θ z)
    (he : ∀ z, R.active (F z) → ∀ v, B z v = A z v + fderiv ℝ θ z v) :
    R.total F B = R.total F A := by
  have hs (z : Plane) : R.line F B z =
      R.line F A z + Cut.wedge (R.degree ∘ F) θ z := by
    rcases R.support (hF.smooth.continuous.continuousAt (x := z)) with ha | hh
    · simp only [Ramp.line,wedge,Cut.wedge,he z ha]
      ring
    simp [Ramp.line,wedge,Cut.wedge,hh.self_of_nhds]
  unfold Ramp.total
  simp_rw [hs]
  rw [integral_add (h.integrable hF) (R.exact_integrable hF hp hθ),
    R.exact_integral hF hp hθ,add_zero]

lemma angular_controlled (hY : ContDiff ℝ 1 Y)
    (hQ : ∀ z, R.active (F z) → ContDiffAt ℝ 1 Q z) :
    Controlled R F (fun z v => angular C Y Q z v) :=
  fun _ h _ => (angular_continuous C hY.contDiffAt (hQ _ h)).clm_apply continuousAt_const

lemma BandFrame.reference (h : BandFrame R F N M) (hz : R.active (F z)) :
    Surface.Reference (N z) (pairField N M z) := (h.pair z hz).reference

lemma BandFrame.reference_near (h : BandFrame R F N M)
    (hf : Continuous F) (hz : R.active (F z)) :
    ∀ᶠ y in 𝓝 z, Surface.Reference (N y) (pairField N M y) :=
  (h.near hf hz).mono fun _ h => h.reference

lemma BandFrame.pair_smooth (h : BandFrame R F N M) (hz : R.active (F z)) :
    ContDiffAt ℝ 1 (pairField N M) z :=
  (h.smooth z hz).prodMk ((smooth_cross.of_le (by simp)).contDiffAt.comp z
    ((h.normal z hz).prodMk (h.smooth z hz)))

lemma BandFrame.controlled (h : BandFrame R F N M) :
    Controlled R F (alpha N M) := by
  intro x hx v
  have hh := (h.pair_smooth hx).snd.continuousAt
  exact hh.inner ((h.smooth x hx).continuousAt_fderiv (by simp) |>.clm_apply continuousAt_const)

lemma Ramp.flux_flat (R : Ramp) (F : Plane → ℝ) (Y N M : Plane → E3) :
    R.flux F Blowdown.Round.flatConn Y (pairField N M) = R.cap F N M := by
  simp only [flux,angular_flat]
  rfl

def liftPair (g : E3 → Bil3) (Y N M : Plane → E3) :=
  lifted g Y (pairField N M)

include C in
lemma BandFrame.lifted (h : BandFrame R F N M) (hY : ContDiff ℝ 1 Y)
    (hz : R.active (F z)) : ContDiffAt ℝ 1 (liftPair g Y N M) z :=
  lifted_smooth C (by simp) (h.reference hz) hY.contDiffAt (h.pair_smooth hz)

lemma BandFrame.lift_controlled (h : BandFrame R F N M) (hY : ContDiff ℝ 1 Y) :
    Controlled R F (fun z v => angular C Y (liftPair g Y N M) z v) :=
  angular_controlled C hY (fun _ hz => h.lifted C hY hz)

lemma flux_difference (hY : ContDiff ℝ 1 Y) (hF : PeriodicLift F a b)
    (hM : BandFrame R F N M) (hZ : BandFrame R F N Z) :
    R.flux F C Y (liftPair g Y N M) - R.flux F C Y (liftPair g Y N Z) =
      R.cap F N M - R.cap F N Z := by
  change _ = R.total F (alpha N M) - R.total F (alpha N Z)
  unfold Ramp.flux Ramp.total
  rw [← integral_sub ((hM.lift_controlled C hY).integrable hF)
      ((hZ.lift_controlled C hY).integrable hF),
    ← integral_sub (hM.controlled.integrable hF) (hZ.controlled.integrable hF)]
  refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
  rcases R.support (hF.smooth.continuous.continuousAt (x:=z)) with hz | he
  · have hd := change_switch C hY.contDiffAt (hM.pair_smooth hz) (hZ.pair_smooth hz)
      (hM.reference_near hF.smooth.continuous hz) (hZ.reference_near hF.smooth.continuous hz)
    have hv (v : Plane) := DFunLike.congr_fun hd v
    simp only [change,sub_apply,angular_flat] at hv
    simp only [Ramp.line,wedge,liftPair]
    linear_combination (fderiv ℝ (R.degree ∘ F) z (1,0)) * hv (0,1) -
      (fderiv ℝ (R.degree ∘ F) z (0,1)) * hv (1,0)
  simp [Ramp.line,wedge,he.self_of_nhds]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
