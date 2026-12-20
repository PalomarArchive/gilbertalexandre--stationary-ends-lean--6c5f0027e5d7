module

public import StationaryEnds.RiemannianAppendix.SpinIntegral

/-!
# Intrinsic form of the degree obstruction

The boundary term from the transgression cancels the frame change
for the normal of the phase. The other two contributions use a
common boundary normal and their changes of frame cancel directly.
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

variable {S : Set E3} {R : Ramp} {f u k : E3 → ℝ} {D : Stokes.Form E3}
    {Y Z M : Plane → E3} {F : Plane → ℝ} {a b : ℤ} {z : Plane} {x : E3}
    {g : E3 → Bil3} (C : MetricConnection g)

def boundaryTrace (R : Ramp) (f : E3 → ℝ) (D : Stokes.Form E3)
    (Y : Plane → E3) : ℝ :=
  ∫ z in square, correction C R f D (Y z) (fderiv ℝ Y z (1,0)) (fderiv ℝ Y z (0,1))

def metricRim (R : Ramp) (F : Plane → ℝ) (Y n ν Z : Plane → E3) :=
  let M := common n ν
  R.flux F C Y (liftPair g Y ν M) - R.flux F C Y (liftPair g Y n M) -
    R.flux F C Y (liftPair g Y ν Z)

lemma Trace.correction (T : Trace S f D Y k F a b) (ha : Active S R f D)
    (hM : BandFrame R F (phaseNormal D ∘ Y) M) (z : Plane) :
    Spin.correction C R f D (Y z) (fderiv ℝ Y z (1,0)) (fderiv ℝ Y z (0,1)) =
      R.line F (alpha (phaseNormal D ∘ Y) M) z -
      R.line F (fun w v => angular C Y (liftPair g Y (phaseNormal D ∘ Y) M) w v) z := by
  rw [Spin.correction,Stokes.skew,← T.weight,← T.weight]
  rcases R.support (T.lift.smooth.continuous.continuousAt (x:=z)) with hz | he
  · have hx := T.boundary.mem z
    have hn := T.smooth.normal hx (ha _ hx (T.active hz))
    have hp := transgression_pull C (T.boundary.smooth.contDiffAt.of_le (by norm_num))
      (hn.1.of_le (by simp)) hn.2 (hM.pair_smooth hz)
      (hM.reference_near T.lift.smooth.continuous hz)
    simp only [hp,change,sub_apply,angular_flat,Ramp.line,wedge,liftPair]
    ring
  simp [Ramp.line,wedge,he.self_of_nhds]

lemma Trace.correction_integral (T : Trace S f D Y k F a b) (ha : Active S R f D)
    (hM : BandFrame R F (phaseNormal D ∘ Y) M) :
    boundaryTrace C R f D Y =
      R.cap F (phaseNormal D ∘ Y) M -
      R.flux F C Y (liftPair g Y (phaseNormal D ∘ Y) M) := by
  have hi := hM.controlled.integrable T.lift
  have hj := (hM.lift_controlled C (T.boundary.smooth.of_le (by norm_num))).integrable T.lift
  unfold boundaryTrace
  simp_rw [T.correction C ha hM]
  rw [integral_sub hi hj]
  rfl

lemma Trace.rim (T : Trace S f D Y k F a b) (ha : Active S R f D)
    (ht : Transverse R Y k D F) (hZ : Reference Y (inward Y k) Z) :
    metricRim C R F Y (phaseNormal D ∘ Y) (inward Y k) Z =
      boundaryTrace C R f D Y + R.rim F (phaseNormal D ∘ Y) (inward Y k) Z := by
  have hm := T.meeting ha ht
  have h := flux_difference C (T.boundary.smooth.of_le (by norm_num)) T.lift
    hm.outer_frame (hZ.boundary T.boundary R F)
  rw [T.correction_integral C ha hm.inner_frame]
  unfold metricRim Ramp.rim
  linarith

variable {ι : Type} [Fintype ι] {Y Z : ι → Plane → E3} {sign a b : ι → ℤ}
    {k : ι → E3 → ℝ} {F : ι → Plane → ℝ}

theorem BoundaryStokes.metric_degree (h : BoundaryStokes S Y sign)
    (hS : IsCompact S) (hs : volume (frontier S) = 0)
    (hf : SmoothPhase S f D) (ha : Active S R f D)
    (T : ∀ i, Trace S f D (Y i) (k i) (F i) (a i) (b i))
    (ht : ∀ i, Transverse R (Y i) (k i) D (F i))
    {m : ι} (hm : ¬ Even (sign m)) (he : ∀ i, i ≠ m → Even (a i) ∧ Even (b i))
    (hodd : ¬ (Even (a m) ∧ Even (b m)))
    (hZ : ∀ i, Reference (Y i) (inward (Y i) (k i)) (Z i)) :
    2*π ≤ |(∫ x in S, integrand C R f D x) + ∑ i, (sign i:ℝ) *
      metricRim C R (F i) (Y i) (phaseNormal D ∘ Y i) (inward (Y i) (k i)) (Z i)| := by
  let L := fun i => Classical.choice (signs_exist (T i).boundary.inward_smooth.continuous
    (hZ i).smooth.continuous (hZ i).pair
    (T i).boundary.inward_first (T i).boundary.inward_second (hZ i).first (hZ i).second)
  have hp := h.spin_sum (fun i => (T i).boundary) hf.smoothAt (fun i => (T i).lift)
    (fun i => (T i).value) hm he hodd hZ L
  have hd := h.angular_bound hS hs (fun i => (T i).boundary.mem)
    (fun i => (T i).boundary.smooth.differentiable (by norm_num)) hf (ha.axis hf)
    (fun i => (T i).lift) (fun i => (T i).value)
    (fun i => (T i).meeting ha (ht i)) (fun i => (hZ i).smooth) L hp
  have hc : (∫ x in S, divergence C R f D x) =
      ∑ i, (sign i:ℝ) * boundaryTrace C R f D (Y i) :=
    h _ (fun _ hx => correction_regular C ha hf hx)
      (fun _ _ => correction_alternating C R f D _)
  have hr (i : ι) := (T i).rim C ha (ht i) (hZ i)
  simp_rw [hr,mul_add]
  unfold integrand
  rw [Finset.sum_add_distrib,integral_sub ((ha.axis hf).bulk_integrable hf hS)
    (divergence_integrable C ha hf hS),hc,← add_assoc,sub_add_cancel]
  exact hd

end Spin

end StationaryEnds.RiemannianAppendix.Cut
