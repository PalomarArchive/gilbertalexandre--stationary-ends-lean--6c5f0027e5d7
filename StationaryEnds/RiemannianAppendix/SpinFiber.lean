module

public import StationaryEnds.RiemannianAppendix.SpinBoundaryArea

/-!
# Metric unit tangents to regular fibers

The common line is tangent to both level surfaces. Differentiating
each tangency identity controls the normal components of its
covariant derivative by the two Hessians.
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

variable {S : Set E3} {R : Ramp} {f k u : E3 → ℝ} {D : Stokes.Form E3}
    {Y M : Plane → E3} {F : Plane → ℝ} {a b : ℤ} {z v w : Plane}
    {g : E3 → Bil3} (C : MetricConnection g)

def lineField (Y : Plane → E3) (D : Stokes.Form E3) (k : E3 → ℝ) :=
  common (phaseNormal D ∘ Y) (inward Y k)

def fiber (g : E3 → Bil3) (Y : Plane → E3) (D : Stokes.Form E3) (k : E3 → ℝ) :=
  metricField g Y (lineField Y D k)

def liftNormal (g : E3 → Bil3) (Y : Plane → E3) (D : Stokes.Form E3)
    (k : E3 → ℝ) (z : Plane) :=
  (aligned g Y (inward Y k) (lineField Y D k) z).2

structure RegularTrace (S : Set E3) (f : E3 → ℝ) (D : Stokes.Form E3)
    (Y : Plane → E3) (k : E3 → ℝ) (F : Plane → ℝ) (a b : ℤ) (R : Ramp) : Prop
    extends Trace S f D Y k F a b where
  valid : Active S R f D
  transverse : Transverse R Y k D F

namespace RegularTrace

variable (T : RegularTrace S f D Y k F a b R)

include T

lemma inner : BandFrame R F (phaseNormal D ∘ Y) (lineField Y D k) :=
  (T.toTrace.meeting T.valid T.transverse).inner_frame

lemma outer : BandFrame R F (inward Y k) (lineField Y D k) :=
  (T.toTrace.meeting T.valid T.transverse).outer_frame

include C in
lemma frame (hz : R.active (F z)) :
    Ortho (g (Y z)) (fiber g Y D k z,liftNormal g Y D k z) := by
  have h := T.outer.ortho C (Y := Y) hz
  have he : (fiber g Y D k z,liftNormal g Y D k z) =
      aligned g Y (inward Y k) (lineField Y D k) z :=
    Prod.ext (T.outer.first C hz).symm rfl
  rwa [he]

lemma tangent (hz : R.active (F z)) :
    ⟪inward Y k z,fiber g Y D k z⟫ = 0 :=
  metricUnit_tangent (T.outer.pair z hz).orth _

include C in
lemma unit (hz : R.active (F z)) :
    CommonUnit g D k (Y z) (fiber g Y D k z) := by
  have hp := T.boundary.mem z
  obtain ⟨u,hu,_⟩ := T.smooth.representative _ hp
  have he : ⟪phaseNormal D (Y z),fiber g Y D k z⟫ = 0 :=
    metricUnit_tangent (T.inner.pair z hz).orth _
  rw [phase_dot hu] at he
  exact ⟨(T.frame C hz).aa,(mul_eq_zero.mp he).resolve_left (inv_ne_zero
    (norm_ne_zero_iff.mpr (T.valid _ hp (T.active hz)))),
    (inward_orth T.boundary _ _).mp (T.tangent hz)⟩

lemma params (hz : R.active (F z)) :
    ∃ v w : Plane, fderiv ℝ Y z v = fiber g Y D k z ∧
      fderiv ℝ Y z w = liftNormal g Y D k z := by
  obtain ⟨v,hv⟩ := T.boundary.surj (T.tangent (g := g) hz)
  obtain ⟨w,hw⟩ := T.boundary.surj (T.outer.second_perp (g := g) (Y := Y) hz)
  exact ⟨v,w,hv,hw⟩

end RegularTrace

lemma tangency_derivative (hY : DifferentiableAt ℝ Y z) (hM : DifferentiableAt ℝ M z)
    (hu : ContDiffAt ℝ ∞ u (Y z)) (hv : fderiv ℝ Y z v = M z)
    (h : ∀ᶠ y in 𝓝 z, fderiv ℝ u (Y y) (M y) = 0) :
    fderiv ℝ u (Y z) (along C Y M z v) = -C.hessian u (Y z) (M z) (M z) := by
  have hh := (hu.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  have he : (fun y => (fderiv ℝ u ∘ Y) y (M y)) =ᶠ[𝓝 z] fun _ => 0 := h
  have hp := DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_clm_apply (hh.comp z hY) hM,fderiv_comp _ hh hY,fderiv_const_apply,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply,hv,zero_apply,Function.comp_apply] at hp
  rw [C.hessian_eq hu,along_apply,hv,map_add]
  linarith

namespace RegularTrace

variable (T : RegularTrace S f D Y k F a b R)

include T C

lemma acceleration (hz : R.active (F z)) (hv : fderiv ℝ Y z v = fiber g Y D k z)
    (hu : Representative D (Y z) u) :
    fderiv ℝ u (Y z) (along C Y (fiber g Y D k) z v) =
      -C.hessian u (Y z) (fiber g Y D k z) (fiber g Y D k z) ∧
    fderiv ℝ k (Y z) (along C Y (fiber g Y D k) z v) =
      -C.hessian k (Y z) (fiber g Y D k z) (fiber g Y D k z) := by
  have hY := T.boundary.smooth.differentiable (by norm_num) z
  have hM : DifferentiableAt ℝ (fiber g Y D k) z :=
    (T.outer.metric_smooth C (T.boundary.smooth.of_le (by norm_num)) hz).differentiableAt
      (by simp)
  have ha := T.lift.smooth.continuous.continuousAt.eventually (Ramp.near_active hz)
  constructor
  · apply tangency_derivative C hY hM hu.1 hv
    filter_upwards [ha,hY.continuousAt.eventually hu.2] with w hw he
    rw [he]
    exact (T.unit C hw).2.1
  · exact tangency_derivative C hY hM (T.boundary.regular z) hv
      (ha.mono fun _ hy => (T.unit C hy).2.2)

lemma angular_estimate {N : Plane → E3}
    (hn : BandFrame R F N (lineField Y D k)) (hz : R.active (F z))
    (hv : fderiv ℝ Y z v = fiber g Y D k z)
    (hu : Representative D (Y z) u) :
    |D (Y z) (liftNormal g Y D k z)| *
      |angular C Y (aligned g Y N (lineField Y D k)) z v| ≤
      boundaryCost C u k (Y z) (fiber g Y D k z) := by
  obtain ⟨huA,hkA⟩ := T.acceleration C hz hv hu
  obtain ⟨h₁,h₂,h₃⟩ := T.unit C hz
  have ht := T.frame C hz
  have hp := hn.ortho C (Y := Y) hz
  have hh : fderiv ℝ k (Y z) (liftNormal g Y D k z) = 0 :=
    (inward_orth T.boundary z _).mp (T.outer.second_perp hz)
  rw [hn.aligned_apply C T.lift.smooth.continuous hz,← hu.2.self_of_nhds]
  rw [← hu.2.self_of_nhds] at h₂
  exact geodesic_cost C h₁ h₂ h₃ (T.boundary.nonzero z) huA hkA
    ht.bb ht.ba hh hp.bb (by rw [fiber,← hn.first C hz]; exact hp.ba)

lemma line_bound {N : Plane → E3} {B : Plane → ℝ} (hB : BoundaryBound C Y k D B)
    (hn : BandFrame R F N (lineField Y D k)) (hx : z ∈ square) (hz : R.active (F z)) :
    |R.line F (fun z v => angular C Y (aligned g Y N (lineField Y D k)) z v) z| ≤
      |deriv R.degree (F z)| * B z := by
  obtain ⟨v,w,hv,hw⟩ := T.params (g := g) hz
  obtain ⟨u,hu,_⟩ := T.smooth.representative _ (T.boundary.mem z)
  have ho : Ortho (g (Y z)) (fderiv ℝ Y z v,fderiv ℝ Y z w) := by
    rw [hv,hw]
    exact T.frame C hz
  have he : D (Y z) (fderiv ℝ Y z v) = 0 := by rw [hv,(T.unit C hz).2.1]
  rw [T.toTrace.area_line C ho he,hw,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_left (T.angular_estimate C hn hz hv hu)
    (sqrt_nonneg _)) (hB z hx u hu _ (T.unit C hz))

end RegularTrace

end Spin

end StationaryEnds.RiemannianAppendix.Cut
