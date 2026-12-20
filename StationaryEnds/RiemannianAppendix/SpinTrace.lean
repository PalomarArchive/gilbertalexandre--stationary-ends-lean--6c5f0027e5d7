module

public import StationaryEnds.RiemannianAppendix.SpinBulk
public import StationaryEnds.RiemannianAppendix.SpinBoundaryParity
public import StationaryEnds.RiemannianAppendix.SpinExact

/-!
# Regular boundary phases

A local representative in the ambient space determines the derivative
on the torus. Independence of the two differentials gives the common
unit tangent along every regular band.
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
    {Y : Plane → E3} {F : Plane → ℝ} {a b : ℤ} {z : Plane} {x : E3}

structure Trace (S : Set E3) (f : E3 → ℝ) (D : Stokes.Form E3)
    (Y : Plane → E3) (k : E3 → ℝ) (F : Plane → ℝ) (a b : ℤ) : Prop where
  boundary : Defining S Y k
  smooth : SmoothPhase S f D
  lift : PeriodicLift F a b
  value : ∀ z, (F z : Circle) = (f (Y z) : Circle)

def Transverse (R : Ramp) (Y : Plane → E3) (k : E3 → ℝ)
    (D : Stokes.Form E3) (F : Plane → ℝ) :=
  ∀ z, R.active (F z) → ∃ v, fderiv ℝ k (Y z) v = 0 ∧ D (Y z) v ≠ 0

lemma Defining.unit (h : Defining S Y k) (z) : ‖inward Y k z‖ = 1 := by
  rw [inward,norm_neg,Surface.normal_unit (h.nonzero z)]

lemma Trace.pull (T : Trace S f D Y k F a b) (z v) :
    fderiv ℝ F z v = D (Y z) (fderiv ℝ Y z v) := by
  obtain ⟨u,hu,he⟩ := T.smooth.representative _ (T.boundary.mem z)
  have hp := (T.smooth.smoothAt _ (T.boundary.mem z)).pullback
    (T.boundary.smooth.contDiffAt (x := z)) (T.lift.smooth.continuous.continuousAt (x:=z))
      (Eventually.of_forall T.value)
  rw [Stokes.differential_eq hu.1.continuousAt (he.mono fun _ h => h.symm),
    hu.2.self_of_nhds] at hp
  rw [hp]
  rfl

lemma Trace.weight (T : Trace S f D Y k F a b) (R : Ramp) (z v) :
    fderiv ℝ (R.degree ∘ F) z v = R.weight f D (Y z) (fderiv ℝ Y z v) := by
  have hd := (R.degree_smooth.differentiable (by simp) (F z)).hasDerivAt
  rw [(hd.comp_hasFDerivAt z (T.lift.smooth.differentiable (by norm_num) z).hasFDerivAt).fderiv,
    smul_apply,T.pull,Ramp.weight,smul_apply,R.deriv_of_circle (T.value z)]

lemma Trace.active (T : Trace S f D Y k F a b) (hz : R.active (F z)) :
    R.active (f (Y z)) := (R.active_of_circle (T.value z)).mp hz

lemma cross_ne {n ν v : E3} (hν : ‖ν‖ = 1) (hv : ⟪ν,v⟫ = 0)
    (hn : ⟪n,v⟫ ≠ 0) : cross ν n ≠ 0 := by
  intro he
  have h := cross_cross ν ν n
  rw [he,show cross ν 0 = 0 from Surface.cross_zero ν,real_inner_self_eq_norm_sq,hν,one_pow,one_smul] at h
  apply hn
  rw [← sub_eq_zero.mp h.symm,real_inner_smul_left,hv,mul_zero]

lemma phase_dot (h : Representative D x u) (v : E3) :
    ⟪phaseNormal D x,v⟫ = ‖D x‖⁻¹ * D x v := by
  rw [h.germ.self_of_nhds,Surface.normal_dot,h.2.self_of_nhds]

lemma inward_orth (h : Defining S Y k) (z : Plane) (v : E3) :
    ⟪inward Y k z,v⟫ = 0 ↔ fderiv ℝ k (Y z) v = 0 := by
  rw [inward,inner_neg_left,Surface.normal_dot,neg_eq_zero,mul_eq_zero]
  exact or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr (h.nonzero z)))

lemma Trace.meeting (T : Trace S f D Y k F a b) (ha : Active S R f D)
    (ht : Transverse R Y k D F) :
    Meeting R F (phaseNormal D ∘ Y) (inward Y k) := by
  have hn (z : Plane) (hz : R.active (F z)) :=
    T.smooth.normal (T.boundary.mem z) (ha _ (T.boundary.mem z) (T.active hz))
  refine ⟨⟨fun z => congrArg (phaseNormal D) (T.boundary.first z),fun z => congrArg (phaseNormal D) (T.boundary.second z)⟩,
    ⟨T.boundary.inward_first,T.boundary.inward_second⟩,
    fun z hz => ((hn z hz).1.of_le (by simp)).comp z T.boundary.smooth.contDiffAt,
    T.boundary.inward_smooth,fun z hz => (hn z hz).2.self_of_nhds,T.boundary.unit,?_⟩
  intro z hz
  obtain ⟨v,hv,hh⟩ := ht z hz
  obtain ⟨u,hu,_⟩ := T.smooth.representative _ (T.boundary.mem z)
  apply cross_ne (T.boundary.unit z) ((inward_orth T.boundary z v).mpr hv)
  rw [Function.comp_apply,phase_dot hu]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr
    (ha _ (T.boundary.mem z) (T.active hz)))) hh

variable {n ν M : Plane → E3}

structure BandFrame (R : Ramp) (F : Plane → ℝ) (n M : Plane → E3) : Prop where
  axis : TorusMap n
  tangent : TorusMap M
  normal : ∀ z, R.active (F z) → ContDiffAt ℝ 1 n z
  smooth : ∀ z, R.active (F z) → ContDiffAt ℝ 1 M z
  pair : ∀ z, R.active (F z) → Pair (n z) (M z)

lemma BandFrame.near (h : BandFrame R F n M) (hf : Continuous F)
    (hz : R.active (F z)) : ∀ᶠ y in 𝓝 z, Pair (n y) (M y) :=
  (hf.continuousAt.eventually (Ramp.near_active hz)).mono fun y hy => h.pair y hy

lemma TorusMap.comp {E G : Type*} {Y : Plane → E} (h : TorusMap Y) (V : E → G) :
    TorusMap (V ∘ Y) := ⟨fun z => congrArg V (h.1 z),fun z => congrArg V (h.2 z)⟩

lemma common_periodic (hn : TorusMap n) (hν : TorusMap ν) : TorusMap (common n ν) :=
  ⟨fun z => congrArg₂ meet (hν.1 z) (hn.1 z),fun z => congrArg₂ meet (hν.2 z) (hn.2 z)⟩

lemma Meeting.inner_frame (h : Meeting R F n ν) : BandFrame R F n (common n ν) := by
  refine ⟨h.first,common_periodic h.first h.second,fun z hz => (h.main z hz).of_le (by norm_num),
    fun z hz => (h.smooth z hz).of_le (by norm_num),?_⟩
  intro z hz
  have he := h.homotopy.pair (0,z) hz
  rw [h.first_at z hz] at he
  exact he

lemma Meeting.outer_frame (h : Meeting R F n ν) : BandFrame R F ν (common n ν) :=
  ⟨h.second,common_periodic h.first h.second,fun _ _ => h.aux.contDiffAt.of_le (by norm_num),
    fun z hz => (h.smooth z hz).of_le (by norm_num),
    fun z hz => meet_pair (h.transverse z hz) (h.other z)⟩

lemma Reference.boundary {Z : Plane → E3} (h : Defining S Y k)
    (hZ : Reference Y (inward Y k) Z) (R : Ramp) (F : Plane → ℝ) :
    BandFrame R F (inward Y k) Z :=
  ⟨⟨h.inward_first,h.inward_second⟩,⟨hZ.first,hZ.second⟩,
    fun _ _ => h.inward_smooth.contDiffAt.of_le (by norm_num),
    fun _ _ => hZ.smooth.contDiffAt.of_le (by norm_num),fun z _ => hZ.pair z⟩

end Spin

end StationaryEnds.RiemannianAppendix.Cut
