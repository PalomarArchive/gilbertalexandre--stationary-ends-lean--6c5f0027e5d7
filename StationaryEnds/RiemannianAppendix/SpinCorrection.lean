module

public import StationaryEnds.RiemannianAppendix.SpinCylinderFrame
public import StationaryEnds.RiemannianAppendix.SpinRelativeDegree

/-!
# Spin correction and the second cylinder

A rotation by the spin periods makes the frame lift periodic. Its
null-homotopy closes the auxiliary cylinder. The angular integral
changes by the determinant of the phase and frame periods.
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

open Degree hiding triple det3
open FacePatch

variable {R : Ramp} {f : Plane → ℝ} {a b : ℤ} {n m : Plane → E3}

lemma slope_periods (p r : ℤ) : PeriodicLift (slope p r) p r :=
  ⟨by unfold slope; fun_prop,slope_first _ _,slope_second _ _⟩

lemma orient_one : orient (1:ℍ) i = north := by
  ext j
  fin_cases j <;> simp [orient,revQ_unit (norm_one (α := ℍ)),i,north,coords]

lemma Ramp.edge_integrable (R : Ramp) (hf : PeriodicLift f a b)
    (hn : Continuous n) (hm : ContDiff ℝ 1 m) : IntegrableOn (R.edge f n m) square := by
  have hd := (periodic_degree R hf).smooth.continuous_fderiv (by norm_num)
  have ht := hm.continuous_fderiv (by simp)
  have hc := smooth_cross.continuous.comp (hn.prodMk hm.continuous)
  have he (v : Plane) : Continuous (fun z => alpha n m z v) :=
    hc.inner (ht.clm_apply continuous_const)
  have hw (v : Plane) : Continuous (fun z => fderiv ℝ (R.degree ∘ f) z v) :=
    hd.clm_apply continuous_const
  exact (((hw _).mul (he _)).sub ((hw _).mul (he _))).continuousOn.integrableOn_compact
    isCompact_Icc

def rotate (n m : Plane → E3) (p r : ℤ) (z : Plane) :=
  turn (n z) (m z) (2 * (slope p r z * π))

lemma Ramp.edge_rotate (R : Ramp) (f : Plane → ℝ)
    (hn : Differentiable ℝ n) (hm : Differentiable ℝ m)
    (hp : ∀ z, Pair (n z) (m z)) (p r : ℤ) (z : Plane) :
    R.edge f n (rotate n m p r) z = R.edge f n m z +
      (2*π) * Cut.wedge (R.degree ∘ f) (slope p r) z := by
  have hs := (slope_periods p r).smooth.differentiable (by norm_num) z
  have hd : DifferentiableAt ℝ (fun z => 2 * (slope p r z * π)) z :=
    (hs.mul_const _).const_mul _
  have ha := alpha_turn hd (hn z) (hm z) (Eventually.of_forall hp)
  unfold rotate
  simp only [edge,wedge,Cut.wedge,ha,
    fderiv_const_mul (hs.mul_const (π:ℝ)),fderiv_mul_const hs,smul_apply,smul_eq_mul]
  ring

lemma Ramp.cap_rotate (R : Ramp) (hf : PeriodicLift f a b)
    (hn : ContDiff ℝ 1 n) (hm : ContDiff ℝ 1 m)
    (hp : ∀ z, Pair (n z) (m z)) (p r : ℤ) :
    R.cap f n (rotate n m p r) = R.cap f n m +
      (2*π) * ((a*r-b*p:ℤ) : ℝ) := by
  have hi := R.edge_integrable hf hn.continuous hm
  have hj : IntegrableOn (Cut.wedge (R.degree ∘ f) (slope p r)) square :=
    (wedge_cont (periodic_degree R hf).smooth (slope_periods p r).smooth).continuousOn
      |>.integrableOn_compact isCompact_Icc
  unfold cap
  simp_rw [R.edge_rotate _ (hn.differentiable (by simp)) (hm.differentiable (by simp)) hp]
  rw [integral_add hi (hj.const_mul _),integral_const_mul,
    (periodic_degree R hf).determinant (slope_periods p r)]

lemma Ramp.cap_constant (R : Ramp) (f : Plane → ℝ) (d e : E3) :
    R.cap f (fun _ => d) (fun _ => e) = 0 := by
  simp [cap,edge,wedge,alpha]

theorem Signs.cylinder (S : Signs n m) (R : Ramp) (hf : PeriodicLift f a b)
    (hn : ContDiff ℝ 2 n) (hm : ContDiff ℝ 2 m) :
    ∃ U : ℝ × Plane → Quat, CylinderMap U ∧
      (∀ z, U (0,z) = R.code (f z) (n z)) ∧
      (∀ z, U (1,z) = R.code (f z) north) ∧
      (∫ x in cube, chartJac3 (U ∘ splitL) x) =
        -(π/2) * (R.cap f n m + (2*π) * ((a*S.r-b*S.p:ℤ):ℝ)) := by
  obtain ⟨U,hu,h₁,h₂,hnorm,hs,he⟩ := S.contracts hn hm
  let A := fun x => orient (U x) i
  let B := fun x => orient (U x) j
  have hp (u : ℍ) : Doubly (fun x => orient (U x) u) :=
    ⟨fun x => congrArg (fun q => orient q u) (h₁ x),
      fun x => congrArg (fun q => orient q u) (h₂ x)⟩
  have hc (u : ℍ) : ContDiff ℝ 2 (fun x => orient (U x) u) :=
    ((smooth_orient u).of_le (by simp)).comp hu
  have H : CylinderFrame R f A B :=
    ⟨hp _,hp _,fun _ _ => (hc _).contDiffAt,fun _ _ => (hc _).contDiffAt,
      fun x _ => orient_pair (hnorm x)⟩
  have h₀ (z) : A (0,z) = n z := by
    unfold A
    rw [hs,fix,adjust,(S.lift z).turn_axis]
  have h₀' (z) : B (0,z) = rotate n m S.p S.r z := by
    unfold B
    rw [hs,fix,adjust,(S.lift z).turn_second]
    rfl
  have h₁' (z) : A (1,z) = north := by simp [A,he,orient_one]
  have h₂' (z) : B (1,z) = orient (1:ℍ) j := by simp [B,he]
  refine ⟨R.cylinder f A,H.maps hf,fun z => ?_,fun z => ?_,?_⟩
  · simp [Ramp.cylinder,h₀]
  · simp [Ramp.cylinder,h₁']
  rw [H.integral hf,funext h₁',funext h₂',funext h₀,funext h₀',R.cap_constant,
    R.cap_rotate hf (hn.of_le (by norm_num)) (hm.of_le (by norm_num))
      (fun z => (S.lift z).pair)]
  ring

end Spin

end StationaryEnds.RiemannianAppendix.Cut
