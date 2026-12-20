module

public import StationaryEnds.RiemannianAppendix.SpinCover

/-!
# Correcting spin signs in a torus trivialization

Right multiplication by an axial phase removes both possible deck
signs. A regular-value argument gives a point on the unit 3-sphere
outside the corrected image and hence a smooth contraction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut

open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff RealInnerProductSpace


namespace Spin

open Quaternion

def spin (t : ℝ) := cos t • (1 : ℍ) + sin t • i

lemma norm_spin (t : ℝ) : ‖spin t‖ = 1 := by
  have h : ‖spin t‖ * ‖spin t‖ = 1 := by
    rw [← normSq_eq_norm_mul_self, normSq_def']
    simp [spin,i,Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (spin t)]

lemma spin_add (s t : ℝ) : spin (s+t) = spin s * spin t := by
  ext <;> simp [spin,i,Real.sin_add,Real.cos_add]
  ring

lemma spin_period (t : ℝ) (k : ℤ) : spin (t + (k:ℝ)*π) = (-1:ℝ)^k • spin t := by
  rw [spin,spin,Real.cos_add_int_mul_pi,Real.sin_add_int_mul_pi]
  simp [smul_add,smul_smul]

lemma smooth_spin : ContDiff ℝ ∞ spin := by
  unfold spin
  fun_prop

def revQ : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap {
  toFun := star
  map_add' := star_add
  map_smul' := fun _ _ => by ext <;> simp }

lemma revQ_unit {q : ℍ} (hq : ‖q‖ = 1) : revQ q = q⁻¹ := by
  have h : q * revQ q = 1 := by
    change q * star q = 1
    rw [self_mul_star,normSq_eq_norm_mul_self,hq]
    simp
  exact (inv_eq_of_mul_eq_one_right h).symm

def orient (q : ℍ) (u : ℍ) := coords (q * u * revQ q)

lemma orient_act {q : ℍ} (hq : ‖q‖ = 1) (u : ℍ) : orient q u = act q u := by
  rw [orient,revQ_unit hq,act]

lemma smooth_orient (u : ℍ) : ContDiff ℝ ∞ (fun q => orient q u) := by
  unfold orient
  fun_prop

lemma spin_axis (t : ℝ) : i * spin t = spin t * i := by
  ext <;> simp [spin,i]

lemma spin_transverse (t : ℝ) :
    spin t * j * (spin t)⁻¹ = cos (2*t) • j + sin (2*t) • k := by
  rw [← revQ_unit (norm_spin t),Real.sin_two_mul,Real.cos_two_mul']
  change spin t * j * star (spin t) = _
  ext <;> simp [spin,i,j,k] <;> nlinarith [Real.sin_sq_add_cos_sq t]

def slope (p r : ℤ) (z : Plane) := z.1 * p + z.2 * r

lemma slope_first (p r : ℤ) (z : Plane) : slope p r (z+(1,0)) = slope p r z + p := by
  simp [slope]
  ring

lemma slope_second (p r : ℤ) (z : Plane) : slope p r (z+(0,1)) = slope p r z + r := by
  simp [slope]
  ring

def adjust (Q : Plane → ℍ) (p r : ℤ) (z : Plane) := Q z * spin (slope p r z * π)

lemma sign_square (l : ℤ) : (-1:ℝ)^l * (-1:ℝ)^l = 1 := by
  rw [← mul_zpow,neg_mul_neg,one_mul,one_zpow]

lemma adjust_period (Q : Plane → ℍ) {p r : ℤ} (v : Plane) (l : ℤ)
    (hv : ∀ z, Q (z+v) = (-1:ℝ)^l • Q z)
    (hs : ∀ z, slope p r (z+v) = slope p r z + l) :
    Function.Periodic (adjust Q p r) v := by
  intro z
  rw [adjust,adjust,hv,hs,add_mul,spin_period,mul_smul_comm,
    smul_mul_assoc,smul_smul,sign_square,one_smul]

def forget : E3 →L[ℝ] Plane := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

lemma range_small {Q : Plane → ℍ} (hQ : Differentiable ℝ Q) :
    volume (range (coords ∘ Q)) = 0 := by
  let U := coords ∘ Q
  have hu : Differentiable ℝ U := coords.differentiable.comp hQ
  suffices volume ((U ∘ forget) '' univ) = 0 by
    apply measure_mono_null _ this
    rintro _ ⟨p,rfl⟩
    exact ⟨!₂[p.1,p.2,0],mem_univ _,rfl⟩
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => (fderiv ℝ U (forget x)).comp forget)
    (fun x _ => ((hu _).hasFDerivAt.comp x forget.hasFDerivAt).hasFDerivWithinAt)
  intro x _
  change LinearMap.det _ = 0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot,Ne,LinearMap.ker_eq_bot]
  intro hi
  have he := hi (a₁ := !₂[0,0,1]) (a₂ := 0) (by
    change fderiv ℝ U (forget x) (forget !₂[0,0,1]) =
      fderiv ℝ U (forget x) (forget 0)
    rw [map_zero]
    rfl)
  simpa using congrArg (fun v : E3 => v 2) he

theorem avoid {Q : Plane → ℍ} (hQ : Differentiable ℝ Q) :
    ∃ a : ℍ, ‖a‖ = 1 ∧ a ≠ -1 ∧ ∀ x, Q x ≠ -a := by
  obtain ⟨p,hp,hp'⟩ : ∃ p : E3, p ∈ ball 0 1 ∧ p ∉ range (coords ∘ Q) := by
    by_contra! he
    exact (measure_ball_pos volume (0:E3) one_pos).ne'
      (measure_mono_null he (range_small hQ))
  rw [mem_ball,dist_zero_right] at hp
  let a : ℍ := ⟨Real.sqrt (1-‖p‖^2),-p 0,-p 1,-p 2⟩
  have hp₀ : 0 < 1-‖p‖^2 := by nlinarith [norm_nonneg p]
  refine ⟨a,?_,?_,?_⟩
  · have ht : ‖a‖ * ‖a‖ = 1 := by
      rw [← normSq_eq_norm_mul_self,normSq_def']
      simp only [a,Real.sq_sqrt hp₀.le]
      rw [← real_inner_self_eq_norm_sq,dot]
      ring
    nlinarith [norm_nonneg a]
  · intro he
    have hh := congrArg QuaternionAlgebra.re he
    simp [a] at hh
    linarith [Real.sqrt_pos.mpr hp₀]
  intro x hx
  apply hp'
  refine ⟨x,?_⟩
  rw [Function.comp_apply,hx,coords_apply]
  ext i
  fin_cases i <;> simp [a]

def chord (t : ℝ) (a b : ℍ) := (1-t) • a + t • b

lemma chord_ne {a b : ℍ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ -b) (t : ℝ) :
    chord t a b ≠ 0 := by
  intro h
  unfold chord at h
  have ht := congrArg norm (eq_neg_iff_add_eq_zero.mpr h)
  rw [norm_smul,norm_neg,norm_smul,ha,hb,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs] at ht
  have hs : t = 1/2 := by
    rcases abs_eq_abs.mp ht with h|h <;> linarith
  rw [hs,show (1:ℝ)-1/2 = 1/2 by norm_num,← smul_add] at h
  exact hne (eq_neg_iff_add_eq_zero.mpr ((smul_eq_zero.mp h).resolve_left (by norm_num)))

def unitize (q : ℍ) := ‖q‖⁻¹ • q

lemma norm_unitize {q : ℍ} (hq : q ≠ 0) : ‖unitize q‖ = 1 := by
  rw [unitize,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

def sweep (t : ℝ) (a q : ℍ) :=
  unitize (chord t q a) * unitize (chord t 1 (revQ a))

lemma chord_rev {a : ℍ} (ha : ‖a‖ = 1) (ha' : a ≠ -1) (t : ℝ) :
    chord t 1 (revQ a) ≠ 0 := by
  rw [revQ_unit ha]
  refine chord_ne (norm_one) (by rw [norm_inv,ha,inv_one]) (fun h => ha' ?_) t
  simpa using (congrArg Inv.inv (show a⁻¹ = -(1:ℍ) from by rw [h,neg_neg]))

lemma norm_sweep {a q : ℍ} (ha : ‖a‖ = 1) (ha' : a ≠ -1)
    (hq : ‖q‖ = 1) (hqa : q ≠ -a) (t : ℝ) : ‖sweep t a q‖ = 1 := by
  rw [sweep,norm_mul,norm_unitize (chord_ne hq ha hqa _),
    norm_unitize (chord_rev ha ha' _),one_mul]

lemma sweep_zero {a q : ℍ} (hq : ‖q‖ = 1) : sweep 0 a q = q := by
  simp [sweep,unitize,chord,hq]

lemma sweep_one {a q : ℍ} (ha : ‖a‖ = 1) : sweep 1 a q = 1 := by
  simp [sweep,unitize,chord,ha,revQ_unit ha,norm_inv,
    mul_inv_cancel₀ (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero))]

lemma smooth_sweep {a : ℍ} (ha : ‖a‖ = 1) (ha' : a ≠ -1)
    {Q : Plane → ℍ} (hQ : ContDiff ℝ 2 Q) (hu : ∀ z, ‖Q z‖ = 1) (hne : ∀ z, Q z ≠ -a) :
    ContDiff ℝ 2 (fun z : ℝ × Plane => sweep z.1 a (Q z.2)) := by
  have h₁ : ContDiff ℝ 2 (fun z : ℝ × Plane => chord z.1 (Q z.2) a) := by
    unfold chord
    fun_prop
  have h₂ : ContDiff ℝ 2 (fun z : ℝ × Plane => chord z.1 1 (revQ a)) := by
    unfold chord
    fun_prop
  have h₃ (z : ℝ × Plane) := chord_ne (hu z.2) ha (hne z.2) z.1
  have h₄ (z : ℝ × Plane) := chord_rev ha ha' z.1
  exact (((h₁.norm ℝ h₃).inv (fun z => norm_ne_zero_iff.mpr (h₃ z))).smul h₁).mul
    (((h₂.norm ℝ h₄).inv (fun z => norm_ne_zero_iff.mpr (h₄ z))).smul h₂)

structure Signs (n m : Plane → E3) where
  Q : Plane → ℍ
  continuous : Continuous Q
  lift : ∀ z, Lift (n z) (m z) (Q z)
  p : ℤ
  r : ℤ
  first : ∀ z, Q (z+(1,0)) = (-1:ℝ)^p • Q z
  second : ∀ z, Q (z+(0,1)) = (-1:ℝ)^r • Q z

variable {n m : Plane → E3}

theorem signs_exist (hn : Continuous n) (hm : Continuous m)
    (hp : ∀ z, Pair (n z) (m z))
    (hn₁ : Function.Periodic n (1,0)) (hn₂ : Function.Periodic n (0,1))
    (hm₁ : Function.Periodic m (1,0)) (hm₂ : Function.Periodic m (0,1)) :
    Nonempty (Signs n m) := by
  obtain ⟨Q,hQ,hl⟩ := lift_pair hn hm hp
  have hs (v : Plane) (h₁ : Function.Periodic n v) (h₂ : Function.Periodic m v) :
      ∃ t : ℤ, ∀ z, Q (z+v) = (-1:ℝ)^t • Q z := by
    apply lift_sign (Q' := fun z => Q (z+v)) hQ (by fun_prop) hl
    intro z
    simpa only [h₁ z,h₂ z] using hl (z+v)
  obtain ⟨p,hp⟩ := hs _ hn₁ hm₁
  obtain ⟨r,hr⟩ := hs _ hn₂ hm₂
  exact ⟨⟨Q,hQ,hl,p,r,hp,hr⟩⟩

lemma Lift.pair {u v : E3} {q : ℍ} (h : Lift u v q) : Pair u v := by
  have h₁ := congrArg Prod.fst h.recover
  have h₂ := congrArg Prod.snd h.recover
  change act q i = u at h₁
  change act q j = v at h₂
  rw [← h₁,← h₂]
  exact act_pair h.unit

namespace Signs

variable (S : Signs n m)

def fix := adjust S.Q S.p S.r

lemma fix_first : Function.Periodic S.fix (1,0) :=
  adjust_period S.Q _ _ S.first (slope_first _ _)

lemma fix_second : Function.Periodic S.fix (0,1) :=
  adjust_period S.Q _ _ S.second (slope_second _ _)

lemma fix_norm (z : Plane) : ‖S.fix z‖ = 1 := by
  rw [fix,adjust,norm_mul,(S.lift z).unit,norm_spin,one_mul]

lemma fix_smooth (hn : ContDiff ℝ 2 n) (hm : ContDiff ℝ 2 m) :
    ContDiff ℝ 2 S.fix := by
  have hQ : ContDiff ℝ 2 S.Q := contDiff_iff_contDiffAt.mpr fun _ =>
    smooth_lift S.continuous.continuousAt hn.contDiffAt hm.contDiffAt
      (Eventually.of_forall S.lift) (Eventually.of_forall fun _ => (S.lift _).pair) (by simp)
  unfold fix adjust
  apply hQ.mul
  refine (smooth_spin.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp ?_
  unfold slope
  fun_prop

theorem contracts (hn : ContDiff ℝ 2 n) (hm : ContDiff ℝ 2 m) :
    ∃ U : ℝ × Plane → ℍ, ContDiff ℝ 2 U ∧
      Function.Periodic U (0,(1,0)) ∧ Function.Periodic U (0,(0,1)) ∧
      (∀ p, ‖U p‖ = 1) ∧ (∀ z, U (0,z) = S.fix z) ∧ (∀ z, U (1,z) = 1) := by
  have hQ := S.fix_smooth hn hm
  obtain ⟨a,ha,ha',he⟩ := avoid (hQ.differentiable (by simp))
  refine ⟨fun x => sweep x.1 a (S.fix x.2),
    smooth_sweep ha ha' hQ S.fix_norm he,?_,?_,
    fun _ => norm_sweep ha ha' (S.fix_norm _) (he _) _,
    fun _ => sweep_zero (S.fix_norm _), fun _ => sweep_one ha⟩
  · intro x
    simp only [Prod.fst_add,Prod.snd_add,add_zero,S.fix_first x.2]
  · intro x
    simp only [Prod.fst_add,Prod.snd_add,add_zero,S.fix_second x.2]

end Signs

end Spin

end StationaryEnds.RiemannianAppendix.Cut
