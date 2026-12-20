module

public import StationaryEnds.RiemannianAppendix.SpinWedge
public import StationaryEnds.RiemannianAppendix.SpinCylinder

/-!
# Framed homotopies of axes

On each regular phase band the interpolating axis and its companion
are differentiable. Away from the band no regularity is needed.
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
open FacePatch Surface

variable {R : Ramp} {f : Plane → ℝ} {a b : ℤ} {n m : ℝ × Plane → E3}

def Doubly {E : Type*} (n : ℝ × Plane → E) : Prop :=
  Function.Periodic n (0,1,0) ∧ Function.Periodic n (0,0,1)

structure CylinderFrame (R : Ramp) (f : Plane → ℝ) (n m : ℝ × Plane → E3) : Prop where
  first : Doubly n
  second : Doubly m
  main : ∀ q, R.active (f q.2) → ContDiffAt ℝ 2 n q
  aux : ∀ q, R.active (f q.2) → ContDiffAt ℝ 2 m q
  pair : ∀ q, R.active (f q.2) → Pair (n q) (m q)

def Ramp.cylinder (R : Ramp) (f : Plane → ℝ) (n : ℝ × Plane → E3) (q : ℝ × Plane) :=
  R.code (f q.2) (n q)

abbrev base (x : E3) := (splitL x).2

def Ramp.edge (R : Ramp) (f : Plane → ℝ) (n m : Plane → E3) (z : Plane) :=
  wedge (R.degree ∘ f) (alpha n m) z (1,0) (0,1)

def Ramp.cap (R : Ramp) (f : Plane → ℝ) (n m : Plane → E3) :=
  ∫ z in square, R.edge f n m z

lemma Ramp.wedge_shift (R : Ramp) (n m : ℝ × Plane → E3) (f : Plane → ℝ)
    {v : E3} {z : Plane} {l : ℤ} (hv : splitL v = (0,z))
    (hn : Function.Periodic n (0,z)) (hm : Function.Periodic m (0,z))
    (hf : ∀ y, f (y+z) = f y + l) (x u w : E3) :
    wedge (R.degree ∘ (f ∘ base)) (alpha (n ∘ splitL) (m ∘ splitL)) (x+v) u w =
      wedge (R.degree ∘ (f ∘ base)) (alpha (n ∘ splitL) (m ∘ splitL)) x u w := by
  have hp (g : ℝ × Plane → E3) (h : Function.Periodic g (0,z)) (y : E3) :
      (g ∘ splitL) (y+v) = (g ∘ splitL) y := by
    rw [Function.comp_apply,map_add,hv,h]
    rfl
  have hs (y : E3) : (R.degree ∘ (f ∘ base)) (y+v) =
      (R.degree ∘ (f ∘ base)) y + l := by
    simp only [Function.comp_apply,base,map_add,hv,Prod.snd_add,hf,R.degree_shift]
  unfold wedge alpha
  rw [← fderiv_comp_add_right,funext hs,fderiv_add_const,hp _ hn,hp _ hm,
    ← fderiv_comp_add_right (f := m ∘ splitL) v,funext (hp _ hm)]

lemma Ramp.near_active {s : ℝ} (h : R.active s) : ∀ᶠ t in 𝓝 s, R.active t := by
  have hl : R.a < s - ⌊s⌋ := h.1
  have hu : s - ⌊s⌋ < R.b := h.2
  have hc := (continuous_id.sub (continuous_const (y := (⌊s⌋:ℝ)))).continuousAt (x := s)
  filter_upwards [hc.eventually_mem (Ioo_mem_nhds hl hu)] with t ht
  change t - ⌊s⌋ ∈ Ioo R.a R.b at ht
  have h' : t - ⌊s⌋ ∈ Ico (0:ℝ) 1 := ⟨R.lower.trans ht.1.le, ht.2.trans_le R.upper⟩
  have he := R.active_shift (t - ⌊s⌋) ⌊s⌋
  rw [sub_add_cancel] at he
  exact he.mpr (by rwa [active,Int.fract_eq_self.mpr h'])

lemma smooth_base : ContDiff ℝ 2 base := contDiff_snd.comp splitL.contDiff

lemma periodic_degree (R : Ramp) (hf : PeriodicLift f a b) :
    PeriodicLift (R.degree ∘ f) a b := by
  refine ⟨(R.degree_smooth.of_le (by simp)).comp hf.smooth,?_,?_⟩
  · intro z; simp [hf.first,R.degree_shift]
  · intro z; simp [hf.second,R.degree_shift]

lemma wedge_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : F → ℝ} {A : F → F → ℝ}
    {P : E → F} {x : E} (hu : DifferentiableAt ℝ u (P x))
    (hP : DifferentiableAt ℝ P x) (v w : E) :
    wedge u A (P x) (fderiv ℝ P x v) (fderiv ℝ P x w) =
      wedge (u ∘ P) (fun y a => A (P y) (fderiv ℝ P y a)) x v w := by
  unfold wedge
  rw [fderiv_comp _ hu hP]
  rfl

lemma alpha_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N M : F → E3}
    {P : E → F} {x : E} (hM : DifferentiableAt ℝ M (P x))
    (hP : DifferentiableAt ℝ P x) (v : E) :
    alpha N M (P x) (fderiv ℝ P x v) = alpha (N ∘ P) (M ∘ P) x v := by
  unfold alpha
  rw [fderiv_comp _ hM hP]
  rfl

lemma CylinderFrame.wedge_join (h : CylinderFrame R f n m) (hf : PeriodicLift f a b)
    (t : ℝ) (z : Plane) :
    wedge (R.degree ∘ (f ∘ base)) (alpha (n ∘ splitL) (m ∘ splitL))
      (Stokes.join t z) (ev 1) (ev 2) =
      R.edge f (fun x => n (t,x)) (fun x => m (t,x)) z := by
  let P := Stokes.join t
  have hp := (Stokes.join_smooth t).differentiable (by norm_num) z
  have hc := (hf.smooth.comp smooth_base).continuous.continuousAt (x := P z)
  have he (v : Plane) : (R.degree ∘ (f ∘ base) ∘ P) v = (R.degree ∘ f) v := by
    simp [P,base,Stokes.split_join]
  have hd : DifferentiableAt ℝ (R.degree ∘ (f ∘ base)) (P z) := (((periodic_degree R hf).smooth.comp smooth_base).differentiable
    (by norm_num)) (P z)
  have h₁ : fderiv ℝ P z (1,0) = ev 1 := (Stokes.join_deriv _ _ _).trans ev_join₁
  have h₂ : fderiv ℝ P z (0,1) = ev 2 := (Stokes.join_deriv _ _ _).trans ev_join₂
  rw [← h₁,← h₂,wedge_comp hd hp,Function.comp_assoc,funext he]
  rcases R.support hc with ha | hz
  · have hm : DifferentiableAt ℝ (m ∘ splitL) (P z) :=
      ((h.aux (splitL (P z)) ha).comp _ splitL.contDiff.contDiffAt).differentiableAt
        (by norm_num)
    simp only [wedge,Ramp.edge,alpha_comp hm hp]
    simp only [Function.comp_def,P,Stokes.split_join]
  · have hh : fderiv ℝ (R.degree ∘ f) z = 0 := by
      rw [← funext he,← Function.comp_assoc,fderiv_comp _ hd hp,hz.self_of_nhds]
      rfl
    simp [wedge,Ramp.edge,hh]

lemma CylinderFrame.maps (h : CylinderFrame R f n m) (hf : PeriodicLift f a b) :
    CylinderMap (R.cylinder f n) := by
  have hp {v : Plane} {l : ℤ} (hn : Function.Periodic n (0,v))
      (hp : ∀ z, f (z+v) = f z + l) : Function.Periodic (R.cylinder f n) (0,v) := by
    intro q
    rw [Ramp.cylinder,Prod.snd_add,hp,hn,R.code_shift]
    rfl
  refine ⟨?_,?_,hp h.first.1 hf.first,hp h.first.2 hf.second⟩
  · exact fun t _ z => R.code_smooth
      (f := f ∘ Prod.snd) (hf.smooth.contDiffAt.comp _ contDiffAt_snd) (h.main (t,z))
  · exact fun t _ z => R.code_unit _ _ fun ha => (h.pair (t,z) ha).1

theorem CylinderFrame.integral (h : CylinderFrame R f n m) (hf : PeriodicLift f a b) :
    (∫ x in cube, chartJac3 (R.cylinder f n ∘ splitL) x) =
      (π/2) * (R.cap f (fun z => n (1,z)) (fun z => m (1,z)) -
        R.cap f (fun z => n (0,z)) (fun z => m (0,z))) := by
  let W := wedge (R.degree ∘ (f ∘ base)) (alpha (n ∘ splitL) (m ∘ splitL))
  have hF (x : E3) := (hf.smooth.comp smooth_base).contDiffAt (x := x)
  have hn (x : E3) (ha : R.active ((f ∘ base) x)) :
      ContDiffAt ℝ 1 (n ∘ splitL) x :=
    ((h.main (splitL x) ha).of_le (by norm_num)).comp x splitL.contDiff.contDiffAt
  have hm (x : E3) (ha : R.active ((f ∘ base) x)) :
      ContDiffAt ℝ 2 (m ∘ splitL) x :=
    (h.aux (splitL x) ha).comp x splitL.contDiff.contDiffAt
  have hp (x : E3) (ha : R.active ((f ∘ base) x)) :
      ∀ᶠ y in 𝓝 x, Pair ((n ∘ splitL) y) ((m ∘ splitL) y) :=
    ((hF x).continuousAt.eventually (Ramp.near_active ha)).mono
      fun y hy => h.pair (splitL y) hy
  have hw (x : E3) (_ : x ∈ cube) (u v : E3) :
      ContDiffAt ℝ 1 (fun y => W y u v) x :=
    R.wedge_smooth (hF x) (fun ha => alpha_smooth (hn x ha) (hm x ha)) _ _
  have he (x : E3) : chartJac3 (R.cylinder f n ∘ splitL) x =
      π/2 * cyclic W x (ev 0) (ev 1) (ev 2) :=
    R.jac_cyclic (hF x) (hn x) (hm x) (hp x) _ _ _
  have hs := cylinder_stokes hw
    (fun x _ => R.wedge_shift n m f ev_split₁ h.first.1 h.second.1 hf.first x)
    (fun x _ => R.wedge_shift n m f ev_split₂ h.first.2 h.second.2 hf.second x)
  simp_rw [he]
  rw [integral_const_mul]
  unfold cyclic
  rw [hs]
  simp only [W,h.wedge_join hf,Ramp.cap]

end Spin

end StationaryEnds.RiemannianAppendix.Cut
