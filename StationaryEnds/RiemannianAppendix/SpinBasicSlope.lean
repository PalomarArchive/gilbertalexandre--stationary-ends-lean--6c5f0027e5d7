module

public import StationaryEnds.RiemannianAppendix.SpinReference
public import StationaryEnds.RiemannianAppendix.SpinLinkParity

/-!
# Spin signs on the three primitive torus curves
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix.Cut.Spin

open Set Filter Topology Metric MeasureTheory Real
open scoped ContDiff RealInnerProductSpace


variable {S : Set E3} {f : E3 → ℝ} {Y N Z : Plane → E3}

open Quaternion

private theorem lift_cross {n m : E3} {q : ℍ} (h : Lift n m q) :
    Lift n (cross n m) (q * spin (π/4)) := by
  have hu : ‖q * spin (π/4)‖ = 1 := by rw [norm_mul,h.unit,norm_spin,one_mul]
  have hl := lift_act hu
  rw [← orient_act hu,← orient_act hu,h.turn_axis,h.turn_second,
    show 2 * (π/4) = π/2 by ring,cos_pi_div_two,sin_pi_div_two,zero_smul,zero_add,one_smul] at hl
  exact hl

theorem Monodromy.crossed {n m : ℝ → E3} {l : ℤ} (h : Monodromy n m l) :
    Monodromy n (fun r => cross (n r) (m r)) l := by
  obtain ⟨Q,hQ,hL,hp⟩ := h
  refine ⟨fun r => Q r * spin (π/4),hQ.mul continuous_const,fun r => lift_cross (hL r),?_⟩
  intro r
  simp only [hp r,smul_mul_assoc]

def slopeCurve (Y : Plane → E3) (v : Plane) (r : ℝ) := Y (r • v)

theorem slopeCurve_periodic {v : Plane} (h : Function.Periodic Y v) :
    Function.Periodic (slopeCurve Y v) 1 := by
  intro r
  simpa only [slopeCurve,add_smul,one_smul] using h (r • v)

theorem slopeCurve_smooth (h : ContDiff ℝ 2 Y) (v : Plane) : ContDiff ℝ 2 (slopeCurve Y v) := by
  unfold slopeCurve
  fun_prop

theorem slopeCurve_derivative (h : ContDiff ℝ 2 Y) (v : Plane) (r : ℝ) :
    deriv (slopeCurve Y v) r = fderiv ℝ Y (r • v) v := by
  have hd := (h.differentiable (by simp) (r • v)).hasFDerivAt
  simpa only [one_smul] using!
    (hd.comp_hasDerivAt r ((hasDerivAt_id' r).smul_const v)).deriv

theorem Signs.slopeCurve_monodromy (L : Signs N Z) {v : Plane} {k : ℤ}
    (h : ∀ z, L.Q (z+v) = (-1:ℝ)^k • L.Q z) :
    Monodromy (slopeCurve N v) (slopeCurve Z v) k := by
  have hc := L.continuous
  refine ⟨fun r => L.Q (r • v),by fun_prop,fun r => L.lift _,?_⟩
  intro r
  simp only [add_smul,one_smul,h]

theorem Signs.diagonal (L : Signs N Z) (z : Plane) :
    L.Q (z+(1,1)) = (-1:ℝ)^(L.p+L.r) • L.Q z := by
  rw [show ((1,1):Plane) = (0,1)+(1,0) by simp,← add_assoc,L.first,L.second,
    zpow_add₀ (by norm_num),smul_smul]

theorem slopeCurve_simple (h : ∀ z w, Y z = Y w ↔ flatTorus.φ z = flatTorus.φ w)
    {v : Plane} (hv : v.1 = 1 ∨ v.2 = 1) :
    Simple (slopeCurve Y v) := by
  intro r t he
  have hu := (h (r • v) (t • v)).mp he
  have hi : (r : Circle) = (t : Circle) := by
    rcases hv with hv|hv
    · have hh : ((r * v.1 : ℝ) : Circle) = ((t * v.1 : ℝ) : Circle) := congrArg Prod.fst hu
      simpa [hv] using hh
    have hh : ((r * v.2 : ℝ) : Circle) = ((t * v.2 : ℝ) : Circle) := congrArg Prod.snd hu
    simpa [hv] using hh
  obtain ⟨u,hu⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp
    (show ((r-t:ℝ) : Circle) = 0 by rw [AddCircle.coe_sub,hi,sub_self])
  exact ⟨u,by simpa using hu.symm⟩

private theorem slopeCurve_independent {v : Plane} (hY : ContDiff ℝ 2 Y)
    (ht : ∀ z, ⟪cross (N z) (Z z),fderiv ℝ Y z v⟫ ≠ 0) :
    independent (slopeCurve Y v) (slopeCurve N v) (slopeCurve Z v) := by
  intro r
  rw [slopeCurve_derivative hY]
  exact ht _

private theorem plus_periodic (hp : Function.Periodic Y (1,0))
    (hq : Function.Periodic Y (0,1)) : Function.Periodic Y (1,1) := by
  simpa using hp.add_period hq

theorem Reference.horizontal (hZ : Reference Y N Z) (hY : ContDiff ℝ 2 Y) :
    independent (slopeCurve Y (1,0)) (slopeCurve N (1,0))
      (fun r => cross (slopeCurve N (1,0) r) (slopeCurve Z (1,0) r)) := by
  intro r
  rw [slopeCurve_derivative hY]
  simp only [slopeCurve,(hZ.pair _).cross_left,inner_neg_left]
  exact neg_ne_zero.mpr (hZ.positive _).ne'

def BasicSlope (s t : ℤ) : Prop :=
  s = 1 ∧ t = 0 ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 1

theorem BasicSlope.periodic {s t : ℤ} (h : BasicSlope s t)
    (hp : Function.Periodic Y (1,0)) (hq : Function.Periodic Y (0,1)) :
    Function.Periodic (slopeCurve Y ((s:ℝ),(t:ℝ))) 1 := by
  apply slopeCurve_periodic
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa using hp
  · simpa using hq
  simpa using plus_periodic hp hq

theorem BasicSlope.simple {s t : ℤ} (h : BasicSlope s t)
    (hY : ∀ z w, Y z = Y w ↔ flatTorus.φ z = flatTorus.φ w) :
    Simple (slopeCurve Y ((s:ℝ),(t:ℝ))) := by
  apply slopeCurve_simple hY
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem Reference.primitive_test (hZ : Reference Y N Z)
    (hY : ContDiff ℝ 2 Y) (hN : ContDiff ℝ 2 N) (hp : Function.Periodic N (1,0))
    (L : Signs N Z) {s t : ℤ} (hst : BasicSlope s t) :
    ∃ M : ℝ → E3, ContDiff ℝ 2 M ∧ Function.Periodic M 1 ∧
      independent (slopeCurve Y ((s:ℝ),(t:ℝ))) (slopeCurve N ((s:ℝ),(t:ℝ))) M ∧
      Monodromy (slopeCurve N ((s:ℝ),(t:ℝ))) M (s*L.p + t*L.r) := by
  rcases hst with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero]
    refine ⟨_,?_,?_,hZ.horizontal hY,(L.slopeCurve_monodromy L.first).crossed⟩
    · exact (smooth_cross.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp
        ((slopeCurve_smooth hN _).prodMk (slopeCurve_smooth hZ.smooth _))
    intro r
    simp only [slopeCurve_periodic hp r,slopeCurve_periodic hZ.first r]
  · simp only [Int.cast_one,Int.cast_zero,zero_mul,one_mul,zero_add]
    exact ⟨_,slopeCurve_smooth hZ.smooth _,slopeCurve_periodic hZ.second,
      slopeCurve_independent hY hZ.vertical,L.slopeCurve_monodromy L.second⟩
  simp only [Int.cast_one,one_mul]
  exact ⟨_,slopeCurve_smooth hZ.smooth _,slopeCurve_periodic (plus_periodic hZ.first hZ.second),
    slopeCurve_independent hY hZ.diagonal,L.slopeCurve_monodromy L.diagonal⟩

theorem Reference.odd_sign (hZ : Reference Y N Z)
    (hY : ContDiff ℝ 2 Y) (h₁ : Function.Periodic Y (1,0)) (h₂ : Function.Periodic Y (0,1))
    (hi : ∀ z w, Y z = Y w ↔ flatTorus.φ z = flatTorus.φ w)
    (hN : ContDiff ℝ 2 N) (hp : Function.Periodic N (1,0)) (hq : Function.Periodic N (0,1))
    (L : Signs N Z) {s t : ℤ} (hst : BasicSlope s t)
    {d : ℝ} (hd : 0 < d) (hsep : Separated (slopeCurve Y ((s:ℝ),(t:ℝ)))
      (slopeCurve N ((s:ℝ),(t:ℝ))) d)
    (hl : ∃ l : ℤ, Even l ∧
      Link (fun r => slopeCurve Y ((s:ℝ),(t:ℝ)) r - d • slopeCurve N ((s:ℝ),(t:ℝ)) r)
        (slopeCurve Y ((s:ℝ),(t:ℝ))) = 4*π*l) :
    ¬ Even (s*L.p + t*L.r) := by
  obtain ⟨M,hm,hr,ht,hL⟩ := hZ.primitive_test hY hN hp L hst
  have h := spin_of_even_link (slopeCurve_smooth hY _) (slopeCurve_smooth hN _) hm
    (hst.periodic h₁ h₂) (hst.periodic hp hq) hr ht hL (hst.simple hi) hd hsep hl
  rintro ⟨k,hk⟩
  rw [hk,zpow_add₀ (by norm_num),sign_square] at h
  norm_num at h

end StationaryEnds.RiemannianAppendix.Cut.Spin
