module

public import StationaryEnds.RiemannianAppendix.SegmentAction
public import StationaryEnds.RiemannianAppendix.SegmentEnergy

/-!
# No corners and the index inequality from metric minimality

Test a broken unit-speed minimizer against all continuous piecewise C¹
variations fixing its endpoints. The two boundary terms of the first
variation force the velocities at the join to agree. The remaining
boundary terms of the second variation then cancel.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


namespace MetricConnection
variable {g : E3 → Bil3} (C : MetricConnection g)
structure UnitArc (a b : ℝ) (q u : ℝ → E3) : Prop extends C.Geodesic a b q u where
  unit : ∀ t ∈ Icc a b, g (q t) (u t) (u t) = 1

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {Φ : E3 ≃ₜ X} {μ : Measure X}
  {C} {a s b : ℝ} {q u p z v w V W : ℝ → E3}

structure MinimizingJoin (C : MetricConnection g) (Φ : E3 ≃ₜ X) (a s b : ℝ)
    (q u p z : ℝ → E3) : Prop where
  left : C.UnitArc a s q u
  right : C.UnitArc s b p z
  inner : s ∈ Ioo a b
  join : q s = p s
  distance : dist (Φ (p b)) (Φ (q a)) = b-a

theorem UnitArc.kinetic_zero (h : C.UnitArc a b q u) (hab : a ≤ b) (v w : ℝ → E3) :
    action (kinetic g) a b q u v w 0 = (b-a)/2 := by
  rw [action_zero]
  have he : EqOn (fun t => kinetic g (q t) (u t) (v t) (w t)) (fun _ => (1:ℝ)/2)
      (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun _ ht => congrArg (· / 2) (h.unit _ ht)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem varied_energy (h : Blowdown.Physical μ Φ g) (hab : a ≤ b)
    (hq : IndexForm.Admissible a b q u) (hv : IndexForm.Admissible a b v w) (r : ℝ) :
    dist (Φ (q b + r • v b)) (Φ (q a + r • v a)) ≤
      action (kinetic g) a b q u v w r + (b-a)/2 := by
  have ha : IndexForm.Admissible a b (fun t => q t + r • v t) (fun t => u t + r • w t) :=
    ⟨fun t ht => (hq.1 _ ht).fun_add ((hv.1 _ ht).const_smul r),
      hq.2.add ((show ContinuousOn (fun _ : ℝ => r) (Icc a b) from continuousOn_const).smul hv.2)⟩
  exact h.segment_energy hab ha

namespace MinimizingJoin
variable (j : C.MinimizingJoin Φ a s b q u p z) (h : Blowdown.Physical μ Φ g)
  (hv : IndexForm.Admissible a s v w) (hV : IndexForm.Admissible s b V W)
  (h₀ : v a = 0) (hm : v s = V s) (h₁ : V b = 0)

include j h hv hV h₀ hm h₁ in
theorem minimal (t : ℝ) :
    action (kinetic g) a s q u v w 0 + action (kinetic g) s b p z V W 0 ≤
    action (kinetic g) a s q u v w t + action (kinetic g) s b p z V W t := by
  have hl := varied_energy h j.inner.1.le j.left.admissible hv t
  have hr := varied_energy h j.inner.2.le j.right.admissible hV t
  rw [h₀,smul_zero,add_zero,j.join,hm] at hl
  rw [h₁,smul_zero,add_zero] at hr
  have hd := dist_triangle (Φ (p b)) (Φ (p s + t • V s)) (Φ (q a))
  rw [j.distance] at hd
  rw [j.left.kinetic_zero j.inner.1.le,j.right.kinetic_zero j.inner.2.le]
  linarith

include j h hv hV h₀ hm h₁ in
theorem first_join : g (q s) (u s) (v s) = g (p s) (z s) (V s) := by
  have hmin : IsLocalMin (fun t => action (kinetic g) a s q u v w t +
      action (kinetic g) s b p z V W t) 0 :=
    Eventually.of_forall (j.minimal h hv hV h₀ hm h₁)
  have hder := (j.left.first_deriv hv j.inner.1.le 0).fun_add (j.right.first_deriv hV j.inner.2.le 0)
  have hz := hmin.hasDerivAt_eq_zero hder
  rw [j.left.first_boundary hv j.inner.1.le,j.right.first_boundary hV j.inner.2.le,h₀,h₁,
    map_zero,map_zero] at hz
  linarith

include j h in
theorem no_corner : u s = z s := by
  apply C.ext_vec (q s)
  intro d
  let A := (s-a)⁻¹ • d
  let B := (b-s)⁻¹ • d
  have hv' : IndexForm.Admissible a s (fun t => (t-a) • A) (fun _ => A) := by
    refine ⟨fun t _ => ?_,continuousOn_const⟩
    simpa using ((hasDerivAt_id' t).sub_const a).smul_const A
  have hV' : IndexForm.Admissible s b (fun t => (b-t) • B) (fun _ => -B) := by
    refine ⟨fun t _ => ?_,continuousOn_const⟩
    simpa using ((hasDerivAt_id' t).const_sub b).smul_const B
  have ha : (s-a) • A = d := smul_inv_smul₀ (sub_pos.mpr j.inner.1).ne' d
  have hb : (b-s) • B = d := smul_inv_smul₀ (sub_pos.mpr j.inner.2).ne' d
  have he := j.first_join h hv' hV' (by simp) (ha.trans hb.symm) (by simp)
  rwa [ha,hb,← j.join] at he

include j h hv hV h₀ hm h₁ in
theorem index_nonnegative :
    0 ≤ action C.indexDensity a s q u v w 0 + action C.indexDensity s b p z V W 0 := by
  have he := IndexForm.second_nonnegative (j.minimal h hv hV h₀ hm h₁)
    (fun t => (j.left.first_deriv hv j.inner.1.le t).fun_add
      (j.right.first_deriv hV j.inner.2.le t))
    ((j.left.second_deriv hv j.inner.1.le 0).fun_add (j.right.second_deriv hV j.inner.2.le 0))
  have h1 := j.left.second_boundary hv j.inner.1.le
  have h2 := j.right.second_boundary hV j.inner.2.le
  have hz (x u : E3) : C.correction x u 0 = 0 := by simp [correction]
  rw [h₀,hz,j.join,j.no_corner h,hm] at h1
  rw [h₁,hz] at h2
  linarith

end MinimizingJoin
end MetricConnection
end StationaryEnds.RiemannianAppendix
