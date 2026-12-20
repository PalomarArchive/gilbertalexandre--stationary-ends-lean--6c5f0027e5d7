module

public import StationaryEnds.RiemannianAppendix.PrimitiveChart

/-!
# Fiber integrals on angular tori

A one-form with positive vertical coefficient gives a measure on each
circle. Its exterior derivative bounds the variation of total mass.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Fiber

structure Coform (c : ℝ) where
  p : Plane → ℝ
  q : Plane → ℝ
  hp : ContDiff ℝ 1 p
  hq : ContDiff ℝ 1 q
  positive : ∀ z, 0 < q z
  first : Function.Periodic q (1,0)
  second : Function.Periodic q (0,1)
  other : Function.Periodic p (0,1)
  bound : ∀ z, |fderiv ℝ q z (1,0) - fderiv ℝ p z (0,1)| ≤ c * q z

variable {c : ℝ} {f : Plane → ℝ}

def column (f : Plane → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..1, f (x,t)

theorem column_smooth (h : ContDiff ℝ 1 f) : ContDiff ℝ 1 (column f) := by
  rw [← contDiffOn_univ]
  exact ContDiffOn.parametric_intervalIntegral (f := fun x t => f (x,t)) (n := 1)
    isOpen_univ h.contDiffOn

theorem horizontal (h : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun a => f (a,y)) (fderiv ℝ f (x,y) (1,0)) x := by
  have hd : HasDerivAt (fun a => (a,y)) ((1,0):Plane) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact (h.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ hd

theorem vertical (h : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun b => f (x,b)) (fderiv ℝ f (x,y) (0,1)) y := by
  have hd : HasDerivAt (fun b => (x,b)) ((0,1):Plane) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact (h.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ hd

theorem column_deriv (h : ContDiff ℝ 1 f) (x b : ℝ) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..b, f (y,t))
      (∫ t in (0:ℝ)..b, fderiv ℝ f (x,t) (1,0)) x := by
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := fun x t => f (x,t)) (μ := volume) (a := 0) (b := b) (x₀ := x)
    (u := univ) univ_mem h.contDiffOn
  have hi : IntervalIntegrable (fun t => fderiv ℝ (fun x => f (x,t)) x) volume 0 b :=
    (ContDiffOn.fderiv_left (n := 0) (f := fun x t => f (x,t)) isOpen_univ
      (s := uIcc 0 b) h.contDiffOn).continuousOn.comp
      (f := fun t : ℝ => (x,t)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨mem_univ _,ht⟩) |>.intervalIntegrable
  convert hd.hasDerivAt using 1
  rw [ContinuousLinearMap.intervalIntegral_apply hi]
  exact intervalIntegral.integral_congr fun t _ => (horizontal h x t).deriv.symm

theorem integral_vertical (h : ContDiff ℝ 1 f) (x b : ℝ) :
    (∫ t in (0:ℝ)..b, fderiv ℝ f (x,t) (0,1)) = f (x,b) - f (x,0) := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => vertical h x t)
    ((((h.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const).intervalIntegrable _ _)

namespace Coform

variable (A : Coform c)

def mass := column A.q

theorem smooth : ContDiff ℝ 1 A.mass := column_smooth A.hq

theorem pos (x : ℝ) : 0 < A.mass x :=
  intervalIntegral.integral_pos zero_lt_one
    (A.hq.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ _ => (A.positive _).le) ⟨0,⟨le_rfl,zero_le_one⟩,A.positive _⟩

theorem periodic : Function.Periodic A.mass 1 := by
  intro x
  refine intervalIntegral.integral_congr fun t _ => ?_
  simpa using A.first (x,t)

theorem vertical_error {x t : ℝ} (ht : 0 ≤ t) :
    |(∫ y in (0:ℝ)..t, fderiv ℝ A.q (x,y) (1,0)) - (A.p (x,t) - A.p (x,0))| ≤
      c * (∫ y in (0:ℝ)..t, A.q (x,y)) := by
  have h v (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) :
      Continuous (fun y => fderiv ℝ f (x,y) v) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hp := h (0,1) _ A.hp
  have hq := h (1,0) _ A.hq
  rw [← integral_vertical A.hp,← intervalIntegral.integral_sub
    (hq.intervalIntegrable _ _) (hp.intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
    (intervalIntegral.integral_mono_on ht ((hq.sub hp).abs.intervalIntegrable _ _)
      ((A.hq.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _ |>.const_mul _)
      (fun t _ => A.bound _))

theorem growth (x : ℝ) : |deriv A.mass x| ≤ c * A.mass x := by
  have h : A.p (x,1) = A.p (x,0) := by simpa using A.other (x,0)
  show |deriv (fun a => ∫ t in (0:ℝ)..1, A.q (a,t)) x| ≤ _
  rw [(column_deriv A.hq x 1).deriv]
  simpa only [h,sub_self,sub_zero,mass,column] using A.vertical_error (x := x) zero_le_one

theorem comparable (hc : c ≤ 1/2) :
    ∃ m, 0 < m ∧ ∀ x : ℝ, A.mass x ≤ m ∧ m ≤ 2 * A.mass x := by
  obtain ⟨x,hx,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) A.smooth.continuous.continuousOn
  have hp := A.pos x
  refine ⟨A.mass x,hp,fun y => ?_⟩
  have hy : Int.fract y ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have he : A.mass (Int.fract y) = A.mass y := by
    simpa using A.periodic.sub_zsmul_eq (x := y) ⌊y⌋
  rw [← he]
  refine ⟨hm hy,?_⟩
  have hd (z : ℝ) (hz : z ∈ Icc 0 1) : ‖deriv A.mass z‖ ≤ 1/2 * A.mass x := by
    rw [Real.norm_eq_abs]
    exact (A.growth z).trans (mul_le_mul hc (hm hz) (A.pos z).le (by norm_num))
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => A.smooth.differentiable one_ne_zero z) hd hy hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
  have hs : |x - Int.fract y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  linarith [(le_abs_self _).trans
    (hh.trans (mul_le_mul_of_nonneg_left hs (show 0 ≤ 1/2 * A.mass x by positivity)))]

end Coform

end Cut.Fiber

end StationaryEnds.RiemannianAppendix
