module

public import StationaryEnds.RiemannianAppendix.FiberMass

/-!
# Calibrating primitive on the universal cover of a torus

Normalize the vertical mass to one and use the horizontal component
as the initial derivative along the zero section. The curl estimate
bounds the horizontal error through a full turn.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


namespace Cut.Fiber.Coform

variable {c : ℝ} (A : Coform c)

def part (z : Plane) := ∫ y in (0:ℝ)..z.2, A.q (z.1,y)

def slope (x : ℝ) := A.p (x,0) / A.mass x

def potential (z : Plane) := A.part z / A.mass z.1 + ∫ x in (0:ℝ)..z.1, A.slope x

theorem part_smooth : ContDiff ℝ 1 A.part := by
  let f := fun z : Plane => fun y : ℝ => A.q (z.1,z.2*y)
  have h : ContDiff ℝ 1 (Function.uncurry f) :=
    A.hq.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have hp : ContDiff ℝ 1 (fun z => ∫ y in (0:ℝ)..1, f z y) := by
    rw [← contDiffOn_univ]
    exact ContDiffOn.parametric_intervalIntegral (f := f) (n := 1) isOpen_univ h.contDiffOn
  convert contDiff_snd.smul hp using 1
  funext z
  simpa [part,f] using (intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := 1) (fun t => A.q (z.1,t)) z.2).symm

theorem slope_continuous : Continuous A.slope :=
  (A.hp.continuous.comp (continuous_id.prodMk continuous_const)).div A.smooth.continuous
    (fun x => (A.pos x).ne')

theorem slope_deriv (x : ℝ) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..y, A.slope t) (A.slope x) x :=
  intervalIntegral.integral_hasDerivAt_right (A.slope_continuous.intervalIntegrable _ _)
    A.slope_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    A.slope_continuous.continuousAt

theorem potential_smooth : ContDiff ℝ 1 A.potential := by
  have hd : ContDiff ℝ 1 (fun y => ∫ t in (0:ℝ)..y, A.slope t) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (A.slope_deriv x).differentiableAt,
      (funext fun x => (A.slope_deriv x).deriv).symm ▸ A.slope_continuous⟩
  exact (A.part_smooth.div (A.smooth.comp contDiff_fst)
    (fun z => (A.pos _).ne')).add (hd.comp contDiff_fst)

theorem shift (x y : ℝ) : A.potential (x,y+1) = A.potential (x,y)+1 := by
  have hp : Function.Periodic (fun z => A.q (x,z)) 1 :=
    fun z => by simpa using A.second (x,z)
  have hi := (A.hq.continuous.comp (continuous_const (y := x) |>.prodMk continuous_id))
  have he : A.part (x,y+1) = A.part (x,y) + A.mass x := by
    have h := hp.intervalIntegral_add_eq y 0
    rw [zero_add] at h
    exact ((intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable 0 y) (hi.intervalIntegrable y (y+1))).symm.trans
      (congrArg (_+·) h))
  rw [potential,potential,he]
  dsimp
  rw [add_div,div_self (A.pos x).ne']
  ring

theorem partial_y (x y : ℝ) :
    fderiv ℝ A.potential (x,y) (0,1) = A.q (x,y) / A.mass x := by
  have hi := A.hq.continuous.comp (continuous_const (y := x) |>.prodMk continuous_id)
  have hd : HasDerivAt (fun t => A.part (x,t)) (A.q (x,y)) y :=
    intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  exact (vertical A.potential_smooth x y).unique ((hd.div_const (A.mass x)).add_const (∫ t in (0:ℝ)..x, A.slope t))

theorem partial_x (x y : ℝ) :
    fderiv ℝ A.potential (x,y) (1,0) =
      ((∫ t in (0:ℝ)..y, fderiv ℝ A.q (x,t) (1,0)) * A.mass x - A.part (x,y) * deriv A.mass x) /
        A.mass x ^ 2 + A.slope x := by
  have hd : HasDerivAt (fun t => A.part (t,y))
      (∫ t in (0:ℝ)..y, fderiv ℝ A.q (x,t) (1,0)) x := column_deriv A.hq _ _
  exact (horizontal A.potential_smooth x y).unique
    ((hd.div (A.smooth.differentiable one_ne_zero x).hasDerivAt (A.pos x).ne').add (A.slope_deriv x))

theorem drift (x y : ℝ) (n : ℤ) :
    A.potential (x,y + n) = A.potential (x,y) + n := by
  have hp : Function.Periodic (fun t => A.potential (x,t) - t) 1 := by
    intro t
    dsimp only
    rw [A.shift]
    ring
  have hh := hp.zsmul n y
  simp only [zsmul_eq_mul,mul_one] at hh
  linarith

theorem part_range (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ A.part (x,t) ∧ A.part (x,t) ≤ A.mass x := by
  have hi := A.hq.continuous.comp (continuous_const (y := x) |>.prodMk continuous_id)
  exact ⟨intervalIntegral.integral_nonneg ht.1 (fun _ _ => (A.positive _).le),
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun _ => (A.positive _).le) (hi.intervalIntegrable _ _)⟩

theorem short_error (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |fderiv ℝ A.potential (x,t) (1,0) - A.p (x,t) / A.mass x| ≤ 2*c := by
  have hc := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (A.bound (x,t))) (A.positive (x,t))
  have hm := A.pos x
  obtain ⟨hp,hq⟩ := A.part_range x ht
  let a := ∫ y in (0:ℝ)..t, fderiv ℝ A.q (x,y) (1,0)
  have he : |a - (A.p (x,t) - A.p (x,0))| ≤ c * A.part (x,t) :=
    A.vertical_error ht.1
  rw [A.partial_x,slope]
  change |(a*A.mass x - A.part (x,t) * deriv A.mass x) / A.mass x ^ 2 +
      A.p (x,0) / A.mass x - A.p (x,t) / A.mass x| ≤ _
  rw [show (a*A.mass x - A.part (x,t) * deriv A.mass x) / A.mass x ^ 2 +
      A.p (x,0) / A.mass x - A.p (x,t) / A.mass x =
      (a - (A.p (x,t) - A.p (x,0))) / A.mass x -
      A.part (x,t) * deriv A.mass x / A.mass x ^ 2 by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hm,abs_div,abs_of_nonneg (sq_nonneg (A.mass x)),abs_mul,abs_of_nonneg hp]
  refine le_trans (b := c + c) (add_le_add ?_ ?_) (by ring_nf; exact le_rfl)
  · exact (div_le_iff₀ hm).mpr (he.trans (mul_le_mul_of_nonneg_left hq hc))
  · rw [div_le_iff₀ (pow_pos hm _)]
    exact (mul_le_mul hq (A.growth x) (abs_nonneg _) hm.le).trans_eq (by ring)

theorem error (x y : ℝ) :
    |fderiv ℝ A.potential (x,y) (1,0) - A.p (x,y) / A.mass x| ≤ 2*c := by
  have hp : Function.Periodic (fun t => A.p (x,t)) 1 :=
    fun t => by simpa using A.other (x,t)
  have he : A.p (x,Int.fract y) = A.p (x,y) := by
    simpa using hp.sub_zsmul_eq (x := y) ⌊y⌋
  have hh : (fun t => A.potential (t,y)) =
      fun t => A.potential (t,Int.fract y) + ⌊y⌋ := by
    funext t
    simpa using A.drift t (Int.fract y) ⌊y⌋
  rw [← (horizontal A.potential_smooth x y).deriv,hh,
    ((horizontal A.potential_smooth x (Int.fract y)).add_const _).deriv,← he]
  exact A.short_error x ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem estimate (z v : Plane) :
    |fderiv ℝ A.potential z v| ≤
      |A.p z * v.1 + A.q z * v.2| / A.mass z.1 + 2*c*|v.1| := by
  have he : fderiv ℝ A.potential z v =
      (A.p z * v.1 + A.q z * v.2) / A.mass z.1 +
        (fderiv ℝ A.potential z (1,0) - A.p z / A.mass z.1)*v.1 := by
    conv_lhs =>
      rw [show v = v.1 • ((1,0):Plane) + v.2 • ((0,1):Plane) by ext <;> simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,A.partial_y z.1 z.2]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (A.pos _),abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (A.error _ _) (abs_nonneg _))

end Cut.Fiber.Coform

end StationaryEnds.RiemannianAppendix
