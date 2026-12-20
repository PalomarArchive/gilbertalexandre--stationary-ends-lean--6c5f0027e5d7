module

public import StationaryEnds.RiemannianAppendix.ExteriorVolume

/-!
# The compact-side volume estimate

A finite covering of a fixed sphere suffices for the comparison with
distant spheres. Bounded patch groups disappear and unbounded groups
supply shortcuts avoiding the exceptional ball. The weak comparison
tested against the collar cutoff divided by the shifted distance then
gives the inverse-square integral bound of Step 2.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology Metric MeasureTheory Real


namespace Cut

variable {X : Type*} [MetricSpace X]

/-- Existence of a point at each prescribed distance along a minimizing
segment between two given endpoints. -/
def HasSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ a ∈ Icc 0 (dist y x), ∃ z : X, dist z x = a ∧ dist y z = dist y x - a

/-- A uniform shortcut to an arbitrarily distant sphere. The lower
threshold on the starting radius is independent of the chosen sphere. -/
theorem distant_sphere_shortcut [ProperSpace X] (hg : HasSegments X)
    (o : X) {r₀ : ℝ} (hr : 0 ≤ r₀) :
    ∀ᶠ R : ℝ in atTop, ∀ x : X, R ≤ dist x o → ∀ L ≥ r₀ + 1,
      ∃ y ∈ sphere o L, dist x y < dist x o + L - 2 * r₀ := by
  classical
  let b := r₀ + 1
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨a,_,ha,hcov⟩ := (isCompact_sphere o b).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/2)
  let G := fun c : X => {z : X | ∃ p ∈ sphere o b, p ∈ ball c (1/2) ∧ dist z p = dist z o - b}
  have hgroup : ∀ c ∈ a, ∀ᶠ R : ℝ in atTop, ∀ x ∈ G c, R ≤ dist x o →
      ∀ L : ℝ, ∃ z ∈ G c, L ≤ dist z o := by
    intro c _
    by_cases h : ∀ L : ℝ, ∃ z ∈ G c, L ≤ dist z o
    · exact Eventually.of_forall fun _ _ _ _ => h
    push Not at h
    obtain ⟨T,hT⟩ := h
    filter_upwards [eventually_ge_atTop T] with R hR
    intro x hx hh
    exact ((hT x hx).not_ge (hR.trans hh)).elim
  filter_upwards [eventually_ge_atTop b,(eventually_all_finite ha).mpr hgroup] with R hR hR'
  intro x hx L hL
  obtain ⟨p,hp,hxp⟩ := hg o x b ⟨hb.le,hR.trans hx⟩
  obtain ⟨c,hc,hpc⟩ := mem_iUnion₂.mp (hcov (mem_sphere.mpr hp))
  have hG : x ∈ G c := ⟨p,mem_sphere.mpr hp,hpc,hxp⟩
  obtain ⟨z,⟨q,hq,hqc,hzq⟩,hz⟩ := hR' c hc x hG hx L
  obtain ⟨y,hyq,hzy⟩ := hg q z (L-b) ⟨sub_nonneg.mpr hL,by linarith⟩
  have hqo := mem_sphere.mp hq
  have hyo : dist y o = L := by linarith [dist_triangle y q o,dist_triangle z y o]
  refine ⟨y,mem_sphere.mpr hyo,?_⟩
  have hpq := dist_triangle_right p q c
  change dist z q = dist z o - (r₀ + 1) at hzq
  unfold b at hxp hyq
  linarith [mem_ball.mp hpc, mem_ball.mp hqc, dist_triangle4 x p q y, dist_comm q y]

/-- A minimizing segment to the distant sphere that enjoys the shortcut
cannot visit the exceptional ball. -/
theorem avoids_core {o x y z : X} {r₀ : ℝ}
    (hshort : dist x y < dist x o + dist y o - 2 * r₀)
    (hz : dist x z + dist z y = dist x y) : r₀ < dist z o := by
  linarith [dist_triangle x z o,dist_triangle y z o,dist_comm z y]

theorem eventually_avoids_core [ProperSpace X] (hg : HasSegments X)
    (o : X) {r₀ : ℝ} (hr : 0 ≤ r₀) :
    ∀ᶠ R : ℝ in atTop, ∀ x : X, R ≤ dist x o → ∀ L ≥ r₀ + 1,
      ∀ y ∈ sphere o L, dist x y = infDist x (sphere o L) →
      ∀ z, dist x z + dist z y = dist x y → r₀ < dist z o := by
  filter_upwards [distant_sphere_shortcut hg o hr] with R hR
  intro x hx L hL y hy he z hz
  obtain ⟨w,hw,hd⟩ := hR x hx L hL
  apply avoids_core (x := x) (y := y) _ hz
  rw [he, mem_sphere.mp hy]
  exact (infDist_le_dist_of_mem hw).trans_lt hd


variable [MeasurableSpace X] {P : Type*} [MeasurableSpace P]

def barrier (o : X) (L : ℝ) (x : X) : ℝ := 4 + infDist x (sphere o L) - L

/-- Core geometry and the weak distance comparison at the test `χ/h`.
The term `grad` is the pairing of the cutoff and distance gradients.
Only the collar cost and the area bound on its gradient enter the final
constant. -/
structure BarrierTest (μ : Measure P) (x : P → X) (o : X) (A C : ℝ) where
  D : ℝ
  L : ℝ
  radius : ∀ p, 1 ≤ dist (x p) o ∧ dist (x p) o ≤ D
  far : 8 * (4 + D) ≤ L
  sphere_nonempty : (sphere o L).Nonempty
  separation : ∀ p, ∀ y ∈ sphere o L, ∃ z, dist z o ≤ 13/10 ∧
    dist (x p) z + dist z y = dist (x p) y
  mx : Measurable x
  χ : P → ℝ
  grad : P → ℝ
  mχ : Measurable χ
  hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1
  gradient : Integrable grad μ
  collar : (∫ p, 1 - χ p ∂μ) ≤ C * A
  grad_cost : (∫ p, |grad p| ∂μ) ≤ C * A
  weak : (∫ p, χ p / barrier o L (x p) ^ 2 ∂μ) ≤
    (∫ p, 2 * χ p / ((L-D) * barrier o L (x p)) ∂μ) + ∫ p, grad p / barrier o L (x p) ∂μ

namespace BarrierTest

variable {μ : Measure P} {x : P → X} {o : X} {A C : ℝ} (H : BarrierTest μ x o A C)

def h (p : P) : ℝ := barrier o H.L (x p)

theorem bounds (p : P) : 1 ≤ H.h p ∧ H.h p ≤ 4 + dist (x p) o ∧
    4 * H.h p ≤ H.L - H.D := by
  have hlo : H.L - 13 / 10 ≤ infDist (x p) (sphere o H.L) := by
    rw [le_infDist H.sphere_nonempty]
    intro y hy
    obtain ⟨z,hz,he⟩ := H.separation p y hy
    linarith [dist_nonneg (x := x p) (y := z), dist_triangle y z o, dist_comm y z, mem_sphere.mp hy]
  obtain ⟨y,hy⟩ := H.sphere_nonempty
  have hup := infDist_le_dist_of_mem (x := x p) hy
  have hdist := dist_triangle_right (x p) y o
  have hyo := mem_sphere.mp hy
  unfold h barrier
  exact ⟨by linarith,by linarith,by linarith [H.far,(H.radius p).2,dist_nonneg (x := x p) (y := o)]⟩

theorem mh [BorelSpace X] : Measurable H.h := by
  unfold h barrier
  have hdist := (continuous_infDist_pt (sphere o H.L)).measurable.comp H.mx
  exact (measurable_const.add hdist).sub measurable_const

theorem pointwise (p : P) :
    2 * H.χ p / ((H.L-H.D) * H.h p) ≤ (H.χ p / H.h p ^ 2) / 2 ∧
    |H.grad p / H.h p| ≤ |H.grad p| ∧
    1 / dist (x p) o ^ 2 ≤ (1 - H.χ p) + 25 * (H.χ p / H.h p ^ 2) := by
  obtain ⟨hh,hh',hh''⟩ := H.bounds p
  have hp : 0 < H.h p := by linarith
  have hL : 0 < H.L-H.D := by linarith
  have hr := (H.radius p).1
  have hr' : 0 < dist (x p) o := by linarith
  obtain ⟨hχ,hχ'⟩ := H.hχ p
  refine ⟨?_,?_,?_⟩
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hh'' (mul_nonneg hχ hp.le)]
  · rw [abs_div, abs_of_pos hp]
    exact div_le_self (abs_nonneg _) hh
  · have h1 : 1 / dist (x p) o ^ 2 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hr)
    have h2 : 1 / dist (x p) o ^ 2 ≤ 25 / H.h p ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [pow_le_pow_left₀ hp.le (by linarith : H.h p ≤ 5 * dist (x p) o) 2]
    rw [← mul_div_assoc, mul_comm 25, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hχ'),
      mul_le_mul_of_nonneg_left h2 hχ]

variable [BorelSpace X] [IsFiniteMeasure μ]

omit [BorelSpace X] in
theorem cutoff_integrable : Integrable H.χ μ := by
  refine (integrable_const (1:ℝ)).mono' H.mχ.aestronglyMeasurable (Eventually.of_forall ?_)
  intro p
  rw [Real.norm_of_nonneg (H.hχ p).1]
  exact (H.hχ p).2

theorem weighted_integrable : Integrable (fun p => H.χ p / H.h p ^ 2) μ := by
  refine H.cutoff_integrable.mono' (H.mχ.div (H.mh.pow_const _)).aestronglyMeasurable
    (Eventually.of_forall ?_)
  intro p
  have h1 := (H.hχ p).1
  rw [Real.norm_of_nonneg (div_nonneg h1 (sq_nonneg _))]
  exact div_le_self h1 (one_le_pow₀ (H.bounds p).1)

include H

theorem radial_integrable : Integrable (fun p => 1 / dist (x p) o ^ 2) μ := by
  have hm : Measurable (fun p => 1 / dist (x p) o ^ 2) := by
    have hx := H.mx
    fun_prop
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall ?_)
  intro p
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (one_le_pow₀ (H.radius p).1)

/-- Testing the logarithmic barrier bounds the integral away from the
collar by twice the gradient cost. Both sides of the weak inequality are
integrable by the preceding pointwise comparisons. -/
theorem weighted_bound : (∫ p, H.χ p / H.h p ^ 2 ∂μ) ≤ 2 * (C * A) := by
  let f := fun p => H.χ p / H.h p ^ 2
  let g := fun p => 2 * H.χ p / ((H.L-H.D) * H.h p)
  let k := fun p => H.grad p / H.h p
  have hg : Integrable g μ := by
    have hm : Measurable g := by
      have hh := H.mh
      have hχ := H.mχ
      unfold g
      fun_prop
    refine (H.weighted_integrable.div_const 2).mono' hm.aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro p
    have hp := (H.hχ p).1
    have hq := (H.bounds p).1
    have hL : 0 < H.L - H.D := by linarith [(H.bounds p).2.2]
    have hh : 0 < H.h p := by linarith
    rw [Real.norm_of_nonneg (by unfold g; positivity)]
    exact (H.pointwise p).1
  have hk : Integrable k μ := by
    refine H.gradient.abs.mono' (H.gradient.aemeasurable.div H.mh.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro p
    rw [Real.norm_eq_abs]
    exact (H.pointwise p).2.1
  have h1 := integral_mono hg (H.weighted_integrable.div_const 2) (fun p => (H.pointwise p).1)
  rw [integral_div] at h1
  have h2 := integral_mono hk H.gradient.abs
    (fun p => (le_abs_self _).trans (H.pointwise p).2.1)
  have h3 : (∫ p, f p ∂μ) ≤ (∫ p, g p ∂μ) + ∫ p, k p ∂μ := H.weak
  unfold f at h3
  linarith [H.grad_cost]

/-- **Step 2, inverse-square integral.** The constant is independent of
the maximum radius of the compact side and of the comparison sphere. -/
theorem volume_bound : (∫ p, 1 / dist (x p) o ^ 2 ∂μ) ≤ (51 * C) * A := by
  have hi : Integrable (fun p => 1 - H.χ p) μ :=
    (integrable_const (1:ℝ)).sub H.cutoff_integrable
  have hj := H.weighted_integrable.const_mul 25
  have hb := integral_mono H.radial_integrable (hi.add hj) (fun p => (H.pointwise p).2.2)
  simp only [Pi.add_apply] at hb
  rw [integral_add hi hj,integral_const_mul] at hb
  linarith [H.weighted_bound,H.collar]


end BarrierTest


end Cut

end StationaryEnds.RiemannianAppendix
