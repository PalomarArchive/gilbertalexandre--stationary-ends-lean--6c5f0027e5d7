module

public import StationaryEnds.RiemannianAppendix.TorusIntersection

/-!
# Smooth lifts preserving the winding increment

Approximate the periodic remainder of a real lift after removing its
affine increment. A small truncation at zero makes it vanish near
both ends of the interval. Smooth approximation with support control
then gives a smooth periodic extension.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open scoped ContDiff

namespace Cut

theorem smooth_fractional {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h₀ : ∀ᶠ y in 𝓝 (0:ℝ), f y = 0) (h₁ : ∀ᶠ y in 𝓝 (1:ℝ), f y = 0) :
    ContDiff ℝ 2 (fun y => f (Int.fract y)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hu := Int.lt_floor_add_one x
  by_cases h : (⌊x⌋:ℝ) < x
  · have he : (fun y => f (Int.fract y)) =ᶠ[𝓝 x] fun y => f (y - ⌊x⌋) := by
      filter_upwards [Ioo_mem_nhds h hu] with y hy
      have hxy : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩
      simp [Int.fract,hxy]
    exact (hf.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq he
  have he : x = (⌊x⌋:ℝ) := le_antisymm (le_of_not_gt h) (Int.floor_le _)


  have h' : (fun y => f (Int.fract y)) =ᶠ[𝓝 x] fun _ => 0 := by
    have hz : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))
    have ho : Tendsto (fun y => y - x + 1) (𝓝 x) (𝓝 1) := by
      simpa using hz.add (tendsto_const_nhds (x := (1:ℝ)))
    filter_upwards [hz.eventually h₀, ho.eventually h₁,
      Ioo_mem_nhds (show x - 1 < x by linarith) (show x < x + 1 by linarith)] with y hy hy' hyx
    rcases le_or_gt x y with hxy|hxy
    · have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨he ▸ hxy,hyx.2.trans_eq (by rw [← he])⟩
      rw [Int.fract,hfl,← he]
      exact hy
    have hfl : ⌊y⌋ = ⌊x⌋ - 1 := Int.floor_eq_iff.mpr (by
      push_cast
      rw [← he]
      exact ⟨hyx.1.le,by linarith⟩)
    rw [Int.fract,hfl,Int.cast_sub,Int.cast_one,← he,sub_sub_eq_add_sub,
      show y + 1 - x = y - x + 1 by ring]
    exact hy'
  exact contDiffAt_const.congr_of_eventuallyEq h'

/-- A smooth periodic perturbation of a prescribed affine lift.
Both values at the seam are retained. -/
theorem smooth_increment {u : ℝ → ℝ} {k δ : ℝ}
    (hu : ContinuousOn u (Icc 0 1)) (hk : u 1 - u 0 = k) (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ (∀ t, f (t + 1) = f t + k) ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist (f t) (u t) < δ := by
  let r := fun t : ℝ => IccExtend zero_le_one ((Icc 0 1).domRestrict u) t - (u 0 + k * t)
  have hr : Continuous r := (continuous_IccExtend_iff.mpr hu.domRestrict).sub (by fun_prop)
  have hr' : ∀ t ∈ Icc (0:ℝ) 1, r t = u t - (u 0 + k * t) := by
    intro t ht
    dsimp only [r]
    rw [IccExtend_of_mem zero_le_one _ ht]
    rfl
  have hr₀ : r 0 = 0 := by rw [hr' 0 (by simp)]; ring
  have hr₁ : r 1 = 0 := by rw [hr' 1 (by simp)]; linarith
  let g : ℝ → ℝ := fun t => r t - max (-(δ / 2)) (min (δ / 2) (r t))
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨h, hh, hclose, hs⟩ := hg.exists_contDiff_approx (n := 2) (ε := fun _ => δ/2)
    continuous_const (fun _ => by positivity)
  have hz : ∀ x, r x = 0 → ∀ᶠ y in 𝓝 x, h y = 0 := by
    intro x hx
    have ht : Tendsto r (𝓝 x) (𝓝 0) := hx ▸ hr.continuousAt
    filter_upwards [ht.eventually (Ioo_mem_nhds (show -(δ/2) < 0 by linarith)
      (show 0 < δ/2 by linarith))] with y hy
    apply Function.notMem_support.mp
    intro hm
    apply (Function.mem_support.mp (hs hm))
    change r y - max (-(δ / 2)) (min (δ / 2) (r y)) = 0
    rw [min_eq_right hy.2.le,max_eq_right hy.1.le,sub_self]
  have hp := smooth_fractional hh (hz _ hr₀) (hz _ hr₁)
  refine ⟨fun t => u 0 + k * t + h (Int.fract t), ?_, ?_, ?_⟩
  · exact ContDiff.add (by fun_prop) hp
  · intro t
    dsimp only
    rw [Int.fract_add_one]
    ring
  intro t ht
  have he : h (Int.fract t) = h t := by
    rcases ht.2.eq_or_lt with rfl|ht'
    · simp [(hz 0 hr₀).self_of_nhds,(hz 1 hr₁).self_of_nhds]
    · rw [Int.fract_eq_self.mpr ⟨ht.1,ht'⟩]
  dsimp only
  rw [he, Real.dist_eq, show u 0 + k * t + h t - u t = h t - r t by
    rw [hr' _ ht]; ring, ← Real.dist_eq]
  have hb : dist (g t) (r t) ≤ δ / 2 := by
    rw [Real.dist_eq, abs_le]
    dsimp only [g]
    have hm := le_max_left (-(δ/2)) (min (δ/2) (r t))
    have hm' : max (-(δ/2)) (min (δ/2) (r t)) ≤ δ/2 := max_le (by linarith) (min_le_left _ _)
    constructor <;> linarith
  linarith [hclose t,dist_triangle (h t) (g t) (r t)]

theorem smooth_winding {T : Type*} [MetricSpace T] (f : C(T,Circle)) (γ : RectLoop T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ (∀ t, g (t+1) = g t + (winding f γ:ℝ)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist (g t : Circle) (f (γ.path t)) < δ := by
  obtain ⟨u,hu⟩ := Lift.exists_lift γ.continuous f.continuous
  obtain ⟨g,hg,hk,hclose⟩ := smooth_increment hu.cont (winding_eq f γ hu).symm hδ
  refine ⟨g,hg,hk,fun t ht => ?_⟩
  rw [← hu.coe _ ht]
  exact (Sard.circle_dist _ _).trans_lt (hclose t ht)

end Cut

end StationaryEnds.RiemannianAppendix
