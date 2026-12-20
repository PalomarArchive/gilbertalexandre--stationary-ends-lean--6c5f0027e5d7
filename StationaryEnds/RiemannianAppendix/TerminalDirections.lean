module

public import StationaryEnds.RiemannianAppendix.ExteriorVolume

/-!
# The negligible set of terminal minimizing directions

In a complete metric space with a geodesic exponential we work directly
with the equality set of the distance comparison. The terminal points
form a Borel antichain on positive rays, so their dilates are pairwise
disjoint. This argument requires no regularity of the cut time.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped Pointwise

/-- Any measurable set meeting each positive ray at most once, and missing
the origin, is negligible for three-dimensional Lebesgue measure. -/
theorem radial_antichain_null {K : Set E3} (hm : MeasurableSet K)
    (hK : ∀ v ∈ K, ∀ t : ℝ, 1 < t → t • v ∉ K) : volume K = 0 := by
  let A (s : ℝ) := if 0 < s then s • K else ∅
  have hd (s t : ℝ) (hst : s < t) : Disjoint (A s) (A t) := by
    by_cases hs : 0 < s
    · have ht := hs.trans hst
      simp only [A, ite_eq_left hs, ite_eq_left ht]
      rw [← image_smul, ← image_smul]
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      change t • y = s • x at e
      apply hK y hy (t/s) ((one_lt_div hs).mpr hst)
      have eq : (t/s) • y = x := by
        rw [div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ hs.ne']
      rwa [eq]
    · simp [A,hs]
  have hpair : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h
    · exact (hd j i h).symm
  have ha (s : ℝ) : MeasurableSet (A s) := by
    unfold A
    split
    · exact hm.const_smul₀ _
    · exact MeasurableSet.empty
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) ha hpair
  by_contra h
  have hsub : Ioi (0:ℝ) ⊆ {i | 0 < volume (A i)} := by
    intro i hi
    change 0 < i at hi
    change 0 < volume (A i)
    rw [show A i = i • K from ite_eq_left hi, Measure.addHaar_smul_of_nonneg _ hi.le]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hi _)).ne' h
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) nonempty_Ioi).ne'
    ((hc.mono hsub).measure_zero volume)

variable {X : Type*} [MetricSpace X] {x : X}

/-- Radial comparison and existence of initial vectors for minimizing
geodesics. The initial coordinates are orthonormal. -/
structure RadialMap (x : X) where
  exp : E3 → X
  cont : Continuous exp
  center : exp 0 = x
  length : ∀ v : E3, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    dist (exp v) (exp (t • v)) ≤ (1-t) * ‖v‖
  minimizing : ∀ y : X, ∃ v : E3, exp v = y ∧ dist y x = ‖v‖

namespace RadialMap

variable (G : RadialMap x)

def short : Set E3 := {v | dist (G.exp v) x = ‖v‖}

def uncut : Set E3 := {v | ∃ t : ℝ, 1 < t ∧ t • v ∈ G.short}

def last : Set E3 := G.short \ G.uncut

theorem closed : IsClosed G.short :=
  isClosed_eq (G.cont.dist continuous_const) continuous_norm

theorem bound (v : E3) : dist (G.exp v) x ≤ ‖v‖ := by
  simpa [G.center] using G.length v 0 le_rfl zero_le_one

theorem partial_eq {v : E3} (hv : v ∈ G.short) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • v ∈ G.short ∧ dist (G.exp v) (G.exp (t • v)) = (1-t) * ‖v‖ := by
  have h := G.bound (t • v)
  have h' := G.length v t ht.1 ht.2
  change dist (G.exp v) x = ‖v‖ at hv
  have hb := dist_triangle (G.exp v) (G.exp (t • v)) x
  have hnorm : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
  change dist _ x = ‖t • v‖ ∧ _
  constructor <;> linarith

theorem inward {v : E3} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t)
    (h : t • v ∈ G.short) : s • v ∈ G.short := by
  have hn := (G.partial_eq h ⟨div_nonneg hs ht.le, (div_le_one ht).mpr hst⟩).1
  rwa [smul_smul, div_mul_cancel₀ _ ht.ne'] at hn

theorem uncut_short : G.uncut ⊆ G.short := by
  rintro v ⟨t,ht,h⟩
  simpa using G.inward zero_le_one ht.le (zero_lt_one.trans ht) h

theorem measurable_uncut : MeasurableSet G.uncut := by
  let a (i : ℕ) : ℝ := 1 + 1 / (i + 1 : ℝ)
  have he : G.uncut = ⋃ i : ℕ, (fun v => a i • v) ⁻¹' G.short := by
    ext v
    rw [mem_iUnion]
    constructor
    · rintro ⟨t,ht,h⟩
      obtain ⟨i,hi⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
      refine ⟨i,G.inward (s := a i) ?_ ?_ (zero_lt_one.trans ht) h⟩
      · unfold a
        positivity
      · unfold a
        linarith
    · rintro ⟨i,hi⟩
      refine ⟨a i, ?_, hi⟩
      unfold a
      exact lt_add_of_pos_right _ (by positivity)
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    G.closed.measurableSet.preimage (by fun_prop)

theorem last_null : volume G.last = 0 := by
  refine radial_antichain_null (G.closed.measurableSet.diff G.measurable_uncut) ?_
  exact fun _ hv t ht h => hv.2 ⟨t,ht,h.1⟩

theorem uncut_inward {v : E3} (hv : v ∈ G.short) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) : t • v ∈ G.uncut := by
  refine ⟨t⁻¹, one_lt_inv₀ ht.1 |>.mpr ht.2, ?_⟩
  rwa [inv_smul_smul₀ ht.1.ne']

include G in
theorem radial_midpoint (y : X) (a : ℝ) (ha : a ∈ Icc 0 (dist y x)) :
    ∃ z : X, dist z x = a ∧ dist y z = dist y x - a := by
  obtain ⟨v,rfl,hv⟩ := G.minimizing y
  by_cases hv₀ : ‖v‖ = 0
  · exact ⟨x, by rw [dist_self]; linarith [ha.1,ha.2], by linarith [ha.1,ha.2]⟩
  have hn := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv₀)
  have ht : a / ‖v‖ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.1 hn.le, (div_le_one hn).mpr (ha.2.trans_eq hv)⟩
  obtain ⟨hz,hz'⟩ := G.partial_eq (v := v) hv ht
  refine ⟨G.exp ((a/‖v‖) • v), ?_, ?_⟩
  · change dist _ x = ‖(a/‖v‖) • v‖ at hz
    rw [hz, norm_smul, Real.norm_of_nonneg ht.1, div_mul_cancel₀ _ hv₀]
  · rw [hz',hv,sub_mul,one_mul,div_mul_cancel₀ _ hv₀]

end RadialMap
end StationaryEnds.RiemannianAppendix
