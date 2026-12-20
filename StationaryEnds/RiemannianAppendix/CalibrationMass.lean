module

public import StationaryEnds.RiemannianAppendix.CalibrationDilation

/-!
# Weighted mass of a compact side

The distant comparison poles and the telescoping sum give an
inverse-square bound by the volume of a single collar, with no
dependence on the extrinsic size of the compact side.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix.Cut.Calibration

open Filter Topology Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {S T : Set X} {o x y z p : X} {R r₀ L a b : ℝ}

namespace Narrow

theorem partial_square (N : ℕ) : ∑ i ∈ Finset.range N, 1/((i:ℝ)+1)^2 ≤ 2 := by
  let f (i : ℕ) := 2/((i:ℝ)+1)
  have h (i : ℕ) : 1/((i:ℝ)+1)^2 ≤ f i - f (i+1) := by
    unfold f
    push_cast
    field_simp
    linarith
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_range_sub']
  exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])

variable (H : Narrow S T o R a)
include H

def visible (S : Set X) (o y : X) (r₀ : ℝ) :=
  S ∩ {x | dist x y < dist x o + dist y o - 2*r₀}

omit [IsFiniteMeasureOnCompacts μ] in
theorem measurable_visible (y : X) (r₀ : ℝ) : MeasurableSet (visible S o y r₀) :=
  H.compact.measurableSet.inter ((isOpen_lt (by fun_prop) (by fun_prop)).measurableSet)

omit [BorelSpace X] [MeasurableSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem covered (hp : p ∈ frontier S) (hb : b = dist p y - a) (hy : y ∉ S)
    (r₀ : ℝ) :
    ∃ N : ℕ, ∀ x ∈ visible S o y r₀, ∃ i ∈ Finset.range N, x ∈ strip S o y r₀ a b i := by
  obtain ⟨d,hd⟩ := (Metric.isBounded_iff_subset_closedBall y).mp H.compact.isBounded
  obtain ⟨N,hN⟩ := exists_nat_gt ((d-b)/a)
  refine ⟨N,?_⟩
  intro x hx
  have ha := H.window
  let s := (dist x y - b)/a
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (H.first hp hb hy hx.1)) ha.le
  have hh : s < N :=
    (div_le_div_of_nonneg_right (sub_le_sub (mem_closedBall.mp (hd hx.1)) le_rfl) ha.le).trans_lt hN
  exact ⟨⌊s⌋₊,Finset.mem_range.mpr ((Nat.floor_lt hs).mpr hh),hx,
    by linarith [(le_div_iff₀ ha).mp (Nat.floor_le hs)],
    by linarith [(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one s)]⟩

theorem pole_mass (hd : ExteriorDilation μ o r₀) (ht : μ T ≠ ⊤)
    (hl : 10*R ≤ dist y o) (hy : ∀ x ∈ S, dist x o < dist y o) :
    ∫ x in visible S o y r₀, inverseWeight o x ∂μ ≤ 3200 * μ.real T / a^2 := by
  obtain ⟨p,hp⟩ := H.boundary
  let b := dist p y - a
  obtain ⟨N,hN⟩ := H.covered hp (b := b) rfl (fun h => (hy y h).false) r₀
  have hu := H.weight_integrable (μ := μ)
  refine (integral_cover (hu.mono_set inter_subset_left) (weight_nonneg o)
    (H.measurable_visible y r₀) (Finset.range N) _ (fun i _ =>
      measurable_strip o y r₀ a b i H.compact.isClosed) (fun _ _ => inter_subset_left) hN).trans ?_
  refine (Finset.sum_le_sum fun i _ => H.strip_cost hd ht hp rfl hl hy i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (partial_square N) (by positivity)).trans ?_
  exact le_of_eq (by ring)

omit H in
theorem mass_bound [ProperSpace X] (hd : ExteriorDilation μ o r₀) (hg : HasSegments X)
    (hr : 0 ≤ r₀) :
    ∃ M > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ (S T : Set X) (a : ℝ),
      Narrow S T o R a → μ T ≠ ⊤ →
      ∫ x in S, inverseWeight o x ∂μ ≤ M * μ.real T / a^2 := by
  obtain ⟨N,hN⟩ := finite_poles hg o hr
  refine ⟨((N:ℝ)+1)*3200,by positivity,?_⟩
  filter_upwards [hN] with R hp
  intro S T a H ht
  obtain ⟨d,hd'⟩ := (Metric.isBounded_iff_subset_closedBall o).mp H.compact.isBounded
  let L := max (max (10*R) (d+1)) (r₀+1)
  obtain ⟨A,hA,hp,hc⟩ := hp L (le_max_right _ _)
  have hL : 10*R ≤ L := le_max_of_le_left (le_max_left _ _)
  have hu (y : X) (hy : y ∈ A) (x : X) (hx : x ∈ S) : dist x o < dist y o := by
    rw [hp y hy]
    exact lt_of_lt_of_le (lt_add_of_le_of_pos (mem_closedBall.mp (hd' hx)) one_pos)
      (le_max_of_le_left (le_max_right _ _))
  refine (integral_cover H.weight_integrable (weight_nonneg o) H.compact.measurableSet A
    (fun y => visible S o y r₀) (fun y _ => H.measurable_visible y r₀)
    (fun _ _ => inter_subset_left) ?_).trans ?_
  · intro x hx
    obtain ⟨y,hy,he⟩ := hc x (H.inner x hx)
    exact ⟨y,hy,hx,he⟩
  · refine (Finset.sum_le_sum fun y hy =>
      H.pole_mass hd ht (hL.trans_eq (hp y hy).symm) (hu y hy)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hs : (A.card:ℝ) ≤ N+1 := (Nat.cast_le.mpr hA).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)
end Narrow

end StationaryEnds.RiemannianAppendix.Cut.Calibration
