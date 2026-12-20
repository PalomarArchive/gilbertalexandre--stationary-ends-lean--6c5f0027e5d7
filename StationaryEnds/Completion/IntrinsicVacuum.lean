module

public import StationaryEnds.Completion.IntrinsicMetric
public import StationaryEnds.Completeness.ConformalCompleteness
public import StationaryEnds.Completion.IntrinsicEntry
public import StationaryEnds.RiemannianAppendix.Bochner

/-!
# The lapse and the metric at infinity

A stationary Ricci-flat product determines an Ernst energy on a full exterior.
The Ricci and Bochner inequalities apply to the actual Riemannian length
metric constructed from the quotient. Subcritical completeness then implies
properness, in particular for the rest metric.
-/

@[expose] public section

namespace StationaryEnds.Completion.Geometry

open Set Filter Topology MeasureTheory Metric Manifold Bundle Bornology
open scoped ContDiff RealInnerProductSpace ENNReal
open RiemannianAppendix RiemannianAppendix.Blowdown

set_option maxSynthPendingDepth 7

noncomputable section

open MetricConnection Coupled.Ernst
open ADM (infinity)
variable {g : E3 → Bil3} (C : MetricConnection g) {v : Coupled.Scalar} {α : Coords → Coords}

/-- Ricci controls the logarithmic lapse of a stationary vacuum metric on the tail. -/
theorem lapse_bound (hv : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x) :
    Completeness.LapseBound C (logLapse v) := by
  obtain ⟨w,hw⟩ := RawVacuumAt.stationary hv (chartMetric_smooth C.smooth)
  rw [Completeness.LapseBound, ← infinity_eq_cocompact]
  exact hw.mono fun _ hx => ⟨logLapse_smooth hx.2.norm hx.2.lapse,C.ricci_bound hx.2⟩

/-- A smooth Bochner supersolution obtained from the Ernst energy of the physical metric. -/
theorem bochner_bound (hv : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x) :
    ∃ e : E3 → ℝ, ∀ᶠ x in cocompact E3, ContDiffAt ℝ ∞ e x ∧
      2 / 3 * e x ^ 2 ≤ C.laplace e x ∧ C.gradientSq (logLapse v) x ≤ e x := by
  obtain ⟨w,hw⟩ := RawVacuumAt.stationary hv (chartMetric_smooth C.smooth)
  refine ⟨C.ernstEnergy v w,?_⟩
  rw [← infinity_eq_cocompact]
  filter_upwards [ADM.eventually_local hw] with x h
  have hx := h.self_of_nhds.2
  exact ⟨C.ernstEnergy_smooth hx.norm hx.potential hx.lapse,
    C.bochner (h.mono fun _ he => he.2), C.logLapse_bound _ hx.norm hx.lapse⟩

/-- The actual quotient distance is proper when its subcritical lapse rescaling is complete. -/
theorem proper_of_conformal (hv : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x)
    {p : ℝ} (hp : |p| < 2) (hc : Completeness.Complete
      (Completeness.conformal g (logLapse v) p)) : ProperSpace (Space C) :=
  Completeness.proper_of_subcritical (physical C) (approximates C) (lapse_bound C hv) hp hc

theorem rest_eq (g : E3 → Bil3) (h : ∀ x, 0 < v x) :
    Completeness.conformal g (logLapse v) 1 = fun x => (v x)⁻¹ • g x := by
  funext x
  rw [Completeness.conformal, logLapse, sq, ← Real.exp_add,
    show -(1:ℝ) * (Real.log (v x) / 2) + -1 * (Real.log (v x) / 2) = -Real.log (v x) by ring,
    Real.exp_neg,Real.exp_log (h x)]

theorem proper_of_rest (hv : ∀ᶠ x in infinity, RawVacuumAt (chartMetric g) v α x)
    (h : ∀ x, 0 < v x) (hc : Completeness.Complete (fun x => (v x)⁻¹ • g x)) :
    ProperSpace (Space C) :=
  proper_of_conformal C hv (p:=1) (by norm_num) (by rwa [rest_eq g h])

end

end StationaryEnds.Completion.Geometry
