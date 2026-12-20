module

public import StationaryEnds.Completion.GluedCoordinates
public import StationaryEnds.Completion.KelvinOrbit

/-! # The asymptotic chart with all Cartesian derivative limits

The global metric is the inverse pullback, with its coefficients evaluated
on the Cartesian unit vectors. The rescaled derivative bounds are obtained
from the local annuli independently of any quantitative power rate.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Set Metric RiemannianAppendix ADM
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 6

/-- The Cartesian interpretation of a function with little-oh decay
through every derivative order. -/
def VanishingJets {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : E3 → Y) : Prop :=
  ∀ m : ℕ, Tendsto (fun y => ‖y‖ ^ m * ‖iteratedFDeriv ℝ m f y‖) infinity (𝓝 0)

namespace VanishingJets

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : E3 → Y}

theorem limit (h : VanishingJets f) : Tendsto f infinity (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using h 0

theorem estimate (h : VanishingJets f) (hs : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ f y) (n : ℕ) :
    Estimate cartesian n 0 f := by
  apply Estimate.of_iterated (hs.mono fun _ h => h.of_le (by simp))
  intro j _
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [(h j).eventually (gt_mem_nhds zero_lt_one),ADM.eventually_gt 0] with y hy h₀
  change ‖_‖ ≤ 1 * ‖y‖ ^ (0 - (j:ℝ))
  rw [one_mul,zero_sub,Real.rpow_neg h₀.le,Real.rpow_natCast,← one_div,
    le_div_iff₀ (pow_pos h₀ _),mul_comm]
  exact hy.le

theorem map (h : VanishingJets f) (hs : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ f y)
    (A : Y →L[ℝ] Z) : VanishingJets (A ∘ f) := by
  intro m
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
    (by simpa using (h m).const_mul ‖A‖)
  filter_upwards [hs] with y hy
  rw [mul_left_comm ‖A‖]
  exact mul_le_mul_of_nonneg_left (A.norm_iteratedFDeriv_comp_left hy (by simp)) (by positivity)

end VanishingJets

theorem infinity_eq_cocompact : infinity = cocompact E3 := by
  rw [infinity, comap_norm_atTop, Metric.cobounded_eq_cocompact]

namespace Coupled.Ernst

open Elliptic Matrix

/-- An exterior chart in which the metric tends to the Euclidean metric
with every rescaled derivative. -/
structure FlatChart (Q : MetricField) : Prop where
  symmetric : ∀ᶠ y in ADM.infinity, (Q y)ᵀ = Q y
  smooth : ∀ᶠ y in ADM.infinity, ∀ i j, ContDiffAt ℝ ∞ (fun x => Q x i j) y
  derivatives : ∀ i j, VanishingJets (fun y => Q y i j - (1:Mat3) i j)

variable {Q : MetricField}

theorem FlatChart.tends (h : FlatChart Q) (i j : Fin 3) :
    Tendsto (fun y => Q y i j) infinity (𝓝 ((1:Mat3) i j)) := by
  simpa using (h.derivatives i j).limit.add_const ((1:Mat3) i j)

theorem FlatChart.bound (h : FlatChart Q) (n : ℕ) (i j : Fin 3) :
    Completion.Estimate cartesian n 0 (fun y => Q y i j) :=
  ((h.derivatives i j).estimate
    (h.smooth.mono fun _ h => (h i j).sub contDiffAt_const) n).of_difference le_rfl

/-- Coefficients in the Cartesian frame of a chart. -/
noncomputable def chartMetric (g : E3 → Bil3) : MetricField :=
  fun y => Matrix.of fun i j => g y (ev i) (ev j)

theorem chartMetric_field (g : E3 → Bil3) : physicalForm (chartMetric g) = g := by
  have ex (x : R3) : (∑ i, x i • ev i) = x := by
    ext j
    simp [ev, Pi.single_apply]
  ext y u v
  rw [physicalForm,matBil_apply]
  conv_rhs => rw [← ex u, ← ex v]
  simp only [chartMetric, Matrix.of_apply, map_sum, _root_.sum_apply, map_smul,
    _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem flatChart_of_jets {g : E3 → Bil3}
    (hs : ∀ᶠ y in infinity, ∀ v w, g y v w = g y w v)
    (hd : ∀ᶠ y in infinity, ContDiffAt ℝ ∞ g y)
    (hf : FlatAtInfinity g) : FlatChart (chartMetric g) := by
  let A (i j : Fin 3) : Bil3 →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (ev j) ∘L ContinuousLinearMap.apply ℝ SpatialDual (ev i)
  constructor
  · filter_upwards [hs] with y hy
    ext i j
    exact hy (ev j) (ev i)
  · exact hd.mono fun y hy i j => (A i j).contDiff.contDiffAt.comp y hy
  · intro i j
    have he : (fun y => chartMetric g y i j - (1:Mat3) i j) =
        A i j ∘ (fun y => g y - flatForm) := by
      funext y
      rw [← flatForm_apply]
      rfl
    rw [he]
    exact VanishingJets.map hf (hd.mono fun _ hy => hy.sub contDiffAt_const) _

end Coupled.Ernst

namespace GluedChart

variable {g : E3 → Bil3} {B : AlignedChain g} (C : GluedChart B)

/-- The end is covered in both directions and neither map returns to a
compact set along an escaping sequence. -/
theorem forward : Tendsto C.coords.e infinity infinity := by
  have hr : Tendsto B.A.r infinity atTop := by
    rw [infinity_eq_cocompact]
    exact B.A.proper_r
  have he := C.coords.radial
  rw [← infinity_eq_cocompact] at he
  rw [infinity,tendsto_comap_iff,Filter.tendsto_atTop]
  intro R
  filter_upwards [hr.eventually_ge_atTop (2*R),hr.eventually (eventually_gt_atTop 0),
    he.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))] with x h hx h'
  change R ≤ ‖C.coords.e x‖
  have hb := (lt_div_iff₀ hx).mp h'
  linarith

theorem backward : Tendsto C.coords.e.symm infinity infinity := by
  rw [infinity,tendsto_comap_iff,Filter.tendsto_atTop]
  intro R
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:E3) R).bddAbove_image B.A.continuous_r.continuousOn
  filter_upwards [C.distance,ADM.eventually_gt (2*D)] with y hy he
  change R ≤ ‖C.coords.e.symm y‖
  by_contra! h
  have hb := hD (show B.A.r (C.coords.e.symm y) ∈ B.A.r '' closedBall (0:E3) R from
    ⟨C.coords.e.symm y,mem_closedBall_zero_iff.mpr h.le,rfl⟩)
  linarith

theorem coefficients (h : AnnularControl g B.A) (hg : ContDiff ℝ ∞ g) :
    Coupled.Ernst.FlatChart (Coupled.Ernst.chartMetric C.coeff) := by
  apply Coupled.Ernst.flatChart_of_jets _ _ (C.flat h hg)
  · have hr : Tendsto B.A.r infinity atTop := by
      rw [infinity_eq_cocompact]
      exact B.A.proper_r
    filter_upwards [(hr.comp C.backward).eventually_ge_atTop (5/4*B.A.S₀)] with y hy
    intro v w
    rw [coeff,scaledPullback_apply,scaledPullback_apply,B.metric_symm hy]
  · exact C.target.mono fun _ hy => Blowdown.smooth_pullback hg (C.coords.inverse _ hy)

end GluedChart

open MeasureTheory Real

variable {X : Type*} [MetricSpace X] [ProperSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {o : X} {r₀ : ℝ} {Φ : E3 ≃ₜ X} {g : E3 → Bil3}

/-- The global chart with derivative decay of all orders obtained from
the local annuli, the exterior normals, and the volume limit. -/
theorem global_flat_chart (ha : LocalAnnuli μ Φ o (Blowdown.Jets g)) (hg : ContDiff ℝ ∞ g)
    (hn : ExteriorNormals μ o r₀) (hr : 0 ≤ r₀) {v : ℝ} (hv : 0 < v)
    (hvol : Tendsto (fun S : ℝ => μ.real (ball o S) / S ^ 3) atTop (𝓝 v)) :
    ∃ c : AsymptoticCoordinates g (fun x => dist (Φ x) o),
      Tendsto c.e infinity infinity ∧ Tendsto c.e.symm infinity infinity ∧
      FlatAtInfinity (scaledPullback g 1 c.e.symm) ∧
      Coupled.Ernst.FlatChart (Coupled.Ernst.chartMetric (scaledPullback g 1 c.e.symm)) := by
  obtain ⟨N,hN,hcov⟩ := hn.shell_cover hr
  obtain ⟨A,k,_,hA,hk,hj,_⟩ := LocalAnnuli.chain hv hN hcov hvol ha
    (η := π * 4 / 3 / 4 * (1/20) ^ 3) (by positivity) (by linarith [pi_pos])
  have hs : AnnularControl g A := ⟨k,hk,fun j => (hj j).2.2.2.2.2⟩
  obtain ⟨B,hB,hb⟩ := hs.align
  obtain ⟨c,hc,hd⟩ := B.coordinates_eq
  let C : GluedChart B := ⟨c,hc,hd⟩
  rw [← hA,← hB]
  exact ⟨c,C.forward,C.backward,C.flat hb hg,C.coefficients hb hg⟩

end StationaryEnds.Completion
