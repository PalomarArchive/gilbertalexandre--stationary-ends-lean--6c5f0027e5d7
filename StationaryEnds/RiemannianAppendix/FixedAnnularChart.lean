module

public import StationaryEnds.RiemannianAppendix.HarmonicChart

/-!
# One exterior chart for every sufficiently large annulus

The embeddings on a fixed compact model are restrictions of a single
chart composed with dilations. Their transition maps on adjacent scales
are exact homotheties and they cover the entire annular band.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open Blowdown Completion
open scoped ContDiff

namespace FlatExterior

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {o : X}
    (B : FlatExterior g Φ o)

theorem inverse_annulus :
    ∀ᶠ S : ℝ in atTop, ∀ u ∈ standardAnnulus, S • u ∈ B.e.target := by
  filter_upwards [B.exhausted (show (0:ℝ) < 1/8 by norm_num),eventually_gt_atTop 0]
    with S hu hS u hx
  exact (hu hS (show (1:ℝ)/8 ≤ ‖u‖ from hx.1)).2

theorem point_eq {S : ℝ} {u : E3} (hu : S • u ∈ B.e.target) :
    B.points S =ᶠ[𝓝 u] fun z => B.e.symm (S • z) := by
  have hc : ContinuousAt (fun z : E3 => S • z) u := by fun_prop
  filter_upwards [hc.eventually (B.e.open_target.mem_nhds hu)] with z hz
  exact B.space_on hz

theorem annular_jets (m : ℕ) :
    TendstoUniformlyOn (fun S => iteratedFDeriv ℝ m
      (fun u => scaledPullback g S (fun z => B.e.symm (S • z)) u - flatMetric))
      (fun _ => 0) atTop standardAnnulus := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (B.scaled_derivative (show (0:ℝ) < 1/8 by norm_num) m) ε hε,B.inverse_annulus]
    with S he hS u hu
  have hp := B.point_eq (hS u hu)
  have hq : (fun z => scaledPullback g S (B.points S) z - flatMetric) =ᶠ[𝓝 u]
      (fun z => scaledPullback g S (fun y => B.e.symm (S • y)) z - flatMetric) := by
    filter_upwards [hp,hp.eventually_nhds] with z hz hz'
    rw [scaledPullback,scaledPullback,hz,(show B.points S =ᶠ[𝓝 z] _ from hz').fderiv_eq]
  rw [← (hq.iteratedFDeriv ℝ m).self_of_nhds]
  exact he _ hu.1

variable [MeasurableSpace X] [ProperSpace X] {μ : Measure X}
    (h : Physical μ Φ g) (ha : LengthApprox Φ g)

include h ha

theorem annular_radius :
    TendstoUniformlyOn (fun S u => dist (Φ (B.e.symm (S • u))) o / S)
      (fun u => ‖u‖) atTop standardAnnulus := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (B.points_radius h ha (by norm_num : (0:ℝ) < 16)) ε hε,B.inverse_annulus]
    with S he hS u hu
  rw [← B.space_on (hS u hu)]
  exact he _ (mem_closedBall.mpr (by rw [dist_zero_right]; exact hu.2))

theorem annular_coverage :
    ∀ᶠ S : ℝ in atTop, ∀ x, 1/4 ≤ dist (Φ x) o / S → dist (Φ x) o / S ≤ 4 →
      x ∈ B.e.source ∧ S⁻¹ • B.e x ∈ standardAnnulus := by
  filter_upwards [B.coords_radius h ha (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) < 1/8),eventually_gt_atTop (12 * B.R),eventually_gt_atTop 0]
      with S hs hs' hS x hx hx'
  have hy : x ∈ B.e.source := B.source (show 3*B.R ≤ dist (Φ x) o from by
    linarith [(le_div_iff₀ hS).mp hx])
  have hz := hs x hx'
  rw [coords,B.model_on hy] at hz
  obtain ⟨hl,hu⟩ := abs_lt.mp hz
  exact ⟨hy,by constructor <;> linarith⟩

end FlatExterior

namespace Blowdown.Physical

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {g : E3 → Bil3} {Φ : E3 ≃ₜ X} {v w : E3 → ℝ}
  (h : Physical μ Φ g) (ha : LengthApprox Φ g) (o : X)

omit [MeasurableSpace X] [BorelSpace X] in
theorem radius_onto (Φ : E3 ≃ₜ X) {S : ℝ} (hS : 0 ≤ S) :
    ∃ x, dist (Φ x) o = S := by
  let : NoncompactSpace X := Φ.isClosedEmbedding.noncompactSpace
  have ht : Tendsto (fun x => dist (Φ x) o) (cocompact E3) atTop :=
    (tendsto_dist_right_cocompact_atTop o).comp Φ.isClosedEmbedding.tendsto_cocompact
  obtain ⟨y,hy⟩ := (ht.eventually_ge_atTop S).exists
  exact intermediate_value_univ (Φ.symm o) y (Φ.continuous.dist continuous_const)
    (show S ∈ _ from ⟨by simpa using hS,hy⟩)

open Completion.Coupled.Ernst

include h ha in
/-- A single chart supplies every scale and every marked point. Every
large ball passes the lower volume test below the Euclidean threshold. -/
theorem harmonic_bands (hv : ∀ᶠ x in ADM.infinity, StationaryAt (chartMetric g) v w x) :
    (∀ η, η < π*4/3 * (1/20)^3 →
      ∀ᶠ S : ℝ in atTop, ∀ x, η*S^3 ≤ μ.real (ball (Φ x) (S/20))) ∧
    (∀ S : ℝ, 0 ≤ S → ∃ x, dist (Φ x) o = S) ∧
    ∃ e : OpenPartialHomeomorph E3 E3,
      (∀ x ∈ e.source, ContDiffAt ℝ ∞ e x) ∧
      (∀ x ∈ e.target, ContDiffAt ℝ ∞ e.symm x) ∧
      (∀ᶠ S : ℝ in atTop,
        (∀ u ∈ standardAnnulus, S • u ∈ e.target) ∧
        ∀ x, 1/4 ≤ dist (Φ x) o / S → dist (Φ x) o / S ≤ 4 →
          x ∈ e.source ∧ S⁻¹ • e x ∈ standardAnnulus) ∧
      TendstoUniformlyOn (fun S u => dist (Φ (e.symm (S • u))) o / S)
        (fun u => ‖u‖) atTop standardAnnulus ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun S => iteratedFDeriv ℝ m
        (fun u => scaledPullback g S (fun z => e.symm (S • z)) u - flatMetric))
        (fun _ => 0) atTop standardAnnulus := by
  obtain ⟨B⟩ := h.harmonic_chart ha o hv
  refine ⟨fun _ hη => ?_,fun _ hS => radius_onto o Φ hS,
    B.e,B.smooth,B.inverse,B.inverse_annulus.and (B.annular_coverage h ha),
    B.annular_radius h ha,B.annular_jets⟩
  exact (B.all_centers_pass h ha hη).mono fun _ hS x => hS (Φ x)

end Blowdown.Physical

end StationaryEnds.RiemannianAppendix
