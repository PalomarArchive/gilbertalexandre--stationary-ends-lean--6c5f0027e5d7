module

public import StationaryEnds.RiemannianAppendix.PointedChart

/-!
# Pointed distance convergence through the origin

The maps anchored at the two basepoints define mutual approximations
on each bounded rescaled ball. Their distances also converge uniformly
on bounded-separation pairs whose centers may escape to infinity.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open Blowdown Completion
open scoped ContDiff

namespace FlatExterior

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X]
    {μ : Measure X} {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {o : X}
    (B : FlatExterior g Φ o) (h : Physical μ Φ g) (ha : LengthApprox Φ g)

include h ha

theorem points_dist {M : ℝ} (hM : 0 < M) :
    TendstoUniformlyOn (fun S (z : E3 × E3) =>
      dist (Φ (B.points S z.1)) (Φ (B.points S z.2)) / S)
      (fun z => dist z.1 z.2) atTop {z | dist z.1 z.2 ≤ M} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [B.space_distances h ha _ hM _ hε,eventually_gt_atTop 0] with S hs hS z hz
  have he : dist (S • z.1) (S • z.2) = dist z.1 z.2 * S := by
    rw [dist_eq_norm,← smul_sub,norm_smul_of_nonneg hS.le,← dist_eq_norm,mul_comm]
  have hh := hs (S • z.1) (S • z.2) (by rw [he]; exact mul_le_mul_of_nonneg_right hz hS.le)
  rw [he,mul_div_cancel_right₀ _ hS.ne'] at hh
  rw [Real.dist_eq,abs_sub_comm]
  exact hh

theorem points_radius {M : ℝ} (hM : 0 < M) :
    TendstoUniformlyOn (fun S u => dist (Φ (B.points S u)) o / S)
      (fun u => ‖u‖) atTop (closedBall 0 M) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (B.points_dist h ha hM) _ hε] with S hs u hu
  have hh := hs (u,0) hu
  simpa only [dist_zero_right,points_base] using hh

theorem coords_dist {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ x y, dist (Φ x) (Φ y) / S ≤ M →
      |dist (B.coords S x) (B.coords S y) - dist (Φ x) (Φ y) / S| < ε := by
  filter_upwards [B.model_distances h ha _ hM _ hε,eventually_gt_atTop 0] with S hs hS x y hxy
  rw [coords,coords,dist_eq_norm,← smul_sub,norm_smul_of_nonneg (by positivity),← dist_eq_norm,
    inv_mul_eq_div]
  exact hs _ _ ((div_le_iff₀ hS).mp hxy)

theorem coords_radius {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ x, dist (Φ x) o / S ≤ M →
      |‖B.coords S x‖ - dist (Φ x) o / S| < ε := by
  filter_upwards [B.coords_dist h ha hM hε] with S hs x hx
  simpa using hs x (Φ.symm o) (by simpa using hx)

theorem mutual_approximation {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop,
    (∀ u v, dist u v ≤ M →
      |dist (Φ (B.points S u)) (Φ (B.points S v)) / S - dist u v| < ε) ∧
    (∀ x y, dist (Φ x) (Φ y) / S ≤ M →
      |dist (B.coords S x) (B.coords S y) - dist (Φ x) (Φ y) / S| < ε) ∧
    (∀ u, dist (B.coords S (B.points S u)) u < ε) ∧
    (∀ x, dist (Φ (B.points S (B.coords S x))) (Φ x) / S < ε) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (B.points_dist h ha hM) _ hε,
    B.coords_dist h ha hM hε,eventually_gt_atTop (3*B.R/ε),eventually_gt_atTop 0]
      with S hu hx hS hS'
  have hh : 3*B.R/S < ε := (div_lt_iff₀ hS').mpr (by
    rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp hS)
  refine ⟨fun u v hv => ?_,hx,fun u => ?_,fun x => (B.points_coords hS' x).trans_lt hh⟩
  · have he := hu (u,v) hv
    rw [Real.dist_eq,abs_sub_comm] at he
    exact he
  refine (B.coords_points hS' u).trans_lt (lt_of_le_of_lt ?_ hh)
  exact div_le_div_of_nonneg_right (by linarith [B.pos]) hS'.le

include B in
theorem all_centers_pass {η : ℝ} (hη : η < π*4/3 * (1/20)^3) :
    ∀ᶠ S : ℝ in atTop, ∀ p : X, η*S^3 ≤ μ.real (ball p (S/20)) := by
  let d := (π*4/3 - η*20^3)
  have hd : 0 < d := by unfold d; linarith
  have ht : Tendsto (fun S : ℝ => S/20) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (Metric.tendstoUniformly_iff.mp (B.uniform_ball_ratio h ha) _ hd),
    eventually_gt_atTop 0] with S hs hS p
  have he := hs p
  rw [Real.dist_eq] at he
  have h' : η*20^3 ≤ μ.real (ball p (S/20)) / (S/20)^3 := by
    unfold d at he
    linarith [(abs_lt.mp he).2]
  have hm := (le_div_iff₀ (by positivity : 0 < (S/20)^3)).mp h'
  linarith

end FlatExterior

end StationaryEnds.RiemannianAppendix
