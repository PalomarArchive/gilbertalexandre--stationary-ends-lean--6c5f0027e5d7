module

public import StationaryEnds.VacuumEnd.KelvinTransition
public import StationaryEnds.Completion.GeodesicStraightening

/-!
# Inverting a small perturbation of the identity on a Cartesian exterior

A large target point has a unique preimage by contraction on the unit ball
about that point. The same argument rules out other preimages in the chosen
tail. The local inverse theorem then gives a global Cᵏ diffeomorphism from
the preimage of the target exterior.
-/

@[expose] public section

namespace StationaryEnds.Completion

open Filter Topology Metric Set ADM
open scoped ContDiff

set_option maxSynthPendingDepth 6

theorem half_contraction_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : X → X} {x : X}
    (hm : MapsTo f (closedBall x 1) (closedBall x 1))
    (hd : ∀ y ∈ closedBall x 1, DifferentiableAt ℝ f y)
    (hb : ∀ y ∈ closedBall x 1, ‖fderiv ℝ f y‖ ≤ 1 / 2) :
    ∃ y ∈ closedBall x 1, f y = y ∧ ∀ z ∈ closedBall x 1, f z = z → z = y := by
  let T : closedBall x 1 → closedBall x 1 := fun y => ⟨f y, hm y.2⟩
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num,
      dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le hd hb z.2 y.2
  have : CompleteSpace (closedBall x 1) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall x 1) := ⟨⟨x, mem_closedBall_self (by norm_num)⟩⟩
  let y := ContractingWith.fixedPoint T hT
  refine ⟨y, y.2, congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hT), ?_⟩
  intro z hz he
  have hfix : Function.IsFixedPt T ⟨z, hz⟩ := Subtype.ext he
  exact congrArg Subtype.val (ContractingWith.fixedPoint_unique hT hfix)

/-- The map represented by a small Cartesian displacement. -/
noncomputable def displaced (w : E3 → E3) (x : E3) := x + w x

variable {w : E3 → E3} {k : WithTop ℕ∞} {r : ℝ}

structure SmallDisplacement (w : E3 → E3) (k : WithTop ℕ∞) (r : ℝ) : Prop where
  positive : 0 < r
  order : k ≠ 0
  regular : ∀ x, r < ‖x‖ → ContDiffAt ℝ k w x
  small : ∀ x, r < ‖x‖ → ‖w x‖ ≤ 1
  first : ∀ x, r < ‖x‖ → ‖fderiv ℝ w x‖ ≤ 1 / 2

namespace SmallDisplacement

variable (h : SmallDisplacement w k r)

include h

theorem regular_map {x : E3} (hx : r < ‖x‖) : ContDiffAt ℝ k (displaced w) x :=
  contDiffAt_id.add (h.regular x hx)

theorem injective_derivative {x : E3} (hx : r < ‖x‖) :
    Function.Injective (fderiv ℝ (displaced w) x) := by
  have hd := ((hasFDerivAt_id x).add ((h.regular x hx).differentiableAt h.order).hasFDerivAt).fderiv
  rw [show fderiv ℝ (displaced w) x = _ from hd]
  intro u v huv
  have he : u - v = fderiv ℝ w x (v - u) := by
    rw [map_sub]
    simp only [add_apply, ContinuousLinearMap.id_apply] at huv
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using huv)
  have hn := ((fderiv ℝ w x).le_opNorm (v - u)).trans
    (mul_le_mul_of_nonneg_right (h.first x hx) (norm_nonneg _))
  rw [← he, norm_sub_rev v u] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

theorem unique_preimage {y : E3} (hy : r + 1 < ‖y‖) :
    ∃ x, r < ‖x‖ ∧ displaced w x = y ∧ ∀ z, r < ‖z‖ → displaced w z = y → z = x := by
  have hfar (x : E3) (hx : x ∈ closedBall y 1) : r < ‖x‖ := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
    linarith [norm_le_norm_sub_add y x]
  have hm : MapsTo (fun z => y - w z) (closedBall y 1) (closedBall y 1) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    simpa using h.small z (hfar z hz)
  have hd (z : E3) (hz : z ∈ closedBall y 1) :=
    (hasFDerivAt_const (𝕜 := ℝ) y z).sub
      ((h.regular z (hfar z hz)).differentiableAt h.order).hasFDerivAt
  obtain ⟨x, hx, hxy, hu⟩ := half_contraction_ball hm
    (fun z hz => (hd z hz).differentiableAt) (fun z hz => by
      rw [show fderiv ℝ (fun u => y - w u) z = _ from (hd z hz).fderiv, zero_sub, norm_neg]
      exact h.first z (hfar z hz))
  have e : x + w x = y := (sub_eq_iff_eq_add.mp hxy).symm
  refine ⟨x, hfar x hx, e, fun z hz hzy => hu z ?_ ?_⟩
  · rw [mem_closedBall, dist_eq_norm, ← hzy, displaced]
    simpa using h.small z hz
  · exact sub_eq_iff_eq_add.mpr hzy.symm

end SmallDisplacement

/-- A diffeomorphism of tails, with the whole target exterior covered. -/
structure ExteriorDiffeo (k : WithTop ℕ∞) (F : E3 → E3) where
  radius : ℝ
  positive : 0 < radius
  chart : OpenPartialHomeomorph E3 E3
  chart_eq : (chart : E3 → E3) = F
  source : chart.source = {x | radius < ‖x‖ ∧ radius + 1 < ‖F x‖}
  target : chart.target = {y | radius + 1 < ‖y‖}
  cofinal : ∀ x, radius + 2 < ‖x‖ → x ∈ chart.source
  smooth : ∀ x ∈ chart.source, ContDiffAt ℝ k F x
  smooth_inverse : ∀ y ∈ chart.target, ContDiffAt ℝ k chart.symm y

/-- The chart is proper relative to the two open exteriors. -/
theorem ExteriorDiffeo.proper {F : E3 → E3} (d : ExteriorDiffeo k F)
    {K : Set E3} (hK : IsCompact K) (hs : K ⊆ d.chart.target) :
    IsCompact (d.chart.source ∩ F ⁻¹' K) := by
  have hi : d.chart.symm '' K = d.chart.source ∩ F ⁻¹' K := by
    have hpre : F ⁻¹' K = d.chart ⁻¹' K := congrArg (fun f : E3 → E3 => f ⁻¹' K) d.chart_eq.symm
    rw [hpre]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨d.chart.map_target (hs hy), show d.chart (d.chart.symm y) ∈ K from
        (d.chart.right_inv (hs hy)).symm ▸ hy⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨d.chart x, hx', d.chart.left_inv hx⟩
  rw [← hi]
  exact hK.image_of_continuousOn (d.chart.continuousOn_symm.mono hs)

theorem SmallDisplacement.chart (h : SmallDisplacement w k r) :
    Nonempty (ExteriorDiffeo k (displaced w)) := by
  let S := {x | r < ‖x‖ ∧ r + 1 < ‖displaced w x‖}
  let T := {y : E3 | r + 1 < ‖y‖}
  have he (y : E3) : ∃ x, y ∈ T →
      r < ‖x‖ ∧ displaced w x = y ∧ ∀ z, r < ‖z‖ → displaced w z = y → z = x := by
    by_cases hy : y ∈ T
    · obtain ⟨x, hx⟩ := h.unique_preimage hy
      exact ⟨x, fun _ => hx⟩
    exact ⟨y, fun hy' => (hy hy').elim⟩
  choose G hG using he
  have hS : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact inter_mem (continuous_norm.continuousAt.eventually (lt_mem_nhds hx.1))
      ((h.regular_map hx.1).continuousAt.norm.preimage_mem_nhds (Ioi_mem_nhds hx.2))
  have hT : IsOpen T := isOpen_lt continuous_const continuous_norm
  have hGT (y : E3) (hy : y ∈ T) : G y ∈ S :=
    ⟨(hG y hy).1, by rw [(hG y hy).2.1]; exact hy⟩
  have hleft (x : E3) (hx : x ∈ S) : G (displaced w x) = x :=
    ((hG _ hx.2).2.2 x hx.1 rfl).symm
  have hsm (y : E3) (hy : y ∈ T) : ContDiffAt ℝ k G y := by
    have hx := hGT y hy
    have hs := regular_left_inverse (g := G) (h.regular_map hx.1) h.order
      (h.injective_derivative hx.1) (Eventually.mono (hS.mem_nhds hx) hleft)
    rw [(hG y hy).2.1] at hs
    exact hs
  let e : OpenPartialHomeomorph E3 E3 := {
    toFun := displaced w
    invFun := G
    source := S
    target := T
    map_source' := fun _ hx => hx.2
    map_target' := fun _ hy => hGT _ hy
    left_inv' := fun _ hx => hleft _ hx
    right_inv' := fun _ hy => (hG _ hy).2.1
    continuousOn_toFun := fun _ hx => (h.regular_map hx.1).continuousAt.continuousWithinAt
    continuousOn_invFun := fun _ hy => (hsm _ hy).continuousAt.continuousWithinAt
    open_source := hS
    open_target := hT }
  refine ⟨r, h.positive, e, rfl, rfl, rfl, ?_, fun _ hx => h.regular_map hx.1, hsm⟩
  intro x hx
  have hx' : r < ‖x‖ := by linarith
  refine ⟨hx', ?_⟩
  have hnorm := norm_sub_norm_le x (-w x)
  rw [sub_neg_eq_add, norm_neg] at hnorm
  unfold displaced
  linarith [h.small x hx']

theorem exterior_diffeomorphism (hk : k ≠ 0)
    (hs : ∀ᶠ x in infinity, ContDiffAt ℝ k w x)
    (h₀ : Tendsto w infinity (𝓝 0))
    (h₁ : Tendsto (fderiv ℝ w) infinity (𝓝 0)) :
    Nonempty (ExteriorDiffeo k (displaced w)) := by
  obtain ⟨R, hR, h⟩ := ADM.eventually_iff.mp
    (hs.and ((h₀.eventually (ball_mem_nhds _ zero_lt_one)).and
      (h₁.eventually (ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num)))))
  apply SmallDisplacement.chart (r := R)
  refine ⟨hR, hk, fun x hx => (h x hx).1, ?_, ?_⟩
  · intro x hx
    exact le_of_lt (by simpa [mem_ball] using (h x hx).2.1)
  · intro x hx
    exact le_of_lt (by simpa [mem_ball] using (h x hx).2.2)

end StationaryEnds.Completion
