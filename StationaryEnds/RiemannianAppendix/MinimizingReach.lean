module

public import StationaryEnds.RiemannianAppendix.NormalReach
public import StationaryEnds.RiemannianAppendix.SmoothExponential
public import StationaryEnds.RiemannianAppendix.TangentFrame

/-!
## Minimizers from the intrinsic length distance

For a fixed target maximize the length of an initial radial segment which
saturates the triangle inequality. A positive residual distance would
give a second short segment in a normal neighborhood. First variation
excludes a corner at the join, so uniqueness continues the original ray
and contradicts maximality.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real

open scoped ContDiff RealInnerProductSpace


open Blowdown
namespace MetricConnection
variable {g : E3 → Bil3} {C : MetricConnection g}

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {x : X}
namespace Exponential
variable (A : C.Exponential Φ x)

variable [MeasurableSpace X] {μ : Measure X} (h : Physical μ Φ g)
  (ha : LengthApprox Φ g)

include h in
theorem nonempty [ProperSpace X] (C : MetricConnection g) (x : X) :
    Nonempty (C.Exponential Φ x) := by
  obtain ⟨B,hB⟩ := C.exists_orthonormal (Φ.symm x)
  obtain ⟨F,hd,hf,he,hq⟩ := C.exists_exp h (Φ.symm x) B
  exact ⟨⟨F,hd,by rw [hf,Φ.apply_symm_apply],by rw [hf,he]; exact hB,hq⟩⟩

omit [MeasurableSpace X] in
theorem shifted_unit_arc {v : E3} (hv : ‖v‖ = 1) (a b : ℝ) :
    C.UnitArc a b (fun t => A.ray v (t-a)) (fun t => A.vel v (t-a)) := by
  refine ⟨⟨fun t _ => ?_,fun t _ => ?_⟩,fun t _ => by rw [A.speed,hv,one_pow]⟩
  · have hd := (A.tangent v (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
    rw [one_smul] at hd
    exact hd
  · have hd := (A.equation v (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
    rw [one_smul] at hd
    exact hd

include h in
theorem extend_join {v : E3} {w z : X} (B : C.Exponential Φ z) {p : E3}
    (hv : 0 < ‖v‖) (hp : 0 < ‖p‖)
    (he : Φ (A.F v) = z) (he' : Φ (B.F p) = w) (hd : dist w x = ‖v‖ + ‖p‖) :
    ∃ u : E3, Φ (A.F u) = w ∧ ‖u‖ = ‖v‖ + ‖p‖ := by
  let u := ‖v‖⁻¹ • v
  let a := ‖p‖⁻¹ • p
  obtain ⟨hu,hu'⟩ := RadialMap.unit_vector hv
  obtain ⟨ha,ha'⟩ := RadialMap.unit_vector hp
  have j : C.MinimizingJoin Φ 0 ‖v‖ (‖v‖+‖p‖) (A.ray u) (A.vel u)
      (fun t => B.ray a (t-‖v‖)) (fun t => B.vel a (t-‖v‖)) := by
    refine ⟨A.unit_arc hu _ _,B.shifted_unit_arc ha _ _,⟨hv,lt_add_of_pos_right _ hp⟩,?_,?_⟩
    · apply Φ.injective
      simp only [ray, u, hu', he, sub_self, zero_smul, B.base]
    · simp only [ray, a, add_sub_cancel_left, ha', he', zero_smul, A.base, hd, sub_zero]
  have hq := ((A.geodesic u _ _).unique j.right.toGeodesic j.join (j.no_corner h)).1
    (right_mem_Icc.mpr (le_add_of_nonneg_right hp.le))
  refine ⟨(‖v‖+‖p‖) • u, ?_, ?_⟩
  · change Φ (A.ray u (‖v‖+‖p‖)) = w
    rw [hq]
    simp only [ray,a,add_sub_cancel_left,ha',he']
  · rw [norm_smul,Real.norm_of_nonneg (add_pos hv hp).le,show ‖u‖ = 1 from hu,mul_one]

variable [ProperSpace X]

include h ha in
theorem local_step (y : X) (hy : x ≠ y) :
    ∃ v : E3, 0 < ‖v‖ ∧ ‖v‖ + dist y (Φ (A.F v)) = dist x y := by
  obtain ⟨R,hR,hreach⟩ := A.local_reach h ha
  let r := min (R/2) (dist x y)
  have hr : 0 < r := lt_min (half_pos hR) (dist_pos.mpr hy)
  obtain ⟨w,hw,hd⟩ := between h ha (show r ∈ Icc 0 (dist x y) from ⟨hr.le,min_le_right _ _⟩)
  obtain ⟨v,he,hv⟩ := hreach w (hw.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hR)))
  rw [hw] at hv
  exact ⟨v,hv ▸ hr,by rw [he,← hv,hd]⟩

include h ha in
theorem reaches : A.Reaches := by
  intro y
  by_cases hxy : x = y
  · exact ⟨0, A.base.trans hxy, by simp [hxy]⟩
  let T := {v : E3 | ‖v‖ + dist y (Φ (A.F v)) = dist x y}
  have hc : IsCompact T := by
    have hcl : IsClosed T := isClosed_eq (continuous_norm.add
      (continuous_const.dist (Φ.continuous.comp A.smooth.continuous))) continuous_const
    refine (isCompact_closedBall (0:E3) (dist x y)).of_isClosed_subset hcl ?_
    intro v hv
    rw [mem_closedBall,dist_zero_right]
    exact (le_add_of_nonneg_right dist_nonneg).trans_eq hv
  obtain ⟨a,ha',hat⟩ := A.local_step h ha y hxy
  obtain ⟨v,hv,hm⟩ := hc.exists_isMaxOn ⟨a,hat⟩ continuous_norm.continuousOn
  have hpos : 0 < ‖v‖ := ha'.trans_le (hm hat)
  let z := Φ (A.F v)
  change ‖v‖ + dist y z = dist x y at hv
  by_cases hz : z = y
  · refine ⟨v,hz,?_⟩
    rw [dist_comm,← hv,hz,dist_self,add_zero]
  obtain ⟨B⟩ := nonempty h C z
  obtain ⟨p,hp,hq⟩ := B.local_step h ha y hz
  let w := Φ (B.F p)
  have hx : dist z x ≤ ‖v‖ := by simpa [z,A.base] using A.length h v 0 zero_le_one
  have hw : dist w z ≤ ‖p‖ := by simpa [w,B.base] using B.length h p 0 zero_le_one
  change ‖p‖ + dist y w = dist z y at hq
  rw [dist_comm z y] at hq
  have hd : dist w x = ‖v‖ + ‖p‖ := by
    refine le_antisymm (by linarith [dist_triangle w z x]) ?_
    linarith [dist_triangle y w x,dist_comm y x]
  obtain ⟨u,hu,he⟩ := A.extend_join h B hpos hp rfl rfl hd
  have hut : u ∈ T := by
    change ‖u‖ + dist y (Φ (A.F u)) = dist x y
    rw [hu,he,add_assoc,hq,hv]
  have := show ‖u‖ ≤ ‖v‖ from hm hut
  linarith


end Exponential

end MetricConnection
end StationaryEnds.RiemannianAppendix
