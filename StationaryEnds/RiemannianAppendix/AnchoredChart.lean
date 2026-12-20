module

public import StationaryEnds.RiemannianAppendix.AsymptoticDistance

/-!
# Pointed maps from the asymptotic chart

Each map sends the compact complement of its coordinate domain to
the opposite basepoint. They are mutually inverse off the compact
cores and have uniformly bounded composition errors everywhere.
-/

@[expose] public section

noncomputable section

namespace StationaryEnds.RiemannianAppendix

open Set Filter Topology MeasureTheory Metric Real


open ADM (infinity)
open Completion Blowdown
open scoped ContDiff Classical

namespace FlatExterior

variable {X : Type*} [MetricSpace X] {Φ : E3 ≃ₜ X} {g : E3 → Bil3} {o : X}
    (B : FlatExterior g Φ o)

def toModel (x : E3) : E3 := if x ∈ B.e.source then B.e x else 0

def toSpace (u : E3) : E3 := if u ∈ B.e.target then B.e.symm u else Φ.symm o

theorem model_on {x : E3} (hx : x ∈ B.e.source) : B.toModel x = B.e x :=
  ite_eq_left hx

theorem space_on {u : E3} (hu : u ∈ B.e.target) : B.toSpace u = B.e.symm u :=
  ite_eq_left hu

@[simp]
theorem model_base : B.toModel (Φ.symm o) = 0 := by
  have h : Φ.symm o ∉ B.e.source := by
    intro hx
    have hh : B.R < dist (Φ (Φ.symm o)) o := B.source_outer hx
    rw [Φ.apply_symm_apply, dist_self] at hh
    linarith [B.pos]
  exact ite_eq_right h

@[simp]
theorem space_base : B.toSpace 0 = Φ.symm o := by
  have h : (0:E3) ∉ B.e.target := by
    rw [B.target]
    change ¬ 2*B.R < ‖(0:E3)‖
    rw [norm_zero]
    linarith [B.pos]
  exact ite_eq_right h

theorem space_model {x : E3} (hx : x ∈ B.e.source) : B.toSpace (B.toModel x) = x := by
  rw [B.model_on hx,B.space_on (B.e.map_source hx),B.e.left_inv hx]

theorem model_space {u : E3} (hu : u ∈ B.e.target) : B.toModel (B.toSpace u) = u := by
  rw [B.space_on hu,B.model_on (B.e.map_target hu),B.e.right_inv hu]

theorem space_model_error (x : E3) :
    dist (Φ (B.toSpace (B.toModel x))) (Φ x) ≤ 3 * B.R := by
  by_cases hx : x ∈ B.e.source
  · rw [B.space_model hx,dist_self]
    linarith [B.pos]
  rw [show B.toModel x = 0 from ite_eq_right hx,B.space_base,Φ.apply_symm_apply,dist_comm]
  exact (not_le.mp (fun h => hx (B.source h))).le

theorem model_space_error (u : E3) :
    dist (B.toModel (B.toSpace u)) u ≤ 2 * B.R := by
  by_cases hu : u ∈ B.e.target
  · rw [B.model_space hu,dist_self]
    linarith [B.pos]
  rw [show B.toSpace u = Φ.symm o from ite_eq_right hu,B.model_base,dist_zero_left]
  rw [B.target] at hu
  exact not_lt.mp hu

theorem model_near {x : E3} (hx : x ∈ B.e.source) : B.toModel =ᶠ[𝓝 x] B.e :=
  (eventually_mem_set.mpr (B.e.open_source.mem_nhds hx)).mono (fun _ hy => B.model_on hy)

theorem space_near {u : E3} (hu : u ∈ B.e.target) : B.toSpace =ᶠ[𝓝 u] B.e.symm :=
  (eventually_mem_set.mpr (B.e.open_target.mem_nhds hu)).mono (fun _ hv => B.space_on hv)

theorem space_limit : Tendsto B.toSpace infinity infinity :=
  B.backward.congr' (B.target_tail.mono (fun _ hu => (B.space_on hu).symm))

variable [ProperSpace X]

theorem model_limit : Tendsto B.toModel infinity infinity :=
  B.forward.congr' (B.source_tail.mono (fun _ hx => (B.model_on hx).symm))

theorem model_radius :
    Tendsto (fun x => ‖B.toModel x‖ / dist (Φ x) o) infinity (𝓝 1) := by
  have hr := B.radial
  rw [← infinity_eq_cocompact] at hr
  exact hr.congr' (B.source_tail.mono (fun x hx => by simp only [B.model_on hx]))

theorem space_radius :
    Tendsto (fun u => dist (Φ (B.toSpace u)) o / ‖u‖) infinity (𝓝 1) := by
  have h := (B.model_radius.comp B.space_limit).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [B.target_tail] with u hu
  rw [Function.comp_apply,B.model_space hu,inv_div]

omit [ProperSpace X] in
theorem derivative_space {C : ℝ} (hC : 1 < C) :
    ∀ᶠ u in infinity, DifferentiableAt ℝ B.toSpace u ∧
    ∀ v, let q := g (B.toSpace u) (fderiv ℝ B.toSpace u v) (fderiv ℝ B.toSpace u v)
         ‖v‖^2 ≤ C^2 * q ∧ q ≤ C^2 * ‖v‖^2 := by
  have hc : 1 < C^2 := by nlinarith
  have h₀ : 0 < C^2 := by linarith
  let δ := min (C^2-1) (1-1/C^2)
  have hδ : 0 < δ := lt_min (by linarith)
    (sub_pos.mpr ((div_lt_iff₀ h₀).mpr (by linarith)))
  have h := B.metric
  rw [← infinity_eq_cocompact] at h
  filter_upwards [B.target_tail,h.eventually (Metric.ball_mem_nhds _ hδ)] with u hu hv
  have he := B.space_near hu
  refine ⟨((B.inverse _ hu).differentiableAt (by simp)).congr_of_eventuallyEq he,fun v => ?_⟩
  dsimp only
  rw [B.space_on hu,he.fderiv_eq]
  let M := scaledPullback g 1 B.e.symm u
  have hm : ‖M-flatMetric‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hv).le
  have hb := (M-flatMetric).le_opNorm₂ v v
  simp only [sub_apply,flatMetric_apply,real_inner_self_eq_norm_sq,
    Real.norm_eq_abs] at hb
  have hlo := mul_le_mul_of_nonneg_right (hm.trans (min_le_right _ _)) (sq_nonneg ‖v‖)
  have hhi := mul_le_mul_of_nonneg_right (hm.trans (min_le_left _ _)) (sq_nonneg ‖v‖)
  have hM : M v v = g (B.e.symm u) (fderiv ℝ B.e.symm u v) (fderiv ℝ B.e.symm u v) := by
    simp only [M,scaledPullback_apply,one_pow,inv_one,one_mul]
  rw [← hM]
  constructor
  · rw [mul_comm,← div_le_iff₀ h₀,div_eq_inv_mul]
    rw [one_div] at hlo
    linarith [(abs_le.mp hb).1]
  linarith [(abs_le.mp hb).2]

theorem derivative_model {C : ℝ} (hC : 1 < C) :
    ∀ᶠ x in infinity, DifferentiableAt ℝ B.toModel x ∧
    ∀ v, ‖fderiv ℝ B.toModel x v‖^2 ≤ C^2 * g x v v := by
  filter_upwards [B.source_tail,B.model_limit.eventually (B.derivative_space hC)] with x hx hh
  have hf := ((B.smooth _ hx).differentiableAt (by simp)).congr_of_eventuallyEq (B.model_near hx)
  refine ⟨hf,fun v => ?_⟩
  have he : B.toSpace ∘ B.toModel =ᶠ[𝓝 x] id := by
    filter_upwards [B.e.open_source.mem_nhds hx] with y hy
    exact B.space_model hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hh.1 hf,fderiv_id] at hd
  have hid : fderiv ℝ B.toSpace (B.toModel x) (fderiv ℝ B.toModel x v) = v :=
    DFunLike.congr_fun hd v
  have hb := (hh.2 (fderiv ℝ B.toModel x v)).1
  rwa [B.space_model hx,hid] at hb

variable [MeasurableSpace X] {μ : Measure X}

theorem model_upper (h : Physical μ Φ g) (ha : LengthApprox Φ g) {C : ℝ} (hC : 1 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y,
      dist (B.toModel x) (B.toModel y) ≤ C * dist (Φ x) (Φ y) + D := by
  refine compare_distance_at_infinity h physical_euclidean
    (intrinsic_segments h.connection h ha) (o := o) (p := 0) (F := B.toModel) hC B.space_limit ?_ ?_ ?_
  · intro x
    by_cases hx : x ∈ B.e.source
    · exact Or.inl (B.space_model hx)
    exact Or.inr (ite_eq_right hx)
  · simpa only [Homeomorph.refl_apply,id_eq,dist_zero_right] using B.model_radius
  simpa only [flatMetric_apply,real_inner_self_eq_norm_sq] using B.derivative_model hC

theorem space_upper (h : Physical μ Φ g) {C : ℝ} (hC : 1 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ u v,
      dist (Φ (B.toSpace u)) (Φ (B.toSpace v)) ≤ C * dist u v + D := by
  refine compare_distance_at_infinity physical_euclidean h euclidean_segments
    (o := 0) (p := o) (F := B.toSpace) hC B.model_limit ?_ ?_ ?_
  · intro u
    by_cases hu : u ∈ B.e.target
    · exact Or.inl (B.model_space hu)
    right
    rw [show B.toSpace u = Φ.symm o from ite_eq_right hu,Φ.apply_symm_apply]
  · simpa only [Homeomorph.refl_apply,id_eq,dist_zero_right] using B.space_radius
  filter_upwards [B.derivative_space hC] with u hu
  refine ⟨hu.1,fun v => ?_⟩
  rw [flatMetric_apply,real_inner_self_eq_norm_sq]
  exact (hu.2 v).2

end FlatExterior

end StationaryEnds.RiemannianAppendix
